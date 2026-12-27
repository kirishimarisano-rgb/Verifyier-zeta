"""Round 1 soundness regressions. Native tests require rustc, including release builds."""
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
import z3

from zeta.agent import run_agent_loop
from zeta.anticheat import lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.codegen import PythonCodegen, RustCodegen, build_verified
from zeta.parser import parse_source
from zeta.verifier import _abstract_mod_expr, verify_program


def verified(src):
    program = parse_source(src)
    report = verify_program(program)
    assert report.passed, report.to_dict()
    return program


def runtime(tmp_path, src, py, rs, *, overflow=False, filename="test.zeta"):
    program = verified(src)
    script = tmp_path / "main.py"
    script.write_text(PythonCodegen(program, "", filename).generate() + py, encoding="utf-8")
    subprocess.run([sys.executable, str(script)], check=True, timeout=10)
    main = tmp_path / "main.rs"
    main.write_text(RustCodegen(program, "", filename).generate() + "fn main() {" + rs + "}", encoding="utf-8")
    exe = tmp_path / "main.exe"
    subprocess.run(["rustc", "--edition=2021", "-O", str(main), "-o", str(exe)], check=True, timeout=30)
    run = subprocess.run([str(exe)], capture_output=True, timeout=10)
    if overflow:
        assert run.returncode != 0 and b"Zeta int" in run.stderr
    else:
        assert run.returncode == 0, run.stderr


BUMP = """
fn bump(mut x: int) -> bool ensures { x == old(x) + 1; result; }
{ x = x + 1; return true; }
"""


@pytest.mark.parametrize("expr", [
    "if true { bump(x) } else { false }", "false && bump(x)", "true || bump(x)",
    "if false { bump(x) } else { true }", "[bump(x)][0]", "Flag { b: bump(x) }.b",
    "len([bump(x)]) > 0", "bump(x) == true",
])
def test_conditional_and_nested_mut(expr):
    src = "struct Flag { b: bool, }" + BUMP + """
    fn f() -> int ensures { result == 0; } {
        let mut x: int = 0;
        let mut i: int = 0;
        while i < 5 invariant { 0 <= i; i <= 5; } decreases { 5 - i } {
            let ignored: bool = EXPR;
            i = i + 1;
        }
        return x;
    }""".replace("EXPR", expr)
    report = verify_program(parse_source(src))
    assert any("mut call" in e["message"] for e in report.errors)


@pytest.mark.parametrize("stmt", [
    "while bump(x) decreases { 0 } { return 1; }",
    "a[step(x)] = 2;", "let y: i64 = step(x) as i64;",
    "let z: int = [1][step(x)];",
])
def test_other_effect_positions(stmt):
    src = BUMP + """
    fn step(mut x: int) -> int { x = 1; return 0; }
    fn f() -> int { let mut x: int = 0; let mut a: Array<int> = [0]; STMT return x; }
    """.replace("STMT", stmt)
    assert any("mut call" in e["message"] for e in verify_program(parse_source(src)).errors)


def test_loop_havoc_and_writeback(tmp_path):
    src = BUMP + """
    fn f() -> int ensures { result == 5; } {
        let mut x: int = 0;
        while x < 5 invariant { 0 <= x; x <= 5; } decreases { 5 - x } {
            bump(x);
        }
        return x;
    }"""
    runtime(tmp_path, src, "assert f() == 5", "assert_eq!(f(), 5);")


@pytest.mark.parametrize("ty,start,end", [("i64", "0", "7"), ("bool", "false", "true")])
def test_mut_same_type(tmp_path, ty, start, end):
    src = f"""
    fn setval(mut x: {ty}) -> {ty} ensures {{ x == {end}; result == {start}; }}
    {{ x = {end}; return {start}; }}
    fn f() -> {ty} ensures {{ result == {end}; }} {{
        let mut x: {ty} = {start}; let y = setval(x); return x;
    }}"""
    runtime(tmp_path, src, f"assert f() == {end.title()}", f"assert_eq!(f(), {end});")


def test_struct_rebinding_and_snapshot(tmp_path):
    src = """
    struct S { x: int, }
    fn replace(mut s: S) -> S ensures { s.x == 9; result.x == old(s.x); } {
        let before = s; s = S { x: 9 }; return before;
    }
    fn f() -> int ensures { result == 10; } {
        let mut s = S { x: 1 }; let prev = replace(s); return prev.x + s.x;
    }"""
    runtime(tmp_path, src, "assert f() == 10", "assert_eq!(f(), 10);")


def test_keyword_forwarding(tmp_path):
    src = """
    fn change(mut x: int) ensures { x == 3; } { x = 3; }
    fn forward(mut match: int) ensures { match == 3; } { change(match); }
    """
    runtime(tmp_path, src, "", "let mut x = 0i64; forward(&mut x); assert_eq!(x,3);")


def test_value_copy_and_mut_snapshot(tmp_path):
    src = """
    struct S { x: int, }
    fn change(mut a: S, b: S) ensures { a.x == b.x + 1; } { a.x = b.x + 1; }
    fn f() -> int ensures { result == 3; } {
        let mut a = S { x: 1 }; let b = a; change(a, a); return a.x + b.x;
    }"""
    runtime(tmp_path, src, "assert f() == 3", "assert_eq!(f(), 3);")


@pytest.mark.parametrize("ty", ["i64", "int"])
@pytest.mark.parametrize("op,expected", [("/", [-3, -3, 3]), ("%", [-1, 1, -1])])
def test_division(tmp_path, ty, op, expected):
    src = f"""fn f(a: {ty}, b: {ty}) -> {ty}
        requires {{ b == 2 || b == -2; }}
        ensures {{ result == a {op} b; }} {{ return a {op} b; }}"""
    args = [(-7, 2), (7, -2), (-7, -2)]
    py = "\n".join(f"assert f({a},{b}) == {e}" for (a,b),e in zip(args, expected))
    rs = "".join(f"assert_eq!(f({a},{b}),{e});" for (a,b),e in zip(args, expected))
    runtime(tmp_path, src, py, rs)


@pytest.mark.parametrize("expression,ty,x", [
    ("x + 1", "int", 2**63-1), ("-x", "int", -(2**63)), ("x as int", "u64", 2**63)
])
def test_rust_checked_int(tmp_path, expression, ty, x):
    src = f"fn f(x: {ty}) -> int ensures {{ result == {expression}; }} {{ return {expression}; }}"
    runtime(tmp_path, src, f"assert f({x}) == 2**63", f"f({x});", overflow=True)


def test_old_local():
    report = verify_program(parse_source("fn f() { let x = 1; assert { old(x) == 1; }; }"))
    assert any(e["rule"] == "TYPE_ERROR" for e in report.errors)


def test_shadow_after_assignment():
    src = """fn f() -> int ensures { result == 0; } {
        let mut x = 0; if true { x = 2; let x = 1; } return x;
    }"""
    assert not verify_program(parse_source(src)).passed


def test_fresh_symbol_collision():
    src = """fn one() -> int ensures { result == 1; } { return 1; }
    fn f(ret_one_1: int) -> int ensures { result == ret_one_1; } { return one(); }"""
    assert not verify_program(parse_source(src)).passed


@pytest.mark.parametrize("src", [
    "spec fn pos(x: int) -> bool requires { x > 0; } { true } fn f() ensures { pos(0); } {}",
    "spec fn bad(x: int) -> int { 1 / x }",
    "spec fn bad(x: int) -> int ensures { result > x; } { x }",
    "fn f() ensures { 1 / 0 == 1 / 0; } {}",
    "fn f() requires { 1 % 0 == 1 % 0; } {}",
    "fn f() ensures { exists |k: int| 1 / k == 1; } {}",
])
def test_spec_domains(src):
    assert not verify_program(parse_source(src)).passed
    verified("""spec fn q(x: int) -> int requires { x != 0; } { 1 / x }
    fn safe() ensures { forall |k: int| k != 0 ==> q(k) == 1 / k; } {}""")


def test_abstraction_avoids_capture_and_preserves_order():
    x, y, free = z3.Ints("x y _ab_0_x")
    mod = z3.Function("M", *([z3.IntSort()] * 3))
    original = z3.ForAll([x,y], x % y == free)
    abstract = _abstract_mod_expr(original, mod, {})
    assert abstract.body().eq(z3.ForAll([x,y], mod(x,y) == free).body())


def test_lambda_abstraction():
    x = z3.Int("x")
    mod = z3.Function("M", *([z3.IntSort()] * 3))
    lam = z3.Lambda([x], x % 2)
    assert _abstract_mod_expr(lam, mod, {}).eq(lam)


def locked(tmp_path):
    spec = tmp_path / "f.zeta.spec"
    impl = tmp_path / "f.zeta"
    contract = "fn f() -> int ensures { result == 1; }"
    spec.write_text(contract + ";")
    impl.write_text(contract + " { return 1; }")
    lock, _ = lock_spec_file(spec)
    return spec, lock, impl


def test_duplicate_lock_key(tmp_path):
    spec, lock, impl = locked(tmp_path)
    lock.write_text('{"items": {},' + lock.read_text()[1:])
    assert not monitor_files(spec, lock, impl).passed


@pytest.mark.parametrize("agent", [True, False])
def test_monitor_snapshot(tmp_path, monkeypatch, agent):
    spec, lock, impl = locked(tmp_path)
    read = Path.read_text
    count = 0

    def swapped(path, *args, **kwargs):
        nonlocal count
        if path == impl:
            count += 1
            if count > 1:
                return "fn f() -> int { return 42; }"
        return read(path, *args, **kwargs)

    monkeypatch.setattr(Path, "read_text", swapped)
    if agent:
        assert run_agent_loop(spec, lock, impl, "unused").passed
    else:
        assert build_verified(spec, lock, impl, "python").passed
        assert "42" not in impl.with_suffix(".py").read_text().split("def f(")[1]
    assert count == 1


def test_agent_cannot_replace_spec_and_lock(tmp_path, monkeypatch):
    spec, lock, impl = locked(tmp_path)
    impl.write_text(impl.read_text().replace("return 1", "return 2"))

    def replace(*args, **kwargs):
        spec.write_text(spec.read_text().replace("== 1", "== 2"))
        impl.write_text(impl.read_text().replace("== 1", "== 2"))
        lock_spec_file(spec)
        return SimpleNamespace(returncode=0)

    monkeypatch.setattr(subprocess, "run", replace)
    report = run_agent_loop(spec, lock, impl, "dummy")
    assert report.breaker_reason == "CONTRACT_CHANGED"


@pytest.mark.parametrize("stage", ["POSTCONDITION", "CANDIDATE"])
def test_auditor_unknown(monkeypatch, stage):
    original = z3.Solver.check

    def check(solver, *args):
        terms = solver.assertions().sexpr()
        if ("result" in terms if stage == "POSTCONDITION" else "(not (and (=" in terms):
            return z3.unknown
        return original(solver, *args)

    monkeypatch.setattr(z3.Solver, "check", check)
    report = audit_program(parse_source("fn f(x: int) -> int ensures { result == x + 2; };"))
    assert not report.passed
    assert any(f.rule == stage + "_SOLVER_UNKNOWN" for f in report.functions[0].findings)


def test_auditor_domain():
    report = audit_program(parse_source("fn f(x: int) -> int ensures { result == 10 / x; };"))
    assert not report.passed
    assert any(f.rule == "SPEC_DOMAIN" for f in report.functions[0].findings)


def test_filename_cannot_emit_code(tmp_path):
    runtime(tmp_path, "fn f() -> int { return 1; }", "assert f() == 1", "assert_eq!(f(),1);",
            filename='"""\nraise RuntimeError()\n"""')


def test_python_keyword_collision(tmp_path):
    src = "fn f(from: int, from_: int) -> int ensures { result == from; } { return from; }"
    runtime(tmp_path, src, "assert f(1,2) == 1", "assert_eq!(f(1,2),1);")


def test_python_local_shadow(tmp_path):
    src = """fn f() -> int ensures { result == 1; } {
        let v = 1; if true { let v = 2; } return v;
    }"""
    runtime(tmp_path, src, "assert f() == 1", "assert_eq!(f(), 1);")


def test_rust_index_write_uses_original_storage(tmp_path):
    src = """fn f() -> int ensures { result == 9; } {
        let mut a: Array<Array<int>> = [[0]]; a[0][0] = 9; return a[0][0];
    }"""
    runtime(tmp_path, src, "assert f() == 9", "assert_eq!(f(), 9);")



def test_mutable_array_rebinding(tmp_path):
    src = """fn change(mut a: Array<int>) ensures { len(a) == 1; a[0] == 8; } {
        a = [8];
    }
    fn f() -> int ensures { result == 8; } {
        let mut a: Array<int> = [0]; change(a); return a[0];
    }"""
    runtime(tmp_path, src, "a = [0]\nchange(a)\nassert a == [8] and f() == 8",
            "let mut a = vec![0]; change(&mut a); assert_eq!(a, vec![8]); assert_eq!(f(),8);")


def test_repeated_values_do_not_alias(tmp_path):
    src = """fn f() -> int ensures { result == 0; } {
        let x: Array<int> = [0]; let mut a = [x, x]; a[0][0] = 9; return a[1][0];
    }"""
    runtime(tmp_path, src, "assert f() == 0", "assert_eq!(f(),0);")


def test_struct_fields_do_not_alias(tmp_path):
    src = """struct Pair { a: Array<int>, b: Array<int>, }
    fn f() -> int ensures { result == 0; } {
        let x: Array<int> = [0]; let mut p = Pair { a: x, b: x };
        p.a[0] = 9; return p.b[0];
    }"""
    runtime(tmp_path, src, "assert f() == 0", "assert_eq!(f(),0);")



def test_auditor_unknown_needs_real_witness(monkeypatch):
    check = z3.Solver.check
    attempts = []

    def incomplete(solver, *args):
        terms = solver.assertions().sexpr()
        if "result" in terms:
            attempts.append(terms)
            if len(attempts) == 1:
                return z3.unknown
        return check(solver, *args)

    monkeypatch.setattr(z3.Solver, "check", incomplete)
    src = "fn f(a: Array<int>) -> int requires { len(a) > 0; } ensures { result == a[0] + 2; };"
    assert audit_program(parse_source(src)).passed
    assert len(attempts) == 2

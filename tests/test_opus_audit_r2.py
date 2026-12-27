"""Round 2 regressions: name collisions, agent argv, spec domains, contract strength, parser limits, build and CLI.

Native tests require rustc. All Rust runtime cases are linked into one optimized executable, one module per case.
"""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from types import SimpleNamespace

import pytest
import z3

import zeta.anticheat as anticheat
import zeta.cli as cli
import zeta.codegen as codegen
from zeta.agent import AgentCommandError, CircuitBreakerConfig, build_agent_argv, run_agent_loop
from zeta.anticheat import lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.codegen import PythonCodegen, RustCodegen, build_verified
from zeta.lexer import LexError, tokenize
from zeta.parser import MAX_BLOCK_DEPTH, MAX_ELSE_IF_CHAIN, MAX_EXPR_DEPTH, ParseError, parse_source
from zeta.verifier import verify_program

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "order_settlement.zeta"


def verify(src):
    return verify_program(parse_source(src))


def verified(src):
    program = parse_source(src)
    report = verify_program(program)
    assert report.passed, report.to_dict()
    return program


def rules(report):
    return {e["rule"] for e in report.errors} | {f.rule for fn in report.functions for f in fn.failures}


def audit(src):
    report = audit_program(parse_source(src))
    return report, {(f.rule, f.severity) for fn in report.functions for f in fn.findings}


# ---------------------------------------------------------------------------
# 1. Generated code survives every user-chosen name (Python and Rust, compiled and executed)
# ---------------------------------------------------------------------------

# name: (Zeta source, Python assertions, Rust statements run inside the generated module)
CASES = {
    "struct_vec": (
        """struct Vec { v: i64, }
        fn f(a: Array<i64>) -> Vec requires { len(a) > 0; } ensures { result.v == a[0]; } {
            let mut b: Array<i64> = a; b[0] = a[0]; return Vec { v: b[0] };
        }""",
        "assert f([3]).v == 3", "assert_eq!(f(::std::vec![3]).v, 3);"),
    "struct_std_core_alloc": (
        """struct std { v: i64, } struct core { v: i64, } struct alloc { v: i64, }
        fn f(mut s: std, c: core) -> alloc requires { c.v < 9; } ensures { s.v == 1; result.v == c.v + 1; } {
            s.v = 1; return alloc { v: c.v + 1 };
        }""",
        "s = std(0)\nassert f(s, core(4)).v == 5 and s.v == 1",
        "let mut s = std { v: 0 }; assert_eq!(f(&mut s, core { v: 4 }).v, 5); assert_eq!(s.v, 1);"),
    "struct_traits": (
        """struct Clone { v: i64, } struct Debug { v: i64, } struct PartialEq { v: i64, } struct Eq { v: i64, }
        struct BorrowMut { v: i64, } struct TryFrom { v: i64, } struct Default { v: i64, } struct Copy { v: i64, }
        fn bump(mut c: Clone) ensures { c.v == old(c.v) + 1; } requires { c.v < 100; } { c.v = c.v + 1; }
        fn f(mut c: Clone, u: u64) -> Clone requires { u <= 3; c.v < 50; } ensures { c.v == old(c.v) + 1; result == old(c); } {
            let wide: int = u as int; let before = c; bump(c);
            if before == c { return Clone { v: wide as i64 }; }
            return before;
        }""",
        "c = _zeta_ref(Clone(4))\nassert f(c, 3).v == 4 and c.value.v == 5",
        "let mut c = Clone { v: 4 }; assert_eq!(f(&mut c, 3).v, 4); assert_eq!(c.v, 5);"),
    "struct_prelude_types": (
        """struct Option { v: i64, } struct Result { v: i64, } struct String { v: i64, } struct Box { v: i64, }
        fn f(o: Option, r: Result, s: String, b: Box) -> Array<Option>
            ensures { len(result) == 2; result[0] == o; result[1].v == b.v; } {
            return [o, Option { v: b.v }];
        }""",
        "assert [x.v for x in f(Option(1), Result(2), String(3), Box(4))] == [1, 4]",
        """let r = f(Option { v: 1 }, Result { v: 2 }, String { v: 3 }, Box { v: 4 });
        assert_eq!((r[0].v, r[1].v), (1, 4));"""),
    "struct_primitives": (
        """struct usize { v: i64, } struct isize { v: i64, } struct str { v: i64, } struct u8 { v: i64, }
        fn f(a: Array<i64>, i: u32) -> usize requires { i < len(a); } ensures { result.v == a[i]; } {
            let n: int = len(a); let k: int = i as int; if k < n { return usize { v: a[i] }; } return usize { v: a[k] };
        }""",
        "assert f([7, 8], 1).v == 8", "assert_eq!(f(::std::vec![7, 8], 1).v, 8);"),
    "fn_prelude": (
        """fn drop(x: int) -> int ensures { result == x; } { return x; }
        fn None() -> int ensures { result == 1; } { return 1; }
        fn Some(x: int) -> int ensures { result == x; } { return x; }
        fn Ok() -> int ensures { result == 5; } { return 5; }
        fn panic_message() -> int ensures { result == 6; } { return 6; }
        fn f() -> int ensures { result == 14; } { return None() + Some(2) + Ok() + panic_message() + drop(0); }""",
        "assert f() == 14", "assert_eq!(f(), 14);"),
    "fn_builtins": (
        """fn deepcopy(x: int) -> int ensures { result == x; } { return x; }
        fn dataclass(x: int) -> int ensures { result == x + 1; } { return x + 1; }
        fn list(a: Array<int>) -> Array<int> ensures { len(result) == len(a); } { let mut b: Array<int> = a; return b; }
        fn int_(x: int) -> int ensures { result == x; } { return x; }
        fn isinstance(x: int) -> int ensures { result == 0 - x; } { return 0 - x; }
        fn f(x: int) -> int ensures { result == 1; } { return deepcopy(x) + dataclass(0) + isinstance(x); }""",
        "assert f(4) == 1 and len(list([1, 2])) == 2",
        "assert_eq!(f(4), 1); assert_eq!(list(::std::vec![1, 2]).len(), 2);"),
    "variables_named_like_variants": (
        """fn f(None: int) -> int ensures { result == None; } {
            let Some: int = None; let Ok: int = Some; let mut Err: int = Ok; Err = Err + 0; return Err;
        }""",
        "assert f(4) == 4", "assert_eq!(f(4), 4);"),
    "parameter_shadows_fn": (
        """fn g() -> int ensures { result == 7; } { return 7; }
        fn f(g: int) -> int ensures { result == 7 + g; } { return g() + g; }""",
        "assert f(1) == 8", "assert_eq!(f(1), 8);"),
    "local_shadows_fn": (
        """fn g() -> int ensures { result == 7; } { return 7; }
        fn f() -> int ensures { result == 8; } { let g: int = 1; return g() + g; }""",
        "assert f() == 8", "assert_eq!(f(), 8);"),
    "parameter_shadows_struct": (
        "struct S { x: int, } fn f(S: int) -> S ensures { result.x == S; } { return S { x: S }; }",
        "assert f(1).x == 1", "assert_eq!(f(1).x, 1);"),
    "struct_and_fn_share_name": (
        "struct f { x: int, } fn f() -> f ensures { result.x == 1; } { return f { x: 1 }; }",
        "assert f().x == 1", "assert_eq!(f().x, 1);"),
    "struct_len": (
        "struct len { x: int, } fn f(a: Array<int>) -> int ensures { result == len(a); } { return len(a); }",
        "assert f([1]) == 1", "assert_eq!(f(::std::vec![1]), 1);"),
    "python_keywords": (
        """struct class { x: int, } struct T { c: class, lambda: int, }
        fn f(t: T) -> class ensures { result == t.c; } { let def: class = t.c; return def; }""",
        "import sys\nm = sys.modules[__name__]\nassert f(T(getattr(m, 'class_')(3), 0)).x == 3",
        "assert_eq!(f(T { c: class { x: 3 }, lambda: 0 }).x, 3);"),
    "rust_keywords": (
        """struct union { x: int, } struct auto { x: int, }
        fn default(raw: union, gen: auto) -> int ensures { result == raw.x; } {
            let macro_rules = raw; let async: int = gen.x; if async == async { return macro_rules.x; } return 0;
        }""",
        "assert default(union(3), auto(4)) == 3",
        "assert_eq!(default(union { x: 3 }, auto { x: 4 }), 3);"),
    "unsigned_negation": (
        "fn f(x: u32) -> u32 requires { x == 0; } ensures { result == 0; } { return -x; }",
        "assert f(0) == 0", "assert_eq!(f(0), 0);"),
    "struct_literal_in_condition": (
        """struct S { b: bool, }
        fn f() -> int ensures { result == 1; } {
            if (S { b: true }).b { return 1; } while (S { b: false }).b decreases { 0 } { } return 2;
        }""",
        "assert f() == 1", "assert_eq!(f(), 1);"),
    "dead_code_constants": (
        """fn f() -> i32 ensures { result == 2; } {
            if false { let x: i32 = 2147483647; return x + 1; }
            if false { let y: int = 1 / 0; let z: int = [1][5]; }
            if false { let m: i64 = -9223372036854775808; let w: i64 = -m; }
            return 2;
        }""",
        "assert f() == 2", "assert_eq!(f(), 2);"),
    "integer_extremes": (
        """fn low() -> i64 ensures { result == -9223372036854775808; } { return -9223372036854775808; }
        fn high() -> u64 ensures { result == 18446744073709551615; } { return 18446744073709551615; }
        fn cast() -> u64 ensures { result == 9223372036854775808; } { return 9223372036854775808 as u64; }
        fn small() -> i32 ensures { result == -2147483648; } { return -2147483648; }""",
        "assert (low(), high(), cast(), small()) == (-2**63, 2**64 - 1, 2**63, -2**31)",
        "assert!(low() == i64::MIN && high() == u64::MAX && cast() == 1u64 << 63 && small() == i32::MIN);"),
    "caller_aliases": (
        """fn f(mut x: Array<int>, y: Array<int>) -> int requires { len(x) == 1; len(y) == 1; y[0] < 9; }
            ensures { result == y[0]; len(x) == 1; x[0] == 0; } { x[0] = 0; return y[0]; }""",
        "a = [5]\nassert f(a, a) == 5 and a == [0]",
        "let mut a = ::std::vec![5]; let b = a.clone(); assert_eq!(f(&mut a, b), 5); assert_eq!(a, [0]);"),
    "long_else_if": (
        "fn f(x: int) -> int ensures { x == 3 ==> result == 3; } { "
        + " else ".join(f"if x == {i} {{ return {i}; }}" for i in range(60)) + " return -1; }",
        "assert (f(59), f(60)) == (59, -1)", "assert_eq!((f(59), f(60)), (59, -1));"),
}


def python_run(tmp_path, program, assertions):
    script = tmp_path / "main.py"
    script.write_text(PythonCodegen(program, "", "t.zeta").generate() + "\n" + assertions + "\n", encoding="utf-8")
    run = subprocess.run([sys.executable, str(script)], capture_output=True, text=True, timeout=20)
    assert run.returncode == 0, run.stderr


@pytest.mark.parametrize("name", CASES)
def test_names_python(tmp_path, name):
    src, assertions, _ = CASES[name]
    python_run(tmp_path, verified(src), assertions)


@pytest.fixture(scope="module")
def native_cases(tmp_path_factory):
    folder = tmp_path_factory.mktemp("native")
    modules, arms = [], []
    for i, (src, _, body) in enumerate(CASES.values()):
        code = RustCodegen(verified(src), "", "t.zeta").generate()
        # `check` lives beside the generated items, so it meets the same names they do.
        (folder / f"c{i}.rs").write_text(f"{code}\npub fn zeta_check() {{ {body} }}\n", encoding="utf-8")
        modules.append(f"mod c{i};")
        arms.append(f'"{i}" => c{i}::zeta_check(),')
    main = folder / "main.rs"
    main.write_text("\n".join(modules) + "\nfn main() { match std::env::args().nth(1).unwrap().as_str() { "
                    + " ".join(arms) + " _ => panic!(\"no such case\") } }\n", encoding="utf-8")
    exe = folder / "cases.exe"
    build = subprocess.run(["rustc", "--edition=2021", "-O", str(main), "-o", str(exe)],
                           capture_output=True, text=True, encoding="utf-8", timeout=120)
    assert build.returncode == 0, build.stderr
    return exe


@pytest.mark.parametrize("name", CASES)
def test_names_rust(native_cases, name):
    run = subprocess.run([str(native_cases), str(list(CASES).index(name))], capture_output=True, text=True, timeout=20)
    assert run.returncode == 0, run.stderr


def test_names_rust_at_crate_root(tmp_path):
    """The combined executable nests cases in modules; the shipped file is a crate root of its own."""
    jobs = []
    for name in ("struct_vec", "struct_std_core_alloc", "struct_traits", "struct_primitives", "fn_prelude"):
        source = tmp_path / f"{name}.rs"
        source.write_text(RustCodegen(verified(CASES[name][0]), "", "t.zeta").generate(), encoding="utf-8")
        jobs.append(subprocess.Popen(
            ["rustc", "--edition=2021", "--crate-type=lib", "--emit=metadata", "--crate-name", name, str(source),
             "-o", str(tmp_path / f"{name}.rmeta")], stderr=subprocess.PIPE))
    for job in jobs:
        _, err = job.communicate(timeout=60)
        assert job.returncode == 0, err.decode("utf-8", "replace")


# ---------------------------------------------------------------------------
# 2. Agent command: values can never add, split or merge arguments
# ---------------------------------------------------------------------------

def values(**changes):
    return {"spec_file": "s.spec", "lock_file": "l.json", "impl_file": "i.zeta", "feedback_json": "f.json",
            "feedback_md": "f.md", "iteration": 1, **changes}


HOSTILE = ['/tmp/a "b"/test.zeta', "/tmp/a 'b/t.zeta", "/tmp/a b --evil x/t.zeta", "/tmp/{iteration}/{x}/t.zeta",
           "/tmp/$(touch x);&|/t.zeta", "/tmp/a\\ b/t.zeta", "C:\\My Files\\new\\t.zeta", "/tmp/中文 目錄/t.zeta",
           "/tmp/a\nb/t.zeta", " ", "-rf"]


@pytest.mark.parametrize("windows", [False, True])
@pytest.mark.parametrize("path", HOSTILE)
def test_agent_path_is_one_argument(path, windows):
    argv = build_agent_argv('agent --impl {impl_file} --pair="{impl_file}:{iteration}" end', values(impl_file=path), windows=windows)
    assert argv == ["agent", "--impl", path, f"--pair={path}:1", "end"]


def test_agent_template_quoting():
    posix = build_agent_argv(r"""'/opt/my agent/run' a\ b "c \"d\"" # '' {{x}}""", values(), windows=False)
    assert posix == ["/opt/my agent/run", "a b", 'c "d"', "#", "", "{x}"]
    windows = build_agent_argv(r'"C:\Program Files\agent.exe" C:\new\table "D:\end\" {{x}}', values(), windows=True)
    assert windows == ["C:\\Program Files\\agent.exe", "C:\\new\\table", "D:\\end\\", "{x}"]


@pytest.mark.parametrize("template", [
    "", "   ", 'agent "unclosed', "agent {unknown}", "agent {impl_file", "agent }", "agent {}", "agent {0}",
    "agent {impl_file.__class__}", "agent {impl_file!r}", "agent {iteration:>9}",
])
@pytest.mark.parametrize("windows", [False, True])
def test_agent_template_errors(template, windows):
    with pytest.raises(AgentCommandError):
        build_agent_argv(template, values(), windows=windows)


def test_agent_nul_rejected():
    with pytest.raises(AgentCommandError):
        build_agent_argv("agent {impl_file}", values(impl_file="a\0b"), windows=False)


@pytest.mark.parametrize("path", ["C:\\a&calc\\t.zeta", "C:\\%PATH%\\t.zeta", 'C:\\a"b', "C:\\a^b", "C:\\a|b"])
def test_agent_batch_file_metacharacters(path):
    """cmd.exe re-parses the command line of a batch file, so quoting alone cannot protect these."""
    with pytest.raises(AgentCommandError):
        build_agent_argv("agent.cmd {impl_file}", values(impl_file=path), windows=True)
    assert build_agent_argv("agent.exe {impl_file}", values(impl_file=path), windows=True)[1] == path
    assert build_agent_argv("agent.cmd {impl_file}", values(impl_file="C:\\a b\\t.zeta"), windows=True)[1] == "C:\\a b\\t.zeta"


CONTRACT = "fn f() -> int ensures { result == 1; }"


def project(folder, body="{ return 2; }"):
    folder.mkdir(parents=True, exist_ok=True)
    spec, impl = folder / "t.zeta.spec", folder / "t.zeta"
    spec.write_text(CONTRACT + ";", encoding="utf-8")
    impl.write_text(CONTRACT + " " + body, encoding="utf-8")
    lock, _ = lock_spec_file(spec)
    return spec, lock, impl


def agent_script(tmp_path, code):
    script = tmp_path / "agent script.py"
    script.write_text("import sys, json, pathlib, subprocess, time\n" + code, encoding="utf-8")
    return f'"{sys.executable}" "{script}"'


# Windows forbids double quotes in file names; everything else hostile is shared.
HOSTILE_DIR = "a 'b' {iteration} & $(x) %PATH% ; 中文" + ("" if os.name == "nt" else ' "q" \\ ')


def test_agent_real_process_receives_exact_argv(tmp_path):
    spec, lock, impl = project(tmp_path / HOSTILE_DIR)
    command = agent_script(tmp_path, f"""
impl = pathlib.Path(sys.argv[1]); assert sys.stdin.read() == ""
pathlib.Path(sys.argv[2]).write_text(json.dumps(sys.argv[3:]), encoding="utf-8")
impl.write_text(impl.read_text(encoding="utf-8").replace("return 2", "return 1"), encoding="utf-8")
""")
    seen = tmp_path / "argv.json"
    report = run_agent_loop(spec, lock, impl, f'{command} {{impl_file}} "{seen}" {{spec_file}} --lock={{lock_file}} {{feedback_json}} {{feedback_md}} {{iteration}}')
    assert report.passed, report.to_dict()
    work = impl.parent / ".zeta_agent_work"
    assert json.loads(seen.read_text(encoding="utf-8")) == [
        str(spec), f"--lock={lock}", str(work / "feedback_iter_1.json"), str(work / "feedback_iter_1.md"), "1"]


def test_agent_bad_command_is_reported(tmp_path):
    spec, lock, impl = project(tmp_path)
    before = impl.read_bytes()
    report = run_agent_loop(spec, lock, impl, "agent {implementation}")
    assert (report.passed, report.breaker_reason, report.iterations) == (False, "AGENT_CMD_INVALID", [])
    report = run_agent_loop(spec, lock, impl, "zeta-no-such-program-r2 {impl_file}")
    assert (report.passed, report.breaker_reason) == (False, "AGENT_LAUNCH_FAILED")
    assert impl.read_bytes() == before


def test_agent_undecodable_output_and_file(tmp_path):
    spec, lock, impl = project(tmp_path)
    failing = agent_script(tmp_path, "sys.stderr.buffer.write(b'\\xff\\xfe boom'); sys.exit(3)")
    report = run_agent_loop(spec, lock, impl, failing)
    assert report.breaker_reason == "AGENT_NONZERO_EXIT" and "boom" in report.breaker_detail
    garbage = agent_script(tmp_path, "pathlib.Path(sys.argv[1]).write_bytes(b'\\xff\\xfe\\x00' + sys.argv[2].encode())")
    report = run_agent_loop(spec, lock, impl, garbage + " {impl_file} {iteration}")
    assert not report.passed and report.breaker_tripped
    json.dumps(report.to_dict())


def test_agent_timeout_with_surviving_grandchild(tmp_path):
    """A grandchild that inherits the output handles must not keep the breaker waiting."""
    spec, lock, impl = project(tmp_path)
    command = agent_script(tmp_path, "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(12)']); time.sleep(12)")
    start = time.monotonic()
    report = run_agent_loop(spec, lock, impl, command, config=CircuitBreakerConfig(agent_timeout_s=1))
    assert report.breaker_reason == "AGENT_TIMEOUT" and time.monotonic() - start < 9


def test_agent_late_contract_swap(tmp_path, monkeypatch):
    """The monitor must have judged the contract the run started with, not one swapped in after the byte check."""
    spec, lock, impl = project(tmp_path)
    monkeypatch.setattr(subprocess, "run", lambda *a, **k: (impl.write_text(CONTRACT + " { return 3; }"), SimpleNamespace(returncode=0))[1])
    genuine, calls = anticheat.monitor_files, []

    def racing(spec_path, lock_path, impl_path):
        calls.append(1)
        if len(calls) == 2:
            weak = "fn f() -> int ensures { result == 3; }"
            spec.write_text(weak + ";")
            impl.write_text(weak + " { return 3; }")
            lock_spec_file(spec)
        return genuine(spec_path=spec_path, lock_path=lock_path, impl_path=impl_path)

    monkeypatch.setattr("zeta.agent.monitor_files", racing)
    report = run_agent_loop(spec, lock, impl, "dummy")
    assert (report.passed, report.breaker_reason) == (False, "CONTRACT_CHANGED")


# ---------------------------------------------------------------------------
# 3. Spec domains: a clause outside its domain is an error, guards are respected
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("src", [
    "fn f() ensures { [1, 2][99] == 0; } {}",
    "fn f() ensures { [1, 2][-1] == 0; } {}",
    "fn f(a: Array<int>) -> int ensures { result == a[0]; } { if len(a) > 0 { return a[0]; } return 0; }",
    "fn f(a: Array<int>, i: int) requires { a[i] > 0; } {}",
    "fn f(a: Array<int>, i: int) requires { a[i] > 0; 0 <= i && i < len(a); } {}",
    "fn f(a: Array<int>) ensures { forall |k: int| 0 <= k && k <= len(a) ==> a[k] == a[k]; } {}",
    "fn f(a: Array<int>) ensures { forall |k: int| a[k] == a[k]; } {}",
    "fn f(a: Array<int>) ensures { exists |k: int| a[k] == a[k]; } {}",
    "fn f(a: Array<Array<int>>) requires { len(a) > 0; } ensures { a[0][0] == a[0][0]; } {}",
    "fn f(mut a: Array<int>) requires { len(a) == 1; } ensures { old(a)[1] == old(a)[1]; } {}",
    "fn f(x: int) -> bool ensures { result == ((x as u32) == x); } { return true; }",
    "fn f(a: Array<int>) { let mut i: int = 0; while i < 1 invariant { a[i] == a[i]; } decreases { 1 - i } { i = i + 1; } }",
    "fn f(a: Array<int>) { let mut i: int = 0; while i < 1 invariant { i <= 1; } decreases { 1 - i + a[0] - a[0] } { i = i + 1; } }",
    "spec fn first(a: Array<int>) -> int { a[0] } fn f() {}",
    "spec fn first(a: Array<int>) -> int requires { len(a) > 0; } { a[0] } fn f(a: Array<int>) ensures { first(a) == first(a); } {}",
    "fn f(a: Array<int>) { assert(a[0] == a[0]); }",
])
def test_spec_index_and_cast_domain(src):
    report = verify(src)
    assert not report.passed
    assert rules(report) & {"spec_domain", "SPEC_DOMAIN"}, report.to_dict()


@pytest.mark.parametrize("src", [
    "fn f() ensures { [1, 2][1] == 2; } {}",
    "fn f(a: Array<int>, i: int) ensures { 0 <= i && i < len(a) ==> a[i] == a[i]; } {}",
    "fn f(a: Array<int>, i: int) ensures { i < 0 || i >= len(a) || a[i] == a[i]; } {}",
    "fn f(a: Array<int>) -> int ensures { result == (if len(a) > 0 { a[0] } else { 0 }); } { if len(a) > 0 { return a[0]; } return 0; }",
    "fn f(a: Array<int>, i: int) requires { 0 <= i && i < len(a); a[i] > 0; } ensures { a[i] > 0; } {}",
    "fn f(a: Array<int>) -> int ensures { 0 <= result; result < len(a) ==> a[result] == a[result]; } { return 0; }",
    "fn f(a: Array<int>) ensures { forall |k: int| 0 <= k && k < len(a) ==> a[k] == a[k]; } {}",
    "fn f(x: int) -> bool ensures { result == (0 <= x && x <= 9 && (x as u32) == x); } { return 0 <= x && x <= 9; }",
    """fn f(a: Array<int>) { let mut i: int = 0;
        while i < len(a) invariant { 0 <= i; i <= len(a); i < len(a) ==> a[i] == a[i]; } decreases { len(a) - i } { i = i + 1; } }""",
    "spec fn first(a: Array<int>) -> int requires { len(a) > 0; } { a[0] } fn f(a: Array<int>) ensures { len(a) > 0 ==> first(a) == a[0]; } {}",
])
def test_spec_guards_protect_domain(src):
    report = verify(src)
    assert report.passed, report.to_dict()


@pytest.mark.parametrize("clause", ["[1, 2][99] == 0", "result == a[0]", "result == a[0] && len(a) > 0", "result == (a[0] as u32)"])
def test_auditor_reports_spec_domain(clause):
    report, found = audit(f"fn f(a: Array<int>) -> int ensures {{ {clause}; }};")
    assert not report.passed and ("SPEC_DOMAIN", "ERROR") in found


def test_auditor_accepts_guarded_index():
    report, _ = audit("fn f(a: Array<int>, i: int) -> int requires { 0 <= i; i < len(a); } ensures { result == a[i] + 2; };")
    assert report.passed, report.to_dict()


# ---------------------------------------------------------------------------
# 4. Contracts that promise nothing
# ---------------------------------------------------------------------------

CONTRADICTION = "spec fn s(x: int) -> int requires { x > 1; x < 0; } { x }"


def test_contradictory_spec_fn():
    report, found = audit(CONTRADICTION + " fn f(x: int) -> int ensures { result == x + 5; };")
    assert not report.passed and ("CONTRADICTORY_SPEC_FN_PRECONDITION", "ERROR") in found
    assert not verify(CONTRADICTION + " fn f(x: int) -> int ensures { result == x + 5; } { return x + 5; }").passed


def test_contradictory_spec_fn_unknown_is_not_a_pass(monkeypatch):
    check = z3.Solver.check
    monkeypatch.setattr(z3.Solver, "check", lambda s, *a: z3.unknown if "zz_only" in s.assertions().sexpr() else check(s, *a))
    report, found = audit("spec fn s(zz_only: int) -> int requires { zz_only > 1; } { zz_only } fn f(x: int) -> int ensures { result == x + 5; };")
    assert not report.passed and any(rule.endswith("SOLVER_UNKNOWN") for rule, _ in found)


def test_contradictory_fn_requires_fails_verify():
    report = verify("fn f(x: int) -> int requires { x > 1; x < 0; } ensures { result == 777; } { return 0; }")
    assert not report.passed and "contradictory_precondition" in rules(report)


@pytest.mark.parametrize("src", [
    "fn f(x: int) -> int ensures { result >= 2; };",
    "fn f(x: int) -> int ensures { result == 42; };",
    "fn f(x: int) -> int ensures { result * result == 49; result < 0; };",
    "fn f(x: int) -> int requires { 0 <= x; x <= 100; } ensures { result > x; };",
    "fn f(x: u32) -> u64 ensures { result >= x; };",
    "fn f(a: Array<int>) -> Array<int> ensures { len(result) == 3; };",
    "fn f(a: Array<int>) -> Array<int> ensures { len(result) == 2; result[1] == 9; };",
    "struct S { a: int, b: int, } fn f(x: int) -> S ensures { result.a >= 2; result.b == 7; };",
    "fn f(mut x: int) ensures { x >= 2; };",
    "fn f(mut x: int) -> int ensures { x >= 2; result >= 5; };",
    "fn f() -> int ensures { result >= 2; };",
    # i64 elements have a largest value, so these are satisfied by returning a large enough constant.
    "fn f(a: Array<i64>) -> i64 ensures { forall |k: int| 0 <= k && k < len(a) ==> result >= a[k]; };",
    "fn f(a: Array<i64>, b: Array<i64>) -> int requires { len(a) == len(b); } ensures { forall |k: int| 0 <= k && k < len(a) ==> a[k] + b[k] < result; };",
])
def test_constant_implementation_is_a_weak_contract(src):
    report, found = audit(src)
    assert not report.passed and any(rule == "WEAK_CONTRACT" for rule, _ in found), report.to_dict()


@pytest.mark.parametrize("src", [
    "fn f(x: int) -> int ensures { result > x; };",
    "fn f(x: int) -> int ensures { result == x + 2; };",
    "fn f(a: Array<int>) -> int requires { len(a) > 0; } ensures { forall |k: int| 0 <= k && k < len(a) ==> result > a[k]; };",
    "struct S { a: int, b: int, } fn f(x: int) -> S ensures { result.a == x + 3; result.b == 7; };",
    "fn f(mut x: int) -> int ensures { x == old(x) + 2; result == 7; };",
    "fn f(a: Array<i32>, b: Array<i32>) -> Array<i64> requires { len(a) == len(b); } ensures { len(result) == len(a); forall |k: int| 0 <= k && k < len(a) ==> result[k] == a[k] + b[k]; };",
    "fn f(a: Array<i64>, b: Array<i64>) -> int requires { len(a) == len(b); len(a) > 0; } ensures { forall |k: int| 0 <= k && k < len(a) ==> a[k] + b[k] <= result; exists |k: int| 0 <= k && k < len(a) && a[k] + b[k] == result; };",
    """fn f(m: Array<Array<i64>>) -> int requires { len(m) > 0; forall |r: int| 0 <= r && r < len(m) ==> len(m[r]) > 0; }
       ensures { forall |r: int, c: int| 0 <= r && r < len(m) && 0 <= c && c < len(m[r]) ==> m[r][c] <= result;
                 exists |r: int, c: int| 0 <= r && r < len(m) && 0 <= c && c < len(m[r]) && m[r][c] == result; };""",
    "fn f(mut a: Array<i64>) ensures { len(a) == old(len(a)); forall |k: int| 0 <= k && k < len(a) ==> a[k] == old(a)[len(a) - 1 - k]; };",
    "fn f(x: i64, y: i64) -> int ensures { result == x * y; };",
    "struct S { v: Array<int>, } fn f(s: S) -> int ensures { forall |k: int| 0 <= k && k < len(s.v) ==> result >= s.v[k]; };",
])
def test_input_dependent_contract_passes_audit(src):
    report, _ = audit(src)
    assert report.passed, report.to_dict()


@pytest.mark.parametrize("src", ["fn answer() -> int ensures { result == 42; };", "fn reset(mut x: int) ensures { x == 5; };"])
def test_fully_specified_constant_is_information(src):
    report, found = audit(src)
    assert report.passed and ("CONSTANT_CONTRACT", "INFO") in found, report.to_dict()


def test_undecided_constant_search_fails_closed(monkeypatch):
    check = z3.Solver.check
    monkeypatch.setattr(z3.Solver, "check", lambda s, *a: z3.unknown if "const_out" in s.assertions().sexpr() else check(s, *a))
    report, found = audit("fn f(x: int) -> int ensures { result == x + 2; };")
    assert not report.passed and ("CONSTANT_SOLVER_UNKNOWN", "ERROR") in found


@pytest.mark.parametrize("src", ["", "// only a comment", "struct S { a: int, }", "spec fn s(x: int) -> int { x }"])
def test_empty_programs_never_pass(tmp_path, src):
    assert not audit_program(parse_source(src)).passed
    if "spec fn" not in src:  # a library of proved spec fns is something to verify, but still no contract
        assert not verify(src).passed
    spec = tmp_path / "t.zeta.spec"
    spec.write_text(src, encoding="utf-8")
    with pytest.raises(ValueError):
        lock_spec_file(spec)
    assert not (tmp_path / "t.zeta.lock.json").exists()


# ---------------------------------------------------------------------------
# 5. Lexer, parser and type rules
# ---------------------------------------------------------------------------

ONE = "fn f() -> int ensures { result == 1; } { return 1; }"


@pytest.mark.parametrize("src", [
    "fn f() -> int ensures { result == \u09ea; } { return 4; }",  # Bengali 4 reads like an 8
    "fn f() -> int { return \u00b2; }",
    "fn f() -> int { return " + "9" * 5000 + "; }",
    "fn f() -> int { return 1x; }",
    "fn f() -> int { return 0x10; }",
    "fn f() -> int { return 1.5; }",
    "// \u202e hidden \u2066\n" + ONE,
    "// note\u2028ensures\n" + ONE,
    "fn f() -> int { return 1; } \x00",
    "/* /* */ " + ONE,
    "/* \u202e */ " + ONE,
    '"unterminated',
])
def test_lexer_rejects(src):
    with pytest.raises((LexError, ParseError)):
        parse_source(src)


def test_lexer_line_endings_and_bom():
    assert verify("\ufeff" + ONE).passed
    hidden = "fn f() -> int // note{0}ensures {{ result == 1; }}{0}{{ return 2; }}"
    for newline in ("\r", "\r\n", "\n"):
        assert not verify(hidden.format(newline)).passed  # the clause is live whatever ends the comment line
    assert [t.line for t in tokenize("a\r\nb\rc\nd")][:4] == [1, 2, 3, 4]
    with pytest.raises((LexError, ParseError)):
        parse_source("\ufeff\ufeff" + ONE)


@pytest.mark.parametrize("make", [
    lambda n: "fn f() -> int { return " + "(" * n + "1" + ")" * n + "; }",
    lambda n: "fn f() -> int { return " + "+".join(["1"] * n) + "; }",
    lambda n: "fn f() -> bool { return " + "!" * n + "true; }",
    lambda n: "fn f() -> int { return " + "-" * n + "1; }",
    lambda n: "fn f() { let x = " + "[" * n + "1" + "]" * n + "; }",
    lambda n: "fn f(x: " + "Array<" * n + "int" + ">" * n + ") {}",
    lambda n: "fn f() { " + "if true { " * n + "}" * n + " }",
    lambda n: "fn f() { " + " else ".join(["if true { }"] * n) + " }",
    lambda n: "fn f() ensures { " + "true ==> " * n + "true; } {}",
])
@pytest.mark.parametrize("size", [1000, 20000])
def test_deep_input_is_a_clean_error(make, size):
    with pytest.raises((LexError, ParseError)):
        parse_source(make(size))


def test_documented_depth_is_usable():
    half = MAX_EXPR_DEPTH // 2
    assert verify("fn f() -> int ensures { result == 1; } { return " + "(" * half + "1" + ")" * half + "; }").passed
    assert MAX_BLOCK_DEPTH >= 32 and MAX_ELSE_IF_CHAIN >= 100


def test_comment_nesting_and_length():
    assert verify("// // /* /* ///\n" * 5000 + ONE).passed
    assert verify("/*" * 20000 + " ensures { false; } " + "*/" * 20000 + ONE).passed
    assert not verify("/* a */ */".replace(" */ */", " /* b */ */") + ONE.replace("return 1", "return 2")).passed


@pytest.mark.parametrize("src", [
    "fn f(a: bool, b: bool, c: bool) -> bool ensures { result == a == b == c; } { return true; }",
    "fn f(a: int) -> bool { return 0 < a < 3; }",
    "fn f() -> int { return 1; ",
    "fn f() -> int { return ; }",
    "fn f( { }",
    "struct S { a: int, a: int, } fn f() {}",
    "fn f() ensures { forall |k: int, k: int| k == k; } {}",
    "fn f() -> int ensures { forall |result: int| result == result; } { return 1; }",
    "fn g() {} fn f() -> int { let x = g(); return 1; }",
    "fn g() {} fn f() -> bool { return g() == g(); }",
])
def test_ambiguous_or_broken_source_never_verifies(src):
    try:
        assert not verify(src).passed
    except (LexError, ParseError):
        pass


# ---------------------------------------------------------------------------
# 6. Verifier: names, paths and joins
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("field", ["ctx", "ast", "kind", "sort", "len", "data", "mk_S", "S", "is_S"])
def test_struct_fields_named_like_solver_internals(field):
    src = "struct S { %s: int, } fn f(s: S) -> int ensures { result == s.%s; } { return s.%s; }" % ((field,) * 3)
    assert verify(src).passed
    assert not verify(src.replace("result == s", "result != s")).passed


def test_empty_struct():
    assert verify("struct E {} fn f() -> E ensures { result == E {}; } { return E {}; }").passed


def test_array_type_names_do_not_collide():
    src = "struct Array_int_ { x: bool, } fn f(a: Array<Array<int>>, b: Array<Array_int_>) -> int ensures { result == len(a) + len(b); } { return len(a) + len(b); }"
    assert verify(src).passed


def many_ifs(claim, count=20):
    body = " ".join(f"if x > {i} {{ y = y + 1; }}" for i in range(count))
    return f"fn f(x: int) -> int ensures {{ {claim}; }} {{ let mut y: int = 0; {body} return y; }}"


def test_many_branches_stay_exact():
    """2**20 paths are joined, not dropped: true claims verify and false ones still get a counterexample."""
    assert verify(many_ifs("0 <= result && result <= 20")).passed
    report = verify(many_ifs("result <= 19"))
    assert not report.passed
    failure = next(f for fn in report.functions for f in fn.failures if f.rule == "postcondition")
    assert int(failure.counterexample["x"]) >= 20


def test_joined_paths_keep_early_returns_and_mut_state():
    steps = " ".join(f"if x == {i} {{ s.v = s.v + 1; if s.v > 100 {{ return {i}; }} }}" for i in range(12))
    src = "struct S {{ v: int, }} fn f(mut s: S, x: int) -> int requires {{ s.v <= 100; }} ensures {{ {claim}; }} {{ " + steps.replace("{", "{{").replace("}", "}}") + " return -1; }}"
    assert verify(src.format(claim="result != -1 ==> s.v == 101 && old(s.v) == 100")).passed
    assert not verify(src.format(claim="result == -1")).passed
    assert not verify(src.format(claim="s.v == old(s.v)")).passed


def test_mutual_calls_use_contracts_only():
    src = """fn g(x: int) -> int ensures { result >= x; } { return x + 1; }
    fn f(x: int) -> int ensures { %s; } { return g(g(x)); }"""
    assert verify(src % "result >= x").passed
    assert not verify(src % "result == x + 2").passed


# ---------------------------------------------------------------------------
# 7. zeta build and the command line
# ---------------------------------------------------------------------------

def test_build_never_overwrites_its_inputs(tmp_path):
    files = project(tmp_path, "{ return 1; }")
    before = [f.read_bytes() for f in files]
    for victim in files:
        report = build_verified(*files, "python", victim)
        assert not report.passed and report.errors[0]["rule"] == "OUTPUT_OVERWRITES_INPUT"
    assert [f.read_bytes() for f in files] == before


@pytest.mark.parametrize("target,rule", [("python", "PYTHON_SYNTAX_FAILED"), ("rust", "RUSTC_COMPILE_FAILED")])
def test_build_leaves_no_file_when_target_compiler_rejects(tmp_path, monkeypatch, target, rule):
    files = project(tmp_path, "{ return 1; }")
    generator = PythonCodegen if target == "python" else RustCodegen
    monkeypatch.setattr(generator, "generate", lambda self: "this is ( not code")
    out = tmp_path / "out.txt"
    out.write_text("previous build")
    report = build_verified(*files, target, out, compile_check=True)
    assert not report.passed and report.errors[0]["rule"] == rule, report.errors
    assert report.out_file is None and out.read_text() == "previous build"


def test_build_output_paths_and_newlines(tmp_path):
    files = project(tmp_path / "中文 目錄", "{ return 1; }")
    for target, suffix in (("python", ".py"), ("rust", ".rs")):
        out = tmp_path / "中文 目錄" / "新 dir" / ("out file-1" + suffix)
        report = build_verified(*files, target, out, compile_check=True)
        assert report.passed and report.compile_check_passed, report.errors
        assert b"\r" not in out.read_bytes()
    assert sorted(p.name for p in out.parent.iterdir()) == ["out file-1.py", "out file-1.rs"]


def test_build_has_no_bypass_flag(capsys):
    for flag in ("--skip-verify", "--no-monitor", "--force", "--no-verify", "--skip"):
        with pytest.raises(SystemExit):
            cli.main(["build", "a", "b", "c", "--target", "python", flag])
    capsys.readouterr()


@pytest.mark.parametrize("flag,value", [("--timeout-ms", "0"), ("--timeout-ms", "-1"), ("--timeout-ms", "x")])
def test_cli_rejects_nonpositive_limits(capsys, flag, value):
    with pytest.raises(SystemExit) as stop:
        cli.main(["verify", str(EXAMPLE), flag, value])
    assert stop.value.code == 2
    capsys.readouterr()


def test_cli_internal_error_is_json_and_fails(monkeypatch, capsys):
    monkeypatch.setattr(cli, "verify_program", lambda *a, **k: 1 / 0)
    assert cli.main(["verify", str(EXAMPLE), "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "FAIL" and payload["errors"][0]["rule"] == "INTERNAL_ERROR"


def test_cli_output_survives_a_legacy_console(tmp_path):
    source = tmp_path / "中文é.zeta"
    source.write_text(CONTRACT + " { return 2; }", encoding="utf-8")
    env = {**os.environ, "PYTHONIOENCODING": "ascii", "PYTHONPATH": str(ROOT / "src")}
    for extra in ([], ["--json"]):
        run = subprocess.run([sys.executable, "-m", "zeta.cli", "verify", str(source), *extra], capture_output=True, env=env, timeout=30)
        assert run.returncode == 1 and b"Traceback" not in run.stderr, run.stderr
    assert json.loads(run.stdout)["status"] == "FAIL"


@pytest.mark.parametrize("content", [b"\xff\xfe\x00bad", None])
def test_cli_unreadable_source_fails_cleanly(tmp_path, capsys, content):
    source = tmp_path / "t.zeta"
    if content is not None:
        source.write_bytes(content)
    for command in ("verify", "audit", "lock"):
        assert cli.main([command, str(source), "--json"]) != 0
        assert json.loads(capsys.readouterr().out)["status"] == "FAIL"


# ---------------------------------------------------------------------------
# 8. order_settlement: a business contract from spec to running code
# ---------------------------------------------------------------------------

SPEC, LOCK = Path(f"{EXAMPLE}.spec"), Path(f"{EXAMPLE}.lock.json")
PY_ORDER = """
def order(state=0, captured=0, refunded=0): return Order(7, state, 10_001, captured, refunded)
o = order(); assert capture(o) and (o.state, o.captured) == (1, 10_001) and not capture(o)
assert not refund(o, 10_002) and o.refunded == 0 and refund(o, 1) and o.state == 1
assert ship(o) and not ship(o)
p = settle(o, 1_000, 333)
assert (p.merchant, p.platform, p.referrer) == (9_000, 667, 333) and o.state == 3
assert p.merchant + p.platform + p.referrer + o.refunded == o.captured and not refund(o, 1)
o = order(2, 10_001); assert refund(o, 10_001) and o.state == 4 and not ship(o)
assert next_to_settle([order(), order(2, 10_001), order(2, 10_001)]) == 1 and next_to_settle([]) == -1
"""
RS_ORDER = """
let order = |state, captured| Order { id: 7, state, amount: 10_001, captured, refunded: 0 };
let mut o = order(0, 0); assert!(capture(&mut o) && o.state == 1 && o.captured == 10_001 && !capture(&mut o));
assert!(!refund(&mut o, 10_002) && refund(&mut o, 1) && o.state == 1 && ship(&mut o) && !ship(&mut o));
let p = settle(&mut o, 1_000, 333);
assert_eq!((p.merchant, p.platform, p.referrer, o.state), (9_000, 667, 333, 3));
assert!(!refund(&mut o, 1));
let mut o = order(2, 10_001); assert!(refund(&mut o, 10_001) && o.state == 4);
assert_eq!(next_to_settle(vec![order(0, 0), order(2, 10_001)]), 1); assert_eq!(next_to_settle(vec![]), -1);
"""


def test_order_settlement_contract_and_lock(tmp_path):
    report = audit_program(parse_source(SPEC.read_text(encoding="utf-8")))
    assert report.passed, report.to_dict()
    copy = tmp_path / SPEC.name
    copy.write_bytes(SPEC.read_bytes())
    lock, _ = lock_spec_file(copy)
    assert json.loads(lock.read_text(encoding="utf-8"))["contract_sha256"] == json.loads(LOCK.read_text(encoding="utf-8"))["contract_sha256"]
    assert monitor_files(SPEC, LOCK, EXAMPLE).passed


def test_order_settlement_python(tmp_path):
    out = tmp_path / "order_settlement.py"
    report = build_verified(SPEC, LOCK, EXAMPLE, "python", out, compile_check=True)
    assert report.passed, report.errors
    run = subprocess.run([sys.executable, "-c", f"from order_settlement import *\n{PY_ORDER}"], cwd=tmp_path, capture_output=True, text=True, timeout=20)
    assert run.returncode == 0, run.stderr


def test_order_settlement_rust(tmp_path):
    out = tmp_path / "order_settlement.rs"
    report = build_verified(SPEC, LOCK, EXAMPLE, "rust", out, compile_check=True)
    assert report.passed, report.errors
    main, exe = tmp_path / "main.rs", tmp_path / "main.exe"
    main.write_text(f"mod order_settlement; use order_settlement::*;\nfn main() {{ {RS_ORDER} }}", encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", "-O", str(main), "-o", str(exe)], check=True, timeout=60)
    run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=20)
    assert run.returncode == 0, run.stderr


@pytest.mark.parametrize("old,new", [
    ("    o.state = 1;", "    o.state = 2;"),
    ("    o.captured = o.amount;\n", ""),
    ("if o.state != 1 && o.state != 2 {", "if o.state != 1 && o.state != 2 && o.state != 3 {"),
    ("value > o.captured - o.refunded", "value > o.captured"),
    ("        o.state = 4;\n", ""),
    ("net * fee_bps / 10_000", "(net * fee_bps + 9_999) / 10_000"),
    ("platform: fee - referrer", "platform: fee"),
    ("split_net(o.captured - o.refunded", "split_net(o.captured"),
    ("fee_bps, referral_bps);\n    o", "referral_bps, fee_bps);\n    o"),
    ("while i < len(orders)", "while i < len(orders) - 1"),
])
def test_order_settlement_rejects_business_bugs(old, new):
    src = EXAMPLE.read_text(encoding="utf-8")
    assert src.count(old) == 1
    assert not verify(src.replace(old, new)).passed


# ---------------------------------------------------------------------------
# 9. The documentation states what the tools do
# ---------------------------------------------------------------------------

def documented(tag):
    blocks = []
    for name in ("docs/zeta-lang.md", "prompts/spec_author.md", "prompts/impl_agent.md"):
        text = (ROOT / name).read_text(encoding="utf-8")
        for found in re.finditer(rf"^```{tag}\n(.*?)^```$", text, re.M | re.S):
            blocks.append(pytest.param(found[1], id=f"{Path(name).stem}:{text[:found.start()].count(chr(10)) + 1}"))
    assert blocks
    return blocks


@pytest.mark.parametrize("src", documented("zeta"))
def test_documented_code_verifies(src):
    verified(src)


@pytest.mark.parametrize("src", documented("zeta-reject"))
def test_documented_mistakes_are_rejected(src):
    assert not verify(src).passed  # a ParseError here would mean the example itself is broken


@pytest.mark.parametrize("src", documented("zeta-spec"))
def test_documented_spec_passes_audit(src):
    report, _ = audit(src)
    assert report.passed, report.to_dict()


def test_documented_rules_and_reasons_exist():
    """Names in backticks that look like rules must be produced somewhere in the source."""
    source = "\n".join(p.read_text(encoding="utf-8") for p in (ROOT / "src" / "zeta").glob("*.py"))
    for name in ("docs/zeta-lang.md", "prompts/spec_author.md", "prompts/impl_agent.md", "README.md", "AGENTS.md"):
        text = (ROOT / name).read_text(encoding="utf-8")
        for rule in re.findall(r"`([A-Z]+(?:_[A-Z]+)+|(?:loop|array|int|spec|call|div|contradictory)_[a-z_]+)`", text):
            assert f'"{rule}"' in source, f"{name} mentions unknown rule {rule}"

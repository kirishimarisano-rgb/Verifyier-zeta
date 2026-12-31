"""v0.3: the finished Python and Rust are run against the reference interpreter. A wrong code generator must not ship."""

from __future__ import annotations

import json
from pathlib import Path

import pytest
import z3

from v03_shared import ACCOUNT, BODY, all_rules, load, pems, project, questions, run, session  # noqa: F401
from zeta import boundary, codegen, translation_check
from zeta.ast_nodes import FnDecl
from zeta.codegen import PythonCodegen, RustCodegen
from zeta.plugins import Budget, PluginContext
from zeta.sampling import Sampler, branches_of
from zeta.translation_check import compare, prepare
from zeta.verifier import Verifier, verify_program

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ["bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement"]

ZOO = """
struct Empty { }
struct class { lambda: i64 }
struct Deep { rows: Array<Array<i64>>, tag: class, flag: bool, big: u64, nothing: Empty }
fn None(x: i64) -> i64 requires { x > -100; x < 100; } ensures { result == x / 7; } { return x / 7; }
fn rem(x: i64, y: i32) -> i64 requires { y != 0; x > -1000; } ensures { result == x % (y as i64); } { return x % (y as i64); }
fn first(d: Deep, k: u32) -> i64
    requires { len(d.rows) > 0; len(d.rows[0]) > 0; }
    ensures { result == d.rows[0][0]; }
{ return d.rows[0][0]; }
fn touch(a: Array<i64>, mut d: Deep, mut n: i64)
    requires { len(d.rows) > 0; n < 1000; len(a) >= 1; }
    ensures { len(d.rows) == len(old(d.rows)); d.rows[0] == old(a); d.big == old(d.big); d.flag == !old(d.flag); d.tag.lambda == 5; n == old(n) + 1; }
{
    d.rows[0] = a;
    d.flag = !d.flag;
    d.tag = class { lambda: 5 };
    n = n + 1;
}
fn twice(a: class, mut b: class) -> class
    requires { a.lambda < 50; a.lambda > -50; }
    ensures { b.lambda == 1; result.lambda == old(a.lambda) + 1; }
{
    b.lambda = 1;
    return class { lambda: a.lambda + b.lambda };
}
fn sum_to(n: i64) -> i64
    requires { n >= 0; n < 50; }
    ensures { result == n; }
{
    let mut i: i64 = 0;
    while i < n invariant { 0 <= i; i <= n; } decreases { n - i } { i = i + 1; }
    return if i == n { i } else { 0 - 1 };
}
"""


def generate(program, target: str) -> str:
    return (PythonCodegen if target == "python" else RustCodegen)(program, "0" * 64, "x").generate()


def trial_of(source: str, target: str):
    program = load(source)
    return program, prepare(program, target, {}, None, Budget(30_000))


def problems(trial, code: str, folder: Path, limit_ms: int = 60_000) -> set[str]:
    return {f.rule for f in [*trial.findings, *compare(trial, code, limit_ms, folder)] if f.severity == "ERROR"}


@pytest.mark.parametrize("target", ["python", "rust"])
@pytest.mark.parametrize("name", EXAMPLES)
def test_the_examples_do_what_their_source_says(name, target, tmp_path, capsys):
    base, out = ROOT / "examples" / name, tmp_path / "out"
    build = ["build", "--spec", f"{base}.zeta.spec", "--lock", f"{base}.zeta.lock.json", "--impl", f"{base}.zeta", "--target", target, "-o", out]
    assert run(capsys, *build, "--plugin", "boundary-guard")[0] == 0
    plain = out.read_bytes()
    code, document = run(capsys, *build, "--plugin", "boundary-guard", "--plugin", "translation-check", "--receipt", tmp_path / "r.json")
    assert code == 0 and out.read_bytes() == plain  # it only looks
    details = next(p for p in document["plugins"] if p["name"] == "translation-check")["details"]
    assert all(f["inputs"] >= 100 and len(set(f["branches"].split("/"))) == 1 for f in details["functions"].values())
    assert sorted(p.name for p in tmp_path.iterdir()) == ["out", "r.json"]
    receipt = json.loads((tmp_path / "r.json").read_text(encoding="utf-8"))
    assert next(p for p in receipt["plugins"] if p["name"] == "translation-check")["details"] == details


@pytest.mark.parametrize("target", ["python", "rust"])
def test_unusual_programs(target, tmp_path):
    program, trial = trial_of(ZOO, target)
    assert verify_program(program).passed
    assert problems(trial, generate(program, target), tmp_path) == set()
    assert trial.details["functions"].keys() == {"None", "rem", "first", "touch", "twice", "sum_to"}
    assert target == "rust" or any(c.style == "shared" and c.fn.name == "twice" for c in trial.calls)


PYTHON_BUGS = {
    "floor division": ("q = abs(a) // abs(b)\n    return -q if (a < 0) ^ (b < 0) else q", "return a // b"),
    "sign of the remainder": ("return a - b * _zeta_tdiv(a, b)", "return a % b"),
    "lost assignment": (".value.flag = (not d.value.flag)", ".value.flag = d.value.flag"),
    "aliased argument": ("a = copy.deepcopy(a)", "a = a"),
    "wrong loop step": (".value + 1)\n    return", ".value + 2)\n    return"),
    "swapped branches": ("if (_zeta_local_1.value == n) else", "if (_zeta_local_1.value != n) else"),
    "number instead of bool": ("(not d.value.flag)", "int(not d.value.flag)"),
    "tuple instead of list": (".rows[0] = copy.deepcopy(a)", ".rows[0] = tuple(a)"),
}


def test_wrong_python_is_noticed(tmp_path):
    program, trial = trial_of(ZOO, "python")
    code = generate(program, "python")
    for name, (old, new) in PYTHON_BUGS.items():
        assert old in code, name
        assert problems(trial, code.replace(old, new), tmp_path) == {"TRANSLATION_MISMATCH"}, name


@pytest.mark.parametrize("old, new", [
    ("(x / 7i64)", "(x.div_euclid(7i64))"), ("d.flag = _zeta_rhs", "let _ = _zeta_rhs"), ("(i + 1i64)", "(i + 2i64)"), ("(x % ", "(x.wrapping_neg() % "),
])
def test_wrong_rust_is_noticed(old, new, tmp_path):
    program, trial = trial_of(ZOO, "rust")
    code = generate(program, "rust")
    assert old in code or old.replace("d.flag", "(*d).flag") in code, code
    changed = code.replace(old, new).replace(old.replace("d.flag", "(*d).flag"), new)
    assert changed != code and problems(trial, changed, tmp_path) == {"TRANSLATION_MISMATCH"}


def test_a_wrong_code_generator_ships_nothing(project, tmp_path, capsys, monkeypatch):
    p = project
    assert run(capsys, "lock", p["spec"])[0] == 0
    real = PythonCodegen.generate
    monkeypatch.setattr(PythonCodegen, "generate", lambda self: real(self).replace(" - amount", " + amount"))
    build = ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", tmp_path / "out.py"]
    assert run(capsys, *build)[0] == 0  # nothing else notices
    (tmp_path / "out.py").unlink()
    code, out = run(capsys, *build, "--plugin", "translation-check", "--receipt", tmp_path / "r.json")
    assert code == 1 and "TRANSLATION_MISMATCH" in all_rules(out) and not (tmp_path / "out.py").exists() and not (tmp_path / "r.json").exists()


@pytest.mark.parametrize("body, rule", [
    (BODY.replace("amount <= a.balance", "amount <= a.balance + 1"), "postcondition"),
    ("{ assert(a.balance > 5); " + BODY.strip()[1:], "assert"),
    ("{ let x = a.balance * 9223372036854775807; " + BODY.strip()[1:], "int_overflow"),
])
def test_a_wrong_proof_is_noticed(body, rule, monkeypatch):
    monkeypatch.setattr(Verifier, "_run_solver", lambda *a, **k: (z3.unsat, z3.Solver()))
    program = load(ACCOUNT + body)
    assert verify_program(program).passed
    found = [f for f in prepare(program, "python", {}, None, Budget(20_000)).findings if f.severity == "ERROR"]
    assert found[0].rule == "PROOF_CONTRADICTED" and rule in found[0].message and found[0].evidence


@pytest.mark.parametrize("target", ["python", "rust"])
def test_a_wrong_guard_is_noticed(target, project, tmp_path, capsys, monkeypatch):
    p = project
    assert run(capsys, "lock", p["spec"])[0] == 0
    build = ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", target, "-o", tmp_path / "out",
             "--plugin", "boundary-guard", "--plugin", "translation-check"]
    guard = boundary._PythonGuard if target == "python" else boundary._RustGuard
    real = guard.wrapper
    monkeypatch.setattr(guard, "wrapper", lambda self, fn, clauses: real(self, fn, clauses[:-1]))
    code, out = run(capsys, *build)
    assert code == 1 and "GUARD_ACCEPTS_VIOLATION" in all_rules(out) and not (tmp_path / "out").exists()
    never = "False" if target == "python" else "false"
    monkeypatch.setattr(guard, "wrapper", lambda self, fn, clauses: real(self, fn, [(never, "x"), *clauses]))
    assert "GUARD_CHANGES_RESULT" in all_rules(run(capsys, *build)[1]), run(capsys, *build)[1]


@pytest.mark.parametrize("change", [
    lambda code: code + "raise SystemExit(0)\n", lambda code: code + "import os\nos._exit(0)\n", lambda code: code + "print('{}')\nraise ValueError\n",
    lambda code: code + "while True: pass\n", lambda code: code.replace("def withdraw", "def withdrew"),
])
def test_code_that_does_not_run_is_refused(change, tmp_path):
    program, trial = trial_of(ACCOUNT + BODY, "python")
    code = generate(program, "python")
    assert problems(trial, code + "print('noise')\n", tmp_path) == set()
    assert problems(trial, change(code), tmp_path, 3000) <= {"TRANSLATION_NOT_RUN", "TRANSLATION_MISMATCH"}
    assert problems(trial, change(code), tmp_path, 3000)


def test_rust_that_does_not_compile_or_run_is_refused(tmp_path, monkeypatch):
    program, trial = trial_of(ACCOUNT + BODY, "rust")
    code = generate(program, "rust")
    assert problems(trial, code + "fn broken( {}", tmp_path) == {"RUSTC_COMPILE_FAILED"}
    assert problems(trial, code.replace("return false;", "std::process::exit(0);"), tmp_path) == {"TRANSLATION_NOT_RUN"}
    assert problems(trial, code.replace("return false;", "panic!(\"Zeta int overflow\");"), tmp_path) == {"TRANSLATION_MISMATCH"}  # not an excuse here
    monkeypatch.setattr(translation_check.shutil, "which", lambda name: None)
    assert problems(trial, code, tmp_path) == {"RUSTC_NOT_FOUND"}
    assert list(tmp_path.iterdir()) == []


def test_the_documented_stop_of_int_is_not_a_mismatch(tmp_path):
    program, trial = trial_of("fn square(x: int) -> int ensures { result == x * x; } { return x * x; }", "rust")
    code = generate(program, "rust")
    assert any(s.wide for c in trial.calls for s in c.samples) and problems(trial, code, tmp_path) == set()
    wrapped = code.replace('.checked_mul(x).expect("Zeta int overflow")', ".wrapping_mul(x)")
    assert wrapped != code and problems(trial, wrapped, tmp_path) == {"TRANSLATION_MISMATCH"}


def test_a_function_without_a_single_run_is_refused():
    source = """fn count(n: i64) -> i64 requires { n > 5000000; } ensures { result == n; }
    { let mut i: i64 = 0; while i < n invariant { 0 <= i; i <= n; } decreases { n - i } { i = i + 1; } return i; }"""
    program = load(source)
    output = translation_check.translation_check(PluginContext("build", program, Budget(4_000), data={"target": "python", "code": "", "folder": None}))
    assert "TRANSLATION_NOT_TESTED" in {f.rule for f in output.findings}


def test_untested_branches_are_named():
    source = """fn f(x: int) -> int requires { x > 0; } ensures { result == x; }
    { if x * x * x + 7 * x == 1000000007000000001 * 3 { return x; } return x; }"""
    found = prepare(load(source), "python", {}, None, Budget(5_000)).findings
    assert [(f.severity, f.rule) for f in found] == [("WARNING", "BRANCH_NOT_TESTED")]


def test_running_out_of_time_is_a_failure(project, tmp_path, capsys):
    p = project
    assert run(capsys, "lock", p["spec"])[0] == 0
    code, _ = run(capsys, "build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", tmp_path / "out.py",
                  "--plugin", "translation-check", "--plugin-timeout-ms", "1")
    assert code == 1 and not (tmp_path / "out.py").exists()


def test_a_crash_is_a_failure(project, tmp_path, capsys, monkeypatch):
    p = project
    assert run(capsys, "lock", p["spec"])[0] == 0
    monkeypatch.setattr(translation_check, "prepare", lambda *a: 1 / 0)
    code, out = run(capsys, "build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", tmp_path / "out.py",
                    "--plugin", "translation-check")
    assert code == 1 and "PLUGIN_CRASHED" in all_rules(out) and not (tmp_path / "out.py").exists()


def test_a_ring_is_tried_in_more_than_one_size(tmp_path):
    """In a ring of size 1 every position is 0. When the computer was busy, 195 of 200 inputs looked like that, and three
    wrong versions of the Rust code went through."""
    program = load((ROOT / "examples" / "ring_buffer.zeta").read_text(encoding="utf-8"))
    trial = prepare(program, "python", {}, None, Budget(60_000))
    for call in trial.calls:
        sizes = [len(inputs["rb"]["buf"]) for inputs in call.cases]
        assert max(map(sizes.count, set(sizes))) <= len(sizes) // 2 and {2, 3} <= set(sizes), (call.name, sizes)
    code = generate(program, "python")
    step = "_zeta_local_1.value = (_zeta_local_1.value + 1)"
    assert code.count(step) == 1
    assert problems(trial, code.replace(step, step.replace("+ 1", "+ 2")), tmp_path) == {"TRANSLATION_MISMATCH"}


def test_a_search_is_tried_with_elements_that_differ(tmp_path):
    """If all elements are equal, or the number is hardly ever in the array, a search may skip an element and nobody sees it."""
    program = load((ROOT / "examples" / "binary_search.zeta").read_text(encoding="utf-8"))
    trial = prepare(program, "python", {}, None, Budget(60_000))
    cases = [inputs for call in trial.calls for inputs in call.cases]
    assert len({inputs["a"].index(inputs["target"]) for inputs in cases if inputs["target"] in inputs["a"]}) >= 4
    code = generate(program, "python")
    step = "_zeta_local_1.value = (_zeta_local_3.value + 1)"
    assert code.count(step) == 1
    assert problems(trial, code.replace(step, step.replace("+ 1", "+ 2")), tmp_path) == {"TRANSLATION_MISMATCH"}


def test_what_was_verified_before_does_not_change_the_inputs():
    """Z3 picks other values when the same formula has other names, or comes after other formulas. Then a wrong translation
    is found on one day and not on the next."""
    program = load((ROOT / "examples" / "ring_buffer.zeta").read_text(encoding="utf-8"))

    def inputs() -> list[str]:
        sampler = Sampler(program)
        return [json.dumps(i, sort_keys=True) for i in sampler._from_solver(sampler.reference.fns["rb_peek_at"], Budget(60_000))]

    first = inputs()
    Sampler(load(ZOO))
    assert len(first) > 40 and inputs() == first


def test_inputs_are_reproducible_and_reach_loops_and_twins():
    first, second = (Sampler(load(ZOO)) for _ in range(2))
    for fn in [it for it in first.program.items if isinstance(it, FnDecl)]:
        one = first.samples(fn, 80, Budget(20_000))
        two = second.samples(second.reference.fns[fn.name], 80, Budget(20_000))
        assert [s.inputs for s in one.accepted] == [s.inputs for s in two.accepted] and one.branches >= branches_of(fn) - {b for b in branches_of(fn) if fn.name == "sum_to"}
        if fn.name == "twice":
            assert any(s.inputs["a"] == s.inputs["b"] for s in one.accepted)

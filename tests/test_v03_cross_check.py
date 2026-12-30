"""v0.3: every proof is found twice. Z3 may be wrong, cvc5 may be missing or silent; none of that may end in PASS."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest
import z3

from v03_shared import ACCOUNT, BODY, all_rules, load, pems, project, questions, run, session  # noqa: F401
from zeta import cross_check, smt2
from zeta.plugins import Budget, Finding, PluginContext
from zeta.smt2 import NotPrintable, queries, script
from zeta.smt_worker import judge, judge_all
from zeta.verifier import Verifier, verify_program

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ["bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement"]
WRONG = ACCOUNT + BODY.replace("amount <= a.balance", "amount <= a.balance + 1")


def example(name: str):
    return load((ROOT / "examples" / f"{name}.zeta").read_text(encoding="utf-8"))


def plugin(program, ms: int = 100_000):
    return cross_check.cross_check(PluginContext("verify", program, Budget(ms)))


def lie(monkeypatch) -> None:
    """The worst solver bug there is: everything counts as proved."""
    monkeypatch.setattr(Verifier, "_run_solver", lambda *a, **k: (z3.unsat, z3.Solver()))


@pytest.mark.parametrize("name", EXAMPLES)
def test_cvc5_confirms_every_proof_of_the_examples(name):
    program = example(name)
    output = plugin(program)
    assert output.findings == []
    proofs = sum(f.obligations_checked for f in verify_program(program).functions)
    assert output.details["confirmed"] == output.details["proofs"] >= proofs > 0
    assert all(output.details["requires_satisfiable"].values()) or name == "binary_search"  # quantified: cvc5 cannot tell


@pytest.mark.parametrize("name", EXAMPLES)
def test_the_scripts_say_what_the_verifier_asked(name):
    """The printer is new code. Z3 reads its output back and has to come to the same answers."""
    answers = []
    for q in queries(example(name)):
        solver = z3.Solver()
        solver.set("timeout", 1000)
        solver.from_string(q.scripts[-1])
        answers.append((q.rule == "requires", solver.check()))
    assert not any(a == z3.sat for requires, a in answers if not requires)
    assert not any(a == z3.unsat for requires, a in answers if requires)
    assert sum(a == z3.unsat for requires, a in answers if not requires) >= 0.9 * sum(not requires for requires, _ in answers)


@pytest.mark.parametrize("source", [
    WRONG, ACCOUNT + BODY.replace("return false", "return true"), ACCOUNT + "{ return false; }",
    "fn f(x: i64) -> i64 requires { x > 0; } ensures { result == x + 1; } { return x + 1; }",  # overflow
    "fn f(x: int, y: int) -> int requires { y != 0; } ensures { result * y <= x; } { return x / y; }",
    "fn f(xs: Array<i64>, i: i64) -> i64 requires { i >= 0; i <= len(xs); } ensures { result == xs[i]; } { return xs[i]; }",
    "fn f(n: i64) -> i64 requires { n >= 0; n < 9; } ensures { result == n; } { let mut i: i64 = 0; while i < n invariant { i >= 0; } decreases { n - i } { i = i + 1; } return i; }",
])
def test_a_lying_z3_is_caught(source, monkeypatch):
    program = load(source)
    assert not verify_program(program).passed
    assert "SOLVERS_DISAGREE" in {f.rule for f in plugin(program).findings}
    lie(monkeypatch)
    assert verify_program(program).passed  # nothing else notices
    assert "SOLVERS_DISAGREE" in {f.rule for f in plugin(program).findings}


def test_a_lying_z3_builds_nothing(project, tmp_path, monkeypatch, capsys):
    p = project
    assert run(capsys, "lock", p["spec"])[0] == 0
    build = ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", tmp_path / "out.py"]
    code, out = run(capsys, *build, "--plugin", "cross-check", "--receipt", tmp_path / "r.json")
    receipt = json.loads((tmp_path / "r.json").read_text(encoding="utf-8"))
    assert code == 0 and next(x for x in receipt["plugins"] if x["name"] == "cross-check")["details"]["solver"].startswith("cvc5 ")
    (tmp_path / "out.py").unlink()
    p["impl"].write_text(WRONG, encoding="utf-8")
    lie(monkeypatch)
    code, out = run(capsys, *build, "--plugin", "cross-check")
    assert code == 1 and "SOLVERS_DISAGREE" in all_rules(out) and not (tmp_path / "out.py").exists()
    assert "SOLVERS_DISAGREE" in all_rules(run(capsys, "verify", p["impl"], "--plugin", "cross-check")[1])


def test_contradicting_requires_are_caught(monkeypatch):
    program = load("fn f(x: i64) -> i64 requires { x > 5; x < 5; } ensures { result == 7; } { return 1; }")
    monkeypatch.setattr(Verifier, "_is_unsatisfiable", lambda *a: False)
    assert verify_program(program).passed
    assert {f.rule for f in plugin(program).findings} == {"CROSS_CHECK_VACUOUS"}


def test_no_answer_is_not_a_confirmation(monkeypatch):
    monkeypatch.setattr(cross_check, "TRIES_MS", [20])
    program = load("fn f(x: int, y: int, z: int) -> bool requires { x > 0; y > 0; z > 0; } ensures { result; } { return x * x * x + y * y * y != z * z * z; }")
    output = plugin(program)
    assert {f.rule for f in output.findings} == {"CROSS_CHECK_UNDECIDED"} and output.details["confirmed"] < output.details["proofs"]


def test_running_out_of_time_is_a_failure(tmp_path, capsys):
    path = tmp_path / "a.zeta"
    path.write_text(ACCOUNT + BODY, encoding="utf-8")
    code, out = run(capsys, "verify", path, "--plugin", "cross-check", "--plugin-timeout-ms", "1")
    assert code == 1 and {"PLUGIN_TIMEOUT", "CROSS_CHECK_UNAVAILABLE"} & all_rules(out)


REAL = cross_check._execute


@pytest.mark.parametrize("tamper", [
    lambda code, lines: (code, []),
    lambda code, lines: (code, lines[:-1]),
    lambda code, lines: (code, [*lines, lines[-1]]),
    lambda code, lines: (code, [lines[0], lines[2], lines[1], *lines[3:]]),
    lambda code, lines: (code, [lines[0], *(json.dumps({**json.loads(x), "answer": "UNSAT"}) for x in lines[1:])]),
    lambda code, lines: (code, [lines[0], *(json.dumps({**json.loads(x), "sha256": "0" * 64}) for x in lines[1:])]),
    lambda code, lines: (code, ["not json", *lines[1:]]),
    lambda code, lines: (code, [json.dumps({"solver": None, "error": "No module named 'cvc5'"})]),
    lambda code, lines: (3, lines),
])
def test_damaged_answers_are_not_used(tamper, monkeypatch):
    def execute(*args):
        code, output, stderr, problem = REAL(*args)
        code, lines = tamper(code, output.decode().splitlines())
        return code, "\n".join(lines).encode(), stderr, problem

    monkeypatch.setattr(cross_check, "_execute", execute)
    assert {f.rule for f in plugin(load(ACCOUNT + BODY)).findings} == {"CROSS_CHECK_UNAVAILABLE"}


def test_a_worker_that_does_not_run(monkeypatch):
    monkeypatch.setattr(cross_check, "_execute", lambda *a: (None, b"", "", Finding("ERROR", "PLUGIN_LAUNCH_FAILED", "no")))
    assert {f.rule for f in plugin(load(ACCOUNT + BODY)).findings} == {"CROSS_CHECK_UNAVAILABLE"}


def test_only_the_complete_question_can_be_refuted():
    """A script with less in it may be satisfiable without any disagreement."""
    import cvc5

    less, full = "(set-logic ALL)(declare-const x Int)(check-sat)", "(set-logic ALL)(declare-const x Int)(assert (< x x))(check-sat)"
    assert judge(cvc5, [less, full], 500)["answer"] == "unsat"
    assert judge(cvc5, [less, less], 500)["answer"] == "sat"
    assert judge(cvc5, ["(set-logic ALL)(assert nonsense)(check-sat)"], 500)["answer"] == "unknown"
    assert judge(cvc5, ["(set-logic ALL)(echo \"unsat\")(check-sat)"], 500)["answer"] == "unknown"


def test_giving_up_early_never_confirms_anything():
    import cvc5

    good, bad = ("(set-logic ALL)(declare-const x Int)(assert (%s x x))(check-sat)" % op for op in ("<", "="))
    ask = lambda *scripts: [r["answer"] for r in judge_all(cvc5, [{"scripts": [s], "tries": [300, 300], "required": True} for s in scripts])]  # noqa: E731
    assert ask(good, bad, good) == ["unsat", "sat", "unknown"] and ask(good, good) == ["unsat", "unsat"] and ask("nonsense", good) == ["unknown", "unsat"]


def test_unknown_formulas_are_refused(monkeypatch):
    x = z3.Int("x")
    for formula in (z3.ToReal(x) > 1, z3.String("s") == "a", z3.Lambda([x], x)[x] == 1, x ** 2 == 4, z3.BitVec("b", 8) == 1):
        with pytest.raises(NotPrintable):
            script([formula])
    monkeypatch.setattr(smt2, "_OPERATORS", {})
    assert {f.rule for f in plugin(load(ACCOUNT + BODY)).findings} == {"CROSS_CHECK_UNDECIDED"}


def test_a_program_that_never_reached_the_solver_is_refused():
    assert {f.rule for f in plugin(load(ACCOUNT + ";")).findings} == {"CROSS_CHECK_UNDECIDED"}


def test_shared_terms_stay_shared():
    x = z3.Int("x")
    total = x
    for _ in range(200):
        total = total * total + 1
    assert len(script([total > 0])) < 20_000


def test_names_cannot_be_confused():
    program = load("struct select { store: i64 } fn div(and: i64, mod: select) -> i64 requires { and > 0; and < 9; } ensures { result == and; } { return and; }")
    assert plugin(program).findings == []


def test_the_questions_have_a_fingerprint():
    one, two, other = (smt2.digest(queries(load(s))) for s in (ACCOUNT + BODY, ACCOUNT + BODY, WRONG))
    assert one == two != other


def test_the_second_solver_is_a_separate_process():
    code = "import sys, zeta.smt_worker, cvc5; sys.exit(any(m in sys.modules for m in ('z3', 'zeta.verifier', 'zeta.smt2')))"
    assert subprocess.run([sys.executable, "-c", code], env={**__import__("os").environ, "PYTHONPATH": str(ROOT / "src")}).returncode == 0


def test_export(tmp_path, capsys):
    import cvc5

    path, out = tmp_path / "a.zeta", tmp_path / "smt"
    path.write_text(ACCOUNT + BODY, encoding="utf-8")
    code, reply = run(capsys, "smt2", "export", path, "-o", out)
    files = sorted(out.iterdir())
    assert code == 0 and reply["obligations"] == len(files) == verify_program(load(ACCOUNT + BODY)).functions[0].obligations_checked
    assert all(judge(cvc5, [f.read_text(encoding="utf-8")], 2000)["answer"] == "unsat" for f in files)
    before = [f.read_bytes() for f in files]
    assert run(capsys, "smt2", "export", path, "-o", out)[0] == 1 and [f.read_bytes() for f in files] == before
    assert run(capsys, "smt2", "export", tmp_path / "none.zeta", "-o", tmp_path / "x")[0] == 1
    path.write_text(ACCOUNT + ";", encoding="utf-8")
    assert run(capsys, "smt2", "export", path, "-o", tmp_path / "y")[0] == 1 and not (tmp_path / "y").exists()

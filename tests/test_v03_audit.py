"""The audit of a contract may not depend on the luck of the solver."""

from __future__ import annotations

from pathlib import Path

import pytest
import z3

from zeta.auditor import RETRY_SEEDS, _Solver, audit_program
from zeta.parser import parse_source

EXAMPLES = Path(__file__).resolve().parent.parent / "examples"
GOOD = """fn fee(amount: i64) -> i64
    requires { 0 <= amount; amount <= 1000; }
    ensures { result * 100 <= amount * 3; amount * 3 < result * 100 + 100; };
"""


def unlucky(monkeypatch, attempts: int) -> list[int]:
    """The first `attempts` solvers that see a query of the audit give up."""
    check, asked = z3.Solver.check, []

    def give_up(self, *assumptions):
        if isinstance(self, _Solver):
            asked.append(0)
            return z3.unknown
        if asked and asked[-1] < attempts - 1:
            asked[-1] += 1
            return z3.unknown
        return check(self, *assumptions)

    monkeypatch.setattr(z3.Solver, "check", give_up)
    return asked


@pytest.mark.parametrize("attempts", range(1, len(RETRY_SEEDS) + 1))
def test_a_good_contract_does_not_fail_for_bad_luck(monkeypatch, attempts):
    """Linux CI refused order_settlement once: one query took 5 seconds in place of 10 milliseconds."""
    asked = unlucky(monkeypatch, attempts)
    report = audit_program(parse_source(GOOD))
    assert asked and report.passed, report.to_dict()
    assert len(report.functions[0].valid_samples) == 2


@pytest.mark.parametrize("contract, rule", [
    ("fn f(x: i64) -> i64 requires { x > 1; x < 1; } ensures { result == x; };", "CONTRADICTORY_PRECONDITION"),
    ("fn f(x: i64) -> i64 requires { x > 1; } ensures { result > 0; };", "WEAK_CONTRACT"),
])
def test_a_bad_contract_is_still_refused_after_bad_luck(monkeypatch, contract, rule):
    unlucky(monkeypatch, 1)
    report = audit_program(parse_source(contract))
    assert not report.passed and rule in {f.rule for f in report.functions[0].findings}, report.to_dict()


def test_a_retry_decides_the_same_question(monkeypatch):
    unlucky(monkeypatch, 1)
    x, solver = z3.Int("x"), _Solver()
    solver.set("timeout", 1000)
    solver.add(x > 3, x < 5)
    assert solver.check() == z3.sat and solver.model()[x].as_long() == 4
    assert solver.check(x != 4) == z3.unsat
    solver.add(x > 4)
    assert solver.check() == z3.unsat


def test_no_answer_from_any_attempt_is_an_error(monkeypatch):
    monkeypatch.setattr(z3.Solver, "check", lambda self, *_: z3.unknown)
    solver = _Solver()
    solver.set("timeout", 1000)
    assert solver.check() == z3.unknown
    report = audit_program(parse_source(GOOD))
    assert not report.passed and any(f.rule.endswith("SOLVER_UNKNOWN") for f in report.functions[0].findings)


def test_the_same_contract_gets_the_same_verdict_again_and_again():
    source = (EXAMPLES / "order_settlement.zeta.spec").read_text(encoding="utf-8")
    assert all(audit_program(parse_source(source)).passed for _ in range(6))

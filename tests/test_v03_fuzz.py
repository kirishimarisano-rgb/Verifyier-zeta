"""v0.3: random programs and contracts with a known answer. The full experiments are in benchmarks/fuzz_*.py."""

from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "benchmarks"))

import fuzz_edges  # noqa: E402
import fuzz_influence  # noqa: E402
import fuzz_prover  # noqa: E402
import fuzz_same_meaning  # noqa: E402
from zeta import edges, influence, verifier  # noqa: E402
from zeta.interp import Interpreter  # noqa: E402
from zeta.scenes import Explorer  # noqa: E402


@pytest.mark.parametrize("loops", [False, True])
def test_the_prover_agrees_with_the_truth(loops):
    rows = [fuzz_prover.judge(seed, loops) for seed in range(5000, 5040)]
    wrong = [r for r in rows if r["verdict"] in ("UNSOUND", "false alarm")]
    assert not wrong, wrong[0]["text"]
    used = [r for r in rows if r["verdict"] == "agree"]
    assert any(r["holds"] for r in used) and any(not r["holds"] for r in used)


@pytest.mark.parametrize("name, seeds", [("old(x) is x", range(1, 120)), ("loops change nothing", range(1, 120)), ("array bounds are not checked", range(1, 120))])
def test_a_broken_prover_is_noticed(name, seeds, monkeypatch):
    """Otherwise the test above would say nothing."""
    monkeypatch.setattr(verifier, "eval_spec_expr", verifier.eval_spec_expr)  # put back afterwards
    for method in ("_havoc_state", "_add_obligation"):
        monkeypatch.setattr(verifier.Verifier, method, getattr(verifier.Verifier, method))
    assert fuzz_prover.damaged(name, seeds) is not None


def test_a_refused_helper_has_to_be_wrong():
    step = """fn step(mut a: i64, b: i64) -> bool requires { a >= -2; a <= 100; b >= -3; b <= 1000; }
        ensures { a == old(a) + b; result == (old(a) < b); } { let r: bool = a < b; a = a + b; return r; }"""
    mix = "fn mix(a: i64, b: bool) -> i64 requires { a >= -3; a <= 100; } ensures { result == 1 / a; } { return 1 / a; }"
    assert not fuzz_prover.breaks(Interpreter(fuzz_prover.parsed(step).items), "step")  # an input outside of `requires` is no fault
    assert fuzz_prover.breaks(Interpreter(fuzz_prover.parsed(mix).items), "mix")


def test_random_programs_do_the_same_in_every_language(tmp_path):
    rows = [fuzz_prover.translate(seed, False, tmp_path) for seed in range(7000, 7020)]
    assert not [r["problems"] for r in rows if r["verdict"] == "DIFFERENT"]
    assert sum(r["verdict"] == "agree" for r in rows) >= 3


def test_same_meaning_is_the_same_meaning():
    rows = [fuzz_same_meaning.judge(seed) for seed in range(3000, 3007)]
    assert not [r["holes"] for r in rows if r["verdict"] == "HOLE"]
    assert sum(r.get("same", 0) for r in rows) > 50


def test_the_same_with_claims_inside_claims():
    """"Every element was there before" is one. A near miss of this contract once passed without a word."""
    row = fuzz_same_meaning.judge(7000040, pairs=True)
    assert row["verdict"] == "fine" and row["same"] > 5, row.get("holes")


def test_a_careless_verdict_is_noticed(monkeypatch):
    monkeypatch.setattr(Explorer, "_impossible", Explorer._impossible)
    assert fuzz_same_meaning.careless(range(1_000_000, 1_000_012)) is not None


def test_what_makes_a_difference_really_does():
    rows = [fuzz_influence.judge(seed) for seed in range(9000, 9030)]
    assert not [r["wrong"] for r in rows if r["verdict"] == "WRONG"]
    claims = sum((r["claims"] for r in rows if r["verdict"] != "skipped"), Counter())
    assert claims["result"] >= 5 and claims["nothing"] >= 5 and claims["valid or nothing"] >= 5 and not [c for c in claims if "?" in c]


def test_what_has_to_be_compared_really_has_to_be():
    rows = [fuzz_influence.judge_validity(seed) for seed in range(9000, 9040)]
    assert not [r["wrong"] for r in rows if r["verdict"] == "WRONG"]
    claims = sum((r["claims"] for r in rows if r["verdict"] != "skipped"), Counter())
    assert claims["compared"] >= 10 and claims["judged alone"] >= 10 and not claims["compared?"]


def test_ranges_are_what_they_are_said_to_be():
    rows = [fuzz_edges.judge(seed) for seed in range(8000, 8040)]
    assert not [r["wrong"] for r in rows if r["wrong"]]
    claims = sum((r["claims"] for r in rows), Counter())
    assert min(claims[k] for k in ("a range", "a range with exceptions", "values", "never", "possible at all", "limits shown")) >= 5
    assert not [c for c in claims if "undecided" in c]


@pytest.mark.parametrize("kind", fuzz_edges.DAMAGE)
def test_a_mistake_about_ranges_is_noticed(kind, monkeypatch):
    for name in ("_first", "limits", "_on_line", "_together", "agrees"):
        monkeypatch.setattr(edges.Edges, name, edges.Edges.__dict__[name])  # put back afterwards
    assert fuzz_edges.damaged(kind, range(1_000_000, 1_000_012)) is not None


def test_a_mistake_about_differences_is_noticed(monkeypatch):
    monkeypatch.setattr(influence._Reader, "_overlaps", influence._Reader._overlaps)
    assert fuzz_influence.damaged("values after the call are overlooked", range(1_000_066, 1_000_070)) is not None


@pytest.mark.parametrize("kind", fuzz_influence.DAMAGE[5:7])
def test_a_mistake_about_comparisons_is_noticed(kind, monkeypatch):
    for name in ("compared", "mixtures"):
        monkeypatch.setattr(influence.Influence, name, influence.Influence.__dict__[name])  # put back afterwards
    assert fuzz_influence.damaged(kind, range(9000, 9040)) is not None

"""What the receipt says about proofs is what happened to them: nothing that was not checked is called checked.

The checks with the real Carcara run wherever it is installed. Everywhere else the same tests insist that asking for it
fails, so none of them ever passes without having tested anything.
"""

from __future__ import annotations

import json
import shutil
import stat
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from types import SimpleNamespace

import pytest
import rare_rules

from zeta.cli import main as cli_main
from zeta.parser import parse_source
from zeta.plugins import Budget, PluginConfig, PluginConfigError
from zeta.proof_checker import RULES
from zeta.smt_worker import NoProof, read_proof
from zeta.wp import wp_cross_check

ROOT = Path(__file__).resolve().parent.parent
PROGRAM = """
fn add(a: i64, b: i64) -> i64 requires { 0 <= a; a <= 100; 0 <= b; b <= 100; } ensures { result == a + b; result <= 200; } { return a + b; }
"""
TRUE_PROOF = "(assume a0 p)\n(assume a1 (not p))\n(step t1 (cl) :rule resolution :premises (a0 a1))\n"


# ---------------------------------------------------------------------------
# The rules that a checker is told to believe
# ---------------------------------------------------------------------------


def test_every_rewrite_rule_is_true() -> None:
    rules = rare_rules.read_rules(RULES.read_text(encoding="utf-8"))
    assert len(rules) > 50 and len({r[1] for r in rules}) == len(rules)
    with ProcessPoolExecutor(4) as pool:
        wrong = {rule[1]: p for rule, p in zip(rules, pool.map(rare_rules.problem, rules)) if p is not None}
    assert not wrong, wrong


@pytest.mark.parametrize("rule", [
    "(declare-rare-rule div-by-zero ((t Int)) :args (t) :conclusion (= (div t 0) 0))",
    "(declare-rare-rule mod-by-zero ((t Int)) :args (t) :conclusion (= (mod t 0) t))",
    "(declare-rare-rule or-drops-one ((x Bool) (ys Bool :list)) :args (x ys) :conclusion (= (or x ys) (or ys false)))",
])
def test_a_false_rule_is_found(rule: str) -> None:
    """The first two are rules that cvc5 itself uses. They are not in our file, because SMT-LIB does not say what x / 0 is."""
    assert rare_rules.problem(rare_rules.read_rules(rule)[0]) is not None


# ---------------------------------------------------------------------------
# What counts as a proof
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("text", [
    "", "unsat", '(error "Proof unsupported by Alethe: contains a sort")',
    TRUE_PROOF.replace("resolution", "hole"), TRUE_PROOF.replace("resolution", "trust"),
    TRUE_PROOF.replace("(cl)", "(cl p)"), TRUE_PROOF + '(error "stopped")', "(assume a0 p)",
])
def test_this_is_not_a_proof(text: str) -> None:
    with pytest.raises(NoProof):
        read_proof(text)


def test_this_is_a_proof() -> None:
    assert read_proof(TRUE_PROOF) == 1


# ---------------------------------------------------------------------------
# A checker that was asked for cannot be avoided
# ---------------------------------------------------------------------------

STUB = """#!{python}
import sys, time
if sys.argv[1] == "--version":
    print({version!r})
else:
    problem = open(sys.argv[-1]).read()
    trial = problem.count("assert") == 2 and "declare-fun q" in problem
    {body}
"""
HONEST_TRIAL = "right = '(not p)' in problem\n    if trial: print('valid' if right else 'invalid'); sys.exit(0)\n    "


def stub(folder: Path, body: str, version: str = "carcara 9.9.9 [stub]") -> str:
    path = folder / "checker"
    path.write_text(STUB.format(python=sys.executable, version=version, body=body), encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return str(path)


def run(checker: str | None, budget_ms: int = 20_000, source: str = PROGRAM) -> tuple[set[str], dict]:
    out = wp_cross_check(SimpleNamespace(program=parse_source(source), budget=Budget(budget_ms), proof_checker=checker))
    return {f.rule for f in out.findings if f.severity == "ERROR"}, out.details


@pytest.mark.parametrize("body, version, rule", [
    ("print('valid')", "carcara 1.2.0", "PROOF_CHECKER_UNAVAILABLE"),  # believes everything
    ("print('invalid')", "carcara 1.2.0", "PROOF_CHECKER_UNAVAILABLE"),  # believes nothing
    (HONEST_TRIAL + "print('valid')", "z3 4.13", "PROOF_CHECKER_UNAVAILABLE"),  # another program
    (HONEST_TRIAL + "print('invalid')", "carcara 1.2.0", "PROOF_REJECTED"),
    (HONEST_TRIAL + "print('holey')", "carcara 1.2.0", "PROOF_REJECTED"),
    (HONEST_TRIAL + "print('valid, probably')", "carcara 1.2.0", "PROOF_REJECTED"),
    (HONEST_TRIAL + "pass", "carcara 1.2.0", "PROOF_REJECTED"),
    (HONEST_TRIAL + "print('valid'); sys.exit(1)", "carcara 1.2.0", "PROOF_REJECTED"),
])
def test_only_valid_means_valid(body: str, version: str, rule: str, tmp_path: Path) -> None:
    errors, details = run(stub(tmp_path, body, version))
    assert errors == {rule}
    check = details["third_party_check"]
    assert check == {"status": "failed"} or (check["status"] == "done" and check["accepted"] == 0 and check["rejected"] > 0)


def test_a_checker_that_hangs_runs_out_of_time(tmp_path: Path) -> None:
    errors, details = run(stub(tmp_path, HONEST_TRIAL + "time.sleep(60)"), budget_ms=4_000)
    assert errors == {"PROOF_CHECKER_UNAVAILABLE"} and details["third_party_check"] == {"status": "failed"}


def test_a_checker_that_does_not_exist() -> None:
    errors, details = run("no-such-proof-checker")
    assert errors == {"PROOF_CHECKER_UNAVAILABLE"} and details["third_party_check"] == {"status": "failed"}


def test_without_a_checker_nobody_claims_that_there_was_one() -> None:
    errors, details = run(None)
    assert not errors and details["third_party_check"] == {"status": "not requested"}
    assert details["alethe_proof_checked"] == details["confirmed"] == details["proofs"] > 0


def test_an_obligation_without_a_proof_is_named(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """cvc5 may know an answer without being able to write its proof down. That is a warning, and an error if a checker was asked for."""
    from zeta import cross_check

    real = cross_check.ask

    def forgetful(found, budget, required=True, proof_tries=(), proof_folder=None):
        solver, replies = real(found, budget, required, proof_tries, proof_folder)
        last = next(i for i in reversed(range(len(found))) if found[i].rule != "requires")
        replies[last] = {**replies[last], "proof": {"problem": "a step without a reason"}}
        return solver, replies

    monkeypatch.setattr(cross_check, "ask", forgetful)
    out = wp_cross_check(SimpleNamespace(program=parse_source(PROGRAM), budget=Budget(20_000), proof_checker=None))
    assert [(f.severity, f.rule) for f in out.findings] == [("WARNING", "PROOF_MISSING")]
    assert out.details["alethe_proof_checked"] == out.details["proofs"] - 1
    errors, details = run(stub(tmp_path, HONEST_TRIAL + "print('valid')"))
    assert errors == {"PROOF_MISSING"} and details["third_party_check"]["no_proof"] == 1


def test_asking_for_a_checker_turns_the_second_frontend_on() -> None:
    assert "wp-cross-check" in PluginConfig(proof_checker="carcara").names("verify")
    with pytest.raises(PluginConfigError):
        PluginConfig(proof_checker="carcara").names("audit")


# ---------------------------------------------------------------------------
# The real one
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", ["bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement",
                                  "protocol_frame", "verified_ledger", "recursive_math"])
def test_carcara_accepts_every_proof_of_every_example(name: str, capsys: pytest.CaptureFixture[str]) -> None:
    code = cli_main(["verify", str(ROOT / "examples" / f"{name}.zeta"), "--proof-checker", "carcara", "--json"])
    plugin = next(p for p in json.loads(capsys.readouterr().out)["plugins"] if p["name"] == "wp-cross-check")
    if shutil.which("carcara") is None:
        assert code == 1 and [f["rule"] for f in plugin["findings"]] == ["PROOF_CHECKER_UNAVAILABLE"]
        return
    assert code == 0, plugin
    check = plugin["details"]["third_party_check"]
    assert check["status"] == "done" and check["checker"].startswith("carcara ")
    assert check["accepted"] == plugin["details"]["proofs"] > 0 and check["rejected"] == check["no_proof"] == 0

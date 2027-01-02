"""v0.3: the experiments in benchmarks/ still say something about this source.

They take too long to be repeated here. But a defence whose text has changed in the source would quietly stop protecting
anything, and a wrong contract that means the same as the right one would make the results look better than they are.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "benchmarks"))

import contract_errors  # noqa: E402
import forgotten_rules  # noqa: E402
from defences import DEFENCES, test_file as file_of  # noqa: E402

from zeta.mutate import contract_items  # noqa: E402
from zeta.pretty import format_expr  # noqa: E402
from zeta.typecheck import typecheck_program  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402


@pytest.mark.parametrize("test", DEFENCES)
def test_every_defence_can_still_be_removed(test):
    assert (ROOT / file_of(test)).is_file()
    for what, file, before, after in DEFENCES[test]:
        source = (ROOT / "src/zeta" / file).read_text(encoding="utf-8")
        assert source.count(before) == 1, (what, file)
        if file.endswith(".py"):
            ast.parse(source.replace(before, after))  # a syntax error would be noticed by every test


@pytest.mark.parametrize("name", [n for g in ("unseen", "fresh", "sealed", "changing") for n in contract_errors.GROUPS[g]])
def test_the_contracts_for_the_experiment_are_right(name):
    assert verify_program(contract_errors.read(name, ".zeta")).passed
    items = contract_items(contract_errors.read(name, ".zeta.spec"))
    assert not any(contract_errors.v02_checks(name, items).values())
    mistakes = list(contract_errors.business_errors(name))
    assert len(mistakes) >= 4 and all(contract_errors.relation(items, broken) != "same" for _, _, broken in mistakes)


def test_a_consistent_error_is_the_same_everywhere():
    """A contract that is wrong in one place contradicts itself. One author with one wrong idea does not."""
    items = contract_items(contract_errors.read("library_loan", ".zeta.spec"))
    found = {text: broken for _, text, broken in contract_errors.consistent_errors(items)}
    assert len(found) >= 15 and all(contract_errors.relation(items, broken) != "same" for text, broken in found.items() if text.startswith("1000 is"))

    def words(program) -> str:
        return " ".join(format_expr(c) for it in program for _, _, c in contract_errors._parts(it))

    later = words(found["1000 is 1001, in 2 places"])
    assert "1000 " not in f"{later} " and later.count("1001") == 2 and words(items).count("1001") == 0
    mixed = words(found["books and owes are mixed up, in 14 places"])
    assert mixed.count("owes") == words(items).count("books") and mixed.count("books") == words(items).count("owes")


def test_a_fee_of_200_is_no_code():
    """`result == 200` begins like `result == 2`. The experiment then took another contract, in which nobody knows `member`."""
    typecheck_program(forgotten_rules.parsed("member && result == 200 || !member && result == amount"))
    for seed in range(4_000_000, 4_000_040):
        for make in (forgotten_rules.random_fee, forgotten_rules.random_check, forgotten_rules.random_part, forgotten_rules.random_own):
            for rules in make(seed)[2:]:
                typecheck_program(forgotten_rules.parsed(rules))

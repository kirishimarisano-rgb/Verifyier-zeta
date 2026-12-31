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
from defences import DEFENCES  # noqa: E402

from zeta.mutate import contract_items  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402


@pytest.mark.parametrize("test", DEFENCES)
def test_every_defence_can_still_be_removed(test):
    assert (ROOT / "tests" / f"test_v03_{test}.py").is_file()
    for what, file, before, after in DEFENCES[test]:
        source = (ROOT / "src/zeta" / file).read_text(encoding="utf-8")
        assert source.count(before) == 1, (what, file)
        if file.endswith(".py"):
            ast.parse(source.replace(before, after))  # a syntax error would be noticed by every test


@pytest.mark.parametrize("name", [n for g in ("unseen", "fresh", "sealed") for n in contract_errors.GROUPS[g]])
def test_the_contracts_for_the_experiment_are_right(name):
    assert verify_program(contract_errors.read(name, ".zeta")).passed
    items = contract_items(contract_errors.read(name, ".zeta.spec"))
    assert not any(contract_errors.v02_checks(name, items).values())
    mistakes = list(contract_errors.business_errors(name))
    assert len(mistakes) >= 4 and all(contract_errors.relation(items, broken) != "same" for _, _, broken in mistakes)

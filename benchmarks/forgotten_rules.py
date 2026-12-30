"""Rules that nobody wrote down, and that no clause of the contract hints at. Does the review notice?

The person knows the rule and answers truthfully; the contract only says `amount <= 500`. The first column leaves out the
question "which of these can change what comes out?" (src/zeta/influence.py), so the difference is what that question is worth.

    python benchmarks/forgotten_rules.py
"""

from __future__ import annotations

import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta.ast_nodes import Program  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.review import Record, check, deck, make_session  # noqa: E402
from zeta.scenes import Explorer, Matters  # noqa: E402

SALE = """
struct Buyer { id: i64, country: u32, age: u32, blocked: bool, score: i64, }
fn sell(b: Buyer, amount: i64) -> bool
    requires { amount >= 0; }
    ensures { result == (RULES); };
"""
WRITTEN = "amount <= 500"
RULES = (
    "b.country != 7", "b.country == 1", "b.age >= 18", "b.age < 65", "!b.blocked", "b.blocked", "b.score > 80", "b.score >= 0", "b.score != 13",
    "b.id != 4", "b.id > 1000", "b.country != 7 || b.age >= 21", "amount <= 100 || b.age >= 18", "amount <= 100 || b.score > 50", "b.score % 2 == 0",
    "b.id % 10 != 3",
)


def sale(rules: str) -> Program:
    return parse_source(SALE.replace("RULES", rules))


def noticed(rule: str) -> tuple[bool, bool, int]:
    """(without the question, with it, how many questions there are)"""
    contract, person = sale(WRITTEN), Explorer(contract_items(sale(f"{WRITTEN} && ({rule})")))
    asked, found = deck(contract), []
    for general in (False, True):
        said = [(q, person.reply(q)) for q in asked.questions if general or not isinstance(q, Matters)]
        findings = check(contract, Record((make_session("Somebody", asked.contract_sha256, said),))).findings
        found.append(any(f.rule == "REVIEW_DISAGREES" for f in findings))
    return found[0], found[1], len(asked.questions)


def main() -> int:
    with ProcessPoolExecutor(4) as pool:
        rows = list(pool.map(noticed, RULES))
    for rule, (without, with_it, _) in zip(RULES, rows):
        print(f"{rule:34} without the question: {'noticed' if without else 'MISSED':8} with it: {'noticed' if with_it else 'MISSED'}")
    print(f"noticed without the question: {sum(r[0] for r in rows)} of {len(rows)}, with it: {sum(r[1] for r in rows)} of {len(rows)}; {rows[0][2]} questions")
    return 0 if all(r[1] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())

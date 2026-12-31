"""Two authors write the same contract, each makes their own mistakes. Does `zeta review diff` find them?

For each pair of wrong contracts the comparison produces a few situations. A person who knows what is wanted answers
them. A mistake is noticed if these answers contradict the contract that contains it.

Three kinds of pairs:
  independent   two different mistakes, drawn at random
  one right     one author made a mistake, the other did not
  shared        both made the same mistake; nothing can be found this way, and the table says so
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "benchmarks")]

import contract_errors as ce  # noqa: E402
from zeta.ast_nodes import Program  # noqa: E402
from zeta.contract_diff import compare_contracts  # noqa: E402
from zeta.review import contract_sha256, make_session  # noqa: E402
from zeta.review import Record, opinion_of, standing  # noqa: E402
from zeta.scenes import Explorer  # noqa: E402


def contradicted(explorer: Explorer, session: Any) -> bool:
    return bool(opinion_of(explorer, standing([session])).against)


def try_pair(name: str, kind: str, one: tuple[str, Any], two: tuple[str, Any]) -> dict[str, Any]:
    """Compare, ask, correct what was noticed, and compare again until nothing new turns up."""
    truth = ce.read(name, ".zeta.spec")
    right, now = Explorer(ce.contract_items(truth)), [list(one[1]), list(two[1])]
    row: dict[str, Any] = {"example": name, "kind": kind, "mistakes": [one[0], two[0]], "questions": 0, "unanswered": 0, "undecided": [],
                           "first": [False, False], "noticed": [False, False], "rounds": 0}
    began = time.perf_counter()
    while True:
        result = compare_contracts(Program(now[0]), Program(now[1]))
        row["undecided"] += result.undecided
        answers = [(q, right.reply(q)) for q in result.questions()]
        known = [(q, a) for q, a in answers if a is not None]
        row["rounds"] += 1
        row["questions"] += len(answers)
        row["unanswered"] += len(answers) - len(known)
        session = make_session("Ideal", contract_sha256(truth), known) if known else None
        new = [session is not None and contradicted(explorer, session) for explorer in result.explorers.values()]
        if row["rounds"] == 1:
            row["first"] = new
        if not any(new):
            return {**row, "same": result.same, "seconds": round(time.perf_counter() - began, 2)}
        for i in (i for i, wrong in enumerate(new) if wrong):
            assert not row["noticed"][i], "the right contract was accused"
            row["noticed"][i], now[i] = True, ce.contract_items(truth)


def meaningful(items: list) -> bool:
    """`zeta audit` refuses contracts that read outside an array, so their authors know already."""
    explorer = Explorer(items)
    return explorer._undefined(explorer.models) is False


def pairs(name: str, count: int, seed: int) -> list[tuple]:
    truth = ce.contract_items(ce.read(name, ".zeta.spec"))
    rng = random.Random(f"{seed}|{name}")
    wrong = [(text, items) for _, text, items in [*ce.heldout_errors(truth, 60, seed), *ce.business_errors(name)]
             if ce.relation(truth, items) != "same" and meaningful(items)]
    rng.shuffle(wrong)
    found = [(name, "one right", ("(none)", truth), w) for w in wrong[:count]]
    found += [(name, "independent", *rng.sample(wrong, 2)) for _ in range(count)]
    found += [(name, "shared", w, w) for w in wrong[:2]]
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pairs", type=int, default=20, help="per example and kind")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--seed", type=int, default=11)
    parser.add_argument("--out", type=Path, default=None, help="write every pair as one JSON line")
    args = parser.parse_args()
    with ProcessPoolExecutor(args.jobs) as pool:
        work = [p for found in pool.map(pairs, ce.EXAMPLES, [args.pairs] * 9, [args.seed] * 9) for p in found]
        rows = list(pool.map(try_pair, *zip(*work)))
    if args.out:
        args.out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")
    print("| pairs | count | wrong contracts | noticed in the first round | noticed in the end | questions, average | most | seconds, median |\n|---|---|---|---|---|---|---|---|")
    for kind in ("one right", "independent", "shared"):
        some = [r for r in rows if r["kind"] == kind]
        first, wrong = ([n for r in some for m, n in zip(r["mistakes"], r[key]) if m != "(none)"] for key in ("first", "noticed"))
        asked = [r["questions"] for r in some]
        print(f"| {kind} | {len(some)} | {len(wrong)} | {sum(first)} ({sum(first) / len(first):.1%}) | {sum(wrong)} ({sum(wrong) / len(wrong):.1%}) | {sum(asked) / len(asked):.1f} | {max(asked)} "
              f"| {sorted(r['seconds'] for r in some)[len(some) // 2]:.1f} |")
    for r in rows:
        if r["kind"] != "shared" and not all(n for m, n in zip(r["mistakes"], r["noticed"]) if m != "(none)"):
            why = "both contracts mean the same" if r["same"] else f"undecided: {r['undecided'][:1]}, unanswered: {r['unanswered']}"
            print(f"  missed: {r['example']}, {r['kind']}, {r['noticed']}: {why}: {[m[:200] for m in r['mistakes']]}")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

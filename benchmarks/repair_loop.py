"""Can people who cannot read a contract still correct it? The whole loop, with an ideal reviewer.

A contract contains a mistake. The reviewer knows what is wanted, answers the questions made for the wrong contract, and
`zeta review repair` searches for a version that agrees with all answers. While several versions remain, the reviewer
answers the questions that tell them apart. A proposal then has to pass the ordinary review, which usually asks a few more
questions; if it does not, the search starts again with these answers. In the end Z3 decides whether the approved result
means the same as the original.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "benchmarks")]

import contract_errors as ce  # noqa: E402
from two_authors import meaningful  # noqa: E402
from zeta.ast_nodes import Program  # noqa: E402
from zeta.repair import propose  # noqa: E402
from zeta.review import Record, check, contract_sha256, deck, make_session  # noqa: E402
from zeta.scenes import Explorer  # noqa: E402


def loop(name: str, group: str, text: str, broken: list, limit_s: float) -> dict[str, Any]:
    truth, wrong = ce.contract_items(ce.read(name, ".zeta.spec")), Program(list(broken))
    person, digest = Explorer(truth), contract_sha256(wrong)
    row: dict[str, Any] = {"example": name, "group": group, "mistake": text, "relation": ce.relation(truth, broken), "extra": 0, "rounds": 0, "refused": 0}
    questions, sessions = deck(wrong).questions, []
    row["questions"] = len(questions)
    began = time.perf_counter()

    def answer(asked: list) -> None:
        if asked:
            sessions.append(make_session("Ideal", digest, [(q, person.reply(q)) for q in asked], follows=[sessions[-1].digest] if sessions else []))

    while True:
        answer(questions)
        result = propose(wrong, Record(tuple(sessions)), limit_s=limit_s)
        row.update(seconds=round(time.perf_counter() - began, 1), tried=result.tried, versions=len(result.repairs))
        if not result.disagreeing:
            return {**row, "end": "not noticed"}
        if not result.repairs:
            return {**row, "end": "no proposal" if result.finished else "out of time"}
        if row["rounds"] == 0:
            row["first"] = ce.relation(truth, result.repairs[0].items) == "same"
        if result.settled:
            fixed = Program(result.repairs[0].items)
            again = deck(fixed, Record(tuple(sessions)), "Ideal")
            answer(again.questions)
            row["extra"] += again.new
            if any(f.severity == "ERROR" for f in check(fixed, Record(tuple(sessions))).findings):
                row["refused"] += 1
                if row["refused"] == 8 or not again.questions:
                    return {**row, "end": "not settled"}
                questions = []
                continue
            row["changes"] = [f"{m.owner}/{m.part}: {m.before} => {m.after}" for m in result.repairs[0].changes]
            return {**row, "end": {"same": "right", "safe": "stricter than wanted", "wrong": "wrong"}[ce.relation(truth, result.repairs[0].items)]}
        questions = result.questions()
        if not questions or row["rounds"] == 8:
            return {**row, "end": "not settled"}
        row["rounds"] += 1
        row["extra"] += len(questions)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--sample", type=int, default=12, help="mistakes per example and group")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--seed", type=int, default=23)
    parser.add_argument("--limit", type=float, default=120.0, help="seconds per search")
    parser.add_argument("--out", type=Path, default=None, help="write every mistake as one JSON line")
    args = parser.parse_args()
    work = []
    for name in ce.EXAMPLES:
        items = ce.contract_items(ce.read(name, ".zeta.spec"))
        rng = random.Random(f"{args.seed}|{name}")
        for group, errors in (("near", list(ce.near_errors(items))), ("heldout", ce.heldout_errors(items, args.sample * 4, args.seed)), ("business", list(ce.business_errors(name)))):
            rng.shuffle(errors)
            usable = ((name, group, text, broken, args.limit) for _, text, broken in errors if ce.relation(items, broken) != "same" and meaningful(broken))
            work += [w for _, w in zip(range(args.sample), usable)]
    rows = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(loop, *zip(*work)):
            rows.append(row)
            if args.out:
                with args.out.open("a", encoding="utf-8") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
    ends = ("right", "stricter than wanted", "wrong", "not settled", "no proposal", "out of time", "not noticed")
    print(f"| mistakes | count | {' | '.join(ends)} | first proposal right | proposals the review refused | more questions, average | seconds, median |\n|{'---|' * (len(ends) + 6)}")
    for group in ("near", "heldout", "business", "all"):
        some = [r for r in rows if group in (r["group"], "all")]
        count = Counter(r["end"] for r in some)
        print(f"| {group} | {len(some)} | {' | '.join(str(count[e]) for e in ends)} | {sum(r.get('first', False) for r in some)} | {sum(r['refused'] for r in some)} "
              f"| {sum(r['extra'] for r in some) / len(some):.1f} | {sorted(r['seconds'] for r in some)[len(some) // 2]} |")
    for r in rows:
        if r["end"] != "right":
            print(f"  {r['end']}: {r['example']} [{r['group']}, {r['relation']}] {r['mistake'][:220]} {[c[:160] for c in r.get('changes', [])]}")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

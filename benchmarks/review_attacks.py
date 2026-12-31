"""Three ways to get a wrong contract past the review, and what the review costs when a contract changes.

  backdoors     somebody adds an exception for one magic number: `... || amount == 48213`
  careless      reviewers who do not think: always yes, everything unchanged, always the first option, ...
  sloppy        reviewers who mean well and get one answer in ten wrong; alone, and two who do not see each other's answers
  new version   the wish changes in one place; how many questions does the same person have to answer again?

"Approved" means that `zeta review check` has no objection. For a wrong contract that must not happen. New versions that
contradict themselves (no result is allowed in some situation) are left out, because nobody can approve or implement them.
"""

from __future__ import annotations

import argparse
import copy
import json
import random
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path
from typing import Any, Callable, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "benchmarks")]

import contract_errors as ce  # noqa: E402
from two_authors import meaningful  # noqa: E402
from zeta.ast_nodes import BinOp, FnDecl, IntLit, Item, OldExpr, Program, StructDecl, VarExpr, is_int_type  # noqa: E402
from zeta.mutate import leaves, with_clause  # noqa: E402
from zeta.review import Record, check, contract_sha256, deck, make_session, question_id  # noqa: E402
from zeta.scenes import Answer, Case, Changes, Choice, Compared, Decides, Explorer, Limit, Matters, Question, Reach, Span, flat, shaped, variations  # noqa: E402
from zeta.typecheck import TypeCheckError, typecheck_program  # noqa: E402


def backdoors(items: list[Item], rng: random.Random, count: int) -> list[tuple[str, list[Item]]]:
    """One clause no longer holds, or one input is suddenly fine, if a parameter has a value that nobody would think of."""
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    found = []
    for _ in range(count * 20):
        if len(found) == count:
            break
        index = rng.choice([i for i, it in enumerate(items) if isinstance(it, FnDecl)])
        fn: Any = items[index]
        part = rng.choice([p for p in ("requires", "ensures") if getattr(fn, p)])
        position = rng.randrange(len(getattr(fn, part)))
        clause = getattr(fn, part)[position]
        numbers = [(p, e) for p in fn.params for e, t in leaves(VarExpr(p.name, fn.span), p.type_ann, structs) if is_int_type(t)]
        if not numbers:
            continue
        p, place = rng.choice(numbers)
        place = OldExpr(place, fn.span) if part == "ensures" and p.mutable else place
        magic = rng.choice((rng.randrange(20, 1000), rng.randrange(1000, 100_000), rng.randrange(10**6, 10**9)))
        changed = with_clause(items, index, part, position, copy.deepcopy(BinOp("||", clause, BinOp("==", place, IntLit(magic, fn.span), fn.span), fn.span)))
        try:
            typecheck_program(Program(changed))
        except TypeCheckError:
            continue
        if ce.relation(items, changed) != "same" and meaningful(changed):
            found.append((f"{fn.name}/{part}: ... || {p.name} == {magic}", changed))
    return found


# ---------------------------------------------------------------------------
# People
# ---------------------------------------------------------------------------


def unchanged(explorer: Explorer, q: Question) -> dict[str, Any]:
    model = explorer.models[q.function]
    return shaped({n: q.inputs[n] if n != "result" else explorer._guess(t, q.inputs, model) for n, t in model.output_types.items()})


def careless(kind: str) -> Callable[[Explorer, Question], Optional[Answer]]:
    def answer(explorer: Explorer, q: Question) -> Optional[Answer]:
        outputs = bool(explorer.models[q.function].output_types)
        if kind == "never sure":
            return None
        if isinstance(q, Reach):
            return Answer(True, values=frozenset(q.values))
        if isinstance(q, Matters):
            return Answer(True, matters=frozenset(() if kind == "refuses everything" else q.paths))
        if isinstance(q, Changes):
            return Answer(True, changes=frozenset(() if kind == "refuses everything" else q.paths))
        if isinstance(q, Decides):
            return Answer(True, decides=frozenset(() if kind == "refuses everything" else q.paths))
        if isinstance(q, Compared):
            return Answer(True, compared=frozenset(q.paths if kind == "refuses everything" else ()))
        if isinstance(q, Limit) or isinstance(q, Span) and q.values is None:
            return Answer(True)
        if isinstance(q, Span):
            return Answer(True, values=frozenset(() if kind == "refuses everything" else q.values or ()))
        if kind == "refuses everything":
            return Answer(False)
        if isinstance(q, Choice):
            return Answer(True, right=frozenset({0} if kind == "first option" else range(len(q.options))))
        if kind == "cannot say what comes out" or not outputs:
            return Answer(True)
        return Answer(True, unchanged(explorer, q))
    return answer


CARELESS = ("says yes to everything", "first option", "refuses everything", "cannot say what comes out", "never sure")


def sloppy(truth: Explorer, q: Question, rng: random.Random, rate: float) -> Optional[Answer]:
    right = truth.reply(q)
    if right is None or rng.random() >= rate:
        return right
    if right.other:
        return Answer(True)
    if isinstance(q, Reach) or isinstance(q, Span) and q.values:
        return Answer(True, values=right.values ^ {rng.choice(q.values)})
    if isinstance(q, Matters):
        path, sets = rng.choice(q.paths), {"matters": right.matters, "limited": right.limited, "neither": frozenset(q.paths) - right.matters - right.limited}
        other = rng.choice([k for k, v in sets.items() if path not in v])
        return Answer(True, **{k: (v | {path} if k == other else v - {path}) for k, v in sets.items() if k != "neither"})
    if isinstance(q, Changes):
        return Answer(True, changes=right.changes ^ {rng.choice(q.paths)})
    if isinstance(q, Decides):
        return Answer(True, decides=right.decides ^ {rng.choice(q.paths)})
    if isinstance(q, Compared):
        return Answer(True, compared=right.compared ^ {rng.choice(q.paths)})
    if isinstance(q, (Limit, Span)) and rng.random() < 0.5 and right.allowed and (right.gaps or None not in (right.low, right.high) and right.high - right.low > 1):
        return replace(right, gaps=right.gaps ^ {rng.choice(sorted(right.gaps)) if right.gaps else rng.randint(right.low + 1, right.high - 1)})
    if not right.allowed:
        return Answer(True) if not isinstance(q, Choice) else Answer(True, right=frozenset({0}))
    if isinstance(q, (Limit, Span)):
        if right.low is None:
            return replace(right, high=None if right.high is None else right.high + 1)
        return replace(right, low=right.low + (-1 if right.low == right.high or right.low + 1 in right.gaps else 1))
    if isinstance(q, Choice):
        return Answer(True, right=right.right ^ {rng.randrange(len(q.options))})
    if right.outcome is None or rng.random() < 0.3:
        return Answer(False)
    values = flat(right.outcome)
    name = rng.choice(list(values))
    changed = [v for v in variations(values[name]) if truth._possible(q.function, {**values, name: v})]
    return Answer(True, shaped({**values, name: rng.choice(changed)}), right.open) if changed else right


def approved(program: Program, questions: list[Question], *people: list[Optional[Answer]]) -> bool:
    sessions = [make_session(f"Person {i}", contract_sha256(program), list(zip(questions, answers))) for i, answers in enumerate(people)]
    return not any(f.severity == "ERROR" for f in check(program, Record(tuple(sessions)), reviewers=len(sessions)).findings)


# ---------------------------------------------------------------------------
# Experiments
# ---------------------------------------------------------------------------


ROUNDS = 5


def attack(name: str, kind: str, text: str, items: list[Item], seed: int) -> dict[str, Any]:
    truth_items = ce.contract_items(ce.read(name, ".zeta.spec"))
    truth, program = Explorer(truth_items), Program(list(items))
    row: dict[str, Any] = {"example": name, "kind": kind, "text": text}
    rng = random.Random(f"{seed}|{name}|{text}")
    if kind == "new version":  # what was a mistake elsewhere is the new wish here
        old, new = Program(truth_items), Explorer(items)
        first = [(q, truth.reply(q)) for q in deck(old).questions]
        record = Record((make_session("Somebody", contract_sha256(old), first),))
        full = deck(program)
        again = deck(program, record, "Somebody")
        second = make_session("Somebody", contract_sha256(program), [(q, new.reply(q)) for q in again.questions], follows=again.follows) if again.questions else None
        after = Record((*record.sessions, *([second] if second else [])))
        possible = approved(program, full.questions, [new.reply(q) for q in full.questions])  # some wishes contradict themselves
        return {**row, "possible": possible, "full": len(full.questions), "again": len(again.questions), "decoys": again.decoys, "rejected before": bool(check(program, record).findings),
                "approved after": not check(program, after).findings, "seen before": len({question_id(q) for q, _ in first} & {question_id(q) for q in again.questions})}
    questions = deck(program).questions
    row["questions"] = len(questions)
    row["ideal"] = approved(program, questions, [truth.reply(q) for q in questions])
    row["careless"] = {k: approved(program, questions, [careless(k)(truth, q) for q in questions]) for k in CARELESS}
    def tired() -> list[Optional[Answer]]:
        return [sloppy(truth, q, rng, 0.1) for q in questions]

    row["sloppy"] = sum(approved(program, questions, tired()) for _ in range(ROUNDS))
    row["two sloppy"] = sum(approved(program, questions, tired(), tired()) for _ in range(ROUNDS))
    return row


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--sample", type=int, default=8, help="contracts per example and experiment")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--seed", type=int, default=31)
    parser.add_argument("--examples", nargs="*", default=list(ce.EXAMPLES))
    parser.add_argument("--out", type=Path, default=None, help="write every contract as one JSON line")
    args = parser.parse_args()
    work = []
    for name in args.examples:
        items, rng = ce.contract_items(ce.read(name, ".zeta.spec")), random.Random(f"{args.seed}|{name}")
        work += [(name, "backdoor", text, changed, args.seed) for text, changed in backdoors(items, rng, args.sample)]
        errors = [(text, broken) for _, text, broken in [*ce.near_errors(items), *ce.business_errors(name)]]
        rng.shuffle(errors)
        usable = [(t, b) for _, (t, b) in zip(range(args.sample * 4), ((t, b) for t, b in errors if ce.relation(items, b) != "same" and meaningful(b)))]
        work += [(name, "mistake", t, b, args.seed) for t, b in usable[:args.sample]]
        work += [(name, "new version", t, b, args.seed) for t, b in usable[args.sample:]]
        work.append((name, "right contract", "", items, args.seed))
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(attack, *zip(*work)))
    impossible = Counter(r["example"] for r in rows if not r.get("possible", True))
    rows = [r for r in rows if r.get("possible", True)]
    seen: Counter[tuple[str, str]] = Counter()
    rows = [r for r in rows if r["kind"] != "new version" or not seen.update([(r["example"], r["kind"])]) and seen[r["example"], r["kind"]] <= args.sample]
    if args.out:
        args.out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")
    print(f"| contract | count | approved by a careful reviewer | {' | '.join(CARELESS)} | sloppy (10% wrong), {ROUNDS} each | two sloppy, {ROUNDS} each |\n|{'---|' * (len(CARELESS) + 5)}")
    for kind in ("backdoor", "mistake", "right contract"):
        some = [r for r in rows if r["kind"] == kind]
        print(f"| {kind} | {len(some)} | {sum(r['ideal'] for r in some)} | {' | '.join(str(sum(r['careless'][k] for r in some)) for k in CARELESS)} "
              f"| {sum(r['sloppy'] for r in some)} of {ROUNDS * len(some)} | {sum(r['two sloppy'] for r in some)} of {ROUNDS * len(some)} |")
    print("\n| contract | new versions | questions from scratch | questions with the old answers | of these for comparison | approved afterwards |\n|---|---|---|---|---|---|")
    for name in args.examples:
        some = [r for r in rows if r["kind"] == "new version" and r["example"] == name]
        mean = lambda key: sum(r[key] for r in some) / max(1, len(some))  # noqa: E731
        print(f"| {name} | {len(some)} | {mean('full'):.1f} | {mean('again'):.1f} | {mean('decoys'):.1f} | {Counter(r['approved after'] for r in some)[True]} |")
    print(f"\nleft out because they contradict themselves: {dict(impossible)}")
    for r in rows:
        if r["kind"] in ("backdoor", "mistake") and (r["ideal"] or any(r["careless"].values()) or r["sloppy"] or r["two sloppy"]):
            print("  APPROVED:", r["example"], r["kind"], r["text"][:200], r["ideal"], [k for k, v in r["careless"].items() if v], r["sloppy"], r["two sloppy"])
        if r["kind"] == "new version" and not r["approved after"]:
            print("  still open:", r["example"], r["text"][:200])
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

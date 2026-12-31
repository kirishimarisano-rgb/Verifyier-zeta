"""When the review says "this near miss means the same, nobody has to be asked", is that so?

This verdict rests on Z3 alone, and a wrong one would let a wrong contract pass without a word. Random contracts have few
inputs, so the reference interpreter can compare both versions on all of them, with many outcomes each. A single input or
outcome that one version permits and the other does not is a hole. A near miss that has no meaning for some input is no hole
if `zeta audit` refuses it for that reason, which is tried every time.

`zeta review diff` gets the same treatment with some of the near misses: if it calls two contracts equal, they have to be,
and in every situation that it shows, one of them has to permit what the other forbids.

    python benchmarks/fuzz_same_meaning.py --count 300 --jobs 6
    python benchmarks/fuzz_same_meaning.py --nested       contracts with "for all k there is a j", which are proved in their own way
    python benchmarks/fuzz_same_meaning.py --damage       would this experiment notice a careless verdict?
"""

from __future__ import annotations

import argparse
import itertools
import random
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from typing import Any, Iterable, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "benchmarks")]

import z3  # noqa: E402

from fuzz_prover import Skip, Writer, full, parsed  # noqa: E402
from zeta import scenes  # noqa: E402
from zeta.auditor import audit_program  # noqa: E402
from zeta.ast_nodes import INT_BOUNDS, ArrayType, FnDecl, Program, StructType, TypeNode, is_bool_type  # noqa: E402
from zeta.contract_diff import compare_contracts  # noqa: E402
from zeta.interp import Interpreter, Undecided, Undefined, conforms  # noqa: E402
from zeta.lexer import LexError  # noqa: E402
from zeta.mutate import Mutant, contract_items  # noqa: E402
from zeta.parser import ParseError  # noqa: E402
from zeta.scenes import Explorer, near_misses, variations  # noqa: E402
from zeta.typecheck import TypeCheckError  # noqa: E402


def nested(rng: random.Random, arrays: list[str], depth: int = 0, outer: tuple[tuple[str, str], ...] = ()) -> str:
    """A claim about elements, about pairs of them, or about triples."""
    k, a = "kjm"[depth], rng.choice(arrays)
    seen = (*outer, (k, a))

    def test() -> str:
        (i, x), (j, y) = rng.choice(seen), rng.choice(seen)
        left, right = rng.choice(((f"{x}[{i}]", f"{y}[{j}]"), (i, j), (f"{x}[{i}]", str(rng.randint(-1, 3))), (f"{x}[{i}]", j)))
        return f"{left} {rng.choice(('<=', '<', '==', '!=', '>='))} {right}"

    inside = nested(rng, arrays, depth + 1, seen) if depth == 0 or depth == 1 and rng.random() < 0.3 else test()
    for _ in range(rng.randint(0, 2)):
        more = nested(rng, arrays, depth + 1, seen) if depth == 0 and rng.random() < 0.4 else test()
        inside = f"({inside} {rng.choice(('&&', '||', '==>'))} {more})"
    every = rng.random() < 0.6
    return f"({'forall' if every else 'exists'} |{k}: int| 0 <= {k} && {k} < len({a}) {'==>' if every else '&&'} {inside})"


def contract(seed: int, pairs: bool = False) -> tuple[Program, list[dict[str, Any]]]:
    rng = random.Random(seed)
    writer = Writer(rng, False)
    head, body, result = writer.program()
    inputs = writer.inputs(600)
    for _ in range(20):
        clauses = [writer.promise(result) for _ in range(rng.randint(0 if pairs else 1, 3))]
        if pairs:
            if not (arrays := writer.terms(result)[2]):
                raise Skip("no arrays")
            clauses += [nested(rng, arrays) if rng.random() < 0.7 else f"({writer.promise(result)} {rng.choice(('==>', '||'))} {nested(rng, arrays)})" for _ in range(rng.randint(1, 2))]
        extra = [writer.promise(result, 0) for _ in range(2)]
        extra = [c for c in extra if "result" not in c and "old(" not in c]  # a rule about the input
        try:
            text = full(head.replace("    }\n", "".join(f"        {c};\n" for c in extra) + "    }\n") if extra and "requires" in head else head, clauses, body)
            return parsed(text), inputs
        except (ParseError, TypeCheckError, LexError):
            continue
    raise Skip("not a contract")


def guesses(t: TypeNode, structs: dict[str, Any], numbers: list[int], rng: random.Random) -> Any:
    if is_bool_type(t):
        return rng.random() < 0.5
    if isinstance(t, StructType):
        return {f.name: guesses(f.type_ann, structs, numbers, rng) for f in structs[t.name].fields}
    if isinstance(t, ArrayType):
        return [guesses(t.elem, structs, numbers, rng) for _ in range(rng.choice((0, 1, 1, 2, 2, 3)))]
    lo, hi = INT_BOUNDS.get(t.name, (None, None))  # type: ignore[attr-defined]
    v = rng.choice(numbers)
    return v if lo is None or hi is None else max(lo, min(v, hi))


def verdicts(interp: Interpreter, fn: FnDecl, given: dict[str, Any], outcomes: Iterable[dict[str, Any]]) -> list[Any]:
    """What a contract says about one input and many outcomes. None: it has no meaning there."""
    def ask(question: Any) -> Any:
        try:
            return bool(question())
        except Undefined:
            return None
        except Undecided:
            return "undecided"

    accepted = ask(lambda: interp.accepts_input(fn, given))
    return [accepted, *(ask(lambda: interp.accepts_outcome(fn, given, o)) for o in outcomes if accepted is True)]


def has_no_meaning(program: Program) -> bool:
    """Does the audit refuse it, and for this reason? Random contracts often fail for others."""
    report = audit_program(program)
    return not report.passed and any(f.rule == "SPEC_DOMAIN" and f.severity == "ERROR" for fn in report.functions for f in fn.findings)


def compared(program: Program, mutant: Mutant, differ: bool) -> tuple[str, list[str]]:
    """What zeta review diff says about a contract and a near miss, and what is wrong with that."""
    other = Program(list(mutant.items))
    result = compare_contracts(program, other)
    if result.same:
        return "same", ["called equal"] if differ else []
    sides = [Interpreter(contract_items(p), fuel=20_000) for p in (program, other)]
    wrong = []
    for s in result.situations:
        for _, _, clause, outcome in s.objections:
            told = [verdicts(i, i.fns[s.function], s.inputs, [] if outcome is None else [outcome])[-1] for i in sides]
            if "undecided" not in told and sorted(told, key=str) != [False, True]:
                wrong.append(f"{clause} in {s.inputs} with {outcome}: {told}")
    return "situations" if result.situations else "undecided", wrong


def judge(seed: int, pairs: bool = False) -> dict[str, Any]:
    row: dict[str, Any] = {"seed": seed}
    try:
        program, inputs = contract(seed, pairs)
    except Skip as skip:
        return {**row, "verdict": "skipped", "why": str(skip)}
    items = contract_items(program)
    rng = random.Random(seed)
    base = Interpreter(items, fuel=20_000)
    fn = base.fns["f"]
    numbers = sorted({v + d for given in inputs for v in scenes.numbers(given) for d in (-1, 0, 1)} | set(range(-4, 8)))
    samples = []
    for given in rng.sample(inputs, min(len(inputs), 60)):
        types = {**{p.name: p.type_ann for p in fn.params if p.mutable}, "result": fn.return_type}
        outcomes = [{n: guesses(t, base.structs, numbers, rng) for n, t in types.items()} for _ in range(40)]
        told = verdicts(base, fn, given, outcomes)
        good = [o for o, v in zip(outcomes, told[1:]) if v is True][:3]
        close = [{**o, n: v} for o in good for n in types for v in itertools.islice(variations(o[n]), 12) if conforms(v, types[n], base.structs)]
        samples.append((given, [*outcomes, *close]))
    expected = [verdicts(base, fn, given, outcomes) for given, outcomes in samples]
    if not any(told[0] is True for told in expected):
        return {**row, "verdict": "skipped", "why": "accepts nothing"}
    explorer = Explorer(items)
    if explorer._undefined(explorer.models):
        return {**row, "verdict": "skipped", "why": "no meaning"}
    explorer.start()
    mutants = near_misses(items)
    coverage = explorer.explore(mutants)
    by_id = {m.id: m for m in mutants}
    holes, refused = [], 0
    for name in coverage.equivalent:
        other = Interpreter(by_id[name].items, fuel=20_000)
        for (given, outcomes), before in zip(samples, expected):
            after = verdicts(other, other.fns["f"], given, outcomes)
            differ = [i for i, (a, b) in enumerate(zip(before, after)) if a != b and "undecided" not in (a, b)]
            meaningless = [i for i in differ if after[i] is None]
            if meaningless and len(meaningless) == len(differ) and has_no_meaning(Program(list(by_id[name].items))):
                refused += 1
                break
            differ = [i for i in differ if i not in meaningless] or differ
            if differ:
                i = differ[0]
                holes.append(f"{by_id[name].owner}/{by_id[name].part}: {by_id[name].before} => {by_id[name].after}; input {given}, "
                             f"{'accepted' if i == 0 else 'outcome ' + str(outcomes[i - 1])}: {before[i]} became {after[i]}")
                break
    diffs: Counter[str] = Counter()
    for mutant in rng.sample(mutants, min(len(mutants), 4)):
        other = Interpreter(mutant.items, fuel=20_000)
        differ = any(a != b and None not in (a, b) and "undecided" not in (a, b) for (given, outcomes), before in zip(samples, expected)
                     for a, b in zip(before, verdicts(other, other.fns["f"], given, outcomes)))
        said, wrong = compared(Program(list(items)), mutant, differ)
        diffs[said] += 1
        holes += [f"review diff, {mutant.before} => {mutant.after}: {w}" for w in wrong]
    return {**row, "diffs": diffs, "verdict": "HOLE" if holes else "fine", "holes": holes, "near misses": len(mutants), "same": len(coverage.equivalent),
            "open": len(coverage.undecided), "questions": len(explorer.questions), "compared": sum(map(len, expected)), "refused": refused}


def careless(seeds: range) -> Optional[int]:
    """"Not found quickly" counts as "does not exist", which is the mistake this experiment is there to find."""
    Explorer._impossible = lambda self, variables, *claims: self._attempts(variables, claims, [(0, 1)]) != z3.sat  # type: ignore[method-assign]
    return next((n for n, seed in enumerate(seeds, 1) if judge(seed)["verdict"] == "HOLE"), None)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--nested", action="store_true")
    parser.add_argument("--damage", action="store_true")
    args = parser.parse_args()
    first = args.seed * 1_000_000
    if args.damage:
        n = careless(range(first, first + args.count))
        print(f"noticed after {n} contracts" if n else "NOT NOTICED")
        return 0 if n else 1
    rows = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(partial(judge, pairs=args.nested), range(first, first + args.count)):
            rows.append(row)
            if row["verdict"] == "HOLE":
                print(f"HOLE, seed {row['seed']}: " + "\n    ".join(row["holes"]), flush=True)
    used: list[dict[str, Any]] = [r for r in rows if r["verdict"] != "skipped"]
    print(f"{len(used)} contracts, {sum(r['near misses'] for r in used)} near misses, {sum(r['same'] for r in used)} said to mean the same, "
          f"{sum(r['open'] for r in used)} left open, {sum(r['compared'] for r in used)} situations compared per version, "
          f"{sum(r['refused'] for r in used)} without a meaning and refused by the audit, "
          f"{sum(len(r['holes']) for r in used)} wrong verdicts; review diff: {dict(sum((r['diffs'] for r in used), Counter()))}; skipped {dict(Counter(r['why'] for r in rows if r['verdict'] == 'skipped'))}")
    return 1 if any(r["verdict"] == "HOLE" for r in rows) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

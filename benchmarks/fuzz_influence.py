"""When the review says "this contract ignores the age", or "the age makes a difference", is that so?

The first claim contradicts a person who says that the age matters, the second one a person who says that it does not. Random
contracts have few inputs, so the reference interpreter can take pairs of inputs that differ at one place only and compare
what the contract accepts and permits for both. Many clauses only pass values along or keep them, because that is where the analysis
(src/zeta/influence.py) has to be careful.

    python benchmarks/fuzz_influence.py --count 500 --jobs 6
    python benchmarks/fuzz_influence.py --damage       would this experiment notice mistakes in the analysis?
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import re
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "benchmarks")]

from fuzz_prover import INTS, Skip, Writer, full, parsed  # noqa: E402
from fuzz_same_meaning import guesses, verdicts  # noqa: E402
from zeta import influence, scenes  # noqa: E402
from zeta.ast_nodes import Program  # noqa: E402
from zeta.influence import NOTHING, RESULT, VALID  # noqa: E402
from zeta.interp import Interpreter, conforms, same  # noqa: E402
from zeta.lexer import LexError  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.parser import ParseError  # noqa: E402
from zeta.scenes import Explorer, Fact, get, put, variations  # noqa: E402
from zeta.typecheck import TypeCheckError  # noqa: E402


def contract(seed: int) -> tuple[Program, list[dict[str, Any]]]:
    rng = random.Random(seed)
    writer = Writer(rng, False)
    head, body, result = writer.program()
    inputs = writer.inputs(600)
    before = {n: t for n, t, _ in writer.params}
    after = {**{n: t for n, t, mutable in writer.params if mutable}, "result": result}

    def passes() -> str:
        """A part of the outcome that is kept, copied from somewhere else, or always the same."""
        t = rng.choice([t for t in (*INTS, "bool", "Array<i64>") if writer.places(after, t)])
        place, sources = rng.choice(writer.places(after, t)), writer.places(before, t)
        if sources and rng.random() < 0.8:
            keeps = place in sources and rng.random() < 0.6
            return f"{place} == old({place if keeps else rng.choice(sources)})"
        return f"{place} == {'[]' if t == 'Array<i64>' else rng.choice(('true', 'false')) if t == 'bool' else rng.randint(0, 3)}"

    if rng.random() < 0.5:  # nothing is said about one of the inputs, unless a promise mentions it
        name = rng.choice(writer.params)[0]
        for r in writer.requires:
            head = head.replace(f"        {r};\n", "") if re.search(rf"\b{name}\b", r) else head
        head = head.replace("    requires {\n    }\n", "")
    for _ in range(20):
        clauses = [*(passes() for _ in range(rng.randint(0, 3))), *(writer.promise(result, rng.randint(0, 2)) for _ in range(rng.randint(0, 2)))]
        try:
            return parsed(full(head, clauses or [passes()], body)), inputs
        except (ParseError, TypeCheckError, LexError):
            continue
    raise Skip("not a contract")


def judge(seed: int) -> dict[str, Any]:
    row: dict[str, Any] = {"seed": seed}
    try:
        program, inputs = contract(seed)
    except Skip as skip:
        return {**row, "verdict": "skipped", "why": str(skip)}
    items, rng = contract_items(program), random.Random(seed)
    base, explorer = Interpreter(items, fuel=20_000), Explorer(items)
    if explorer._undefined(explorer.models):
        return {**row, "verdict": "skipped", "why": "no meaning"}
    if len(explorer._leaves(explorer.models["f"])) < 2:
        return {**row, "verdict": "skipped", "why": "one input"}
    fn, numbers = base.fns["f"], sorted({v for given in inputs for v in scenes.numbers(given)} | set(range(-2, 5)))
    types = {**{p.name: p.type_ann for p in fn.params if p.mutable}, "result": fn.return_type}
    wrong, claims, pairs = [], Counter(), 0
    for path in explorer.unasked("f", []):
        groups: dict[str, list[dict[str, Any]]] = {}
        for given in inputs:
            groups.setdefault(json.dumps(put(given, path, None), sort_keys=True), []).append(given)
        couples = [rng.sample(g, 2) for g in rng.sample(list(groups.values()), min(len(groups), 12)) if len(g) > 1]
        valid = outcome = both = None
        for a, b in couples:
            here, there = get(a, path), get(b, path)
            outcomes = [{n: guesses(t, base.structs, numbers, rng) for n, t in types.items()} for _ in range(12)]
            guess = {n: b[n] if n in b else guesses(t, base.structs, numbers, rng) for n, t in types.items()}
            for given in (a, b):  # what the clauses pass along
                for n, m in itertools.product(types, given):
                    if conforms(given[m], types[n], base.structs):
                        outcomes.append(guess := {**guess, n: given[m]})
            good = [o for o, v in zip(outcomes, verdicts(base, fn, a, outcomes)[1:]) if v is True][:2]
            outcomes += [{**o, n: v} for o in good for n in types for v in itertools.islice(variations(o[n]), 8) if conforms(v, types[n], base.structs)]
            # An input that keeps its own value makes no difference: then the outcome of the second one has its value there.
            moved = [put(o, path, there if same(get(o, path), here) else here if same(get(o, path), there) else get(o, path))
                     if path[0] in types else o for o in outcomes]
            one, same_there, moved_there = verdicts(base, fn, a, outcomes), verdicts(base, fn, b, outcomes), verdicts(base, fn, b, moved)
            pairs += 1
            if {one[0], same_there[0]} == {True, False}:
                valid = (a, b)
            elif one[0] is True and same_there[0] is True:
                both = (a, b)
                plain, kept = (next((o for o, x, y in zip(outcomes, one[1:], there[1:]) if {x, y} == {True, False}), None) for there in (same_there, moved_there))
                outcome = (a, b, plain, kept) if plain and kept else outcome
        name, sees = ".".join(path), explorer.influence
        told = {says: sees.agrees("f", path, says) for says in (RESULT, VALID, NOTHING)}
        claims[" or ".join(says + "?" * (v is None) for says, v in told.items() if v is not False) or "no answer"] += 1
        copied = path in sees.mentions("f").copied
        if outcome and told[RESULT] is False:
            wrong.append(f"{name} is said to change nothing: {outcome}")
        if outcome and not copied and True in (told[VALID], told[NOTHING]):
            wrong.append(f"{name} is said to be able to change nothing: {outcome}")
        if valid and not outcome and told[VALID] is False and told[NOTHING] is True:
            wrong.append(f"all values of {name} are said to be valid: {valid}")
        if both and sees.exists("both", "f", path) is False:
            wrong.append(f"{name} is said to have one value only: {both}")
        if explorer.agrees(Fact("matters", "f", {}, sees.expected("f", path), path=path)) is False:
            wrong.append(f"{name}: the contract contradicts its own answer")
        if told[NOTHING] is False and not outcome:  # trying did not find the difference: then Z3 has to show one
            model = explorer.models["f"]
            variables, facts = sees.pairs(model, path, "outcome")
            shown = explorer._find(variables, *facts)
            if not isinstance(shown, list):
                claims["a difference without an example"] += 1
                continue
            given, there, rest = dict(zip(model.inputs, shown)), shown[len(model.inputs)], shown[len(model.inputs) + 1:]
            here, post, second = get(given, path), dict(zip(types_ := model.output_types, rest)), dict(zip(types_, rest[len(types_):]))
            shows = [verdicts(base, fn, given, [post])[-1], verdicts(base, fn, put(given, path, there), [post])[-1]]
            if second:
                own = get(second, path)
                moved_ = put(second, path, there if same(own, here) else here if same(own, there) else own)
                shows += [verdicts(base, fn, given, [second])[-1] != verdicts(base, fn, put(given, path, there), [moved_])[-1]]
            claims["an example from Z3"] += 1
            if shows not in ([True, False], [True, False, True]) and "undecided" not in shows:
                wrong.append(f"{name} is said to change something: {given}, {there}, {post}, {second}: {shows}")
    return {**row, "verdict": "WRONG" if wrong else "fine", "wrong": wrong, "pairs": pairs, "claims": claims}


def _damage(kind: str) -> None:
    if kind == "values after the call are overlooked":
        influence._Reader._overlaps = staticmethod(lambda path, others: False)  # type: ignore[method-assign, assignment]
    elif kind == "not found quickly means none":
        Explorer._never = lambda self, variables, *claims: self._attempts(variables, claims, [(0, 1)]) != influence.z3.sat  # type: ignore[method-assign]
    elif kind == "calls are not followed":
        visit = influence._Reader.visit
        influence._Reader.visit = lambda self, e, env, inside=frozenset(): (  # type: ignore[method-assign]
            None if isinstance(e, influence.CallExpr) and e.callee in self.spec_fns else visit(self, e, env, inside))
    elif kind == "old is overlooked":
        part = influence._Reader.part
        influence._Reader.part = lambda self, e, env: part(self, e.expr if isinstance(e, influence.OldExpr) else e, env)  # type: ignore[method-assign]


DAMAGE = ("values after the call are overlooked", "not found quickly means none", "calls are not followed", "old is overlooked")


def damaged(kind: str, seeds: range) -> Optional[int]:
    """How many contracts does it take to notice this mistake? None if all of them look fine."""
    _damage(kind)
    return next((n for n, seed in enumerate(seeds, 1) if judge(seed)["verdict"] == "WRONG"), None)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", type=int, default=300)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--damage", action="store_true")
    args = parser.parse_args()
    seeds = range(args.seed * 1_000_000, args.seed * 1_000_000 + args.count)
    if args.damage:
        with ProcessPoolExecutor(min(args.jobs, len(DAMAGE)), max_tasks_per_child=1) as pool:
            found = list(pool.map(damaged, DAMAGE, [seeds] * len(DAMAGE)))
        for kind, n in zip(DAMAGE, found):
            print(f"{kind}: " + (f"noticed after {n} contracts" if n else "NOT NOTICED"))
        return 0 if all(found) else 1
    rows = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(judge, seeds):
            rows.append(row)
            if row["verdict"] == "WRONG":
                print(f"WRONG, seed {row['seed']}: " + "\n    ".join(row["wrong"]), flush=True)
    used: list[dict[str, Any]] = [r for r in rows if r["verdict"] != "skipped"]
    print(f"{len(used)} contracts, {sum(r['pairs'] for r in used)} pairs of inputs, {sum(len(r['wrong']) for r in used)} wrong claims; "
          f"accepted answers: {dict(sum((r['claims'] for r in used), Counter()))}; "
          f"skipped {dict(Counter(r['why'] for r in rows if r['verdict'] == 'skipped'))}")
    return 1 if any(r["verdict"] == "WRONG" for r in rows) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

"""When the review says "this contract ignores the age", or "the age makes a difference", is that so?

The first claim contradicts a person who says that the age matters, the second one a person who says that it does not. Random
contracts have few inputs, so the reference interpreter can take pairs of inputs that differ at one place only and compare
what the contract accepts and permits for both. Many clauses only pass values along or keep them, because that is where the analysis
(src/zeta/influence.py) has to be careful.

The same for "this value can be judged without looking at anything else": two acceptable inputs trade one value, and the
interpreter says whether they are still acceptable.

And for "this item can change the answer" (or the state of the order afterwards), asked about functions that do more than one
thing: two acceptable inputs that differ at one place, and an outcome that is right for each. "This never changes" is the
simplest claim of all: an input, and an outcome with another value.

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
from zeta.influence import NOTHING, RESULT, VALID, whole  # noqa: E402
from zeta.interp import EvalError, Interpreter, Undecided, conforms, same  # noqa: E402
from zeta.lexer import LexError  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.parser import ParseError  # noqa: E402
from zeta.scenes import Changes, Compared, Explorer, Fact, Matters, get, put, variations  # noqa: E402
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
    for path in explorer.unasked("f", [], Matters):
        groups: dict[str, list[dict[str, Any]]] = {}
        place = whole(path)
        for given in inputs:  # what is in an array: the same number of items
            groups.setdefault(json.dumps(put(given, place, None if place == path else len(get(given, place))), sort_keys=True), []).append(given)
        couples = [rng.sample(g, 2) for g in rng.sample(list(groups.values()), min(len(groups), 12)) if len(g) > 1]
        valid = outcome = both = None
        for a, b in couples:
            here, there = get(a, place), get(b, place)
            outcomes = [{n: guesses(t, base.structs, numbers, rng) for n, t in types.items()} for _ in range(12)]
            guess = {n: b[n] if n in b else guesses(t, base.structs, numbers, rng) for n, t in types.items()}
            for given in (a, b):  # what the clauses pass along
                for n, m in itertools.product(types, given):
                    if conforms(given[m], types[n], base.structs):
                        outcomes.append(guess := {**guess, n: given[m]})
            good = [o for o, v in zip(outcomes, verdicts(base, fn, a, outcomes)[1:]) if v is True][:2]
            outcomes += [{**o, n: v} for o in good for n in types for v in itertools.islice(variations(o[n]), 8) if conforms(v, types[n], base.structs)]
            # An input that keeps its own value makes no difference: then the outcome of the second one has its value there.
            moved = [put(o, place, there if same(get(o, place), here) else here if same(get(o, place), there) else get(o, place))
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
            here, post, second = get(given, place), dict(zip(types_ := model.output_types, rest)), dict(zip(types_, rest[len(types_):]))
            shows = [verdicts(base, fn, given, [post])[-1], verdicts(base, fn, put(given, place, there), [post])[-1]]
            if second:
                own = get(second, place)
                moved_ = put(second, place, there if same(own, here) else here if same(own, there) else own)
                shows += [verdicts(base, fn, given, [second])[-1] != verdicts(base, fn, put(given, place, there), [moved_])[-1]]
            claims["an example from Z3"] += 1
            if place != path and len(here) != len(there):
                wrong.append(f"{name} is said to change something, but in the example the number of items differs: {given}, {there}")
            if shows not in ([True, False], [True, False, True]) and "undecided" not in shows:
                wrong.append(f"{name} is said to change something: {given}, {there}, {post}, {second}: {shows}")
    return {**row, "verdict": "WRONG" if wrong else "fine", "wrong": wrong, "pairs": pairs, "claims": claims}


def condition(writer: Writer, scope: dict[str, str]) -> str:
    """Something about one to three inputs that is true for some of their values and not for others."""
    rng, compare = writer.rng, ("<", "<=", ">", ">=", "==", "!=")
    places = [(p, t) for t in (*INTS, "bool", "Array<i64>") for p in writer.places(scope, t)]

    def literal(v: int) -> str:
        return str(v) if v >= 0 else f"(-{-v})"

    def about(place: str, t: str) -> str:
        if t == "bool":
            return rng.choice((place, f"!{place}"))
        if t == "Array<i64>":
            most, low = writer.ranges[place]
            return rng.choice((f"len({place}) {rng.choice(compare)} {rng.randint(0, most)}", f"(forall |k: int| 0 <= k && k < len({place}) ==> {place}[k] == {literal(low + rng.randint(0, 1))})",
                               f"(exists |k: int| 0 <= k && k < len({place}) && {place}[k] == {literal(low + rng.randint(0, 1))})"))
        return f"{place} {rng.choice(compare)} {literal(rng.randint(*writer.ranges[place]))}"

    some = rng.sample(places, min(len(places), rng.randint(1, 3)))
    numbers = [(p, t) for p, t in some if t in INTS]
    if len(numbers) > 1 and rng.random() < 0.5:
        (a, _), (b, _) = numbers[:2]
        (low, high), (start, _) = writer.ranges[a], writer.ranges[b]
        return f"({a} as int) - {literal(rng.randint(low, high))} {rng.choice(compare)} ({b} as int) - {literal(start)}"
    text = about(*some[0])
    for place in some[1:]:
        text = f"({text} {rng.choice(('||', '||', '&&', '==>'))} {about(*place)})"
    return text


def judge_validity(seed: int) -> dict[str, Any]:
    """Conditions about several inputs. Which of these inputs have to be compared, and is that so?"""
    row: dict[str, Any] = {"seed": seed}
    rng = random.Random(seed)
    writer = Writer(rng, False)
    head, _, _ = writer.program()
    scope = {n: t for n, t, _ in writer.params}
    more = [condition(writer, scope) for _ in range(rng.randint(1, 2))]
    head = f"{head[:head.index('fn f(')]}fn f({', '.join(f'{n}: {t}' for n, t in scope.items())}) -> bool\n    requires {{ {' '.join(f'{r};' for r in [*writer.requires, *more])} }}\n"
    try:
        items = contract_items(parsed(full(head, ["result"], "    return true;")))
    except (ParseError, TypeCheckError, LexError):
        return {**row, "verdict": "skipped", "why": "not a contract"}
    base, explorer = Interpreter(items, fuel=20_000), Explorer(items)
    if explorer._undefined(explorer.models):
        return {**row, "verdict": "skipped", "why": "no meaning"}
    fn, model, sees = base.fns["f"], explorer.models["f"], explorer.influence

    def accepts(given: dict[str, Any]) -> Optional[bool]:
        try:
            return base.accepts_input(fn, given)
        except (EvalError, Undecided):
            return None

    wrong, claims = [], Counter()
    try:
        fine = [given for given in writer.inputs(600) if accepts(given)]
    except Skip as skip:
        return {**row, "verdict": "skipped", "why": str(skip)}
    for path in explorer.unasked("f", [], Compared):
        couples = itertools.product(fine, fine) if len(fine) <= 30 else ((rng.choice(fine), rng.choice(fine)) for _ in range(900))
        apart = next(((a, b) for a, b in couples if accepts(put(a, path, get(b, path))) is False), None)
        mine, name = sees.compared("f", path), ".".join(path)
        claims["compared?" if mine is None else "compared" if mine else "judged alone"] += 1
        if apart and mine is False:
            wrong.append(f"{name} is said to be judged alone: {apart}")
        if mine and not apart:
            variables, facts = sees.mixtures(model, path)
            shown = explorer._find(variables, *facts)
            if not isinstance(shown, list):
                claims["a mixture without an example"] += 1
                continue
            a, b = (dict(zip(model.inputs, shown[i:])) for i in (0, len(model.inputs)))
            claims["a mixture from Z3"] += 1
            said = [accepts(a), accepts(b), accepts(put(a, path, get(b, path)))]
            if None not in said and said != [True, True, False]:
                wrong.append(f"{name} is said to be compared: {a}, {b}: {said}")
    return {**row, "verdict": "WRONG" if wrong else "fine", "wrong": wrong, "pairs": 0, "claims": claims}


def judge_answers(seed: int) -> dict[str, Any]:
    """A function that changes its data and answers something. Which inputs can change the answer, and is that so?"""
    row: dict[str, Any] = {"seed": seed}
    rng = random.Random(seed)
    writer = Writer(rng, False)
    head, _, _ = writer.program()
    changed = {n: t for n, t, mutable in writer.params if mutable} or dict([rng.choice(writer.params)[:2]])
    before, result = {n: t for n, t, _ in writer.params}, rng.choice(("bool", "bool", "i64"))
    types = (*INTS, "bool", "Array<i64>")

    def known() -> str:
        return re.sub(r"\b(" + "|".join(changed) + r")\b(?!\s*:)", r"old(\1)", condition(writer, before))

    def told() -> str:
        """The answer: something about the inputs, or about what became of them."""
        about = known() if rng.random() < 0.8 else condition(writer, changed)
        return f"result == ({about})" if result == "bool" else f"(result == {rng.randint(0, 1)}) == ({about}); (result == 2) == !({about})"

    def kept() -> str:
        """What happens to the data, perhaps only after one of the answers, or for some inputs."""
        t = rng.choice([t for t in types if writer.places(changed, t)])
        place, source = rng.choice(writer.places(changed, t)), rng.choice([p for p in writer.places(before, t)])
        text = f"{place} == old({place if rng.random() < 0.6 else source})"
        return rng.choice((text, f"({'result' if result == 'bool' else 'result == 2'} ==> {text})", f"(({known()}) ==> {text})"))

    params = ", ".join(f"{'mut ' if n in changed else ''}{n}: {t}" for n, t in before.items())
    clauses = [*told().split("; "), *(kept() for _ in range(rng.randint(0, 2)))]
    head = f"{head[:head.index('fn f(')]}fn f({params}) -> {result}\n    requires {{ {' '.join(f'{r};' for r in writer.requires) or 'true;'} }}\n"
    try:
        items = contract_items(parsed(full(head, clauses, f"    return {'true' if result == 'bool' else '0'};")))
    except (ParseError, TypeCheckError, LexError):
        return {**row, "verdict": "skipped", "why": "not a contract"}
    base, explorer = Interpreter(items, fuel=20_000), Explorer(items)
    if explorer._undefined(explorer.models):
        return {**row, "verdict": "skipped", "why": "no meaning"}
    fn, model, sees = base.fns["f"], explorer.models["f"], explorer.influence
    outputs = {**{p.name: p.type_ann for p in fn.params if p.mutable}, "result": fn.return_type}
    try:
        inputs = writer.inputs(600)
    except Skip as skip:
        return {**row, "verdict": "skipped", "why": str(skip)}
    numbers = sorted({v for given in inputs for v in scenes.numbers(given)} | set(range(-2, 5)))
    wrong, claims, pairs, right = [], Counter(), 0, {}

    def after(given: dict[str, Any]) -> list[dict[str, Any]]:
        """Some of the outcomes that are right. None at all if the input is not acceptable."""
        key = json.dumps(given, sort_keys=True)
        if key not in right:
            data = [{n: given[m] for n, m in zip(changed, some)} for some in itertools.product(given, repeat=len(changed))
                    if all(conforms(given[m], outputs[n], base.structs) for n, m in zip(changed, some))]
            data += [{n: guesses(outputs[n], base.structs, numbers, rng) for n in changed} for _ in range(6)]
            tried = [{**a, "result": r} for a in data[:20] for r in ((True, False) if result == "bool" else (0, 1, 2, 3))]
            valid, *good = verdicts(base, fn, given, tried)
            right[key] = [o for o, v in zip(tried, good) if v is True] if valid is True else []
        return right[key]

    def values(output: tuple[str, ...], *situations: dict[str, Any]) -> set[str]:
        return {json.dumps(get(o, output)) for given in situations for o in after(given)}

    def example(what: str, search: Any, path: Any, shows: Any) -> None:
        """Z3 says that there is such a case. The interpreter has to agree with its example."""
        variables, facts = search
        shown = explorer._find(variables, *facts)
        if not isinstance(shown, list):
            if shown == influence.z3.unsat:
                wrong.append(f"{what}: Z3 proves the opposite")
            claims["a claim without an example"] += 1
            return
        given, rest = dict(zip(model.inputs, shown)), shown[len(model.inputs):]
        other = given
        if path is not None:
            other = put(given, whole(path), rest.pop(0))
        outcomes = [dict(zip(model.output_types, rest[i:])) for i in range(0, len(rest), len(model.output_types))]
        said = [v for given, outcome in zip((given, other), outcomes) for v in verdicts(base, fn, given, [outcome])]
        claims["an example from Z3"] += 1
        if "undecided" not in said and (set(said) != {True} or not shows(given, *outcomes)):
            wrong.append(f"{what}: {given}, {other}, {outcomes}: {said}")

    for path in explorer.unasked("f", [], Changes):
        moves, name = sees.changes_data("f", path), ".".join(path)
        seen = next((given for given in inputs if values(path, given) - {json.dumps(get(given, path))}), None)
        claims["changes?" if moves is None else "changes" if moves else "never changes"] += 1
        if seen and moves is False:
            wrong.append(f"{name} is said to stay as it is: {seen}")
        if moves and not seen:
            example(f"{name} changes", sees.changed(model, path), None, lambda given, post, path=path: not same(get(given, path), get(post, path)))
    parts = [path for path, _ in explorer._output_leaves(model)]
    for output in rng.sample(parts, min(len(parts), 3)):
        part = ".".join(output)
        differs = lambda _, one, two, output=output: not same(get(one, output), get(two, output))  # noqa: E731
        single, several = sees.one_answer("f", output), next((g for g in inputs if len(values(output, g)) > 1), None)
        claims["one value" if single else "several values" if single is False else "one value?"] += 1
        if several and single:
            wrong.append(f"there is said to be one {part} for {several}, but these are right: {values(output, several)}")
        if single is False and not several:
            example(f"several {part}", sees.answers(model, None, model.fn.ensures, output), None, differs)
        for path in explorer.unasked("f", [], Matters) if single else []:
            place, found = whole(path), None
            for given in rng.sample(inputs, min(len(inputs), 60)):
                twin = put(given, place, get(rng.choice(inputs), place))
                if place != path and len(get(twin, place)) != len(get(given, place)) or same(twin, given):
                    continue
                pairs += 1
                if after(given) and after(twin) and len(values(output, given, twin)) > 1:
                    found = given, twin
                    break
            mine, name = sees.decides("f", path, output), f"{'.'.join(path)} for {part}"
            claims["decides?" if mine is None else "decides" if mine else "decides nothing"] += 1
            if found and (mine is False or sees.agrees_about_answer("f", path, False, output) is True or sees.agrees_about_answer("f", path, True, output) is False):
                wrong.append(f"{name} is said to change nothing: {found}")
            if mine and not found:
                example(name, sees.answers(model, path, model.fn.ensures, output), path, differs)
            if mine is not None and explorer.agrees(Fact("decides", "f", {}, mine, path=path, output=output)) is not True:
                wrong.append(f"{name}: the contract contradicts its own answer")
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
    elif kind == "a refused situation counts as one of the two":
        mixtures = influence.Influence.mixtures
        influence.Influence.mixtures = lambda self, model, path: (lambda v, c: (v, [c[0], c[2]]))(*mixtures(self, model, path))  # type: ignore[method-assign]
    elif kind == "parts of a struct are never compared":
        compared = influence.Influence.compared
        influence.Influence.compared = lambda self, f, path: False if len(path) > 1 else compared(self, f, path)  # type: ignore[method-assign]
    elif kind == "more items count as other items":
        pairs = influence.Influence.pairs
        influence.Influence.pairs = lambda self, model, path, what: pairs(self, model, whole(path), what)  # type: ignore[method-assign]
    elif kind == "the data afterwards counts as the answer":
        influence.Influence.decides = lambda self, function, path, output=("result",): self.exists("outcome", function, path)  # type: ignore[method-assign]
    elif kind == "a promise about the data is a promise about the answer":
        influence.Influence.answers = (lambda answers: lambda self, model, path, clauses, output=("result",): answers(self, model, path, clauses[:1], output))(influence.Influence.answers)  # type: ignore[method-assign]


DAMAGE = ("values after the call are overlooked", "not found quickly means none", "calls are not followed", "old is overlooked",
          "more items count as other items",
          "a refused situation counts as one of the two", "parts of a struct are never compared",
          "the data afterwards counts as the answer", "a promise about the data is a promise about the answer")


def damaged(kind: str, seeds: range) -> Optional[int]:
    """How many contracts does it take to notice this mistake? None if all of them look fine."""
    _damage(kind)
    check = judge_answers if DAMAGE.index(kind) > 6 else judge_validity if DAMAGE.index(kind) > 4 else judge
    return next((n for n, seed in enumerate(seeds, 1) if check(seed)["verdict"] == "WRONG"), None)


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
        for row in itertools.chain(pool.map(judge, seeds), pool.map(judge_validity, seeds), pool.map(judge_answers, seeds)):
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

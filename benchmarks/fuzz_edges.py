"""When the review says "the answer is yes from 18 to 64, except for 40", is that so?

Such a claim contradicts a person who says something else (src/zeta/edges.py). Random yes-or-no contracts are asked about
their borderline situations, and the reference interpreter tries the values one by one. The same for answers that are wrong
by one value, and for the promise that the chosen situations show every limit that can be met exactly. "The answer can be yes
for 18 and more, whatever the rest is" needs an example for the values inside, and no example may turn up for the others.
Every third contract answers with 0, 1 or 2 instead of yes or no, and the same is checked for each of these results.

    python benchmarks/fuzz_edges.py --count 500 --jobs 6
    python benchmarks/fuzz_edges.py --damage       would this experiment notice mistakes in the analysis?
"""

from __future__ import annotations

import argparse
import math
import random
import re
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Callable, Iterator, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta.contract_checks import Leaf  # noqa: E402
from zeta.edges import Edges, z3  # noqa: E402
from zeta.interp import Undecided  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.scenes import Answer, Explorer, Fact, Span, facts_of, get, put  # noqa: E402

SMALL = range(-14, 30)
SOURCE = """struct Box {{ limit: i64, count: u32, open: bool, }}
spec fn fits(b: Box, x: int) -> bool {{ {fits} }}
fn f({mut}b: Box, x: i64, code: u32) -> bool
    requires {{ code <= 4; {requires} }}
    ensures {{ {ensures} }};
"""


def _rule(rng: random.Random, names: list[str], depth: int) -> str:
    """A condition with the usual mistakes nearby: exceptions, several limits, sums, a rule for one group only."""
    if depth and rng.random() < 0.6:
        parts = [_rule(rng, names, depth - 1) for _ in range(2)]
        return f"({parts[0]} {rng.choice(('&&', '&&', '||'))} {parts[1]})"
    if rng.random() < 0.12:
        return rng.choice(("b.open", "!b.open", "fits(b, x)"))
    left, number = rng.choice(names), rng.randint(-3, 14)
    if rng.random() < 0.1:
        return f"{left} % {rng.randint(2, 9)} != {rng.randint(0, 1)}"
    right = rng.choice(names) if rng.random() < 0.25 else str(number)
    return f"{left}{rng.choice(('', '', ' + 2', ' * 3'))} {rng.choice(('<=', '<', '>=', '>', '==', '!=', '!='))} {right}"


def contract(seed: int) -> str:
    rng = random.Random(seed)
    names, mutable = ["b.limit", "b.count", "x", "code"], rng.random() < 0.4
    old = [f"old({n})" if mutable and n.startswith("b.") else n for n in names]
    rule = _rule(rng, old, rng.randint(1, 3)).replace("fits(b,", "fits(old(b)," if mutable else "fits(b,")
    rule = rule.replace("b.open", "old(b.open)") if mutable else rule
    says = f"result == ({rule})" if rng.random() < 0.85 else f"result ==> ({rule})"  # the second kind leaves some answers open
    keeps = rng.choice(("b == old(b)", "!result ==> b == old(b); result ==> b.limit == old(b.limit) - 1", "b.count == old(b.count)")) if mutable else ""
    requires = [_rule(rng, names, 0).replace("fits(b, x)", "x <= 20") for _ in range(rng.randint(0, 2))]
    return SOURCE.format(fits=rng.choice(("x <= b.limit", "x + b.count <= 12", "b.open || x > 3")), mut="mut " if mutable else "",
                         requires=" ".join(f"{r};" for r in requires), ensures=f"{says}; {keeps + ';' if keeps else ''}")


def with_codes(seed: int) -> str:
    """0 for some, 2 for others and 1 for the rest, written in one of three ways."""
    rng = random.Random(seed)
    names = ["b.limit", "b.count", "x", "code"]
    first, second = (_rule(rng, names, rng.randint(0, 2)) for _ in range(2))
    says = rng.choice((f"result <= 2; (result == 0) == ({first}); (result == 2) == (!({first}) && ({second}))",
                       f"result == (if {first} {{ 0 }} else {{ if {second} {{ 2 }} else {{ 1 }} }})",
                       f"({first}) ==> result == 0; !({first}) && ({second}) ==> result == 2; !({first}) && !({second}) ==> result == 1"))
    requires = [_rule(rng, names, 0).replace("fits(b, x)", "x <= 20") for _ in range(rng.randint(0, 2))]
    source = SOURCE.replace("-> bool\n", "-> u32\n").format(fits=rng.choice(("x <= b.limit", "x + b.count <= 12", "b.open || x > 3")), mut="",
                                                             requires=" ".join(f"{r};" for r in requires), ensures=f"{says};")
    return f"// {first} // {second}\n{source}"


def limits_in(source: str, aim: Optional[int] = None) -> list[Callable[[dict[str, Any]], bool]]:
    """The comparisons of the rule, read from its text without the help of zeta: "it is met or missed by nothing, and the answer
    would be no without it"."""
    found, step = [], {"<=": 1, "<": -1, ">=": -1, ">": 1}
    rule, decided = source.split("ensures")[1].split(";")[0].replace("old(", "("), "result == " in source
    if aim is not None:
        first, second = source.split("\n")[0].split(" // ")[0].removeprefix("// "), source.split("\n")[0].split(" // ")[1]
        rule = f"{{ result == ({ {0: f'({first})', 1: f'!({first}) && !({second})', 2: f'!({first}) && ({second})'}[aim] })"
    fits = source.split("-> bool {")[1].split("}")[0]

    def python(text: str) -> str:
        text = re.sub(r"((?:\(b\.\w+\)|[a-z][\w.]*)(?: [+*] \d+)?) % (\d+)", r"math.fmod(\1, \2)", text)
        return re.sub(r"!(?!=)", " not ", text.replace("&&", " and ").replace("||", " or "))
    for match in re.finditer(r"((?:\(b\.\w+\)|[a-z][\w.]*)(?: [+*] \d+)?) (<=|<|>=|>) ((?:\(b\.\w+\)|-?[\w.]+))", rule):
        left, op, right = match.groups()
        parts = [f"{rule[:match.start()]}!({match.group()}){rule[match.end():]}"] if aim is None else [rule.replace(match.group(), f"!({match.group()})")]
        without = python(parts[0].split("result ==", 1)[-1]) if decided else "False"

        def value(text: str, inputs: dict[str, Any]) -> Any:
            names = {**inputs, "b": SimpleNamespace(**inputs["b"]), "math": math}
            names["fits"] = lambda b, x: eval(python(fits), {"__builtins__": {}}, {"b": b, "x": x})
            return eval(text.strip(), {"__builtins__": {}}, names)  # text of this file only
        found.append(lambda inputs, l=left, r=right, d=step[op], w=without: value(l, inputs) - value(r, inputs) in (0, d) and not value(w, inputs))
    return found


def others(answer: Answer, of: Optional[list[int]], rng: random.Random) -> Iterator[Answer]:
    """Answers that differ at one value or a few."""
    if of is not None:
        yield replace(answer, values=answer.values ^ {rng.choice(of)})
    elif answer.allowed and not answer.other:
        for end in ("low", "high"):
            if getattr(answer, end) is not None:
                yield replace(answer, **{end: getattr(answer, end) + rng.choice((-1, 1))})
                yield replace(answer, **{end: None})
        yield replace(answer, gaps=answer.gaps ^ {rng.choice(sorted(answer.gaps) or [_middle(answer)])})
        yield Answer(False)


def _middle(answer: Answer) -> int:
    low, high = answer.low if answer.low is not None else -5, answer.high if answer.high is not None else 25
    return (low + high) // 2


def judge(seed: int) -> dict[str, Any]:
    codes, rng = seed % 3 == 2, random.Random(seed)
    source = with_codes(seed) if codes else contract(seed)
    items = contract_items(parse_source(source))
    explorer = Explorer(items)
    interp, edges, wrong, claims = explorer.contract.interp, explorer.edges, [], Counter()
    fn = interp.fns["f"]

    def truth(inputs: dict[str, Any], aim: Optional[int]) -> tuple[bool, bool]:
        """(can the answer be yes, or `aim`; can it be anything else)"""
        if not interp.accepts_input(fn, inputs):
            return False, True
        after = [{}] if not fn.params[0].mutable else [{"b": {**inputs["b"], "limit": inputs["b"]["limit"] - d}} for d in (0, 1) if inputs["b"]["limit"] - d >= -2**63]
        results = [r for r in ((False, True) if aim is None else range(4)) if any(interp.accepts_outcome(fn, inputs, {**a, "result": r}) for a in after)]
        wanted = True if aim is None else aim
        return wanted in results, any(r != wanted for r in results)

    def random_inputs() -> dict[str, Any]:
        return {"b": {"limit": rng.choice(SMALL), "count": rng.randint(0, 20), "open": rng.random() < 0.5}, "x": rng.choice(SMALL), "code": rng.randint(0, 4)}

    model = explorer.models["f"]

    def possible(path: tuple[str, ...], v: int, aim: Optional[int]) -> Optional[bool]:
        """Is there any situation with this value in which the answer is yes? None if none turned up."""
        value = bool(v) if path[-1] == "open" else v
        for _ in range(60):
            if truth(put(random_inputs(), path, value), aim)[0]:
                return True
        post = model.outcome("example")
        shown = explorer._find([*model.typed(model.inputs), *model.typed(post)], model.requires, model.ensures(post), post["result"] if aim is None else post["result"] == aim,
                               model.get(model.inputs, Leaf(path[0], path[1:], edges._type(model, path))) == value)
        if isinstance(shown, list):
            inputs = dict(zip(model.inputs, shown))
            if not truth(inputs, aim)[0]:
                wrong.append(f"Z3 shows a yes (or {aim}) that is none: {inputs}")
            return True
        return None

    def compare_loose(question: Span, answer: Optional[Answer]) -> None:
        if answer is None or answer.other:
            claims["no simple answer to what is possible at all"] += 1
            return
        values = question.values or [v for v in {*range(-4, 20, 3), *(e + d for e in (answer.low, answer.high, *answer.gaps) if e is not None for d in (-1, 0, 1))}
                                     if v >= 0 or question.path[-1] not in ("count", "code")]
        line = {v: possible(question.path, v, question.aim) is True for v in values}
        claims["possible at all"] += 1
        for said in (answer, *others(answer, question.values, rng)):
            differs = [v for v in line if Edges.claims(said, v, question.values) != line[v]]
            told = explorer.agrees(facts_of(question, said)[0])
            claims["answers judged"] += 1
            if told is None or told is True and differs or said is answer and told is not True:
                wrong.append(f"{'.'.join(question.path)} at all: {said} is said to be {told}, it differs at {differs[:5]}")

    def compare(question: Span, answer: Optional[Answer]) -> None:
        line = {v: truth(put(question.inputs, question.path, bool(v) if question.path[-1] == "open" else v), question.aim) for v in (question.values or SMALL) if v >= 0 or question.path[-1] not in ("count", "code")}
        where = f"{'.'.join(question.path)} in {question.inputs} for {'yes' if question.aim is None else question.aim}"
        if answer is None:
            claims["both answers are permitted"] += 1
            return
        if answer.other:
            claims["more than a range"] += 1
            wide = [truth(put(question.inputs, question.path, v), question.aim)[0] for v in range(0 if min(line) == 0 else -100, 100)]
            if wide.count(False) < 5:
                wrong.append(f"{where}: said to be complicated, but it is {line}")
            return
        claims["values" if question.values else "never" if not answer.allowed else "a range with exceptions" if answer.gaps else "a range"] += 1
        claims["values tried"] += len(line)
        for v, (yes, no) in line.items():
            if yes == no or yes != Edges.claims(answer, v, question.values):
                wrong.append(f"{where}: {answer} is wrong for {v}")
                break
        for said in (answer, *others(answer, question.values, rng)):
            differs = [v for v in line if Edges.claims(said, v, question.values) != line[v][0]]
            told = explorer.agrees(facts_of(question, said)[0])
            claims["answers judged"] += 1
            if told is None or told is True and differs or said is answer and told is not True:
                wrong.append(f"{where}: {said} is said to be {told}, it differs at {differs[:5]}")

    try:
        aims = edges.aims("f")
        if codes:
            seen = {r for _ in range(150) for r in range(4) if truth(random_inputs(), r)[0]}
            known = edges.results("f")
            claims["results that are codes"] += len(known)
            if not seen <= set(known) or known and len(aims) != len(known) - 1 or not all(edges.corners("f", r) for r in known):
                wrong.append(f"the results {sorted(seen)} turned up, but {known} are said to be possible, and {aims} are asked about")
        for question, answer in edges.missing("f", []):
            if isinstance(question, Span) and not question.inputs:
                compare_loose(question, answer)
            elif isinstance(question, Span):
                compare(question, answer)
            elif explorer.agrees(facts_of(question, answer)[-1]) is not True:
                wrong.append(f"the contract does not agree with its own answer in {question.inputs}")
        for aim in aims:
            corners = edges.corners("f", aim)
            for path in (("b", "limit"), ("b", "count"), ("x",), ("b", "open")):
                values = [0, 1] if path[-1] == "open" else None
                compare_loose(Span("f", {}, path, values, aim), edges.line("f", {}, path, values, aim=aim))
            limits = limits_in(source, aim)
            shown = {i for i, met in enumerate(limits) for c in corners if met(c)}
            claims["limits shown"] += len(shown)
            for corner in corners:
                if not truth(corner, aim)[0]:
                    wrong.append(f"the answer is not yes, or {aim}, in {corner}")
            for _ in range(150):
                inputs = random_inputs()
                if truth(inputs, aim)[0] and (not corners or not {i for i, met in enumerate(limits) if met(inputs)} <= shown):
                    wrong.append(f"no question shows the limit that {inputs} meets, for {aim}")
                    break
            for path in (("b", "limit"), ("b", "count"), ("x",), ("b", "open")):
                inputs, values = random_inputs(), [0, 1] if path[-1] == "open" else None
                compare(Span("f", inputs, path, values, aim), edges.line("f", inputs, path, values, aim=aim))
    except Undecided as exc:
        claims[f"undecided: {exc}"] += 1
    return {"seed": seed, "wrong": wrong, "claims": claims, "source": source}


def _damage(kind: str) -> None:
    if kind == "exceptions are overlooked":
        Edges._first = staticmethod(lambda no, x, inside, gaps, start: None if inside or gaps else first(no, x, inside, gaps, start))  # type: ignore[method-assign]
    elif kind == "one limit is overlooked":
        limits = Edges.limits
        Edges.limits = lambda self, function, aim=None: [z3.BoolVal(False), *limits(self, function, aim)[1:]]  # type: ignore[method-assign]
    elif kind == "both answers count as yes":
        on_line = Edges._on_line

        def careless(self: Edges, *args: Any, **more: Any) -> Any:
            x, yes, no = on_line(self, *args, **more)
            return x, yes, lambda *where: no(*where) and not yes(*where)
        Edges._on_line = careless  # type: ignore[method-assign]
    elif kind == "what is possible is not looked at closely":
        together = Edges._together
        Edges._together = lambda self, function, path, ends, aim=None: [replace(p, gaps=frozenset()) for p in together(self, function, path, ends, aim) or []]  # type: ignore[method-assign]
    elif kind == "exceptions that people name are believed":
        agrees = Edges.agrees
        Edges.agrees = lambda self, fact, model=None: agrees(self, fact, model) or bool(fact.says.gaps)  # type: ignore[method-assign]


first = Edges._first
DAMAGE = ("exceptions are overlooked", "one limit is overlooked", "both answers count as yes", "what is possible is not looked at closely",
          "exceptions that people name are believed")


def damaged(kind: str, seeds: range) -> Optional[int]:
    """How many contracts does it take to notice this mistake? None if all of them look fine."""
    _damage(kind)
    return next((n for n, seed in enumerate(seeds, 1) if judge(seed)["wrong"]), None)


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
            if row["wrong"]:
                print(f"WRONG, seed {row['seed']}: " + "\n    ".join(row["wrong"]), flush=True)
    print(f"{len(rows)} contracts, {sum(len(r['wrong']) for r in rows)} wrong claims; {dict(sum((r['claims'] for r in rows), Counter()))}")
    return 1 if any(r["wrong"] for r in rows) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

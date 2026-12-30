"""Is the prover right? Random programs whose true answer is known, because all of their inputs can be tried.

Both solvers get their questions from the same symbolic executor. If that asks the wrong question, they agree on a wrong
answer. Here the reference interpreter, which shares no code with it, runs a small random program on every input its
contract accepts. That gives the truth, and `zeta verify` has to say the same:

    PASS although some input breaks a rule    unsound. There must be none
    FAIL although every input is fine         a false alarm, unless the solver honestly said `unknown`

Programs with loops only count in the first direction: without good invariants no prover can say PASS.

    python benchmarks/fuzz_prover.py --count 2000 --jobs 6
    python benchmarks/fuzz_prover.py --damage            would this experiment notice a broken prover?

The programs that hold are also good material for the code generators:

    python benchmarks/fuzz_prover.py --code 200 --folder .venv/fuzz    Python, Rust and proved-rust against the interpreter
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any, Iterator, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta import verifier  # noqa: E402
from zeta.codegen import PythonCodegen, RustCodegen  # noqa: E402
from zeta.ast_nodes import INT_BOUNDS, FnDecl, Program  # noqa: E402
from zeta.interp import Fault, Interpreter, Undecided, Undefined  # noqa: E402
from zeta.lexer import LexError  # noqa: E402
from zeta.parser import ParseError, parse_source  # noqa: E402
from zeta.plugins import Budget  # noqa: E402
from zeta.proved_rust import ProvedRustCodegen, fitting, proved_name  # noqa: E402
from zeta.translation_check import compare, prepare  # noqa: E402
from zeta.typecheck import TypeCheckError, typecheck_program  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402

INTS = ("int", "i64", "i32", "u32", "u64")
STRUCTS = {"P": (("n", "i64"), ("f", "bool")), "Q": (("p", "P"), ("xs", "Array<i64>"), ("c", "u32"))}
HEADER = """struct P { n: i64, f: bool }
struct Q { p: P, xs: Array<i64>, c: u32 }
spec fn twice(v: int) -> int { v + v }
spec fn size(v: int) -> int { if v < 0 { 0 - v } else { v } }
"""


class Skip(Exception):
    """This program is of no use: it has no meaning, too many inputs, or takes too long."""


# ---------------------------------------------------------------------------
# Programs
# ---------------------------------------------------------------------------


class Writer:
    """Writes one random function `f`, and helpers with an exact contract."""

    def __init__(self, rng: random.Random, loops: bool) -> None:
        self.rng, self.loops, self.names = rng, loops, itertools.count()
        self.params: list[tuple[str, str, bool]] = []
        self.requires: list[str] = []
        self.ranges: dict[str, tuple[int, int]] = {}

    def pick(self, *options: Any) -> Any:
        return self.rng.choice(options)

    def window(self, t: str) -> tuple[int, int]:
        """A few values, now and then at the end of the type."""
        lo, hi = INT_BOUNDS.get(t, (-10**6, 10**6))
        width = self.pick(1, 2, 3, 4)
        start = self.pick(-2, -1, 0, 0, 1, lo, hi - width) if self.rng.random() < 0.8 else self.pick(5, 100)
        start = max(lo, min(start, hi - width))
        return start, start + width

    def limits(self, path: str, t: str, depth: int = 0) -> Iterator[str]:
        """Clauses that leave only a few values, so that all of them can be tried."""
        if t in INTS:
            lo, hi = self.ranges[path] = self.window(t)
            yield f"{path} >= {lo}"
            yield f"{path} <= {hi}"
        elif t == "Array<i64>":
            most, lo = self.pick(1, 2, 2), self.pick(-1, 0, 2**63 - 2)
            self.ranges[path] = (most, lo)
            yield f"len({path}) <= {most}"
            yield f"(forall |k: int| 0 <= k && k < len({path}) ==> {path}[k] >= {lo} && {path}[k] <= {lo + 1})"
        elif t in STRUCTS:
            for name, inner in STRUCTS[t]:
                yield from self.limits(f"{path}.{name}", inner, depth + 1)

    def edge(self, t: str = "int") -> str:
        """A number at the end of the range of some input: this is where a mistake in the prover would hide."""
        lo, hi = INT_BOUNDS.get(t, (-2**70, 2**70))
        ends = [v for path, (a, b) in self.ranges.items() for v in ((a, b) if b > a else ()) if lo <= v <= hi] or [1]
        v = self.pick(*ends)
        return str(v) if v >= 0 else f"(-{-v})"

    # -- expressions of running code -------------------------------------

    def places(self, scope: dict[str, str], t: str) -> list[str]:
        found = []

        def visit(path: str, pt: str) -> None:
            if pt == t:
                found.append(path)
            for name, inner in STRUCTS.get(pt, ()):
                visit(f"{path}.{name}", inner)

        for name, pt in scope.items():
            visit(name, pt)
        return found

    def index(self, scope: dict[str, str], array: str, d: int) -> str:
        return self.pick("0", "0", "1", f"len({array}) - 1", self.code("int", scope, d - 1))

    def code(self, t: str, scope: dict[str, str], d: int) -> str:
        r, sub = self.rng, lambda t2=t: self.code(t2, scope, d - 1)
        spots = self.places(scope, t)
        if t == "bool":
            if d <= 0:
                return self.pick("true", "false", *spots, *spots)
            kind = self.pick("compare", "compare", "compare", "logic", "not", "spot", "if")
            if kind == "compare":
                it = self.pick(*INTS)
                left = self.pick(*(self.places(scope, it) or [self.code(it, scope, 1)]))
                return f"{left} {self.pick('<', '<=', '>', '>=', '==', '!=')} {self.code(it, scope, d - 1)}"
            if kind == "logic":
                return f"({sub()} {self.pick('&&', '||')} {sub()})"
            if kind == "not":
                return f"!({sub()})"
            if kind == "if":
                return f"(if {sub('bool')} {{ {sub()} }} else {{ {sub()} }})"
            return self.pick("true", *spots, *spots)
        if t in INTS:
            literal = self.edge(t) if r.random() < 0.3 else str(r.randint(0, 3))
            if d <= 0:
                return self.pick(literal, *spots, *spots, *spots)
            kind = self.pick("math", "math", "math", "spot", "cast", "if", "minus", "index", "len", "help")
            if kind == "math":
                return f"({sub()} {self.pick('+', '+', '-', '-', '*', '/', '%', '%')} {sub()})"
            if kind == "cast":
                return f"({self.code(self.pick(*INTS), scope, d - 1)} as {t})"
            if kind == "if":
                return f"(if {sub('bool')} {{ {sub()} }} else {{ {sub()} }})"
            if kind == "minus" and not t.startswith("u"):
                return f"(-{sub()})"
            arrays = self.places(scope, "Array<i64>")
            if kind == "index" and t == "i64" and arrays:
                array = self.pick(*arrays)
                return f"{array}[{self.index(scope, array, d)}]"
            if kind == "len" and t == "int" and arrays:
                return f"len({self.pick(*arrays)})"
            if kind == "help" and t == "i64":
                return f"mix({sub()}, {sub('bool')})"
            return self.pick(literal, *spots, *spots)
        if t == "Array<i64>":
            return self.pick(*spots, *spots, f"[{', '.join(self.code('i64', scope, d - 1) for _ in range(r.randint(1, 2)))}]")
        if d > 0 and (not spots or r.random() < 0.5):
            return f"{t} {{ " + ", ".join(f"{n}: {self.code(it, scope, d - 1)}" for n, it in STRUCTS[t]) + " }"
        return self.pick(*spots) if spots else self.code(t, scope, 1)

    # -- statements ------------------------------------------------------

    def block(self, scope: dict[str, str], writable: list[str], result: str, count: int, depth: int, pad: str) -> list[str]:
        scope, writable, lines = dict(scope), list(writable), []
        for _ in range(count):
            kind = self.pick("let", "assign", "assign", "assign", "if", "if", "call", "assert", "loop" if self.loops else "assign", "return" if depth else "assign")
            if kind == "let":
                name, t = f"v{next(self.names)}", self.pick("i64", "int", "bool", "i32", "P", "Array<i64>")
                mutable = self.rng.random() < 0.7
                lines.append(f"{pad}let {'mut ' if mutable else ''}{name}: {t} = {self.code(t, scope, 2)};")
                scope[name] = t
                writable += [name] if mutable else []
            elif kind == "assign" and writable:
                spots = [(p, t) for t in (*INTS, "bool", "Array<i64>", "P") for p in self.places({n: scope[n] for n in writable}, t)]
                place, t = self.pick(*spots)
                if t == "Array<i64>" and self.rng.random() < 0.7:
                    place, t = f"{place}[{self.index(scope, place, 1)}]", "i64"
                lines.append(f"{pad}{place} = {self.code(t, scope, 2)};")
            elif kind == "call":
                numbers = self.places({n: scope[n] for n in writable}, "i64")
                plain = [n for n in numbers if "." not in n]
                if plain:
                    name = f"v{next(self.names)}"
                    lines.append(f"{pad}let {name}: bool = step({self.pick(*plain)}, {self.code('i64', {k: v for k, v in scope.items()}, 1)});")
                    scope[name] = "bool"
            elif kind == "assert":
                lines.append(f"{pad}assert({self.code('bool', scope, 1)});")
            elif kind == "if" and depth < 2:
                lines.append(f"{pad}if {self.code('bool', scope, 2)} {{")
                lines += self.block(scope, writable, result, self.rng.randint(1, 2), depth + 1, pad + "    ")
                if self.rng.random() < 0.6:
                    lines.append(f"{pad}}} else {{")
                    lines += self.block(scope, writable, result, self.rng.randint(1, 2), depth + 1, pad + "    ")
                lines.append(f"{pad}}}")
            elif kind == "loop" and depth < 2:
                i, n = f"v{next(self.names)}", self.pick("2", "3", *[f"len({a})" for a in self.places(scope, "Array<i64>")])
                lines += [f"{pad}let mut {i}: int = 0;", f"{pad}while {i} < {n}", f"{pad}    invariant {{ 0 <= {i}; {self.pick(f'{i} <= {n}', f'{i} <= {n}', f'{i} < {n}', f'{i} <= 1', self.code('bool', {**scope, i: 'int'}, 1))}; }}",
                          f"{pad}    decreases {{ {n} - {i} }}", f"{pad}{{"]
                lines += self.block({**scope, i: "int"}, writable, result, self.rng.randint(1, 2), 2, pad + "    ")
                lines += [f"{pad}    {i} = {i} + 1;", f"{pad}}}"]
            elif kind == "return":
                lines.append(f"{pad}return {self.code(result, scope, 2)};")
                break
        return lines

    # -- contracts -------------------------------------------------------

    def terms(self, result: str) -> tuple[list[str], list[str], list[str]]:
        """(numbers, conditions, arrays) that an ensures clause can talk about."""
        scope = {**{n: t for n, t, _ in self.params}, "result": result}
        numbers = [p for t in INTS for p in self.places(scope, t)]
        flags, arrays = self.places(scope, "bool"), self.places(scope, "Array<i64>")
        before = {n: t for n, t, mutable in self.params if mutable}
        old = lambda paths: [f"old({p})" for p in paths]  # noqa: E731
        numbers += old(p for t in INTS for p in self.places(before, t))
        return numbers, flags + old(self.places(before, "bool")), arrays + old(self.places(before, "Array<i64>"))

    def promise(self, result: str, d: int = 2) -> str:
        numbers, flags, arrays = self.terms(result)

        def number(depth: int) -> str:
            kind = self.pick("term", "term", "term", "literal", "math", "len", "twice", "size", "div")
            if kind == "len" and arrays:
                return f"len({self.pick(*arrays)})"
            if depth > 0 and kind == "math":
                return f"({number(depth - 1)} {self.pick('+', '-', '*')} {number(depth - 1)})"
            if depth > 0 and kind == "div":
                return f"({number(depth - 1)} {self.pick('/', '%')} {self.pick('2', '3', '(-2)')})"
            if depth > 0 and kind in ("twice", "size"):
                return f"{kind}({number(depth - 1)})"
            return self.pick(*numbers) if numbers and kind != "literal" else self.pick(self.edge(), str(self.rng.randint(-2, 3)))

        kind = self.pick("compare", "compare", "compare", "flag", "implies", "either", "forall", "exists", "same")
        if kind == "flag" and flags:
            return self.pick("", "!") + self.pick(*flags)
        if d > 0 and kind in ("implies", "either"):
            return f"({self.promise(result, d - 1)} {'==>' if kind == 'implies' else self.pick('||', '&&')} {self.promise(result, d - 1)})"
        if kind in ("forall", "exists") and arrays:
            a = self.pick(*arrays)
            inside = f"{a}[k] {self.pick('<=', '>=', '==', '!=')} {self.pick(number(0), number(1), 'k')}"
            return f"(forall |k: int| 0 <= k && k < len({a}) ==> {inside})" if kind == "forall" else f"(exists |k: int| 0 <= k && k < len({a}) && {inside})"
        if kind == "same" and len(arrays) > 1:
            return f"{self.pick(*arrays)} == {self.pick(*arrays)}"
        return f"{number(1)} {self.pick('<', '<=', '>', '>=', '==', '==', '==', '!=')} {number(1)}"

    def program(self) -> tuple[str, str, str]:
        """(everything before the ensures clauses, the body, the result type)"""
        for i in range(self.rng.randint(1, 3)):
            self.params.append((f"x{i}", self.pick("int", "i64", "i32", "u32", "bool", "Array<i64>", "P", "Q", "i64"), self.rng.random() < 0.4))
        for name, t, _ in self.params:
            self.requires += self.limits(name, t)
        result = self.pick("int", "i64", "bool", "i32", "P", "Array<i64>")
        scope = {n: t for n, t, _ in self.params}
        lines = self.block(scope, [n for n, _, mutable in self.params if mutable], result, self.rng.randint(1, 4), 0, "    ")
        lines.append(f"    return {self.code(result, scope, 2)};")
        body = "\n".join(lines)
        helpers = ""
        if "mix(" in body:
            e = Writer(self.rng, False).code("i64", {"a": "i64", "b": "bool"}, 2).replace("mix(", "(").replace(", b)", ")")
            helpers += f"fn mix(a: i64, b: bool) -> i64\n    requires {{ a >= -3; a <= 100; }}\n    ensures {{ result == {e}; }}\n{{\n    return {e};\n}}\n"
        if "step(" in body:
            helpers += ("fn step(mut a: i64, b: i64) -> bool\n    requires { a >= -2; a <= 100; b >= -3; b <= 1000; }\n"
                        "    ensures { a == old(a) + b; result == (old(a) < b); }\n{\n    let r: bool = a < b;\n    a = a + b;\n    return r;\n}\n")
        head = HEADER + helpers + f"fn f({', '.join(('mut ' if m else '') + f'{n}: {t}' for n, t, m in self.params)}) -> {result}\n"
        if self.requires:
            head += "    requires {\n" + "".join(f"        {r};\n" for r in self.requires) + "    }\n"
        return head, body, result

    def inputs(self, most: int) -> list[dict[str, Any]]:
        def values(path: str, t: str) -> list[Any]:
            if t == "bool":
                return [False, True]
            if t in INTS:
                lo, hi = self.ranges[path]
                return list(range(lo, hi + 1))
            if t == "Array<i64>":
                longest, lo = self.ranges[path]
                return [list(a) for n in range(longest + 1) for a in itertools.product((lo, lo + 1), repeat=n)]
            fields = [(n, values(f"{path}.{n}", it)) for n, it in STRUCTS[t]]
            return [dict(zip((n for n, _ in fields), combination)) for combination in itertools.product(*(v for _, v in fields))]

        columns, size = [values(n, t) for n, t, _ in self.params], 1
        for c in columns:
            size *= len(c)
        if size > most:
            raise Skip("inputs")
        return [dict(zip((n for n, _, _ in self.params), row)) for row in itertools.product(*columns)]


# ---------------------------------------------------------------------------
# The truth
# ---------------------------------------------------------------------------


def parsed(text: str) -> Program:
    program = parse_source(text)
    typecheck_program(program)
    return program


def full(head: str, clauses: list[str], body: str) -> str:
    return head + "    ensures {\n" + "".join(f"        {c};\n" for c in clauses) + "    }\n{\n" + body + "\n}\n"


def example(seed: int, loops: bool) -> tuple[str, list[dict[str, Any]], bool]:
    """(program, all inputs, whether it keeps every rule for all of them)"""
    rng = random.Random(seed)
    writer = Writer(rng, loops)
    head, body, result = writer.program()
    try:
        bare = Interpreter(parsed(full(head, ["true"], body)).items, fuel=20_000)
    except (ParseError, TypeCheckError, LexError) as exc:
        raise Skip("not a program") from exc
    inputs, runs = writer.inputs(1500), []
    faults = 0
    for given in inputs:
        try:
            outcome = bare.call("f", given)
            runs.append((given, {**given, **outcome.mut, "result": outcome.result}))
        except Fault as fault:
            if fault.rule == "UNIMPLEMENTED_FUNCTION":
                raise Skip("no body") from fault
            faults += 1
        except (Undecided, Undefined) as exc:
            raise Skip("undecided") from exc
    if faults and rng.random() < (0.0 if faults * 4 < len(inputs) else 0.5 if faults < len(inputs) else 0.95):
        raise Skip("already wrong")  # keep some of these, but not so many. Rare faults are the interesting ones
    true, false = [], []
    for _ in range(30):
        clause = writer.promise(result)
        try:
            fn = next(it for it in parsed(full(head, [clause], body)).items if isinstance(it, FnDecl) and it.name == "f")
            wrong = sum(not bare.value(fn.ensures[0], after, given) for given, after in runs)
        except (ParseError, TypeCheckError, LexError, Undefined, Undecided):
            continue
        (true.append(clause) if not wrong else false.append((wrong, clause)))
    chosen = true[:3]
    if faults and rng.random() < 0.8:
        chosen, false = ["twice(1) == 2"], []  # the fault is the only reason to refuse this program, so nothing else can hide it
    if false and (not chosen or rng.random() < 0.5):
        rare = min(false) if rng.random() < 0.7 else rng.choice(false)
        chosen.insert(rng.randint(0, len(chosen)), rare[1])
        faults += rare[0]
    if not chosen:
        raise Skip("nothing to promise")
    return full(head, chosen, body), inputs, faults == 0


def breaks(checker: Interpreter, helper: str) -> bool:
    """Is there an input for which this helper breaks a rule?"""
    for a, b in itertools.product(range(-3, 101), (False, True) if helper == "mix" else range(-3, 4)):
        try:
            checker.call(helper, {"a": a, "b": b})
        except Fault as fault:
            if fault.rule != "call_precondition":
                return True
    return False


def judge(seed: int, loops: bool, timeout_ms: int = 5000) -> dict[str, Any]:
    row: dict[str, Any] = {"seed": seed, "loops": loops}
    try:
        text, inputs, holds = example(seed, loops)
    except Skip as skip:
        return {**row, "verdict": "skipped", "why": str(skip)}
    program = parsed(text)
    checker = Interpreter(program.items, fuel=50_000)
    fault = None
    for given in inputs:  # once more with the finished contract, and every rule tested on the way
        try:
            checker.call("f", given)
        except Fault as found:
            fault = (given, f"{found.rule}, line {found.line}: {found}")
            break
    assert (fault is None) == holds, text
    began = time.perf_counter()
    report = verify_program(program, timeout_ms=timeout_ms)
    refused = [r for r in report.functions if r.name != "f" and not r.passed]
    if refused:  # `f` may still be fine, so this program says nothing about it. But is the helper really wrong?
        if all(breaks(checker, r.name) or any(f.rule.endswith("_unknown") for f in r.failures) for r in refused):
            return {**row, "verdict": "skipped", "why": "a helper is wrong"}
        return {**row, "verdict": "false alarm", "inputs": 0, "holds": True, "text": text, "rules": sorted({f.rule for r in refused for f in r.failures})}
    rules = sorted({f.rule for r in report.functions for f in r.failures} | {str(e.get("rule")) for e in report.errors})
    row.update(inputs=len(inputs), holds=holds, passed=report.passed, rules=rules, seconds=round(time.perf_counter() - began, 2))
    if report.passed == holds:
        verdict = "agree"
    elif report.passed:
        verdict = "UNSOUND"
        row["fault"] = fault
    elif any(r.endswith("_unknown") for r in rules):
        verdict = "unknown"
    else:
        verdict = "needs invariants" if loops and "while" in text else "false alarm"
    if verdict not in ("agree", "unknown", "needs invariants"):
        row["text"] = text
        row["failures"] = [f.to_dict() for r in report.functions for f in r.failures]
    return {**row, "verdict": verdict}


def translate(seed: int, loops: bool, folder: Path) -> dict[str, Any]:
    """Generate code for a program that verifies and run all three versions next to the interpreter."""
    row: dict[str, Any] = {"seed": seed, "loops": loops}
    try:
        text, _, holds = example(seed, loops)
    except Skip:
        return {**row, "verdict": "skipped"}
    program = parsed(text)
    if not holds or not verify_program(program).passed:
        return {**row, "verdict": "skipped"}
    names = {it.name: proved_name(it.name) for it in program.items if isinstance(it, FnDecl)}
    fits = fitting(program, Budget(60_000))[0]
    fast = ProvedRustCodegen(program, fits).generate()
    problems = []
    with tempfile.TemporaryDirectory(dir=folder, ignore_cleanup_errors=True) as td:
        for target, code in (("python", PythonCodegen(program, "0" * 64, "x").generate()), ("rust", RustCodegen(program, "0" * 64, "x").generate() + "\n" + fast)):
            trial = prepare(program, target, {}, None, Budget(60_000), names if target == "rust" else None)
            problems += [f"{target}: {f.rule}: {f.message}"[:600] for f in [*trial.findings, *compare(trial, code, 120_000, Path(td))] if f.severity == "ERROR"]
    row["unchecked"] = fast.count("unchecked_")
    return {**row, "verdict": "DIFFERENT" if problems else "agree", "problems": problems, **({"text": text} if problems else {})}


# ---------------------------------------------------------------------------
# Would it notice?
# ---------------------------------------------------------------------------


def _swap(name: str, new: Any, owner: Any = verifier) -> None:
    setattr(owner, name, new)


def _no_obligations(rule: str) -> Any:
    real = verifier.Verifier._add_obligation

    def add(self: Any, *args: Any, **kwargs: Any) -> None:
        if (kwargs.get("rule") or args[0]) != rule:
            real(self, *args, **kwargs)
    return add


def _old_is_now() -> None:
    real = verifier.eval_spec_expr
    _swap("eval_spec_expr", lambda expr, env, old, *rest: real(expr, env, env, *rest))


def _narrow() -> None:
    real = verifier.Z3TypeRegistry.type_bounds

    def bounds(self: Any, val: Any, t: Any, **options: Any) -> list[Any]:
        found = real(self, val, t, **options)
        if getattr(t, "name", "") in INT_BOUNDS:
            found.append(val < INT_BOUNDS[t.name][1])
        return found
    _swap("type_bounds", bounds, verifier.Z3TypeRegistry)


# what is broken: (how, whether only loops can show it)
DAMAGE: dict[str, tuple[Any, bool]] = {
    "division rounds down": (lambda: _swap("z3_trunc_div", lambda a, b, signed: a / b), False),
    "remainders are never negative": (lambda: _swap("z3_trunc_rem", lambda a, b, signed: a % b), False),
    "overflow is not checked": (lambda: _swap("_add_obligation", _no_obligations("int_overflow"), verifier.Verifier), False),
    "array bounds are not checked": (lambda: _swap("_add_obligation", _no_obligations("array_bounds"), verifier.Verifier), False),
    "callers do not keep requires": (lambda: _swap("_add_obligation", _no_obligations("call_precondition"), verifier.Verifier), False),
    "old(x) is x": (_old_is_now, False),
    "the largest number of a type is forgotten": (_narrow, False),
    "loops change nothing": (lambda: _swap("_havoc_state", lambda self, base, changed, suffix: base.clone(), verifier.Verifier), True),
    "invariants need not be preserved": (lambda: _swap("_add_obligation", _no_obligations("loop_invariant_preserve"), verifier.Verifier), True),
}


def damaged(name: str, seeds: range) -> Optional[int]:
    """The number of programs until the first wrong verdict."""
    DAMAGE[name][0]()
    for n, seed in enumerate(seeds, 1):
        if judge(seed, DAMAGE[name][1])["verdict"] == "UNSOUND":
            return n
    return None


# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", type=int, default=1000, help="programs without loops, and half as many with loops")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--damage", action="store_true", help="break the prover on purpose instead")
    parser.add_argument("--code", type=int, default=0, metavar="N", help="test the code generators with N programs that verify")
    parser.add_argument("--folder", type=Path, default=None, help="where to put native test programs")
    parser.add_argument("--show", type=int, default=None, help="print the program with this seed (negative: with loops)")
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    if args.show is not None:
        print(example(abs(args.show), args.show < 0)[0])
        return 0
    if args.damage:
        names = list(DAMAGE)
        with ProcessPoolExecutor(args.jobs, max_tasks_per_child=1) as pool:
            work = [(n, pool.submit(damaged, n, range(args.seed, args.seed + args.count))) for n in names]
            missed = 0
            for name, future in work:
                n = future.result()
                missed += n is None
                print(f"{'noticed after ' + str(n) + ' programs' if n else 'NOT NOTICED'}: {name}", flush=True)
        return 1 if missed else 0
    first = args.seed * 1_000_000
    if args.code:
        if args.folder:
            args.folder.mkdir(parents=True, exist_ok=True)
        done: Counter[str] = Counter()
        unchecked = 0
        with ProcessPoolExecutor(args.jobs) as pool:
            for start in itertools.count(first, 4 * args.jobs):
                for row in pool.map(translate, *zip(*[(s, s % 3 == 0, args.folder) for s in range(start, start + 4 * args.jobs)])):
                    done[row["verdict"]] += 1
                    unchecked += row.get("unchecked", 0)
                    if row["verdict"] == "DIFFERENT":
                        print(f"DIFFERENT, seed {-row['seed'] if row['loops'] else row['seed']}: {row['problems']}\n{row['text']}", flush=True)
                if done["agree"] + done["DIFFERENT"] >= args.code:
                    break
        print(f"{done['agree'] + done['DIFFERENT']} programs, each as Python, Rust and Rust without checks ({unchecked} operations): {done['DIFFERENT']} different")
        return 1 if done["DIFFERENT"] else 0
    work = [(first + i, False) for i in range(args.count)] + [(first + args.count + i, True) for i in range(args.count // 2)]
    rows = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(judge, *zip(*work), chunksize=4):
            rows.append(row)
            if args.out:
                with args.out.open("a", encoding="utf-8") as f:
                    f.write(json.dumps(row) + "\n")
            if row["verdict"] in ("UNSOUND", "false alarm"):
                print(f"{row['verdict']}, seed {-row['seed'] if row['loops'] else row['seed']}: {row['rules']} {row.get('fault', '')}\n{row['text']}", flush=True)
    print("| programs | used | true: PASS | true: FAIL | agree | unknown | needs invariants | false alarm | UNSOUND | inputs tried |\n|---|---|---|---|---|---|---|---|---|---|")
    for title, loops in (("without loops", False), ("with loops", True)):
        some = [r for r in rows if r["loops"] == loops and r["verdict"] != "skipped"]
        count = Counter(r["verdict"] for r in some)
        print(f"| {title} | {len(some)} | {sum(r['holds'] for r in some)} | {sum(not r['holds'] for r in some)} | "
              + " | ".join(str(count[v]) for v in ("agree", "unknown", "needs invariants", "false alarm", "UNSOUND")) + f" | {sum(r['inputs'] for r in some)} |")
    print("skipped:", dict(Counter(r["why"] for r in rows if r["verdict"] == "skipped")), " rules:", dict(Counter(x for r in rows if r["verdict"] == "agree" for x in r["rules"])))
    return 1 if any(r["verdict"] == "UNSOUND" for r in rows) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

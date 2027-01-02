"""Inputs worth trying: they satisfy the requires clauses and reach as many branches of the implementation as possible.

Three sources feed each other:
  - for every path to a proof obligation, Z3 is asked for an input that takes it,
  - known inputs are changed a little: a number next to a limit, one element more, two equal values,
  - inputs that reach a new branch in the reference interpreter are changed first.

Same program, same inputs: the random choices are seeded with the program itself.
"""

from __future__ import annotations

import copy
import hashlib
import itertools
import json
import random
from dataclasses import dataclass, field
from typing import Any, Callable, Iterator, Optional

import z3

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayType,
    AssertStmt,
    FnDecl,
    IfExpr,
    IfStmt,
    IntLit,
    MapType,
    PrimitiveType,
    Program,
    StructType,
    TypeNode,
    WhileStmt,
    is_bool_type,
    types_equal,
)
from zeta.contract_checks import ValueMismatch, from_model
from zeta.interp import CallOutcome, Env, EvalError, Fault, Interpreter, Undecided, conforms
from zeta.plugins import Budget
from zeta.smt2 import NotPrintable, script
from zeta.verifier import ProofObligation, Verifier

MAX_LENGTH = 8
MAX_WISHES = 60

Sized = tuple[z3.ArithRef, Callable[[int], list[z3.ExprRef]]]


@dataclass
class Sample:
    inputs: Env
    outcome: CallOutcome
    wide: bool  # some `int` on the way did not fit into 64 bits


@dataclass
class Samples:
    accepted: list[Sample] = field(default_factory=list)
    refused: list[Env] = field(default_factory=list)  # well-typed inputs that break a requires clause
    faults: list[tuple[Env, Fault]] = field(default_factory=list)  # the reference run broke a rule that was proved
    undecided: int = 0
    branches: set[tuple[int, int, bool]] = field(default_factory=set)


class _Paths(Verifier):
    """Collects the assumptions under which each obligation is reached, in terms of the values at the entry."""

    def __init__(self, program: Program) -> None:
        super().__init__(program)
        self.paths: dict[str, list[list[z3.BoolRef]]] = {}
        self.entry: dict[str, dict[str, z3.ExprRef]] = {}

    def _is_unsatisfiable(self, conds: list[z3.BoolRef], about_types: list[z3.BoolRef]) -> bool:
        return False

    def _solve_obligation(self, ob: ProofObligation) -> None:
        self.entry[ob.fn_name] = dict(self._old_env)
        found = self.paths.setdefault(ob.fn_name, [])
        if not found or [a.get_id() for a in found[-1]] != [a.get_id() for a in ob.assumptions]:
            found.append(ob.assumptions)


def _literals(node: Any) -> Iterator[int]:
    if isinstance(node, IntLit):
        yield node.value
    if isinstance(node, (list, tuple)):
        for item in node:
            yield from _literals(item)
    elif hasattr(node, "__dict__") and not isinstance(node, TypeNode):
        for name, value in vars(node).items():
            if name != "inferred_type":
                yield from _literals(value)


class Sampler:
    def __init__(self, program: Program) -> None:
        self.program, self.reference = program, Interpreter(program.items, fuel=300_000)
        self.structs = self.reference.structs
        self.enums = self.reference.enums
        self.rng = random.Random(hashlib.sha256(repr(program.items).encode()).digest())
        literals = set(_literals(program.items))
        self.numbers = sorted({0, 1, -1, 2, 3, 10} | {v + d for v in literals for d in (-1, 0, 1)} | {-v for v in literals})
        self.verifier = _Paths(program)
        self.verifier.verify()

    # ------------------------------------------------------------------
    # Values
    # ------------------------------------------------------------------

    def value(self, t: TypeNode, near: tuple[int, ...] = ()) -> Any:
        rng = self.rng
        if isinstance(t, StructType):
            if t.name in self.enums:
                return f"{t.name}::{rng.choice(self.enums[t.name].variants)}"
            return {f.name: self.value(f.type_ann, near) for f in self.structs[t.name].fields}
        if isinstance(t, ArrayType):
            return [self.value(t.elem, near) for _ in range(rng.choice((0, 1, 2, 3, MAX_LENGTH)))]
        if isinstance(t, MapType):
            return {self.value(t.key, near): self.value(t.val, near) for _ in range(rng.choice((0, 1, 2, 3, MAX_LENGTH)))}
        if is_bool_type(t):
            return rng.random() < 0.5
        assert isinstance(t, PrimitiveType)
        lo, hi = INT_BOUNDS.get(t.name, (-(2**63), 2**63 - 1))
        pick = rng.random()
        if near and pick < 0.45:
            value = rng.choice(near) + rng.choice((-1, 0, 0, 1))
        elif pick < 0.8:
            value = rng.choice(self.numbers)
        elif pick < 0.88:
            value = rng.choice((lo, hi, lo + 1, hi - 1))
        else:
            value = rng.randint(-20, 200) if pick < 0.95 else rng.randint(lo, hi)
        return min(hi, max(lo, value))

    def changed(self, value: Any, t: TypeNode, near: tuple[int, ...]) -> Any:
        """A copy with one thing different."""
        rng = self.rng
        if isinstance(t, StructType):
            if t.name in self.enums:
                return f"{t.name}::{rng.choice(self.enums[t.name].variants)}"
            if value:
                f = rng.choice(self.structs[t.name].fields)
                return {**value, f.name: self.changed(value[f.name], f.type_ann, near)}
            return value
        if isinstance(t, ArrayType):
            items = list(value)
            what = rng.random()
            if items and what < 0.6:
                i = rng.randrange(len(items))
                items[i] = copy.deepcopy(rng.choice(items)) if what < 0.15 else self.changed(items[i], t.elem, near)
            elif items and what < 0.75:
                del items[rng.randrange(len(items))]
            elif len(items) < 3 * MAX_LENGTH:
                items.insert(rng.randint(0, len(items)), self.value(t.elem, near))
            return items
        if isinstance(t, MapType):
            entries = dict(value)
            what = rng.random()
            if entries and what < 0.5:
                key = rng.choice(list(entries))
                entries[key] = copy.deepcopy(rng.choice(list(entries.values()))) if what < 0.1 else self.changed(entries[key], t.val, near)
            elif entries and what < 0.7:
                del entries[rng.choice(list(entries))]
            elif len(entries) < 3 * MAX_LENGTH:
                entries[self.value(t.key, near)] = self.value(t.val, near)
            return entries
        return not value if isinstance(value, bool) else self.value(t, near)

    # ------------------------------------------------------------------
    # Inputs of one function
    # ------------------------------------------------------------------

    def _from_solver(self, fn: FnDecl, budget: Budget) -> Iterator[Env]:
        """One input for every way through the function, then some that a random change would not find.

        With one element a lot of mistakes are invisible: `i + 1` and `i` are the same place in a ring of size 1. Changing
        one thing at a time does not get away from there if several numbers have to fit together. The same is true if all
        elements are equal, or if a search never finds anything."""
        entry, reg = self.verifier.entry.get(fn.name), self.verifier.reg
        if entry is None or reg is None:
            return
        arrays, numbers = self._parts([(entry[p.name], p.type_ann) for p in fn.params])
        sizes = [size for size, _ in arrays]

        def solve(path: list[z3.BoolRef], *wish: z3.BoolRef) -> Optional[Env]:
            """Which of the possible values Z3 picks depends on every name and on everything that was written down in the same
            context before. So the conditions are printed with plain names and read again in a context of their own."""
            fresh = z3.Context()
            try:
                named, conditions = [entry[p.name] == entry[p.name] for p in fn.params], [*path, *wish]
                asserted = z3.parse_smt2_string(script([*named, *conditions]), ctx=fresh)
            except NotPrintable:
                return None
            solver = z3.SimpleSolver(ctx=fresh)
            solver.set("timeout", 5000)
            solver.set("rlimit", 200_000)  # about 200 ms, but the same inputs on every computer
            solver.add(asserted)
            if solver.check() != z3.sat:
                return None
            try:
                return {p.name: from_model(reg, solver.model(), same.arg(0), p.type_ann) for p, same in zip(fn.params, asserted)}
            except ValueMismatch:
                return None

        short, start = [size <= MAX_LENGTH for size in sizes], None
        for path in self.verifier.paths[fn.name]:
            if budget.left_ms() <= 0:
                return
            inputs = solve(path, *short) or solve(path)
            if inputs is not None:
                yield inputs
                if (start is None or len(path) < len(start)) and self._accepts(fn, inputs):
                    start = path  # here every requires clause is known, and hardly anything else
        if start is None or not sizes:
            return
        small = [[a == m, b == n] for a, b in itertools.combinations([*sizes, *numbers], 2) for m in range(4) for n in range(4)]
        listed = [wish for array in arrays for wish in self._lists(array, numbers)]
        self.rng.shuffle(small)
        self.rng.shuffle(listed)
        wishes = [wish for pair in itertools.zip_longest(small, listed) for wish in pair if wish is not None]
        found = 0
        for wish in wishes[:4 * MAX_WISHES]:
            if budget.left_ms() <= 0 or found == MAX_WISHES:
                return
            if (inputs := solve(start, *short, *wish)) is not None:
                found += 1
                yield inputs

    def _accepts(self, fn: FnDecl, inputs: Env) -> bool:
        try:
            return self.reference.accepts_input(fn, inputs)
        except EvalError:
            return False

    def _parts(self, pending: list[tuple[z3.ExprRef, TypeNode]]) -> tuple[list[Sized], list[z3.ExprRef]]:
        """The arrays in these values, each with its size and its numbers at some position, and the numbers outside of arrays."""
        reg = self.verifier.reg
        assert reg is not None
        arrays: list[Sized] = []
        numbers: list[z3.ExprRef] = []
        while pending:
            term, t = pending.pop()
            if isinstance(t, ArrayType):
                info = reg.array_sort_info(t)
                arrays.append((info.len_acc(term), lambda i, data=info.data_acc(term), of=t.elem: self._parts([(z3.Select(data, i), of)])[1]))
            elif isinstance(t, StructType):
                if t.name not in self.enums:
                    accessors = reg.struct_sort_info(t.name).accessors
                    pending += [(accessors[f.name](term), f.type_ann) for f in self.structs[t.name].fields]
            elif not isinstance(t, MapType) and z3.is_int(term):
                numbers.append(term)
        return arrays, numbers

    @staticmethod
    def _lists(array: Sized, numbers: list[z3.ExprRef]) -> Iterator[list[z3.BoolRef]]:
        """Neighbours differ. In most of these wishes one of the numbers in the input is also an element."""
        size, at = array
        if at(0):
            for n in range(2, 6):
                differ = [z3.Or(*[a != b for a, b in zip(at(i), at(i + 1))]) for i in range(n - 1)]
                yield [size == n, *differ]
                yield from ([size == n, *differ, number == part] for i in range(n) for part in at(i) for number in numbers)

    def samples(self, fn: FnDecl, count: int, budget: Budget, known: Optional[list[Env]] = None,
                *, representable: Optional[Callable[[Env], bool]] = None) -> Samples:
        result, reference = Samples(), self.reference
        types = {p.name: p.type_ann for p in fn.params}
        seen: set[str] = set()
        pool: dict[tuple[int, ...], list[Env]] = {}  # by the sizes of the arrays, so that no size crowds out the others
        news: list[Env] = []  # did something for the first time
        habits: set[tuple[tuple[int, int, bool], int]] = set()  # branches with 1, 2, 3 or more passes in one run

        def attempt(inputs: Env) -> None:
            key = json.dumps(inputs, sort_keys=True)
            if key in seen or not all(conforms(inputs[name], t, self.structs, self.enums) for name, t in types.items()):
                return
            seen.add(key)
            runnable = representable is None or representable(inputs)
            try:
                if not reference.accepts_input(fn, inputs):
                    if runnable and len(result.refused) < count:
                        result.refused.append(inputs)
                    return
            except EvalError:
                return
            reference.branches, reference.wide = {}, False
            try:
                outcome = reference.call(fn.name, inputs)
            except Fault as fault:
                result.faults.append((inputs, fault))
                return
            except Undecided:
                result.undecided += 1
                return
            # Keep source faults above even when the target cannot run the input.
            if not runnable:
                return
            result.accepted.append(Sample(inputs, outcome, reference.wide))
            pool.setdefault(tuple(_sizes(inputs)), []).append(inputs)
            result.branches |= reference.branches.keys()
            behaviour = {(place, min(times, 4)) for place, times in reference.branches.items()}
            if not behaviour <= habits:
                habits.update(behaviour)
                news.append(inputs)

        for inputs in [*(known or []), *self._from_solver(fn, budget.share(2))]:
            attempt(inputs)
        idle = 0
        while budget.left_ms() > 0 and len(result.accepted) < count and len(result.faults) < 3 and idle < 40 * count:
            idle += 1
            before = len(result.accepted)
            if not pool or self.rng.random() < 0.1:
                inputs = {name: self.value(t) for name, t in types.items()}
            else:
                inputs = copy.deepcopy(self.rng.choice(news if news and self.rng.random() < 0.4 else pool[self.rng.choice(list(pool))]))
                near = tuple(_literal_values(inputs))
                for _ in range(self.rng.choice((1, 1, 2, 3)) if types else 0):
                    name = self.rng.choice(list(types))
                    twins = [other for other, t in types.items() if other != name and types_equal(t, types[name])]
                    if twins and self.rng.random() < 0.15:
                        inputs[name] = copy.deepcopy(inputs[self.rng.choice(twins)])
                    else:
                        inputs[name] = self.changed(inputs[name], types[name], near)
            attempt(inputs)
            idle = 0 if len(result.accepted) > before else idle
        return result


def _literal_values(value: Any) -> Iterator[int]:
    if isinstance(value, dict):
        for key, item in value.items():
            yield from _literal_values(key)  # a number if this is a map
            yield from _literal_values(item)
    elif isinstance(value, list):
        yield len(value)
        for item in value:
            yield from _literal_values(item)
    elif isinstance(value, int) and not isinstance(value, bool):
        yield value


def _sizes(value: Any) -> Iterator[int]:
    if isinstance(value, dict):
        for v in value.values():
            yield from _sizes(v)
    elif isinstance(value, list):
        yield min(len(value), MAX_LENGTH)


def branches_of(fn: FnDecl) -> set[tuple[int, int, bool]]:
    """Both ways out of every if, while and if-expression, in the form the interpreter reports them."""
    found: set[tuple[int, int, bool]] = set()
    pending: list[Any] = list(fn.body or [])
    while pending:
        node = pending.pop()
        if isinstance(node, (AssertStmt, TypeNode)):
            continue
        if isinstance(node, (IfStmt, WhileStmt, IfExpr)):
            found |= {(node.span.line, node.span.col, way) for way in (True, False)}
        if isinstance(node, (list, tuple)):
            pending += node
        elif hasattr(node, "__dict__"):
            pending += [v for k, v in vars(node).items() if k not in ("span", "inferred_type", "invariants", "decreases")]
    return found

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
import json
import random
from dataclasses import dataclass, field
from typing import Any, Iterator, Optional

import z3

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayType,
    AssertStmt,
    FnDecl,
    IfExpr,
    IfStmt,
    IntLit,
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
from zeta.verifier import ProofObligation, Verifier

MAX_LENGTH = 8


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

    def _is_unsatisfiable(self, conds: list[z3.BoolRef]) -> bool:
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
            return {f.name: self.value(f.type_ann, near) for f in self.structs[t.name].fields}
        if isinstance(t, ArrayType):
            return [self.value(t.elem, near) for _ in range(rng.choice((0, 1, 2, 3, MAX_LENGTH)))]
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
        if isinstance(t, StructType) and value:
            f = rng.choice(self.structs[t.name].fields)
            return {**value, f.name: self.changed(value[f.name], f.type_ann, near)}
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
        return not value if isinstance(value, bool) else self.value(t, near)

    # ------------------------------------------------------------------
    # Inputs of one function
    # ------------------------------------------------------------------

    def _from_solver(self, fn: FnDecl, budget: Budget) -> Iterator[Env]:
        entry, reg = self.verifier.entry.get(fn.name), self.verifier.reg
        if entry is None or reg is None:
            return
        lengths = [reg.array_sort_info(t).len_acc(term) <= MAX_LENGTH for term, t in self._arrays(fn, entry)]
        for path in self.verifier.paths[fn.name]:
            if budget.left_ms() <= 0:
                return
            solver = z3.Solver()
            solver.set("timeout", 200)
            solver.add(*path)
            solver.push()
            solver.add(*lengths)
            if solver.check() != z3.sat:
                solver.pop()
                if solver.check() != z3.sat:
                    continue
            try:
                yield {p.name: from_model(reg, solver.model(), entry[p.name], p.type_ann) for p in fn.params}
            except ValueMismatch:
                continue

    def _arrays(self, fn: FnDecl, entry: dict[str, z3.ExprRef]) -> Iterator[tuple[z3.ExprRef, ArrayType]]:
        assert self.verifier.reg is not None
        pending: list[tuple[z3.ExprRef, TypeNode]] = [(entry[p.name], p.type_ann) for p in fn.params]
        while pending:
            term, t = pending.pop()
            if isinstance(t, ArrayType):
                yield term, t
            elif isinstance(t, StructType):
                info = self.verifier.reg.struct_sort_info(t.name)
                pending += [(info.accessors[f.name](term), f.type_ann) for f in info.decl.fields]

    def samples(self, fn: FnDecl, count: int, budget: Budget, known: Optional[list[Env]] = None) -> Samples:
        result, reference = Samples(), self.reference
        types = {p.name: p.type_ann for p in fn.params}
        seen: set[str] = set()
        pool: list[Env] = []
        news: list[Env] = []  # did something for the first time
        habits: set[tuple[tuple[int, int, bool], int]] = set()  # branches with 1, 2, 3 or more passes in one run

        def attempt(inputs: Env) -> None:
            key = json.dumps(inputs, sort_keys=True)
            if key in seen or not all(conforms(inputs[name], t, self.structs) for name, t in types.items()):
                return
            seen.add(key)
            try:
                if not reference.accepts_input(fn, inputs):
                    if len(result.refused) < count:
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
            result.accepted.append(Sample(inputs, outcome, reference.wide))
            pool.append(inputs)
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
                inputs = copy.deepcopy(self.rng.choice(news if news and self.rng.random() < 0.6 else pool))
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
        for item in value.values():
            yield from _literal_values(item)
    elif isinstance(value, list):
        yield len(value)
        for item in value:
            yield from _literal_values(item)
    elif not isinstance(value, bool):
        yield value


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

"""Proofs about "for all" and "there is" without waiting for the solver to guess the right value, and limits for the solver.

Two contracts often say the same thing in two ways: "if the marker is somewhere, the result is not -1", and "if the result
is -1, the marker is nowhere". To see that, the value that breaks one clause has to be put into the other one. Z3 finds
such values by search, which takes a moment or a minute, depending on luck.

ground() does the obvious ones first. Every "there is a k" gets a name, and every "for all k" is replaced by what it says
about these names and about the numbers that the claims mention. That is weaker than the claims, so if it cannot hold, the
claims cannot hold either. If it can hold, that means nothing.
"""

from __future__ import annotations

import itertools
from typing import Iterable, Optional

import z3

MAX_TERMS = 8
MAX_INSTANCES = 64  # of one quantifier
MAX_DEPTH = 2  # of quantifiers inside each other

_QUANTIFIED = z3.Probe("has-quantifiers")

# Limits count what Z3 does, not how long it takes: the same review has to end the same way on a slow or busy computer.
# A millisecond stands for the work an ordinary one does in that time. The clock only stops what goes wrong completely.
_WORK_PER_MS, _PATIENCE = 1000, 10


def limit_work(solver: z3.Solver, ms: int) -> None:
    solver.set("timeout", ms * _PATIENCE)
    solver.set("rlimit", ms * _WORK_PER_MS)


def _parts(formulas: Iterable[z3.ExprRef]) -> Iterable[z3.ExprRef]:
    """Every different sub-term once, without looking into quantifiers."""
    seen, todo = set(), list(formulas)
    while todo:
        e = todo.pop()
        if e.get_id() not in seen:
            seen.add(e.get_id())
            yield e
            if z3.is_app(e):
                todo += e.children()


def ground(claims: Iterable[z3.BoolRef]) -> Optional[list[z3.BoolRef]]:
    """Consequences of the claims without quantifiers, or None if there are no quantifiers in them anyway."""
    goal = z3.Goal()
    goal.add(*claims)
    if not _QUANTIFIED(goal):
        return None
    # Afterwards every "for all" is something that has to hold, and every "there is" has become a new constant.
    (same,) = z3.Tactic("snf")(goal)  # one goal; more of them would mean "one of these", and the first says nothing then
    return instances(list(same))


def instances(formulas: list[z3.ExprRef]) -> list[z3.ExprRef]:
    """The formulas with every "for all" replaced by what it says about a few numbers."""
    numbers = [e for e in _parts(formulas) if z3.is_int(e) and z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED]
    terms = [*sorted(numbers, key=lambda e: ("!" not in e.decl().name(), e.decl().name()))[:MAX_TERMS - 1], z3.IntVal(0)]
    # Z3 gives the number of an expression that is gone to the next one. So each expression is kept next to its result.
    done: dict[tuple[int, int], tuple[z3.ExprRef, z3.ExprRef]] = {}
    looked: dict[int, tuple[z3.ExprRef, bool]] = {}

    def quantified(e: z3.ExprRef) -> bool:
        if e.get_id() not in looked:
            looked[e.get_id()] = e, any(z3.is_quantifier(p) for p in _parts([e]))
        return looked[e.get_id()][1]

    def without(e: z3.ExprRef, depth: int) -> z3.ExprRef:
        key = (e.get_id(), depth)
        if key not in done:
            done[key] = e, _without(e, depth)
        return done[key][1]

    def _without(e: z3.ExprRef, depth: int) -> z3.ExprRef:
        if z3.is_quantifier(e):
            sorts = [e.var_sort(i) for i in range(e.num_vars())]
            if not e.is_forall() or depth == MAX_DEPTH or any(s != z3.IntSort() for s in sorts):
                return z3.BoolVal(True)
            values = itertools.islice(itertools.product(terms, repeat=len(sorts)), MAX_INSTANCES)
            inner = quantified(e.body())  # the same for every instance, and looking at all of them takes most of the time
            return z3.And(*[without(z3.substitute_vars(e.body(), *v), depth + 1) if inner else z3.substitute_vars(e.body(), *v) for v in values])
        if z3.is_and(e) or z3.is_or(e):
            parts = [without(c, depth) for c in e.children()]
            return z3.And(*parts) if z3.is_and(e) else z3.Or(*parts)
        return e if not quantified(e) else z3.BoolVal(True)

    return [without(f, 0) for f in formulas]

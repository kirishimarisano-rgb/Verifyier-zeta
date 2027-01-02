"""`zeta suggest`: loop invariants and termination measures for a program that does not verify yet.

Writing the contract is a matter of knowing what one wants. Writing loop invariants is not: it is a craft, and the most
common reason why a correct program is rejected. This module guesses them.

  1. Guess: comparisons between the variables of the loop, weakened loop conditions, clauses of the contract with the
     loop counter in place of a bound, "nothing has changed here yet", and equations such as `left + 2 * half == n` that
     hold in all observed runs (found by linear algebra, like Karr's and Daikon's).
  2. Try: run the program on many inputs and drop every guess that is false at some loop head.
  3. Prove: assume all remaining guesses, drop those that Z3 cannot prove to be preserved, repeat until none is dropped
     (the Houdini algorithm of Flanagan and Leino).
  4. Shorten: leave out every guess that the proof does not need.

A guess cannot do harm. It goes into the program text, and `zeta verify` has to prove it like a handwritten one. The
contract is never touched, because a contract that is adapted to the program proves nothing.
"""

from __future__ import annotations

import copy
import functools
import itertools
import math
import time
from dataclasses import dataclass, field, fields, is_dataclass, replace
from fractions import Fraction
from typing import Any, Iterable, Iterator, Optional

from zeta.ast_nodes import (
    ArrayType,
    BinOp,
    CallExpr,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDecl,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    OldExpr,
    PrimitiveType,
    Program,
    QuantifierExpr,
    Span,
    Stmt,
    StructDecl,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    is_int_type,
    types_equal,
)
from zeta.interp import EvalError, Fault, Undecided
from zeta.lexer import LexError, _normalize, tokenize
from zeta.mutate import leaves, replace_at, walk
from zeta.parser import ParseError, Parser, parse_source
from zeta.plugins import Budget
from zeta.pretty import format_expr
from zeta.review import contract_sha256
from zeta.sampling import Sampler
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import ProofObligation, VerificationFailure, Verifier, verify_program

_LOOP_RULES = ("loop_invariant_entry", "loop_invariant_preserve", "loop_decreases_nonneg", "loop_decreases_strict", "loop_decreases_missing")
_INT = PrimitiveType("int", Span(0, 0))


@dataclass
class LoopHints:
    function: str
    line: int
    invariants: list[str] = field(default_factory=list)  # new ones only
    decreases: Optional[str] = None  # only if the loop has none


@dataclass
class Suggestions:
    program: Program
    loops: list[LoopHints] = field(default_factory=list)
    guesses: int = 0
    verified: bool = False
    failures: list[VerificationFailure] = field(default_factory=list)  # what is still not proved
    bugs: list[tuple[str, dict[str, Any], Fault]] = field(default_factory=list)  # function, input, what went wrong: no invariant can help


# ---------------------------------------------------------------------------
# Guessing
# ---------------------------------------------------------------------------


@dataclass
class _Loop:
    fn: FnDecl
    stmt: WhileStmt
    scope: dict[str, TypeNode]
    guesses: list[Expr] = field(default_factory=list)
    measures: list[Expr] = field(default_factory=list)
    terms: list[Expr] = field(default_factory=list)


def _loops(fn: FnDecl) -> Iterator[_Loop]:
    def visit(stmts: list[Stmt], scope: dict[str, TypeNode]) -> Iterator[_Loop]:
        scope = dict(scope)
        for s in stmts:
            if isinstance(s, LetStmt):
                t = s.type_ann or s.inferred_type or getattr(s.value, "inferred_type", None)
                if t is not None:
                    scope[s.name] = t
            elif isinstance(s, IfStmt):
                yield from visit(s.then_block, scope)
                yield from visit(s.else_block or [], scope)
            elif isinstance(s, WhileStmt):
                yield _Loop(fn, s, dict(scope))
                yield from visit(s.body, scope)

    yield from visit(fn.body or [], {p.name: p.type_ann for p in fn.params})


def _bin(op: str, a: Expr, b: Expr) -> Expr:
    return BinOp(op, a, b, a.span)


def _changed(program: Program, loop: _Loop) -> set[str]:
    found: set[str] = set()
    collector = Verifier(program)
    collector.fns = {it.name: it for it in program.items if isinstance(it, FnDecl)}
    collector._collect_modified_vars(loop.stmt.body, found)
    return found


def _guess(program: Program, loop: _Loop, changed: set[str]) -> tuple[list[Expr], list[Expr]]:
    fn, span = loop.fn, loop.stmt.span
    structs = {it.name: it for it in program.items if isinstance(it, StructDecl)}
    counters: list[tuple[Expr, TypeNode]] = []
    others: list[tuple[Expr, TypeNode]] = []
    arrays: list[tuple[Expr, ArrayType, bool]] = []
    for name, t in loop.scope.items():
        for e, u in leaves(VarExpr(name, span), t, structs):
            if isinstance(u, ArrayType):
                arrays.append((e, u, name in changed))
                others.append((CallExpr("len", [e], span), _INT))
            elif is_int_type(u):
                (counters if name in changed else others).append((e, u))
    guesses: list[Expr] = []

    # Weakened loop conditions, and measures from them.
    measures: list[Expr] = []

    def conditions(e: Expr) -> Iterator[BinOp]:
        if isinstance(e, BinOp) and e.op == "&&":
            yield from conditions(e.left)
            yield from conditions(e.right)
        elif isinstance(e, BinOp) and e.op in ("<", "<=", ">", ">=", "!="):
            yield e

    for c in conditions(loop.stmt.cond):
        a, b = (c.left, c.right) if c.op in ("<", "<=", "!=") else (c.right, c.left)
        guesses.append(_bin("<=", a, b if c.op != "<=" and c.op != ">=" else _bin("+", b, IntLit(1, span))))
        measures.append(_bin("-", b, a))
        if c.op == "!=":
            guesses.append(_bin("<=", b, a))
            measures.append(_bin("-", a, b))
    measures += [_bin("-", b, a) for (a, t), (b, u) in itertools.product(counters, [*others, *counters]) if a is not b and types_equal(t, u)]
    measures += [e for e, _ in counters]

    # Comparisons between numbers.
    for e, t in counters:
        guesses += [_bin("<=", IntLit(0, span), e), _bin("<=", IntLit(1, span), e), _bin("<=", UnaryOp("-", IntLit(1, span), span), e)]
        for other, u in [*others, *counters]:
            if other is not e and types_equal(t, u):
                guesses += [_bin(op, e, other) for op in ("==", "<=", "<", ">=")]
        before = OldExpr(e, span) if isinstance(e, FieldExpr) else None
        if before is not None:
            guesses += [_bin(op, e, before) for op in ("==", "<=", ">=")]
    if len(counters) >= 3:  # a + b == c, for example what was moved and what is left
        for (a, t), (b, u) in itertools.combinations(counters, 2):
            guesses += [_bin("==", _bin("+", a, b), c) for c, v in [*counters, *others] if c is not a and c is not b and types_equal(t, u) and types_equal(t, v)]

    # What the contract promises, for the part that is done.
    mutable = {p.name for p in fn.params if p.mutable}
    numbers = [(e, t) for e, t in [*counters, *others] if types_equal(t, _INT)]
    params = {p.name for p in fn.params}  # an enclosing loop's counter stands still here, but it matters as much
    index = [e for e, t in counters if types_equal(t, _INT)]
    index += [e for e, t in others if types_equal(t, _INT) and isinstance(e, VarExpr) and e.name not in params]
    sizes = [format_expr(CallExpr("len", [e], span)) for e, _, _ in arrays]
    halves = any(isinstance(n, BinOp) and n.op in ("/", "-") for _, n, _, _ in walk(loop.stmt.cond))  # two ends that meet
    mirrored = [_bin("-", CallExpr("len", [e], span), i) for e, _, _ in arrays for i in index] if halves else []
    results = [VarExpr(n, span) for n, t in loop.scope.items() if types_equal(t, fn.return_type)]

    def about_results(clause: Expr) -> Iterator[Expr]:
        places = [path for path, node, _, _ in walk(clause) if isinstance(node, VarExpr) and node.name == "result"]
        if not places:
            yield clause
            return
        for value in results:
            changed_clause = clause
            for path in places:
                changed_clause = replace_at(changed_clause, path, value)
            yield changed_clause

    def partly(clause: Expr) -> Iterator[Expr]:
        """`forall k: 0 <= k && k < len(a) ==> ...` with a loop counter in place of a bound."""
        yield clause
        if not isinstance(clause, QuantifierExpr):  # `result == forall ...`, `result == -1 ==> forall ...`
            inside = [(path, node) for path, node, _, _ in walk(clause) if isinstance(node, QuantifierExpr)]
            for path, node in inside[:1]:
                for part in partly(node):
                    if part is not node:
                        yield replace_at(clause, path, part)
        for value in index:  # the classic one: a constant of the goal becomes the loop counter, everywhere
            for size in sizes:
                places = [path for path, node, _, _ in walk(clause) if isinstance(node, CallExpr) and format_expr(node) == size]
                whole = clause
                for path in places:
                    whole = replace_at(whole, path, value)
                if places:
                    yield whole
        names = {n for n, _ in clause.binders} if isinstance(clause, QuantifierExpr) else set()
        if isinstance(clause, QuantifierExpr) and clause.kind == "forall" and isinstance(clause.body, BinOp) and clause.body.op == "==>":
            guard = clause.body.left
            for name in names:
                k = VarExpr(name, span)
                for value in [*index, *mirrored]:
                    for more in (_bin("<", k, value), _bin("<=", value, k)):
                        yield replace(clause, body=_bin("==>", _bin("&&", guard, more), clause.body.right))
                    if len(names) > 1:  # one of the bound variables is the loop counter right now
                        body = clause.body
                        for path in [path for path, node, _, _ in walk(body) if isinstance(node, VarExpr) and node.name == name]:
                            body = replace_at(body, path, value)
                        yield from partly(replace(clause, binders=[b for b in clause.binders if b[0] != name], body=body))
        for path, node, _, _ in list(walk(clause)):
            if isinstance(node, BinOp) and node.op in ("<", "<=", ">", ">="):
                for side, bound, place in ((node.left, node.right, "right"), (node.right, node.left, "left")):
                    if isinstance(side, VarExpr) and side.name in names and not (isinstance(bound, VarExpr) and bound.name in names):
                        for value in index:
                            yield replace_at(clause, (*path, (place, None)), value)

    pieces: list[Expr] = []
    for clause in [*fn.ensures, *(r for r in fn.requires if mutable & changed)]:
        pieces.append(clause)
        pieces += [node for path, node, _, _ in walk(clause) if path and (isinstance(node, QuantifierExpr) or isinstance(node, BinOp) and node.op != "&&"
                                                                      and any(isinstance(n, QuantifierExpr) for _, n, _, _ in walk(node)))]
    for piece in list(pieces):  # as long as nothing was found, the opposite of `exists` holds for the part that was searched
        for _, node, _, _ in walk(piece):
            if isinstance(node, QuantifierExpr) and node.kind == "exists" and isinstance(node.body, BinOp) and node.body.op == "&&":
                found = node.body.right
                opposite = _bin("!=", found.left, found.right) if isinstance(found, BinOp) and found.op == "==" else UnaryOp("!", found, span)
                pieces.append(QuantifierExpr("forall", node.binders, _bin("==>", node.body.left, opposite), span))
    for piece in pieces:
        for clause in about_results(piece):
            guesses += partly(clause)

    # What has not been touched yet.
    for e, t, touched in arrays:
        if not touched:
            continue
        root = e
        while isinstance(root, FieldExpr):
            root = root.target
        if not (isinstance(root, VarExpr) and root.name in mutable):
            continue
        before, k = OldExpr(e, span), VarExpr("k", span)
        size = CallExpr("len", [e], span)
        guesses.append(_bin("==", size, CallExpr("len", [before], span)))
        same = _bin("==", IndexExpr(e, k, span), IndexExpr(before, k, span))
        ranges = [(IntLit(0, span), size), *((i, size) for i in index), *((IntLit(0, span), i) for i in index)]
        for low, high in [*ranges, *((i, m) for i in index for m in mirrored)]:
            guard = _bin("&&", _bin("<=", low, k), _bin("<", k, high))
            guesses.append(QuantifierExpr("forall", [("k", _INT)], _bin("==>", guard, same), span))
    for name in sorted(changed & mutable):
        for e, t in leaves(VarExpr(name, span), loop.scope[name], structs):
            if not isinstance(t, ArrayType) and not isinstance(e, VarExpr):
                guesses.append(_bin("==", e, OldExpr(e, span)))
    return _distinct(guesses, loop.stmt.invariants), _distinct(measures, []) if loop.stmt.decreases is None else []


def _terms(program: Program, loop: _Loop, changed: set[str]) -> list[Expr]:
    """Numbers that could be part of an equation: `int` variables, their values before the call, and products of two."""
    span, structs = loop.stmt.span, {it.name: it for it in program.items if isinstance(it, StructDecl)}
    mutable = {p.name for p in loop.fn.params if p.mutable}
    moving: list[Expr] = []
    fixed: list[Expr] = []
    for name, t in loop.scope.items():
        for e, u in leaves(VarExpr(name, span), t, structs):
            if types_equal(u, _INT):
                (moving if name in changed else fixed).append(e)
                if name in changed and name in mutable:
                    fixed.append(OldExpr(e, span))
    sizes = [CallExpr("len", [e], span) for name, t in loop.scope.items() for e, u in leaves(VarExpr(name, span), t, structs) if isinstance(u, ArrayType)]
    if not moving or len(moving) + len(fixed) > 8:
        return []
    return [*moving, *(_bin("*", a, b) for a in moving for b in fixed), *(_bin("*", a, b) for a, b in itertools.combinations_with_replacement(moving, 2)), *fixed,
            *sizes[:2]]


def _equations(terms: list[Expr], rows: list[list[int]]) -> Iterator[Expr]:
    """Every linear relation between the terms that holds in all rows (the null space of the matrix, in reduced form)."""
    if len(rows) < len(terms) + 3:
        return
    span, width = terms[0].span, len(terms) + 1
    matrix = [[Fraction(v) for v in (*row, 1)] for row in rows]
    pivots: list[int] = []
    # Eliminate from the right, so that simple terms are expressed by simpler ones.
    for column in reversed(range(width)):
        at = next((i for i in range(len(pivots), len(matrix)) if matrix[i][column] != 0), None)
        if at is None:
            continue
        r = len(pivots)
        matrix[r], matrix[at] = matrix[at], matrix[r]
        factor = matrix[r][column]
        matrix[r] = [v / factor for v in matrix[r]]
        for i, row in enumerate(matrix):
            if i != r and row[column] != 0:
                factor = row[column]
                matrix[i] = [v - factor * p for v, p in zip(row, matrix[r])]
        pivots.append(column)
    for free in (c for c in range(width) if c not in pivots):
        solution = [Fraction(0)] * width
        solution[free] = Fraction(1)
        for r, column in enumerate(pivots):
            solution[column] = -matrix[r][free]
        scale = math.lcm(*(v.denominator for v in solution))
        numbers = [int(v * scale) for v in solution]
        if sum(v != 0 for v in numbers) > 5 or max(map(abs, numbers)) > 1000:
            continue
        sides: list[list[Expr]] = [[], []]
        for v, term in zip(numbers, [*terms, None]):
            if v:
                part = IntLit(abs(v), span) if term is None else term if abs(v) == 1 else _bin("*", IntLit(abs(v), span), term)
                sides[v < 0].append(part)
        left, right = (functools.reduce(lambda a, b: _bin("+", a, b), side) if side else IntLit(0, span) for side in sides)
        yield _bin("==", left, right)


def _distinct(found: Iterable[Expr], known: Iterable[Expr]) -> list[Expr]:
    """Without repetitions; short and quantifier-free ones first, because later ones may rely on them to make sense."""
    seen = {format_expr(e) for e in known}
    unique = [(text, e) for e in found if (text := format_expr(e)) not in seen and not seen.add(text)]  # type: ignore[func-returns-value]
    return [e for _, e in sorted(unique, key=lambda u: ("|" in u[0] or "[" in u[0], len(u[0])))]


# ---------------------------------------------------------------------------
# Trying
# ---------------------------------------------------------------------------


def _marked(e: Any, span: Span) -> Any:
    """A copy whose every node carries the same place, so that a failed proof names the guess."""
    if isinstance(e, Expr) and is_dataclass(e):
        copied = replace(e, **{f.name: _marked(getattr(e, f.name), span) for f in fields(e) if f.init and f.name != "span"}, span=span)
        return copied
    if isinstance(e, list):
        return [_marked(x, span) for x in e]
    return e


class _Workshop:
    """The program with guesses in it."""

    def __init__(self, program: Program) -> None:
        self.program = copy.deepcopy(program)
        typecheck_program(self.program)
        self.loops = [loop for it in self.program.items if isinstance(it, FnDecl) and it.body is not None for loop in _loops(it)]
        self.given = [list(loop.stmt.invariants) for loop in self.loops]
        self.bugs: list[tuple[str, dict[str, Any], Fault]] = []
        for number, loop in enumerate(self.loops):
            guesses, measures = _guess(self.program, loop, _changed(self.program, loop))
            loop.guesses = [_marked(g, Span(-1 - number, i + 1)) for i, g in enumerate(guesses)]
            loop.measures = [_marked(m, Span(-1 - number, 100_000 + i)) for i, m in enumerate(measures)]
            loop.guesses = [g for g in loop.guesses if self.well_typed(loop, g)]
            loop.terms = _terms(self.program, loop, _changed(self.program, loop))
            loop.measures = [m for m in loop.measures if self.well_typed(loop, None, m)]

    def well_typed(self, loop: _Loop, guess: Optional[Expr], measure: Optional[Expr] = None) -> bool:
        invariants, decreases = loop.stmt.invariants, loop.stmt.decreases
        loop.stmt.invariants = [guess] if guess is not None else []
        loop.stmt.decreases = measure if measure is not None else decreases
        try:
            typecheck_program(Program([it if it is loop.fn or not isinstance(it, FnDecl) else replace(it, body=None) for it in self.program.items]))
            return True
        except TypeCheckError:
            return False
        finally:
            loop.stmt.invariants, loop.stmt.decreases = invariants, decreases

    def install(self, measure: Optional[dict[int, Expr]] = None) -> None:
        for number, loop in enumerate(self.loops):
            loop.stmt.invariants = [*self.given[number], *loop.guesses]
            if measure is not None and number in measure:
                loop.stmt.decreases = measure[number]

    def solve(self, seen: dict[int, list[list[int]]]) -> None:
        for number, loop in enumerate(self.loops):
            found = [e for e in _equations(loop.terms, seen[id(loop.stmt)]) if self.well_typed(loop, e)] if loop.terms else []
            fresh = _distinct(found, loop.guesses)
            loop.guesses = [*(_marked(e, Span(-1 - number, 50_000 + i)) for i, e in enumerate(fresh)), *loop.guesses]

    def try_out(self, budget: Budget, count: int = 60) -> None:
        """Drop everything that is false at some loop head of some run."""
        for loop in self.loops:
            loop.stmt.invariants = []
        measured = [loop.stmt.decreases for loop in self.loops]
        by_id = {id(loop.stmt): loop for loop in self.loops}
        sampler = Sampler(self.program)
        reference = sampler.reference
        last: dict[tuple[int, int], int] = {}
        seen: dict[int, list[list[int]]] = {id(loop.stmt): [] for loop in self.loops}

        running, rounds = None, 0

        def at_loop(stmt: WhileStmt, frame: Any, first: bool) -> None:
            nonlocal running, rounds
            loop = by_id[id(stmt)]
            running, rounds = frame, rounds + 1 if frame is running else 1
            if rounds > 200:  # long runs teach nothing new
                raise Undecided("enough")
            fuel = reference._left  # looking must not use up what the program needs, nor fail because of it
            try:
                look(loop, stmt, frame, first)
            finally:
                reference._left = fuel

        def look(loop: _Loop, stmt: WhileStmt, frame: Any, first: bool) -> None:
            def value(e: Expr) -> Any:
                reference._left = 20_000
                return reference._spec(e, frame.env, frame.old)

            def holds(e: Expr) -> bool:
                try:
                    return bool(value(e))
                except EvalError:
                    return False

            loop.guesses = [g for g in loop.guesses if holds(g)]
            if loop.terms and len(seen[id(stmt)]) < 400:
                row = [value(t) for t in loop.terms]
                if max(map(abs, row)) < 10**12:  # enormous numbers slow the elimination down and add nothing
                    seen[id(stmt)].append(row)
            kept = []
            for m in loop.measures:
                try:
                    now, before = value(m), last.get((id(stmt), m.span.col))
                except EvalError:
                    continue
                if first or before is None or before >= 0 and now < before:
                    last[id(stmt), m.span.col] = now
                    kept.append(m)
            loop.measures = kept

        reference.at_loop = at_loop
        fns = {id(loop.fn): loop.fn for loop in self.loops}
        for fn in fns.values():
            samples = sampler.samples(fn, count, budget.share(len(fns)))
            self.bugs += [(fn.name, inputs, fault) for inputs, fault in samples.faults[:1]]
        reference.at_loop = None
        self.solve(seen)
        for loop, decreases in zip(self.loops, measured):
            loop.stmt.decreases = decreases


class _Prover(Verifier):
    """Verifies one fn and looks only at the rules that matter here."""

    def __init__(self, program: Program, fn: FnDecl, timeout_ms: int, rules: Optional[tuple[str, ...]], ends_at: float, first: bool = False) -> None:
        super().__init__(program, timeout_ms)
        self.fn, self.rules, self.ends_at, self.first = fn, rules, ends_at, first
        self.hopeless: set[tuple[int, int]] = set()
        self.failed, self.longest = False, 0.0  # seconds

    def _solve_obligation(self, ob: ProofObligation) -> Optional[VerificationFailure]:
        if ob.fn_name != self.fn.name or self.rules is not None and ob.rule not in self.rules and not (ob.rule == "spec_domain" and ob.line < 0):
            return None
        if (ob.line, ob.col) in self.hopeless or self.first and self.failed:
            return None
        began = time.monotonic()
        failure = VerificationFailure(ob.fn_name, ob.rule, ob.message, ob.line, ob.col) if time.monotonic() > self.ends_at else super()._solve_obligation(ob)
        if failure is not None and ob.line < 0:
            self.hopeless.add((ob.line, ob.col))
        self.failed |= failure is not None
        self.longest = max(self.longest, time.monotonic() - began)
        return failure


# ---------------------------------------------------------------------------
# Proving
# ---------------------------------------------------------------------------


def suggest(program: Program, *, limit_s: float = 60.0, timeout_ms: int = 5000) -> Suggestions:
    ends_at = time.monotonic() + limit_s
    shop = _Workshop(program)
    result = Suggestions(shop.program, guesses=sum(len(loop.guesses) + len(loop.measures) for loop in shop.loops))
    if shop.loops:
        shop.try_out(Budget(int(limit_s * 250)))
        result.bugs = shop.bugs
    wrong = {name for name, _, _ in shop.bugs}
    for fn in {id(loop.fn): loop.fn for loop in shop.loops if loop.fn.name not in wrong}.values():
        mine = [i for i, loop in enumerate(shop.loops) if loop.fn is fn]
        _settle(shop, fn, mine, ends_at)
        _shorten(shop, fn, mine, ends_at, timeout_ms)
    for number, loop in enumerate(shop.loops):
        if loop.fn.name in wrong:
            loop.stmt.invariants = shop.given[number]
            continue
        new = [format_expr(g) for g in loop.guesses]
        measure = loop.stmt.decreases
        added = format_expr(measure) if measure is not None and measure.span.line < 0 else None
        if new or added:
            result.loops.append(LoopHints(loop.fn.name, loop.stmt.span.line, new, added))
    report = verify_program(shop.program, timeout_ms=timeout_ms)
    result.verified = report.passed
    result.failures = [f for r in report.functions for f in r.failures]
    return result


def _failed(shop: _Workshop, fn: FnDecl, timeout_ms: int, rules: Optional[tuple[str, ...]], ends_at: float) -> list[VerificationFailure]:
    report = _Prover(shop.program, fn, timeout_ms, rules, ends_at).verify()
    return [f for r in report.functions for f in r.failures]


def _settle(shop: _Workshop, fn: FnDecl, mine: list[int], ends_at: float) -> None:
    """Drop guesses until the remaining ones carry each other. First quickly, then once more with patience."""
    for timeout_ms in (300, 2000):
        while time.monotonic() < ends_at:
            shop.install()
            failed = {(f.line, f.col) for f in _failed(shop, fn, timeout_ms, ("loop_invariant_entry", "loop_invariant_preserve"), ends_at) if f.line < 0}
            if not failed:
                break
            for i in mine:
                loop = shop.loops[i]
                loop.guesses = [g for g in loop.guesses if (g.span.line, g.span.col) not in failed]
    for i in mine:
        loop = shop.loops[i]
        if loop.stmt.decreases is not None:
            continue
        for measure in loop.measures:
            if time.monotonic() > ends_at:
                break
            shop.install({i: measure})
            if not any(f.line == measure.span.line and f.col == measure.span.col for f in _failed(
                    shop, fn, 1000, ("loop_decreases_nonneg", "loop_decreases_strict"), ends_at)):
                break
            loop.stmt.decreases = None


def _shorten(shop: _Workshop, fn: FnDecl, mine: list[int], ends_at: float, timeout_ms: int) -> None:
    """Leave out what the proof does not need, the longest first. If there is no proof, keep everything that is known to hold."""
    shop.install()
    prover = _Prover(shop.program, fn, timeout_ms, None, ends_at)
    prover.verify()
    if prover.failed:
        return
    patience = min(timeout_ms, max(300, int(prover.longest * 3000)))  # three times what the slowest step of the full proof took

    def enough() -> bool:
        shop.install()
        trial = _Prover(shop.program, fn, patience, None, ends_at, first=True)
        return trial.verify().passed and not trial.failed

    for i in mine:
        loop = shop.loops[i]
        size = max(1, len(loop.guesses) // 2)
        while loop.guesses and time.monotonic() < ends_at:
            at = len(loop.guesses)
            while at > 0 and time.monotonic() < ends_at:
                kept = loop.guesses
                loop.guesses = kept[:max(0, at - size)] + kept[at:]
                if not enough():
                    loop.guesses = kept
                at -= size
            if size == 1:
                break
            size //= 2
    shop.install()


# ---------------------------------------------------------------------------
# Writing it down
# ---------------------------------------------------------------------------


class SuggestionError(ValueError):
    """The hints could not be written into the program text."""


def insert(text: str, hints: Suggestions) -> str:
    """The program text with the new invariants. Everything else, comments included, stays as it is."""
    text = _normalize(text)
    contract = contract_sha256(parse_source(text))
    lines = text.split("\n")
    starts = [0, *itertools.accumulate(len(line) + 1 for line in lines)]
    tokens = tokenize(text)
    for loop in sorted(hints.loops, key=lambda h: -h.line):
        i = next(i for i, t in enumerate(tokens) if t.kind == "WHILE" and t.line == loop.line)
        indent = lines[loop.line - 1][:len(lines[loop.line - 1]) - len(lines[loop.line - 1].lstrip())]
        parser = Parser(tokens)
        parser.pos = i + 1
        parser.parse_expr(allow_struct_lit=False)
        i = parser.pos
        at = starts[tokens[i].line - 1] + tokens[i].col - 1
        new = [f"invariant {{ {'; '.join(loop.invariants)}; }}"] if loop.invariants else []
        new += [f"decreases {{ {loop.decreases} }}"] if loop.decreases else []
        text = f"{text[:at].rstrip()}\n" + "".join(f"{indent}    {line}\n" for line in new) + f"{indent}{'    ' if tokens[i].kind != 'LBRACE' else ''}{text[at:]}"
    try:
        program = parse_source(text)
        typecheck_program(program)
    except (LexError, ParseError, TypeCheckError) as exc:
        raise SuggestionError(f"Invalid suggested program: {exc}") from exc
    if contract_sha256(program) != contract or not verify_program(program).passed:
        raise SuggestionError("The suggestions could not be written into the file; insert them by hand")
    return text

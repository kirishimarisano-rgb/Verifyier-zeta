"""Plausible mistakes in a contract, one at a time.

A contract that says `amount < limit` where the business means `amount <= limit` proves just as well. The only
way to notice is a situation in which the two differ, shown to somebody who knows the right answer. This module
lists the near misses of a contract; review.py finds those situations.

Two kinds of near miss are produced:
  - edits: one operator, constant, name or clause of the contract is different,
  - gaps:  something is missing, e.g. nobody wrote down that `amount` may not be negative, or that a promise
           does not hold for locked accounts.

The relational and logical replacements are the sufficient sets known from mutation testing: any situation that
tells the original from these also tells it from every other replacement of the same operator. For `a && b`, `a || b`,
`a ==> b` and `a == b` that means one situation for each combination of `a` and `b` that can occur at all.
"""

from __future__ import annotations

import copy
import hashlib
from dataclasses import dataclass
from typing import Any, Callable, Iterable, Iterator, Optional, TypeGuard

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayType,
    BinOp,
    BoolLit,
    CallExpr,
    EnumDecl,
    EnumLit,
    Expr,
    FieldExpr,
    FnDecl,
    IfExpr,
    IndexExpr,
    IntLit,
    Item,
    MapType,
    MatchArm,
    MatchExpr,
    OldExpr,
    PrimitiveType,
    Program,
    QuantifierExpr,
    Span,
    SpecFnDecl,
    StructDecl,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    is_bool_type,
    is_int_type,
    types_equal,
)
from zeta.pretty import format_expr
from zeta.typecheck import TypeCheckError, typecheck_program

_NO_SPAN = Span(0, 0)
_INT = PrimitiveType("int", _NO_SPAN)

Place = tuple[tuple[str, Optional[int]], ...]


@dataclass(frozen=True)
class Mutant:
    id: str  # stable for the same contract and edit
    kind: str  # "edit" | "gap"
    operator: str
    owner: str  # the fn or spec fn that changed
    part: str  # "requires" | "ensures" | "body"
    position: Optional[int]  # index of the changed clause, -1 for an added one, None for a body
    line: int
    before: str
    after: str
    items: tuple[Item, ...]  # the changed contract, typechecked


# ---------------------------------------------------------------------------
# Walking and rebuilding expressions
# ---------------------------------------------------------------------------


_KEY = "key of "  # in a path: the first half of an entry, not the second one


def children(e: Expr) -> Iterator[tuple[tuple[str, Optional[int]], Expr]]:
    for name, value in vars(e).items():
        if name in ("span", "inferred_type"):
            continue
        if isinstance(value, Expr):
            yield (name, None), value
        elif isinstance(value, list):
            for i, item in enumerate(value):
                if isinstance(item, Expr):
                    yield (name, i), item
                elif isinstance(item, MatchArm):
                    yield (name, i), item.body
                elif isinstance(item, tuple) and len(item) == 2 and isinstance(item[1], Expr):  # StructLit fields, or MapLit entries
                    if isinstance(item[0], Expr):
                        yield (_KEY + name, i), item[0]
                    yield (name, i), item[1]


def walk(e: Expr, path: Place = (), old: bool = False, bound: tuple[str, ...] = ()) -> Iterator[tuple[Place, Expr, bool, tuple[str, ...]]]:
    """Every sub-expression with its path, whether it stands inside old(...), and the quantified names in scope."""
    yield path, e, old, bound
    inner = bound + tuple(n for n, _ in e.binders) if isinstance(e, QuantifierExpr) else bound
    for step, child in children(e):
        yield from walk(child, (*path, step), old or isinstance(e, OldExpr), inner)


def replace_at(e: Expr, path: Place, new: Expr) -> Expr:
    if not path:
        return new
    (name, index), rest = path[0], path[1:]
    clone, field = copy.copy(e), name.removeprefix(_KEY)
    value = getattr(e, field)
    if index is None:
        setattr(clone, field, replace_at(value, rest, new))
    else:
        items = list(value)
        item = items[index]
        if field != name:
            items[index] = (replace_at(item[0], rest, new), item[1])
        elif isinstance(item, tuple):
            items[index] = (item[0], replace_at(item[1], rest, new))
        elif isinstance(item, MatchArm):
            items[index] = MatchArm(item.pattern, replace_at(item.body, rest, new), item.span)
        else:
            items[index] = replace_at(item, rest, new)
        setattr(clone, field, items)
    return clone


# ---------------------------------------------------------------------------
# Edits
# ---------------------------------------------------------------------------

_COMPARE = {"<": ("<=", "!=", False), "<=": ("<", "==", True), ">": (">=", "!=", False), ">=": (">", "==", True),
            "==": ("<=", ">=", False), "!=": ("<", ">", True)}


def _type_of(e: Expr) -> Optional[TypeNode]:
    return PrimitiveType("bool", _NO_SPAN) if isinstance(e, (BoolLit, QuantifierExpr)) else getattr(e, "inferred_type", None)


class _Scope:
    """What the names in one clause refer to, to find other things of the same type that could be meant instead."""

    def __init__(self, item: FnDecl | SpecFnDecl, part: str, structs: dict[str, StructDecl], enums: dict[str, EnumDecl]) -> None:
        self.item, self.part, self.structs, self.enums = item, part, structs, enums
        self.types = {p.name: p.type_ann for p in item.params}
        self.mutable = {p.name for p in item.params if p.mutable} if part == "ensures" else set()

    def siblings(self, e: Expr) -> Iterator[Expr]:
        if isinstance(e, VarExpr) and e.name in self.types:
            for name, t in self.types.items():
                if name != e.name and types_equal(t, self.types[e.name]):
                    yield VarExpr(name, e.span)
        elif isinstance(e, FieldExpr) and isinstance(owner := _type_of(e.target), StructType):
            fields = {f.name: f.type_ann for f in self.structs[owner.name].fields}
            for name, t in fields.items():
                if name != e.field and types_equal(t, fields[e.field]):
                    yield FieldExpr(e.target, name, e.span)

    def root(self, e: Expr) -> Optional[str]:
        while isinstance(e, (FieldExpr, IndexExpr)):
            e = e.target
        return e.name if isinstance(e, VarExpr) else None


_NEIGHBOURS = 4  # an enum with very many variants would otherwise need a question about each of them in each place


def _neighbours(enum: EnumDecl, variant: str) -> list[str]:
    """The other variants, or the ones next to this one if there are many."""
    i = enum.variants.index(variant)
    after = [*enum.variants[i + 1:], *enum.variants[:i]]
    return after if len(after) <= _NEIGHBOURS else [*after[:_NEIGHBOURS // 2], *after[-_NEIGHBOURS // 2:]]


def _edits(e: Expr, scope: _Scope, old: bool, bound: tuple[str, ...], parent: Optional[Expr]) -> Iterator[tuple[str, Expr]]:
    span = e.span
    if isinstance(e, BinOp):
        left_t = _type_of(e.left)
        if e.op in _COMPARE and left_t is not None and is_int_type(left_t):
            for new in _COMPARE[e.op]:
                yield "comparison", BoolLit(new, span) if isinstance(new, bool) else BinOp(new, e.left, e.right, span)
        elif e.op in ("==", "!=") and left_t is not None and is_bool_type(left_t):
            if e.op == "==":
                yield "one-direction", BinOp("==>", e.left, e.right, span)
                yield "one-direction", BinOp("==>", e.right, e.left, span)
                yield "connective", BinOp("&&", e.left, e.right, span)
                yield "connective", UnaryOp("!", BinOp("||", e.left, e.right, span), span)
            yield "comparison", BinOp("!=" if e.op == "==" else "==", e.left, e.right, span)
        elif e.op in ("==", "!="):
            yield "comparison", BoolLit(e.op == "==", span)
        elif e.op == "&&":
            yield "dropped-condition", e.left
            yield "dropped-condition", e.right
            yield "connective", BinOp("==", e.left, e.right, span)
            yield "connective", BoolLit(False, span)
        elif e.op == "||":
            yield "dropped-condition", e.left
            yield "dropped-condition", e.right
            yield "connective", BinOp("!=", e.left, e.right, span)
            yield "connective", BoolLit(True, span)
        elif e.op == "==>":
            yield "dropped-condition", e.right
            yield "connective", UnaryOp("!", e.left, span)
            yield "connective", BinOp("==", e.left, e.right, span)
            yield "connective", BoolLit(True, span)
        elif e.op in ("+", "-"):
            yield "arithmetic", BinOp("-" if e.op == "+" else "+", e.left, e.right, span)
            yield "arithmetic", e.left
        elif e.op == "*":
            yield "arithmetic", BinOp("+", e.left, e.right, span)
            yield "arithmetic", e.left
        elif e.op == "/":
            one = IntLit(1, span)
            yield "rounding", BinOp("/", BinOp("+", e.left, BinOp("-", e.right, one, span), span), e.right, span)
            for sign in ("+", "-"):  # one step too early, one step too late
                yield "rounding", BinOp("/", BinOp(sign, e.left, one, span), e.right, span)
            yield "arithmetic", e.left
        elif e.op == "%":
            yield "arithmetic", BinOp("/", e.left, e.right, span)
            yield "arithmetic", e.left
    elif isinstance(e, IntLit):
        yield "constant", IntLit(e.value + 1, span)
        yield "constant", IntLit(e.value - 1, span) if e.value > 0 else UnaryOp("-", IntLit(1, span), span)
    elif isinstance(e, BoolLit):
        yield "constant", BoolLit(not e.value, span)
    elif isinstance(e, EnumLit) and e.enum_name in scope.enums:
        for other in _neighbours(scope.enums[e.enum_name], e.variant):
            yield "constant", EnumLit(e.enum_name, other, span)
    elif isinstance(e, MatchExpr):
        for i, arm in enumerate(e.arms):  # each case is treated like the next one
            yield "dropped-condition", replace_at(e, (("arms", i),), e.arms[(i + 1) % len(e.arms)].body)
    elif isinstance(e, UnaryOp):
        yield "negation", e.operand
    elif isinstance(e, (VarExpr, FieldExpr, IndexExpr)):
        for other in scope.siblings(e):
            yield "wrong-name", other
        is_bool_leaf = isinstance(t := _type_of(e), PrimitiveType) and is_bool_type(t)
        if is_bool_leaf and not isinstance(parent, UnaryOp):
            yield "negation", UnaryOp("!", e, span)
        if is_bool_leaf and not (isinstance(parent, BinOp) and parent.op in ("&&", "||", "==>", "==", "!=")):
            yield "dropped-condition", BoolLit(True, span)
            yield "dropped-condition", BoolLit(False, span)
        nested = isinstance(parent, (FieldExpr, IndexExpr)) and parent.target is e
        if scope.mutable and not old and not nested and scope.root(e) in scope.mutable:
            yield "before-or-after", OldExpr(e, span)
    elif isinstance(e, OldExpr):
        if scope.root(e.expr) in scope.mutable:
            yield "before-or-after", e.expr
    elif isinstance(e, QuantifierExpr):
        yield "quantifier", QuantifierExpr("exists" if e.kind == "forall" else "forall", e.binders, e.body, span)
    elif isinstance(e, IfExpr):
        yield "dropped-condition", e.then_expr
        yield "dropped-condition", e.else_expr
    elif isinstance(e, CallExpr) and e.callee != "len":
        if is_bool_type(e.inferred_type) if e.inferred_type else False:
            yield "dropped-condition", BoolLit(True, span)
            if e.callee == "has_key" and not isinstance(parent, UnaryOp):
                yield "negation", UnaryOp("!", e, span)
        if e.callee == "remove":
            yield "dropped-condition", e.args[0]
        for i in range(len(e.args)):
            for j in range(i + 1, len(e.args)):
                a, b = _type_of(e.args[i]), _type_of(e.args[j])
                if a is not None and b is not None and types_equal(a, b):
                    args = list(e.args)
                    args[i], args[j] = args[j], args[i]
                    yield "wrong-name", CallExpr(e.callee, args, span)


# ---------------------------------------------------------------------------
# Gaps
# ---------------------------------------------------------------------------


def leaves(e: Expr, t: TypeNode, structs: dict[str, StructDecl]) -> Iterator[tuple[Expr, TypeNode]]:
    """The scalars, arrays and maps inside a value, reached through struct fields."""
    if isinstance(t, StructType) and t.name in structs:
        for f in structs[t.name].fields:
            yield from leaves(FieldExpr(e, f.name, e.span), f.type_ann, structs)
    else:
        yield e, t


def _is_enum(t: TypeNode, enums: dict[str, EnumDecl]) -> TypeGuard[StructType]:
    return isinstance(t, StructType) and t.name in enums


def _entries(found: list[tuple[Expr, TypeNode]], span: Span) -> Iterator[Expr]:
    """"There is an entry for it": for every map, and every input that could be one of its keys."""
    for e, t in found:
        if isinstance(t, MapType):
            for key, u in found:
                if types_equal(t.key, u):
                    yield CallExpr("has_key", [e, key], span)


def _input_gaps(fn: FnDecl, structs: dict[str, StructDecl], enums: dict[str, EnumDecl]) -> Iterator[tuple[str, Expr]]:
    """Restrictions on the input that the contract might be missing."""
    span = fn.span
    found = [(e, t) for p in fn.params for e, t in leaves(VarExpr(p.name, span), p.type_ann, structs)]
    ints = [(e, t) for e, t in found if is_int_type(t)]

    def compare(op: str, a: Expr, b: Expr | int) -> Expr:
        return BinOp(op, a, IntLit(b, span) if isinstance(b, int) else b, span)

    for e, t in found:
        if isinstance(t, ArrayType):
            size = CallExpr("len", [e], span)
            yield "missing-limit", compare(">", size, 0)
            yield "missing-limit", compare("!=", size, 1)
            yield "missing-limit", compare("<", size, 3)
        elif is_bool_type(t):
            yield "missing-limit", e
            yield "missing-limit", UnaryOp("!", e, span)
        elif is_int_type(t):
            # `int` often counts array elements, and nobody can judge an array of a million elements.
            lo, hi = INT_BOUNDS.get(t.name, (-1, 6))  # type: ignore[attr-defined]
            if lo < 0:
                yield "missing-limit", compare(">=", e, 0)
            yield "missing-limit", compare("!=", e, 0)
            yield "missing-limit", compare("<", e, hi // 2)
        elif _is_enum(t, enums):
            for variant in enums[t.name].variants:
                yield "missing-limit", BinOp("!=", e, EnumLit(t.name, variant, span), span)
    for there in _entries(found, span):
        yield "missing-relation", there
        yield "missing-relation", UnaryOp("!", there, span)
    for i, (a, t) in enumerate(ints):
        for b, u in ints[i + 1:]:
            if types_equal(t, u):
                for op in ("<=", ">=", "!="):
                    yield "missing-relation", compare(op, a, b)
    named = [(e, t) for e, t in found if _is_enum(t, enums)]
    for i, (a, t) in enumerate(named):
        for b, u in named[i + 1:]:
            if types_equal(t, u):
                yield "missing-relation", compare("!=", a, b)


def _choices(clause: Expr, whole: bool) -> Iterator[tuple[Place, Expr]]:
    """The places inside a clause where a condition of its own could have been forgotten."""
    nodes = {path: node for path, node, _, bound in walk(clause) if not bound}
    for path, node in nodes.items():
        parent = nodes.get(path[:-1]) if path else None
        t = _type_of(node)
        if t is None or not is_bool_type(t) or isinstance(node, (BoolLit, VarExpr)):
            continue
        if parent is None and whole or isinstance(parent, BinOp) and (parent.op == "||" or parent.op in ("==", "!=", "==>") and parent.right is node):
            yield path, node


def _codes(items: list[Item]) -> tuple[dict[str, set[int]], set[str]]:
    """The small numbers that each input or field is compared with, and which of the names are codes. Of a code, all values.

    Nobody calculates with a code. `mode <= 3` then says that there are four modes, and a contract that never mentions mode 1
    may have forgotten it. Only what is also compared as in `mode == 2` is certainly a code: `hours < 4` can be an amount."""
    codes: dict[str, set[int]] = {}
    most: dict[str, int] = {}
    amounts: set[str] = set()
    named: set[str] = set()
    for item in items:
        for _, _, clause in _parts(item):
            for _, node, _, _ in walk(clause):
                if not isinstance(node, BinOp) or node.op in ("&&", "||", "==>"):
                    continue
                for side, other, limit in ((node.left, node.right, {"<=": 0, "<": -1}), (node.right, node.left, {">=": 0, ">": -1})):
                    side = side.expr if isinstance(side, OldExpr) else side
                    if not isinstance(side, (VarExpr, FieldExpr)):
                        continue
                    name = side.field if isinstance(side, FieldExpr) else side.name
                    if node.op in _COMPARE and isinstance(other, IntLit):
                        if other.value <= 10:
                            codes.setdefault(name, set()).add(other.value)
                            if node.op in ("==", "!="):
                                named.add(name)
                            if node.op in limit:
                                most[name] = max(other.value + limit[node.op], most.get(name, 0))
                    elif node.op not in ("==", "!="):
                        amounts.add(name)
    for name in most.keys() - amounts:
        codes[name] |= set(range(most[name] + 1))
    return codes, (most.keys() - amounts) & named


def answers_with_code(items: list[Item], fn: FnDecl) -> bool:
    """Does the contract only ever compare `result` with fixed numbers, or with inputs that are codes themselves? Then it is
    one of a few answers. An index, or an amount, is compared with other things."""
    specs = {it.name: it for it in items if isinstance(it, SpecFnDecl)}
    _, codes = _codes(items)
    if any(isinstance(it, EnumDecl) and isinstance(fn.return_type, StructType) and it.name == fn.return_type.name for it in items):
        return True

    def fixed(e: Expr, seen: frozenset[str] = frozenset()) -> bool:
        if isinstance(e, IfExpr):
            return fixed(e.then_expr, seen) and fixed(e.else_expr, seen)
        if isinstance(e, CallExpr) and e.callee in specs and e.callee not in seen:
            return fixed(specs[e.callee].body, seen | {e.callee})
        if isinstance(e, UnaryOp):
            return e.op == "-" and isinstance(e.operand, IntLit)
        return isinstance(e, IntLit) or _name(e) in codes and _name(e) != "result"

    compared = False
    for clause in fn.ensures:
        nodes = {path: (node, bound) for path, node, _, bound in walk(clause)}
        for path, (node, bound) in nodes.items():
            if isinstance(node, VarExpr) and node.name == "result" and "result" not in bound:
                parent = nodes[path[:-1]][0] if path else None
                if not isinstance(parent, BinOp) or parent.op not in _COMPARE or not fixed(parent.left if parent.right is node else parent.right):
                    return False
                compared = True
    return compared


def enums_of(items: Iterable[Item]) -> dict[str, EnumDecl]:
    return {it.name: it for it in items if isinstance(it, EnumDecl)}


def _conditions(items: list[Item], fn: FnDecl | SpecFnDecl, structs: dict[str, StructDecl]) -> list[Expr]:
    """Simple tests on the input that a clause might have forgotten: a flag, a code number, a state, or an entry in a map."""
    codes, _ = _codes(items)
    enums = enums_of(items)
    found: list[Expr] = []
    inputs = [leaf for p in fn.params for leaf in leaves(VarExpr(p.name, fn.span), p.type_ann, structs)]
    for there in _entries(inputs, fn.span):
        found += [there, UnaryOp("!", there, fn.span)]
    for p in fn.params:
        for e, t in leaves(VarExpr(p.name, fn.span), p.type_ann, structs):
            if _is_enum(t, enums):
                found += [BinOp("!=", e, EnumLit(t.name, v, fn.span), fn.span) for v in enums[t.name].variants]
            elif is_bool_type(t):
                found += [e, UnaryOp("!", e, fn.span)]
            elif is_int_type(t):
                name = e.field if isinstance(e, FieldExpr) else p.name
                found += [BinOp("!=", e, IntLit(c, fn.span), fn.span) for c in sorted(codes.get(name, ()))]
    return found


def _before(e: Expr, mutable: set[str]) -> Expr:
    """The same test on the state before the call, for use in ensures."""
    if isinstance(e, BinOp):
        return BinOp(e.op, _before(e.left, mutable), e.right, e.span)
    if isinstance(e, UnaryOp):
        return UnaryOp(e.op, _before(e.operand, mutable), e.span)
    if isinstance(e, CallExpr):
        return CallExpr(e.callee, [_before(a, mutable) for a in e.args], e.span)
    root = e
    while isinstance(root, FieldExpr):
        root = root.target
    return OldExpr(e, e.span) if isinstance(root, VarExpr) and root.name in mutable else e


def _output_gaps(fn: FnDecl, structs: dict[str, StructDecl]) -> Iterator[tuple[str, Expr]]:
    """Promises that the contract might be missing: something stays as it was."""
    span = fn.span
    before = [(OldExpr(e, span), t) for p in fn.params for e, t in leaves(VarExpr(p.name, span), p.type_ann, structs)]

    def name(e: Expr) -> str:
        return format_expr(e.expr if isinstance(e, OldExpr) else e).split(".", 1)[-1]

    for p in fn.params:
        if p.mutable:
            for e, _ in leaves(VarExpr(p.name, span), p.type_ann, structs):
                yield "missing-promise", BinOp("==", e, OldExpr(e, span), span)
    if not (isinstance(fn.return_type, PrimitiveType) and fn.return_type.name == "void"):
        for e, t in leaves(VarExpr("result", span), fn.return_type, structs):
            for source, u in before:
                if types_equal(t, u) and (name(e) == name(source) or name(e) == "result"):
                    yield "missing-promise", BinOp("==", e, source, span)


# ---------------------------------------------------------------------------
# Whole contracts
# ---------------------------------------------------------------------------


def contract_items(program: Program) -> list[Item]:
    """The contract alone: structs, spec fns and fn declarations without bodies."""
    items: list[Item] = []
    for it in program.items:
        if isinstance(it, FnDecl):
            it = copy.copy(it)
            it.body = None
        items.append(it)
    return items


def _parts(item: Item) -> Iterator[tuple[str, Optional[int], Expr]]:
    if isinstance(item, (FnDecl, SpecFnDecl)):
        for part in ("requires", "ensures"):
            for i, clause in enumerate(getattr(item, part)):
                yield part, i, clause
    if isinstance(item, SpecFnDecl):
        yield "body", None, item.body


def with_clause(items: list[Item], index: int, part: str, position: Optional[int], new: Expr) -> list[Item]:
    """The contract with one clause replaced; `position` -1 appends one."""
    item = copy.copy(items[index])
    if position is None:
        setattr(item, part, new)
    else:
        clauses = list(getattr(item, part))
        if position == -1:
            clauses.append(new)
        else:
            clauses[position] = new
        setattr(item, part, clauses)
    return [*items[:index], item, *items[index + 1:]]


Rule = Callable[[Expr, _Scope, bool, tuple[str, ...], Optional[Expr]], Iterator[tuple[str, Expr]]]


def edit_mutants(items: list[Item], rule: Rule = _edits) -> Iterator[Mutant]:
    """One mutant for each way to change one place, as far as the result is still a well-typed contract."""
    structs, enums = {it.name: it for it in items if isinstance(it, StructDecl)}, enums_of(items)
    seen: set[str] = set()
    for index, item in enumerate(items):
        for part, position, clause in _parts(item):
            assert isinstance(item, (FnDecl, SpecFnDecl))
            scope = _Scope(item, part, structs, enums)
            nodes = {path: node for path, node, _, _ in walk(clause)}
            for path, node, old, bound in list(walk(clause)):
                parent = nodes[path[:-1]] if path else None
                for operator, new in rule(node, scope, old, bound, parent):
                    changed = replace_at(clause, path, new)
                    yield from _finish(items, index, part, position, clause, changed, "edit", operator, new, node, seen)


def gap_mutants(items: list[Item]) -> Iterator[Mutant]:
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    seen: set[str] = set()
    for index, item in enumerate(items):
        if isinstance(item, FnDecl):
            for part, gaps in (("requires", _input_gaps(item, structs, enums_of(items))), ("ensures", _output_gaps(item, structs))):
                for operator, new in gaps:
                    yield from _finish(items, index, part, -1, None, new, "gap", operator, new, None, seen)
            mutable = {p.name for p in item.params if p.mutable}
            for condition in _conditions(items, item, structs):
                for position, clause in enumerate(item.ensures):
                    new = BinOp("==>", _before(condition, mutable), clause, clause.span)
                    yield from _finish(items, index, "ensures", position, clause, new, "gap", "missing-condition", new, clause, seen)


def inner_gap_mutants(items: list[Item]) -> Iterator[Mutant]:
    """`role >= 1` where `role >= 1 && action == 0` was meant: a contract that ignores something looks complete."""
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    seen: set[str] = set()
    for index, item in enumerate(items):
        if not isinstance(item, (FnDecl, SpecFnDecl)):
            continue
        mutable = {p.name for p in item.params if p.mutable}
        conditions = _conditions(items, item, structs)
        for part, position, clause in _parts(item):
            if part == "body" or part == "ensures" and isinstance(item, FnDecl):
                for path, node in _choices(clause, part == "body"):
                    for condition in conditions:
                        new = BinOp("&&", node, _before(condition, mutable), node.span)
                        yield from _finish(items, index, part, position, clause, replace_at(clause, path, new), "gap", "missing-condition", new, node, seen)


def _single_tests(clause: Expr, whole: bool) -> Iterator[tuple[Place, Expr]]:
    """The tests that all have to be met, one by one, and the whole they belong to."""
    for path, node in _choices(clause, whole):
        yield path, node
        todo = [(path, node)]
        while todo:
            place, e = todo.pop()
            if isinstance(e, BinOp) and e.op == "&&":
                for side, part in (("left", e.left), ("right", e.right)):
                    todo.append(((*place, (side, None)), part))
                    if not (isinstance(part, BinOp) and part.op == "&&"):
                        yield (*place, (side, None)), part


def exception_mutants(items: list[Item]) -> Iterator[Mutant]:
    """`hour < 22` where `hour < 22 || in_a_bar` was meant: the counterpart of a forgotten condition is a forgotten exception.

    Only for promises. Whether data is acceptable is asked about in other ways, see `compared` in influence.py."""
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    helpers = {it.name: it for it in items if isinstance(it, SpecFnDecl)}
    used, todo = set(), [e for it in items if isinstance(it, FnDecl) for e in it.ensures]
    while todo:
        for _, node, _, _ in walk(todo.pop()):
            if isinstance(node, CallExpr) and node.callee in helpers and node.callee not in used:
                used.add(node.callee)
                todo.append(helpers[node.callee].body)
    seen: set[str] = set()
    for index, item in enumerate(items):
        if not isinstance(item, FnDecl) and not (isinstance(item, SpecFnDecl) and item.name in used):
            continue
        mutable = {p.name for p in item.params if p.mutable}
        conditions = [(c, format_expr(next(n for _, n, _, _ in walk(c) if isinstance(n, (VarExpr, FieldExpr))))) for c in _conditions(items, item, structs)]
        for part, position, clause in _parts(item):
            if part == "body" or part == "ensures" and isinstance(item, FnDecl):
                for path, node in _single_tests(clause, part == "body"):
                    about = {format_expr(n) for _, n, _, _ in walk(node)}
                    for condition, name in conditions:
                        if name not in about:
                            new = BinOp("||", node, _before(condition, mutable), node.span)
                            yield from _finish(items, index, part, position, clause, replace_at(clause, path, new), "gap", "missing-exception", new, node, seen)


def _quantities(e: Expr, codes: set[str]) -> Iterator[tuple[Place, Expr]]:
    """The amounts that an expression reads: `a.debt`, `old(stock)[shelf]`, but no code, and nothing that depends on a quantified name."""
    found: dict[Place, Expr] = {}
    for path, node, _, bound in walk(e):
        t = _type_of(node)
        looked_up = isinstance(node, CallExpr) and node.callee == "get_or"
        if t is None or not is_int_type(t) or not (looked_up or isinstance(node, (VarExpr, FieldExpr, IndexExpr, OldExpr))):
            continue
        name = _name(node)
        if name in codes or any(path[:len(p)] == p for p in found) or any(isinstance(n, VarExpr) and n.name in bound for _, n, _, _ in walk(node)):
            continue
        found[path] = node
        yield path, node


def _name(e: Expr) -> Optional[str]:
    e = e.expr if isinstance(e, OldExpr) else e
    return e.field if isinstance(e, FieldExpr) else e.name if isinstance(e, VarExpr) else None


def amount_mutants(items: list[Item]) -> Iterator[Mutant]:
    """An amount that the contract leaves out where it calculates.

    `amount <= income * 10` where `debt + amount` was meant, and `result == 0` where `result == rest` was meant. Both look
    right in every situation in which the forgotten amount happens to be zero."""
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    _, codes = _codes(items)
    seen: set[str] = set()
    for index, item in enumerate(items):
        if not isinstance(item, (FnDecl, SpecFnDecl)):
            continue
        mutable = {p.name for p in item.params if p.mutable}
        inputs = [e for p in item.params for e, t in leaves(VarExpr(p.name, item.span), p.type_ann, structs) if is_int_type(t) and _name(e) not in codes]
        for part, position, clause in _parts(item):
            nodes = {path: node for path, node, _, _ in walk(clause)}
            amounts = [node for _, node in _quantities(clause, codes)]
            for path, node in nodes.items():
                if isinstance(node, BinOp) and node.op in _COMPARE:
                    sides = [list(_quantities(side, codes)) for side in (node.left, node.right)]
                    if all(sides):  # one amount is compared with another
                        read = {format_expr(n) for side in sides for _, n in side}
                        side, place = (node.right, "right") if node.op == "==" else (node.left, "left")
                        for extra in inputs:
                            extra = _before(extra, mutable if part == "ensures" else set())
                            if format_expr(extra) not in read:
                                new = BinOp("+", side, extra, node.span)
                                yield from _finish(items, index, part, position, clause, replace_at(clause, (*path, (place, None)), new), "gap", "missing-amount", new, side, seen)
                elif isinstance(node, IntLit) and path:
                    parent, (step, _) = nodes[path[:-1]], path[-1]
                    if isinstance(parent, BinOp) and parent.op == "==" and any(True for _ in _quantities(parent.left if step == "right" else parent.right, codes)):
                        own = {format_expr(n) for _, n in _quantities(parent, codes)}
                    elif isinstance(parent, IfExpr) and step != "cond":
                        own = set()
                    else:
                        continue
                    for other in amounts:
                        if format_expr(other) not in own:
                            yield from _finish(items, index, part, position, clause, replace_at(clause, path, other), "gap", "missing-amount", other, node, seen)


_ACROSS = {"<": "+", "<=": "-", ">": "-", ">=": "+"}  # how to get from the edge to the first value on the other side


def edge_mutants(items: list[Item]) -> Iterator[Mutant]:
    """The two sides of a limit, in a situation where no amount is zero.

    `debt + amount <= income * 10` looks right at its very edge if the example has no debt. So this asks for an example at the
    edge, and for one just across it, in which every amount counts. The near miss is wrong there and nowhere else. If a limit
    depends on who is asking, `if guest { free } else { free - 10 }`, each of the two is a limit of its own."""
    _, codes = _codes(items)
    seen: set[str] = set()
    for index, item in enumerate(items):
        if not isinstance(item, (FnDecl, SpecFnDecl)):
            continue
        for part, position, clause in _parts(item):
            nodes = {path: node for path, node, _, _ in walk(clause)}
            for path, node in nodes.items():
                t = _type_of(node)
                branch = isinstance(nodes[path[:-1]], IfExpr) and path[-1][0] != "cond" if path else part == "body"
                if branch and t is not None and is_int_type(t) and not isinstance(node, (IntLit, IfExpr)):
                    for sign in ("+", "-"):
                        new = BinOp(sign, node, IntLit(1, node.span), node.span)
                        yield from _finish(items, index, part, position, clause, replace_at(clause, path, new), "gap", "edge", new, node, seen)
                if not isinstance(node, BinOp) or node.op not in _ACROSS:
                    continue
                left, right = (dict((format_expr(n), n) for _, n in _quantities(side, codes)) for side in (node.left, node.right))
                if not left or not right:
                    continue
                span = node.span
                counts: Optional[Expr] = None
                for amount in (left | right).values():
                    one = BinOp(">", amount, IntLit(1, span), span)
                    counts = one if counts is None else BinOp("&&", counts, one, span)
                assert counts is not None
                across = BinOp(_ACROSS[node.op], node.left, IntLit(1, span), span)
                for at in (node.left, across):
                    here = BinOp("&&", counts, BinOp("==", at, node.right, span), span)
                    new = BinOp("!=", node, here, span)
                    yield from _finish(items, index, part, position, clause, replace_at(clause, path, new), "gap", "edge", new, node, seen)


def _finish(items: list[Item], index: int, part: str, position: Optional[int], clause: Optional[Expr], changed: Expr,
            kind: str, operator: str, new: Expr, node: Optional[Expr], seen: set[str]) -> Iterator[Mutant]:
    item: Any = items[index]
    before, after = "" if clause is None else format_expr(clause), format_expr(changed)
    key = f"{item.name}/{part}/{position}/{kind}/{before}/{after}"
    if key in seen or before == after:
        return
    seen.add(key)
    mutated = with_clause(items, index, part, position, copy.deepcopy(changed))
    # The checker writes types into the tree. Only the changed clause is new, everything else keeps its types.
    try:
        typecheck_program(Program(mutated))
    except TypeCheckError:
        return
    yield Mutant(hashlib.sha256(key.encode()).hexdigest()[:12], kind, operator, item.name, part, position,
                 (node or new).span.line or item.span.line, before, after, tuple(mutated))

"""AST node definitions and type metadata for Zeta v0.1."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Iterator, Optional

# Integer type domains
INT_BOUNDS: dict[str, tuple[int, int]] = {
    "i32": (-(2**31), 2**31 - 1),
    "u32": (0, 2**32 - 1),
    "i64": (-(2**63), 2**63 - 1),
    "u64": (0, 2**64 - 1),
}

ALL_INT_TYPES: frozenset[str] = frozenset({"int", "i32", "u32", "i64", "u64"})
FIXED_INT_TYPES: frozenset[str] = frozenset({"i32", "u32", "i64", "u64"})
SIGNED_FIXED_INT_TYPES: frozenset[str] = frozenset({"i32", "i64"})
UNSIGNED_FIXED_INT_TYPES: frozenset[str] = frozenset({"u32", "u64"})

FORBIDDEN_KEYWORDS: frozenset[str] = frozenset(
    {"assume", "unsafe", "sorry", "admit", "extern", "panic"}
)

BUILTIN_CALLS: frozenset[str] = frozenset({"len", "has_key", "get_or", "remove"})
RESERVED_BUILTINS: frozenset[str] = BUILTIN_CALLS | {"old", "result"}


@dataclass(frozen=True)
class Span:
    line: int
    col: int


# ---------------------------------------------------------------------------
# Types
# ---------------------------------------------------------------------------


class TypeNode:
    span: Span


@dataclass(frozen=True)
class PrimitiveType(TypeNode):
    name: str  # "int", "i64", "u64", "i32", "u32", "bool", "void"
    span: Span


@dataclass(frozen=True)
class ArrayType(TypeNode):
    elem: TypeNode
    span: Span


@dataclass(frozen=True)
class MapType(TypeNode):
    key: TypeNode
    val: TypeNode
    span: Span


@dataclass(frozen=True)
class StructType(TypeNode):
    name: str
    span: Span


def type_to_str(t: TypeNode) -> str:
    if isinstance(t, PrimitiveType):
        return t.name
    if isinstance(t, ArrayType):
        return f"Array<{type_to_str(t.elem)}>"
    if isinstance(t, MapType):
        return f"Map<{type_to_str(t.key)}, {type_to_str(t.val)}>"
    if isinstance(t, StructType):
        return t.name
    return repr(t)


def types_equal(a: TypeNode, b: TypeNode) -> bool:
    if isinstance(a, PrimitiveType) and isinstance(b, PrimitiveType):
        return a.name == b.name
    if isinstance(a, ArrayType) and isinstance(b, ArrayType):
        return types_equal(a.elem, b.elem)
    if isinstance(a, MapType) and isinstance(b, MapType):
        return types_equal(a.key, b.key) and types_equal(a.val, b.val)
    if isinstance(a, StructType) and isinstance(b, StructType):
        return a.name == b.name
    return False


def is_int_type(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name in ALL_INT_TYPES


def is_fixed_int_type(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name in FIXED_INT_TYPES


def is_bool_type(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name == "bool"


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------


class Expr:
    span: Span


@dataclass
class IntLit(Expr):
    value: int
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class BoolLit(Expr):
    value: bool
    span: Span


@dataclass
class VarExpr(Expr):
    name: str
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class UnaryOp(Expr):
    op: str  # "-", "!"
    operand: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class BinOp(Expr):
    op: str  # +, -, *, /, %, ==, !=, <, <=, >, >=, &&, ||, ==>
    left: Expr
    right: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class CallExpr(Expr):
    callee: str
    args: list[Expr]
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class IndexExpr(Expr):
    target: Expr
    index: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class FieldExpr(Expr):
    target: Expr
    field: str
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class StructLit(Expr):
    struct_name: str
    fields: list[tuple[str, Expr]]
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class ArrayLit(Expr):
    elements: list[Expr]
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class OldExpr(Expr):
    expr: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class CastExpr(Expr):
    expr: Expr
    target_type: TypeNode
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class QuantifierExpr(Expr):
    kind: str  # "forall" or "exists"
    binders: list[tuple[str, TypeNode]]
    body: Expr
    span: Span


@dataclass
class IfExpr(Expr):
    cond: Expr
    then_expr: Expr
    else_expr: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class EnumLit(Expr):
    enum_name: str
    variant: str
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class MatchArm:
    pattern: Optional[tuple[str, str]]  # (enum_name, variant) or None for wildcard `_`
    body: Expr
    span: Span


@dataclass
class MatchExpr(Expr):
    scrutinee: Expr
    arms: list[MatchArm]
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class MapLit(Expr):
    entries: list[tuple[Expr, Expr]]
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class ForbiddenExpr(Expr):
    keyword: str
    detail: str
    span: Span


# ---------------------------------------------------------------------------
# Statements
# ---------------------------------------------------------------------------


class Stmt:
    span: Span


@dataclass
class LetStmt(Stmt):
    name: str
    mutable: bool
    type_ann: Optional[TypeNode]
    value: Expr
    span: Span
    inferred_type: Optional[TypeNode] = field(default=None, repr=False, compare=False)


@dataclass
class AssignStmt(Stmt):
    target: Expr  # VarExpr, IndexExpr, or FieldExpr
    value: Expr
    span: Span


@dataclass
class IfStmt(Stmt):
    cond: Expr
    then_block: list[Stmt]
    else_block: Optional[list[Stmt]]
    span: Span


@dataclass
class WhileStmt(Stmt):
    cond: Expr
    invariants: list[Expr]
    decreases: Optional[Expr]
    body: list[Stmt]
    span: Span


@dataclass
class AssertStmt(Stmt):
    expr: Expr
    span: Span


@dataclass
class ReturnStmt(Stmt):
    value: Optional[Expr]
    span: Span


@dataclass
class ExprStmt(Stmt):
    expr: Expr
    span: Span


@dataclass
class ForbiddenStmt(Stmt):
    keyword: str
    detail: str
    span: Span


# ---------------------------------------------------------------------------
# Top-Level Items & Program
# ---------------------------------------------------------------------------


class Item:
    span: Span


@dataclass
class StructField:
    name: str
    type_ann: TypeNode
    span: Span


@dataclass
class StructDecl(Item):
    name: str
    fields: list[StructField]
    span: Span


@dataclass
class EnumDecl(Item):
    name: str
    variants: list[str]
    span: Span


@dataclass
class Param:
    name: str
    mutable: bool
    type_ann: TypeNode
    span: Span


@dataclass
class SpecFnDecl(Item):
    name: str
    params: list[Param]
    return_type: TypeNode
    requires: list[Expr]
    ensures: list[Expr]
    body: Expr
    span: Span
    decreases: Optional[Expr] = None  # a spec fn that calls itself has one


@dataclass
class FnDecl(Item):
    name: str
    params: list[Param]
    return_type: TypeNode
    requires: list[Expr]
    ensures: list[Expr]
    body: Optional[list[Stmt]]  # None for .zeta.spec declarations ending in ';'
    span: Span
    decreases: Optional[Expr] = None


@dataclass
class ForbiddenItem(Item):
    keyword: str
    detail: str
    span: Span


@dataclass
class Program:
    items: list[Item]
    source_path: Optional[str] = None


def syntax_nodes(roots: list[Any]) -> Iterator[Any]:
    stack: list[Any] = list(roots)
    while stack:
        node = stack.pop()
        if isinstance(node, (list, tuple)):
            stack.extend(node)
        elif isinstance(node, (Expr, Stmt, MatchArm)):
            yield node
            stack.extend(v for k, v in vars(node).items() if k not in ("inferred_type", "target_type", "type_ann"))


def expressions_in(roots: list[Any]) -> Iterator[Expr]:
    return (n for n in syntax_nodes(roots) if isinstance(n, Expr))


def spec_calls(roots: list[Any], spec_fns: dict[str, SpecFnDecl]) -> set[str]:
    """The spec fns that are needed to know what these expressions mean, also those that are only called by others."""
    found: set[str] = set()
    todo = [roots]
    while todo:
        for e in expressions_in(todo.pop()):
            if isinstance(e, CallExpr) and e.callee in spec_fns and e.callee not in found:
                found.add(e.callee)
                fn = spec_fns[e.callee]
                todo.append([fn.body, fn.requires, fn.ensures, fn.decreases])
    return found


def calls_itself(fn: SpecFnDecl) -> bool:
    return any(isinstance(e, CallExpr) and e.callee == fn.name for e in expressions_in([fn.body]))

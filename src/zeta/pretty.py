"""Print contract expressions back as Zeta source text (for receipts, guard messages and findings)."""

from __future__ import annotations

from zeta.ast_nodes import (
    ArrayLit,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
    EnumLit,
    Expr,
    FieldExpr,
    IfExpr,
    IndexExpr,
    IntLit,
    MapLit,
    MatchExpr,
    OldExpr,
    QuantifierExpr,
    StructLit,
    UnaryOp,
    VarExpr,
    type_to_str,
)

# Binding strength, weakest first. It mirrors the parse_* chain in parser.py.
_IMPLIES, _OR, _AND, _COMPARE, _ADD, _MUL, _CAST, _UNARY, _POSTFIX = range(9)
_BINARY: dict[str, int] = {
    "==>": _IMPLIES, "||": _OR, "&&": _AND,
    **dict.fromkeys(("==", "!=", "<", "<=", ">", ">="), _COMPARE),
    **dict.fromkeys(("+", "-"), _ADD), **dict.fromkeys(("*", "/", "%"), _MUL),
}


def format_expr(expr: Expr, context: int = _IMPLIES) -> str:
    """Zeta text that parses back to the same tree when it stands where `context` strength is expected."""
    text, strength = _render(expr)
    return f"({text})" if strength < context else text


def _render(e: Expr) -> tuple[str, int]:
    if isinstance(e, IntLit):
        return str(e.value), _POSTFIX if e.value >= 0 else _UNARY
    if isinstance(e, BoolLit):
        return ("true" if e.value else "false"), _POSTFIX
    if isinstance(e, VarExpr):
        return e.name, _POSTFIX
    if isinstance(e, UnaryOp):
        # A nested sign keeps its parentheses, so `-(-x)` never prints as `--x`.
        inner = _POSTFIX if isinstance(e.operand, UnaryOp) else _UNARY
        return e.op + format_expr(e.operand, inner), _UNARY
    if isinstance(e, BinOp):
        level = _BINARY[e.op]
        if e.op == "==>":  # the only right-associative operator
            left, right = level + 1, level
        elif level == _COMPARE:  # comparisons do not chain
            left, right = level + 1, level + 1
        else:
            left, right = level, level + 1
        return f"{format_expr(e.left, left)} {e.op} {format_expr(e.right, right)}", level
    if isinstance(e, CastExpr):
        return f"{format_expr(e.expr, _CAST)} as {type_to_str(e.target_type)}", _CAST
    if isinstance(e, CallExpr):
        return f"{e.callee}({', '.join(map(format_expr, e.args))})", _POSTFIX
    if isinstance(e, OldExpr):
        return f"old({format_expr(e.expr)})", _POSTFIX
    if isinstance(e, IndexExpr):
        return f"{format_expr(e.target, _POSTFIX)}[{format_expr(e.index)}]", _POSTFIX
    if isinstance(e, FieldExpr):
        return f"{format_expr(e.target, _POSTFIX)}.{e.field}", _POSTFIX
    if isinstance(e, ArrayLit):
        return f"[{', '.join(map(format_expr, e.elements))}]", _POSTFIX
    if isinstance(e, StructLit):
        fields = ", ".join(f"{name}: {format_expr(value)}" for name, value in e.fields)
        return f"{e.struct_name} {{ {fields} }}" if fields else f"{e.struct_name} {{}}", _POSTFIX
    if isinstance(e, QuantifierExpr):
        binders = ", ".join(f"{name}: {type_to_str(t)}" for name, t in e.binders)
        return f"{e.kind} |{binders}| {format_expr(e.body)}", _IMPLIES
    if isinstance(e, EnumLit):
        return f"{e.enum_name}::{e.variant}", _POSTFIX
    if isinstance(e, MapLit):
        entries = ", ".join(f"{format_expr(k)}: {format_expr(v)}" for k, v in e.entries)
        return (f"Map {{ {entries} }}" if entries else "Map {}"), _POSTFIX
    if isinstance(e, MatchExpr):
        arms = ", ".join(
            f"{'_' if a.pattern is None else f'{a.pattern[0]}::{a.pattern[1]}'} => {format_expr(a.body)}"
            for a in e.arms
        )
        return f"match {format_expr(e.scrutinee)} {{ {arms} }}", _IMPLIES
    if isinstance(e, IfExpr):
        # Struct literals are not allowed bare in a condition, so the condition always gets parentheses.
        return f"if ({format_expr(e.cond)}) {{ {format_expr(e.then_expr)} }} else {{ {format_expr(e.else_expr)} }}", _IMPLIES
    raise TypeError(f"Cannot print expression: {e!r}")

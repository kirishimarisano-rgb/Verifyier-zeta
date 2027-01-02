"""Built-in build plugin `boundary-guard`: runtime `requires` checks at the entry of the generated module.

For every fn of the locked contract it appends `checked_<fn>`, which evaluates all requires clauses and only
then calls the verified function. Python raises ValueError; Rust returns Err(&'static str).

A guard may refuse too much but must never let a violation through:
  - a clause that has no finite executable form fails the build, it is never dropped;
  - arithmetic is exact in Python and checked i128 in Rust, where overflow refuses the call;
  - the total number of quantifier steps per call is capped, so a hostile length cannot hang the caller.

The verified code is not touched. The guard itself is generated, not proved.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayLit,
    ArrayType,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
    EnumDecl,
    EnumLit,
    Expr,
    FieldExpr,
    FnDecl,
    IfExpr,
    IndexExpr,
    IntLit,
    MapLit,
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
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    calls_itself,
    is_bool_type,
    type_to_str,
)
from zeta.codegen import _RS_BORROW_MUT, _RS_BTREEMAP, _RS_CLONE, _RS_PRIM, _RS_USIZE, _RS_VEC, PythonCodegen, RustCodegen, _accept_owned_argument, _is_void
from zeta.plugins import Finding, PluginContext, PluginOutput
from zeta.pretty import format_expr

MAX_GUARD_STEPS = 50_000_000
MAX_GUARD_DEPTH = 250  # calls of a recursive spec fn inside each other, so that a guard never runs out of stack
_I128_MAX = 2**127 - 1


class NotExecutable(Exception):
    def __init__(self, message: str, span: Span) -> None:
        super().__init__(message)
        self.span = span


def guard_name(fn_name: str) -> str:
    return f"checked_{fn_name}"


# ---------------------------------------------------------------------------
# Finite ranges for quantifiers
# ---------------------------------------------------------------------------


@dataclass
class Near:
    """Enough numbers to decide about all numbers.

    The bound variable is only used as a key of `maps` and in comparisons with `points`. Then nothing can tell two numbers
    apart that lie between the same two neighbours among all these keys and points. So it is enough to try each of them,
    and the number before and after it."""

    points: list[Expr] = field(default_factory=list)
    maps: list[Expr] = field(default_factory=list)
    low: int | None = None  # the ends of the type of the bound variable
    high: int | None = None


@dataclass
class Loop:
    """What a bound variable runs through. Values that do not pass all `filters` are left out.

    Either `values` lists everything (bool as Python values, enums as 'Enum::Variant'), or it is every key of the map
    `keys`, or `max(lowers) .. min(uppers)` (upper ends exclusive), or the numbers around every one of `near`."""

    name: str
    values: list[bool] | list[str] | None = None
    keys: Expr | None = None
    near: Near | None = None
    lowers: list[Expr] = field(default_factory=list)
    uppers: list[Expr] = field(default_factory=list)
    filters: list[Expr] = field(default_factory=list)


def _conjuncts(e: Expr) -> list[Expr]:
    return _conjuncts(e.left) + _conjuncts(e.right) if isinstance(e, BinOp) and e.op == "&&" else [e]


def _names(e: Expr) -> set[str]:
    found: set[str] = set()
    stack: list[object] = [e]
    while stack:
        node = stack.pop()
        if isinstance(node, VarExpr):
            found.add(node.name)
        elif isinstance(node, (list, tuple)):
            stack.extend(node)
        elif isinstance(node, Expr):
            stack.extend(vars(node).values())
    return found


def _parts(e: Expr) -> list[Expr]:
    """The expressions directly inside `e`."""
    found: list[Expr] = []
    stack: list[object] = list(vars(e).values())
    while stack:
        node = stack.pop()
        if isinstance(node, Expr):
            found.append(node)
        elif isinstance(node, (list, tuple)):
            stack.extend(node)
        elif isinstance(node, MatchArm):
            stack.append(node.body)
    return found


def _shift(e: Expr, op: str, offset: Expr) -> Expr:
    return e if isinstance(offset, IntLit) and offset.value == 0 else BinOp(op, e, offset, e.span)


def plan_loops(q: QuantifierExpr, enums: Mapping[str, EnumDecl]) -> tuple[list[Expr], list[Loop], Expr]:
    """Split a quantifier into (conditions without binders, nested loops, remaining body).

    Ranges come only from the conditions that guard the body: values outside them make `forall` instances
    true and `exists` instances false, so they need no visit. Every condition is still evaluated as a filter.
    """
    conditions: list[Expr] = []
    body: Expr = q.body
    if q.kind == "forall":
        while isinstance(body, BinOp) and body.op == "==>":
            conditions += _conjuncts(body.left)
            body = body.right
    else:
        conditions, body = _conjuncts(body), BoolLit(True, q.span)

    types = dict(q.binders)
    unbound = set(types)

    def offset_of(e: Expr, name: str) -> Expr | None:
        """The E in `name + E`, when `e` has that shape and E uses no unbound variable."""
        if isinstance(e, VarExpr) and e.name == name:
            return IntLit(0, e.span)
        if isinstance(e, CastExpr):
            return offset_of(e.expr, name)
        if isinstance(e, BinOp) and e.op in ("+", "-"):
            if not _names(e.right) & unbound and (left := offset_of(e.left, name)) is not None:
                return BinOp(e.op, left, e.right, e.span)
            if e.op == "+" and not _names(e.left) & unbound and (right := offset_of(e.right, name)) is not None:
                return BinOp("+", right, e.left, e.span)
        return None

    def ends(name: str, upper: bool, visiting: frozenset[str] = frozenset()) -> list[Expr]:
        """Inclusive lower or exclusive upper ends for `name` that follow from the conditions."""
        found: list[Expr] = []
        for c in conditions:
            if not isinstance(c, BinOp) or c.op not in ("<", "<=", ">", ">=", "=="):
                continue
            strict = c.op in ("<", ">")
            pairs = [(c.right, c.left)] if c.op in (">", ">=") else [(c.left, c.right)]
            if c.op == "==":
                pairs.append((c.right, c.left))
            for small, big in pairs:
                mine, other = (small, big) if upper else (big, small)
                offset = offset_of(mine, name)
                if offset is None or isinstance(other, BoolLit):
                    continue
                if not _names(other) & unbound:
                    # name + E < T  =>  name < T - E;   T <= name + E  =>  name >= T - E
                    end = _shift(other, "-", offset)
                    found.append(end if strict == upper else BinOp("+", end, IntLit(1, c.span), c.span))
                elif isinstance(other, VarExpr) and other.name != name and other.name not in visiting:
                    # Chain through another variable of the same quantifier: i <= j && j < n gives i < n.
                    found += [_shift(end, "-", offset) for end in ends(other.name, upper, visiting | {name})]
        t = types[name]
        if isinstance(t, PrimitiveType) and t.name in INT_BOUNDS:
            lo, hi = INT_BOUNDS[t.name]
            # The type's own end only counts where it is short: "every u32 from 0" is a range, "every i64" is not.
            if found or (not upper and lo == 0):
                found.append(IntLit(hi + 1 if upper else lo, q.span))
        return found

    def map_with(name: str) -> Expr | None:
        """A map that contains `name`, if one of the conditions says so."""
        for c in conditions:
            if isinstance(c, CallExpr) and c.callee == "has_key" and isinstance(c.args[1], VarExpr) and c.args[1].name == name:
                if not _names(c.args[0]) & unbound:
                    return c.args[0]
        return None

    def near(name: str) -> Near | None:
        found = Near()

        def is_name(e: Expr) -> bool:
            while isinstance(e, CastExpr) and isinstance(e.target_type, PrimitiveType) and e.target_type.name == "int":
                e = e.expr
            return isinstance(e, VarExpr) and e.name == name

        def same_between(e: Expr, before: bool = False) -> bool:
            """Has `e` the same value, or none, for all numbers between two neighbours?"""
            if name not in _names(e):
                return True
            if isinstance(e, BinOp) and e.op in ("==", "!=", "<", "<=", ">", ">="):
                for mine, other in ((e.left, e.right), (e.right, e.left)):
                    if is_name(mine) and not _names(other) & unbound:
                        found.points.append(OldExpr(other, e.span) if before else other)
                        return True
            key = e.args[1] if isinstance(e, CallExpr) and e.callee in ("has_key", "get_or") else e.index if isinstance(e, IndexExpr) else None
            if key is not None and is_name(key):
                where = e.args[0] if isinstance(e, CallExpr) else e.target
                if _names(where) & unbound or not isinstance(where.inferred_type, MapType):
                    return False
                found.maps.append(OldExpr(where, e.span, inferred_type=where.inferred_type) if before else where)
                return not isinstance(e, CallExpr) or all(same_between(a, before) for a in e.args[2:])
            if isinstance(e, (VarExpr, QuantifierExpr)):
                return False
            return all(same_between(p, before or isinstance(e, OldExpr)) for p in _parts(e))

        t = types[name]
        if not isinstance(t, PrimitiveType) or not same_between(q.body) or not found.maps:
            return None  # without a map this is a statement about all numbers: give it a range
        if t.name in INT_BOUNDS:
            found.low, found.high = INT_BOUNDS[t.name]
        return found

    def take(conditions_left: list[Expr]) -> list[Expr]:
        ready = [c for c in conditions_left if not _names(c) & unbound]
        conditions_left[:] = [c for c in conditions_left if _names(c) & unbound]
        return ready

    waiting = list(conditions)
    outside = take(waiting)
    loops: list[Loop] = []
    while unbound:
        for name in (n for n, _ in q.binders if n in unbound):
            t = types[name]
            if is_bool_type(t):
                loop = Loop(name, [False, True])
                break
            if isinstance(t, StructType) and t.name in enums:
                loop = Loop(name, [f"{t.name}::{v}" for v in enums[t.name].variants])
                break
            if (keys := map_with(name)) is not None:
                loop = Loop(name, keys=keys)
                if isinstance(t, PrimitiveType) and t.name in INT_BOUNDS:  # the keys may have a wider type
                    lo, hi = INT_BOUNDS[t.name]
                    low: Expr = UnaryOp("-", IntLit(-lo, q.span), q.span) if lo < 0 else IntLit(lo, q.span)
                    waiting += [BinOp("<=", low, VarExpr(name, q.span), q.span), BinOp("<=", VarExpr(name, q.span), IntLit(hi, q.span), q.span)]
                break
            if not isinstance(t, PrimitiveType):
                raise NotExecutable(f"quantifier over '{name}: {type_to_str(t)}' has no finite range", q.span)
            loop = Loop(name, lowers=ends(name, False), uppers=ends(name, True))
            if loop.lowers and loop.uppers:
                break
            if (around := near(name)) is not None:
                loop = Loop(name, near=around)
                break
        else:
            raise NotExecutable(
                f"no finite range for {', '.join(sorted(unbound))}; write forall |k: int| lo <= k && k < hi ==> ...", q.span)
        unbound.remove(loop.name)
        loop.filters = take(waiting)
        loops.append(loop)
    return outside, loops, body


# ---------------------------------------------------------------------------
# Python
# ---------------------------------------------------------------------------

_PY_RUNTIME = '''
# ---------------------------------------------------------------------------
# Runtime entry guards: checked_<fn> tests every requires clause, then calls the verified fn.
# This section is generated, not proved.
# ---------------------------------------------------------------------------
import builtins as _zeta_builtins


def _zeta_guard_undefined(what):
    raise _zeta_builtins.ValueError("Precondition violated: " + what)


def _zeta_guard_at(array, index):
    if _zeta_builtins.isinstance(array, _zeta_builtins.dict):
        if index not in array:
            _zeta_guard_undefined("map key not present")
        return array[index]
    if not 0 <= index < _zeta_builtins.len(array):
        _zeta_guard_undefined("array index out of range")
    return array[index]


def _zeta_guard_nonzero(divisor):
    if divisor == 0:
        _zeta_guard_undefined("division by zero")
    return divisor


def _zeta_guard_range(steps, lowers, uppers):
    low, high = _zeta_builtins.max(lowers), _zeta_builtins.min(uppers)
    steps[0] -= _zeta_builtins.max(0, high - low)
    if steps[0] < 0:
        _zeta_guard_undefined("too many cases to check at run time")
    return _zeta_builtins.range(low, high)


def _zeta_guard_each(steps, values):
    steps[0] -= _zeta_builtins.len(values)
    if steps[0] < 0:
        _zeta_guard_undefined("too many cases to check at run time")
    return _zeta_builtins.list(values)


def _zeta_guard_near(steps, points, maps, low, high):
    found = {0}
    for point in _zeta_builtins.sum(maps, points):
        found.update((point - 1, point, point + 1))
    return _zeta_guard_each(steps, [v for v in found if (low is None or low <= v) and (high is None or v <= high)])


def _zeta_guard_enter(steps, depth):
    steps[0] -= 1
    if steps[0] < 0 or depth > @DEPTH@:
        _zeta_guard_undefined("too many cases to check at run time")


def _zeta_guard_mismatch(name):
    _zeta_guard_undefined("parameter '" + name + "' does not have its declared type")


def _zeta_guard_scalar(name, value, shape):
    kind = shape[0]
    if kind == "enum":
        cls = _zeta_guard_enums[shape[1]]
        if _zeta_builtins.type(value) is not cls:
            _zeta_guard_mismatch(name)
        return value
    if (_zeta_builtins.type(value) is not (_zeta_builtins.bool if kind == "bool" else _zeta_builtins.int)
            or kind == "fixed" and not shape[1] <= value <= shape[2]):
        _zeta_guard_mismatch(name)
    return value


def _zeta_guard_copy(name, value, shape):
    """Validate a by-value argument and return a private copy, so nobody can change it after the check."""
    kind = shape[0]
    if kind == "array":
        if _zeta_builtins.type(value) is not _zeta_builtins.list:
            _zeta_guard_mismatch(name)
        return [_zeta_guard_copy(name, item, shape[1]) for item in value]
    if kind == "map":
        if _zeta_builtins.type(value) is not _zeta_builtins.dict:
            _zeta_guard_mismatch(name)
        return {_zeta_guard_copy(name, k, shape[1]): _zeta_guard_copy(name, v, shape[2]) for k, v in value.items()}
    if kind == "struct":
        cls, fields = _zeta_guard_structs[shape[1]]
        if _zeta_builtins.type(value) is not cls:
            _zeta_guard_mismatch(name)
        return cls(*[_zeta_guard_copy(name, _zeta_builtins.getattr(value, key, None), item) for key, item in fields])
    return _zeta_guard_scalar(name, value, shape)


def _zeta_guard_mut(name, value, shape, seen):
    """Validate an argument that is written through. No list or struct in it may be reachable twice."""
    kind = shape[0]
    if _zeta_builtins.type(value) is _zeta_ref:
        if _zeta_builtins.id(value) in seen:
            _zeta_guard_undefined("mut parameter '" + name + "' shares its _zeta_ref with another one")
        seen[_zeta_builtins.id(value)] = value
        value = value.value
    elif kind not in ("array", "struct", "map"):
        _zeta_guard_undefined("mut parameter '" + name + "' must be a _zeta_ref")
    pending = [(value, shape)]
    while pending:
        item, shape = pending.pop()
        kind = shape[0]
        if kind not in ("array", "struct", "map"):
            _zeta_guard_scalar(name, item, shape)
            continue
        if _zeta_builtins.id(item) in seen:
            _zeta_guard_undefined("mut parameter '" + name + "' uses one object in two places")
        seen[_zeta_builtins.id(item)] = item
        if kind == "array":
            if _zeta_builtins.type(item) is not _zeta_builtins.list:
                _zeta_guard_mismatch(name)
            pending.extend((element, shape[1]) for element in item)
        elif kind == "map":
            if _zeta_builtins.type(item) is not _zeta_builtins.dict:
                _zeta_guard_mismatch(name)
            for k, v in item.items():
                pending.append((k, shape[1]))
                pending.append((v, shape[2]))
        else:
            cls, fields = _zeta_guard_structs[shape[1]]
            if _zeta_builtins.type(item) is not cls:
                _zeta_guard_mismatch(name)
            pending.extend((_zeta_builtins.getattr(item, key, None), field) for key, field in fields)
    return value
'''


def _depth(callee: SpecFnDecl, emitting: str, number: str = "") -> list[str]:
    """What a recursive spec fn is told about how deep it is."""
    return ([f"_zeta_depth + 1{number}"] if callee.name == emitting else [f"0{number}"]) if calls_itself(callee) else []


class _PythonGuard:
    def __init__(self, program: Program, spec_fns: dict[str, SpecFnDecl]) -> None:
        self.gen = PythonCodegen(program, "", "")
        self.spec_fns = spec_fns
        self.emitting = ""  # the spec fn that is being written
        self.needed: dict[str, None] = {}

    def shape(self, t: TypeNode) -> str:
        if isinstance(t, ArrayType):
            return f"('array', {self.shape(t.elem)})"
        if isinstance(t, MapType):
            return f"('map', {self.shape(t.key)}, {self.shape(t.val)})"
        if isinstance(t, StructType):
            if t.name in self.gen.enums:
                return f"('enum', {t.name!r})"
            return f"('struct', {t.name!r})"
        assert isinstance(t, PrimitiveType)
        if t.name in INT_BOUNDS:
            return f"('fixed', {INT_BOUNDS[t.name][0]}, {INT_BOUNDS[t.name][1]})"
        return f"('{t.name}',)"

    def struct_table(self) -> str:
        rows = [
            f"    {s.name!r}: ({self.gen._py_struct(s.name)}, ({''.join(f'({self.gen._py_ident(f.name)!r}, {self.shape(f.type_ann)}), ' for f in s.fields)})),"
            for s in self.gen.structs.values()]
        erows = [f"    {e.name!r}: {self.gen._py_struct(e.name)}," for e in self.gen.enums.values()]
        return "\n".join(["_zeta_guard_structs = {", *rows, "}", "_zeta_guard_enums = {", *erows, "}"])

    @staticmethod
    def var(name: str) -> str:
        return f"_zeta_v_{name}"

    def expr(self, e: Expr) -> str:
        if isinstance(e, IntLit):
            return str(e.value)
        if isinstance(e, BoolLit):
            return "True" if e.value else "False"
        if isinstance(e, VarExpr):
            return self.var(e.name)
        if isinstance(e, CastExpr):
            return self.expr(e.expr)  # contracts are proved to cast only values that fit
        if isinstance(e, UnaryOp):
            return f"(not {self.expr(e.operand)})" if e.op == "!" else f"(-{self.expr(e.operand)})"
        if isinstance(e, BinOp):
            left, right = self.expr(e.left), self.expr(e.right)
            if e.op == "==>":
                return f"((not {left}) or {right})"
            if e.op in ("&&", "||"):
                return f"({left} {'and' if e.op == '&&' else 'or'} {right})"
            if e.op in ("/", "%"):
                return f"_zeta_t{'div' if e.op == '/' else 'rem'}({left}, _zeta_guard_nonzero({right}))"
            return f"({left} {e.op} {right})"
        if isinstance(e, IndexExpr):
            return f"_zeta_guard_at({self.expr(e.target)}, {self.expr(e.index)})"
        if isinstance(e, FieldExpr):
            return f"{self.expr(e.target)}.{self.gen._py_ident(e.field)}"
        if isinstance(e, StructLit):
            fields = ", ".join(f"{self.gen._py_ident(name)}={self.expr(value)}" for name, value in e.fields)
            return f"{self.gen._py_struct(e.struct_name)}({fields})"
        if isinstance(e, ArrayLit):
            return f"[{', '.join(map(self.expr, e.elements))}]"
        if isinstance(e, EnumLit):
            return self.gen._py_variant(e.enum_name, e.variant)
        if isinstance(e, MapLit):
            return f"{{{', '.join(f'{self.expr(k)}: {self.expr(v)}' for k, v in e.entries)}}}"
        if isinstance(e, MatchExpr):
            body_str = self.expr(e.arms[-1].body)
            for arm in reversed(e.arms[:-1]):
                assert arm.pattern is not None
                body_str = f"({self.expr(arm.body)} if (_zeta_gm == {self.gen._py_variant(*arm.pattern)}) else {body_str})"
            return f"(lambda _zeta_gm: {body_str})({self.expr(e.scrutinee)})"
        if isinstance(e, IfExpr):
            return f"({self.expr(e.then_expr)} if {self.expr(e.cond)} else {self.expr(e.else_expr)})"
        if isinstance(e, CallExpr):
            args = ", ".join(map(self.expr, e.args))
            if e.callee == "len":
                return f"_zeta_builtins.len({args})"
            if e.callee == "has_key":
                return f"({self.expr(e.args[1])} in {self.expr(e.args[0])})"
            if e.callee == "get_or":
                return f"({self.expr(e.args[0])}.get({self.expr(e.args[1])}, {self.expr(e.args[2])}))"
            if e.callee == "remove":
                return ("(lambda _zeta_mm, _zeta_mk: {_zeta_k: _zeta_v for _zeta_k, _zeta_v in _zeta_mm.items() if _zeta_k != _zeta_mk})"
                        f"({self.expr(e.args[0])}, {self.expr(e.args[1])})")
            self.needed[e.callee] = None
            return f"_zeta_spec_{e.callee}({', '.join(['_zeta_steps', *_depth(self.spec_fns[e.callee], self.emitting), *([args] if args else [])])})"
        if isinstance(e, QuantifierExpr):
            outside, loops, body = plan_loops(e, self.gen.enums)
            clauses = []
            for loop in loops:
                if loop.values is not None:
                    source = f"_zeta_guard_each(_zeta_steps, [{', '.join(map(self.constant, loop.values))}])"
                elif loop.keys is not None:
                    source = f"_zeta_guard_each(_zeta_steps, {self.expr(loop.keys)})"
                elif loop.near is not None:
                    points = ", ".join(map(self.expr, loop.near.points))
                    lists = ", ".join(f"_zeta_builtins.list({self.expr(m)})" for m in loop.near.maps)
                    source = f"_zeta_guard_near(_zeta_steps, [{points}], [{lists}], {loop.near.low}, {loop.near.high})"
                else:
                    source = (f"_zeta_guard_range(_zeta_steps, ({', '.join(map(self.expr, loop.lowers))},), "
                              f"({', '.join(map(self.expr, loop.uppers))},))")
                clauses.append(f"for {self.var(loop.name)} in {source}" + "".join(f" if {self.expr(c)}" for c in loop.filters))
            each = f"_zeta_builtins.{'all' if e.kind == 'forall' else 'any'}({self.expr(body)} {' '.join(clauses)})"
            if not outside:
                return each
            condition = " and ".join(map(self.expr, outside))
            return f"((not ({condition})) or {each})" if e.kind == "forall" else f"({condition} and {each})"
        raise NotExecutable(f"cannot evaluate `{format_expr(e)}` at run time", e.span)

    def constant(self, value: bool | str) -> str:
        return str(value) if isinstance(value, bool) else self.gen._py_variant(*value.split("::"))

    def spec_fn(self, spec: SpecFnDecl) -> str:
        recursive, self.emitting = calls_itself(spec), spec.name
        params = ", ".join(["_zeta_steps", *(["_zeta_depth"] if recursive else []), *[self.var(p.name) for p in spec.params]])
        enter = "    _zeta_guard_enter(_zeta_steps, _zeta_depth)\n" if recursive else ""
        return f"def _zeta_spec_{spec.name}({params}):\n{enter}    return {self.expr(spec.body)}\n"

    def wrapper(self, fn: FnDecl, clauses: list[tuple[str, str]]) -> str:
        gen = self.gen
        lines = []
        params = ", ".join(["_zeta_steps", *[self.var(p.name) for p in fn.params]])
        for i, (code, _) in enumerate(clauses):
            lines += [f"def _zeta_guard_{fn.name}_{i}({params}):", f"    return {code}", ""]
        signature = ", ".join(f"{gen._py_param(p.name)}: {gen._py_type(p.type_ann)}" for p in fn.params)
        lines += [f"def {guard_name(fn.name)}({signature}) -> {gen._py_type(fn.return_type)}:"]
        if any(p.mutable for p in fn.params):
            lines.append("    _zeta_shared = {}")
        for i, p in enumerate(fn.params):
            name = gen._py_param(p.name)
            check, shared = ("_zeta_guard_mut", ", _zeta_shared") if p.mutable else ("_zeta_guard_copy", "")
            lines.append(f"    _zeta_arg_{i} = {check}({name!r}, {name}, {self.shape(p.type_ann)}{shared})")
        args = ", ".join(["_zeta_steps", *[f"_zeta_arg_{i}" for i in range(len(fn.params))]])
        if clauses:
            lines.append(f"    _zeta_steps = [{MAX_GUARD_STEPS}]")
        for i, (_, text) in enumerate(clauses):
            lines += [f"    if not _zeta_guard_{fn.name}_{i}({args}):",
                      f"        _zeta_guard_undefined({text!r})"]
        passed = [gen._py_param(p.name) if p.mutable else f"_zeta_arg_{i}" for i, p in enumerate(fn.params)]
        lines += [f"    return {gen._py_ident(fn.name)}({', '.join(passed)})", ""]
        return "\n".join(lines)

    def assemble(self, spec_fns: list[str], wrappers: list[str]) -> str:
        return "\n".join([_PY_RUNTIME.replace("@DEPTH@", str(MAX_GUARD_DEPTH)), "", self.struct_table(), "", *["\n" + part for part in [*spec_fns, *wrappers]]]).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Rust
# ---------------------------------------------------------------------------

_SOME, _NONE = "::std::option::Option::Some", "::std::option::Option::None"
_ERR, _OK = "::std::result::Result::Err", "::std::result::Result::Ok"
_I128, _BOOL = _RS_PRIM + "i128", _RS_PRIM + "bool"
_STEPS = f"&::std::cell::Cell<{_I128}>"

_RS_RUNTIME = f'''
// ---------------------------------------------------------------------------
// Runtime entry guards: checked_<fn> tests every requires clause, then calls the verified fn.
// This section is generated, not proved. Contract arithmetic runs in checked i128; None means "cannot tell".
// ---------------------------------------------------------------------------
fn _zeta_guard_at<T>(array: &[T], index: {_I128}) -> ::std::option::Option<&T> {{
    array.get(<{_RS_USIZE} as ::std::convert::TryFrom<{_I128}>>::try_from(index).ok()?)
}}

fn _zeta_guard_charge(steps: {_STEPS}, count: {_RS_USIZE}) -> ::std::option::Option<()> {{
    steps.set(steps.get().checked_sub(count as {_I128})?);
    if steps.get() < 0 {{ {_NONE} }} else {{ {_SOME}(()) }}
}}

fn _zeta_guard_range(steps: {_STEPS}, lowers: &[{_I128}], uppers: &[{_I128}]) -> ::std::option::Option<::std::ops::Range<{_I128}>> {{
    let low = *lowers.iter().max()?;
    let high = *uppers.iter().min()?;
    if low < high {{
        self::_zeta_guard_charge(steps, <{_RS_USIZE} as ::std::convert::TryFrom<{_I128}>>::try_from(high.checked_sub(low)?).ok()?)?;
    }}
    {_SOME}(low..high)
}}
'''


_RS_NEAR = f'''
fn _zeta_guard_near(steps: {_STEPS}, points: {_RS_VEC}<{_I128}>, low: {_I128}, high: {_I128}) -> ::std::option::Option<{_RS_VEC}<{_I128}>> {{
    let mut found: {_RS_VEC}<{_I128}> = {_RS_VEC}::new();
    found.push(0);
    for point in points {{
        for value in [point.saturating_sub(1), point, point.saturating_add(1)] {{
            if low <= value && value <= high {{
                found.push(value);
            }}
        }}
    }}
    self::_zeta_guard_charge(steps, found.len())?;
    {_SOME}(found)
}}
'''


class _RustGuard:
    """Scalars become i128 or bool values, arrays and structs become references (`ref`)."""

    def __init__(self, program: Program, spec_fns: dict[str, SpecFnDecl]) -> None:
        self.gen = RustCodegen(program, "", "")
        self.proved = False  # call proved_<fn> instead of <fn>
        self.consumed: set[tuple[str, str]] = set()  # the parameters that proved_<fn> takes by value
        self.spec_fns = spec_fns
        self.emitting = ""  # the spec fn that is being written
        self.needed: dict[str, None] = {}
        self._labels = 0
        self._near = False

    @staticmethod
    def var(name: str) -> str:
        return f"_zeta_v_{name}"

    def _is_enum(self, t: object) -> bool:
        return isinstance(t, StructType) and t.name in self.gen.enums

    def _is_aggregate(self, t: object) -> bool:
        return isinstance(t, (ArrayType, MapType)) or (isinstance(t, StructType) and t.name not in self.gen.enums)

    def _value(self, place: str, t: TypeNode | None) -> str:
        """Read a scalar place (already dereferenced) in the guard's own domain."""
        return place if (t is not None and (is_bool_type(t) or self._is_enum(t))) else f"({place} as {_I128})"

    def owned(self, e: Expr, t: TypeNode) -> str:
        if self._is_aggregate(t):
            return f"{_RS_CLONE}({self.ref(e)})"
        if is_bool_type(t) or self._is_enum(t):
            return self.expr(e)
        return f"<{self.gen._rs_type(t)} as ::std::convert::TryFrom<{_I128}>>::try_from({self.expr(e)}).ok()?"

    def ref(self, e: Expr) -> str:
        """An expression of type &T for an array, map, or struct."""
        if isinstance(e, VarExpr):
            return self.var(e.name)
        if isinstance(e, FieldExpr):
            return f"(&({self.ref(e.target)}).{self.gen._rs_ident(e.field)})"
        if isinstance(e, IndexExpr):
            target_t = getattr(e.target, "inferred_type", None)
            if isinstance(target_t, MapType):
                return f"({self.ref(e.target)}).get(&({self.owned(e.index, target_t.key)}))?"
            return f"self::_zeta_guard_at({self.ref(e.target)}, {self.expr(e.index)})?"
        t = getattr(e, "inferred_type", None)
        if isinstance(e, StructLit):
            types = {f.name: f.type_ann for f in self.gen.structs[e.struct_name].fields}
            fields = ", ".join(f"{self.gen._rs_ident(name)}: {self.owned(value, types[name])}" for name, value in e.fields)
            return f"(&{self.gen._rs_ident(e.struct_name)} {{ {fields} }})"
        if isinstance(e, ArrayLit) and isinstance(t, ArrayType):
            items = ", ".join(self.owned(item, t.elem) for item in e.elements)
            return f"(&{{ let _zeta_items: {self.gen._rs_type(t)} = ::std::vec![{items}]; _zeta_items }})"
        if isinstance(e, MapLit) and isinstance(t, MapType):
            inserts = " ".join(f"_zeta_items.insert({self.owned(k, t.key)}, {self.owned(v, t.val)});" for k, v in e.entries)
            return f"(&{{ let mut _zeta_items: {self.gen._rs_type(t)} = {_RS_BTREEMAP}::new(); {inserts} _zeta_items }})"
        if isinstance(e, IfExpr):
            return (f"(&(if {self.expr(e.cond)} {{ {_RS_CLONE}({self.ref(e.then_expr)}) }} "
                    f"else {{ {_RS_CLONE}({self.ref(e.else_expr)}) }}))")
        if isinstance(e, MatchExpr) and t is not None:
            return f"(&{self._match(e, lambda body: self.owned(body, t))})"
        if isinstance(e, CallExpr) and e.callee == "get_or" and t is not None:
            return f"(&{self._lookup(e, f'{_RS_CLONE}(_zeta_mv)', self.owned(e.args[2], t))})"
        if isinstance(e, CallExpr) and e.callee == "remove":
            return (f"(&{{ let mut _zeta_items = {_RS_CLONE}({self.ref(e.args[0])}); "
                    f"if let {_SOME}(_zeta_mk) = {self._key(e)} {{ _zeta_items.remove(&_zeta_mk); }} _zeta_items }})")
        if isinstance(e, CallExpr):
            return f"(&{self._call(e)})"
        raise NotExecutable(f"cannot evaluate `{format_expr(e)}` at run time", e.span)

    def _match(self, e: MatchExpr, body: Callable[[Expr], str]) -> str:
        arms = ", ".join(f"{'_' if a.pattern is None else self._variant(*a.pattern)} => {{ {body(a.body)} }}" for a in e.arms)
        return f"(match ({self.expr(e.scrutinee)}) {{ {arms} }})"

    def _variant(self, enum: str, variant: str) -> str:
        return f"{self.gen._rs_ident(enum)}::{self.gen._rs_ident(variant)}"

    def _key(self, e: CallExpr) -> str:
        """The second argument, as an Option: a number that is no value of the key type is not a key of any map."""
        mt = e.args[0].inferred_type
        assert isinstance(mt, MapType)
        key = self.expr(e.args[1])
        if isinstance(mt.key, PrimitiveType) and not is_bool_type(mt.key):
            return f"<{self.gen._rs_type(mt.key)} as ::std::convert::TryFrom<{_I128}>>::try_from({key}).ok()"
        return f"{_SOME}({key})"

    def _lookup(self, e: CallExpr, found: str, missing: str) -> str:
        """`found` may use the reference _zeta_mv."""
        return (f"(match ({self.ref(e.args[0])}, {self._key(e)}) {{ (_zeta_mm, _zeta_mk) => "
                f"match _zeta_mk.as_ref().and_then(|_zeta_q| _zeta_mm.get(_zeta_q)) {{ {_SOME}(_zeta_mv) => {{ {found} }}, {_NONE} => {{ {missing} }} }} }})")

    def _call(self, e: CallExpr) -> str:
        self.needed[e.callee] = None
        spec = self.spec_fns[e.callee]
        args = _depth(spec, self.emitting, "i128") + [self.ref(a) if self._is_aggregate(p.type_ann) else self.expr(a) for a, p in zip(e.args, spec.params)]
        return f"self::_zeta_spec_{e.callee}({', '.join(['_zeta_steps', *args])})?"

    def expr(self, e: Expr) -> str:
        t = getattr(e, "inferred_type", None)
        if isinstance(e, IntLit):
            if e.value > _I128_MAX:
                raise NotExecutable(f"the constant {e.value} does not fit the i128 arithmetic of the Rust guard", e.span)
            return f"{e.value}i128"
        if isinstance(e, BoolLit):
            return "true" if e.value else "false"
        if isinstance(e, VarExpr):
            return self.var(e.name)
        if isinstance(e, FieldExpr):
            return self._value(f"({self.ref(e.target)}).{self.gen._rs_ident(e.field)}", t)
        if isinstance(e, IndexExpr):
            target_t = getattr(e.target, "inferred_type", None)
            if isinstance(target_t, MapType):
                return self._value(f"(*({self.ref(e.target)}).get(&({self.owned(e.index, target_t.key)}))?)", t)
            return self._value(f"(*self::_zeta_guard_at({self.ref(e.target)}, {self.expr(e.index)})?)", t)
        if isinstance(e, EnumLit):
            return self._variant(e.enum_name, e.variant)
        if isinstance(e, MatchExpr):
            return self._match(e, self.expr)
        if isinstance(e, CastExpr):
            return self.expr(e.expr)  # contracts are proved to cast only values that fit
        if isinstance(e, UnaryOp):
            # The positive magnitude of i128::MIN cannot be emitted as an i128 literal.
            if e.op == "-" and isinstance(e.operand, IntLit) and e.operand.value == _I128_MAX + 1:
                return f"{_I128}::MIN"
            return f"(!{self.expr(e.operand)})" if e.op == "!" else f"({self.expr(e.operand)}).checked_neg()?"
        if isinstance(e, BinOp):
            if e.op in ("==", "!=") and self._is_aggregate(getattr(e.left, "inferred_type", None)):
                return f"(*{self.ref(e.left)} {e.op} *{self.ref(e.right)})"
            left, right = self.expr(e.left), self.expr(e.right)
            if e.op == "==>":
                return f"(!{left} || {right})"
            if method := {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}.get(e.op):
                return f"({left}).checked_{method}({right})?"
            return f"({left} {e.op} {right})"
        if isinstance(e, IfExpr):
            return f"(if {self.expr(e.cond)} {{ {self.expr(e.then_expr)} }} else {{ {self.expr(e.else_expr)} }})"
        if isinstance(e, CallExpr):
            if e.callee == "len":
                return f"(({self.ref(e.args[0])}).len() as {_I128})"
            if e.callee == "has_key":
                return self._lookup(e, "true", "false")
            if e.callee == "get_or":
                return self._lookup(e, self._value("(*_zeta_mv)", t), self.expr(e.args[2]))
            return self._call(e)
        if isinstance(e, QuantifierExpr):
            return self._quantifier(e)
        raise NotExecutable(f"cannot evaluate `{format_expr(e)}` at run time", e.span)

    def _quantifier(self, q: QuantifierExpr) -> str:
        outside, loops, body = plan_loops(q, self.gen.enums)
        self._labels += 1
        flag, label = f"_zeta_holds_{self._labels}", f"'_zeta_loop_{self._labels}"
        # `forall` starts true and stops at the first failure, `exists` the other way round.
        failing, after = ("!", "false") if q.kind == "forall" else ("", "true")
        code = f"if {failing}{self.expr(body)} {{ {flag} = {after}; break {label}; }}"
        for i, loop in reversed(list(enumerate(loops))):
            if loop.values is not None:
                each = [str(v).lower() if isinstance(v, bool) else self._variant(*v.split("::")) for v in loop.values]
                source = f"{{ self::_zeta_guard_charge(_zeta_steps, {len(each)})?; [{', '.join(each)}] }}"
            elif loop.keys is not None:
                mt = loop.keys.inferred_type
                assert isinstance(mt, MapType)
                keys = self.ref(loop.keys)
                source = (f"{{ self::_zeta_guard_charge(_zeta_steps, ({keys}).len())?; "
                          f"({keys}).keys().map(|_zeta_q| {self._value('*_zeta_q', mt.key)}) }}")
            elif loop.near is not None:
                self._near = True
                fill = "".join(f" _zeta_points.push({self.expr(p)});" for p in loop.near.points)
                for m in loop.near.maps:
                    assert isinstance(m.inferred_type, MapType)
                    fill += f" _zeta_points.extend(({self.ref(m)}).keys().map(|_zeta_q| {self._value('*_zeta_q', m.inferred_type.key)}));"
                low, high = (f"{_I128}::{end}" if v is None else f"({v}i128)" for v, end in ((loop.near.low, "MIN"), (loop.near.high, "MAX")))
                source = (f"{{ let mut _zeta_points: {_RS_VEC}<{_I128}> = {_RS_VEC}::new();{fill} "
                          f"self::_zeta_guard_near(_zeta_steps, _zeta_points, {low}, {high})? }}")
            else:
                source = (f"self::_zeta_guard_range(_zeta_steps, &[{', '.join(map(self.expr, loop.lowers))}], "
                          f"&[{', '.join(map(self.expr, loop.uppers))}])?")
            skip = f"if !({' && '.join(map(self.expr, loop.filters))}) {{ continue; }} " if loop.filters else ""
            code = f"{label + ': ' if i == 0 else ''}for {self.var(loop.name)} in {source} {{ {skip}{code} }}"
        if outside:
            code = f"if {' && '.join(map(self.expr, outside))} {{ {code} }}"
        return f"{{ let mut {flag} = {'true' if q.kind == 'forall' else 'false'}; {code} {flag} }}"

    def _param(self, name: str, t: TypeNode) -> str:
        if self._is_aggregate(t):
            return f"{self.var(name)}: &{self.gen._rs_type(t)}"
        if self._is_enum(t):
            return f"{self.var(name)}: {self.gen._rs_type(t)}"
        return f"{self.var(name)}: " + (_BOOL if is_bool_type(t) else _I128)

    def _function(self, name: str, params: list[str], returns: str, body: str, enter: str = "") -> str:
        # The value is bound before returning, so references to temporaries inside it stay alive long enough.
        return (f"fn {name}({', '.join([f'_zeta_steps: {_STEPS}', *params])}) -> ::std::option::Option<{returns}> {{\n{enter}"
                f"    let _zeta_value: {returns} = {body};\n    {_SOME}(_zeta_value)\n}}\n")

    def spec_fn(self, spec: SpecFnDecl) -> str:
        t, recursive, self.emitting = spec.return_type, calls_itself(spec), spec.name
        body = self.owned(spec.body, t) if self._is_aggregate(t) else self.expr(spec.body)
        returns = self.gen._rs_type(t) if (self._is_aggregate(t) or self._is_enum(t)) else _BOOL if is_bool_type(t) else _I128
        enter = f"    if _zeta_depth > {MAX_GUARD_DEPTH}i128 {{ return {_NONE}; }}\n    self::_zeta_guard_charge(_zeta_steps, 1)?;\n" if recursive else ""
        return self._function(f"_zeta_spec_{spec.name}", [*([f"_zeta_depth: {_I128}"] if recursive else []), *(self._param(p.name, p.type_ann) for p in spec.params)],
                              returns, body, enter)

    def wrapper(self, fn: FnDecl, clauses: list[tuple[str, str]]) -> str:
        gen = self.gen
        params = [self._param(p.name, p.type_ann) for p in fn.params]
        parts = [self._function(f"_zeta_guard_{fn.name}_{i}", params, _BOOL, code) for i, (code, _) in enumerate(clauses)]
        signature, setup, seen, passed = [], [], [], []
        for p in fn.params:
            name, t = gen._rs_var(p.name), gen._rs_type(p.type_ann)
            if p.mutable and _accept_owned_argument(fn, p.type_ann, self.gen.enums):
                signature.append(f"mut {name}: impl {_RS_BORROW_MUT}<{t}>")
                setup.append(f"    let {name}: &mut {t} = {_RS_BORROW_MUT}::<{t}>::borrow_mut(&mut {name});")
            else:
                signature.append(f"{name}: {'&mut ' if p.mutable else ''}{t}")
            seen.append(f"&{'*' if p.mutable else ''}{name}" if self._is_aggregate(p.type_ann)
                        else self._value(f"(*{name})" if p.mutable else name, p.type_ann))
            passed.append(name)
        ret = "()" if _is_void(fn.return_type) else gen._rs_type(fn.return_type)
        lines = [f"pub fn {guard_name(fn.name)}({', '.join(signature)}) -> ::std::result::Result<{ret}, &'static {_RS_PRIM}str> {{", *setup]
        if clauses:
            lines.append(f"    let _zeta_steps = &::std::cell::Cell::new({MAX_GUARD_STEPS}i128);")
        for i, (_, text) in enumerate(clauses):
            lines += [f"    match self::_zeta_guard_{fn.name}_{i}({', '.join(['_zeta_steps', *seen])}) {{",
                      f"        {_SOME}(true) => {{}}",
                      f"        {_SOME}(false) => return {_ERR}({_rust_string('Precondition violated: ' + text)}),",
                      f"        {_NONE} => return {_ERR}({_rust_string('Precondition violated: cannot evaluate ' + text)}),",
                      "    }"]
        if self.proved:  # every requires clause holds from here on, which is all that proved_<fn> asks for
            borrowed = [name if p.mutable or not self._is_aggregate(p.type_ann) or (fn.name, p.name) in self.consumed else f"&{name}" for p, name in zip(fn.params, passed)]
            lines += [f"    {_OK}(unsafe {{ self::proved_{fn.name}({', '.join(borrowed)}) }})", "}", ""]
        else:
            lines += [f"    {_OK}(self::{gen._rs_ident(fn.name)}({', '.join(passed)}))", "}", ""]
        return "\n".join([*parts, *lines])

    def assemble(self, spec_fns: list[str], wrappers: list[str]) -> str:
        return "\n".join([_RS_RUNTIME, *([_RS_NEAR] if self._near else []), *spec_fns, *wrappers]).rstrip() + "\n"


def _rust_string(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


# ---------------------------------------------------------------------------
# Plugin entry point
# ---------------------------------------------------------------------------


def boundary_guard(ctx: PluginContext) -> PluginOutput:
    """`ctx.program` is the verified implementation; `ctx.data` names the target and the locked functions."""
    program, target, locked = ctx.program, ctx.data["target"], ctx.data["locked_functions"]
    spec_fns = {it.name: it for it in program.items if isinstance(it, SpecFnDecl)}
    declared = {it.name for it in program.items if isinstance(it, (FnDecl, StructDecl, EnumDecl))}
    guard: _PythonGuard | _RustGuard = (_PythonGuard if target == "python" else _RustGuard)(program, spec_fns)
    if isinstance(guard, _RustGuard):
        guard.proved = ctx.data.get("proved", False)
        if guard.proved:
            from zeta.proved_rust import consumed

            guard.consumed = consumed(program)
    findings: list[Finding] = []

    def attempt(fn: FnDecl, rule_span: Span, what: str, build: Callable[[], str]) -> str:
        try:
            return build()
        except NotExecutable as exc:
            findings.append(Finding(
                "ERROR", "GUARD_NOT_EXECUTABLE",
                f"Cannot generate {guard_name(fn.name)}: {what} cannot be checked at run time ({exc})", fn.name, rule_span.line, rule_span.col))
            return ""

    wrappers: list[str] = []
    guarded: list[FnDecl] = [it for it in program.items if isinstance(it, FnDecl) and it.name in locked]
    for fn in guarded:
        if guard_name(fn.name) in declared:
            findings.append(Finding(
                "ERROR", "GUARD_NAME_COLLISION", f"'{guard_name(fn.name)}' is already declared, so '{fn.name}' cannot get a guard with that name",
                fn.name, fn.span.line, fn.span.col))
        clauses = [(attempt(fn, r.span, f"`{format_expr(r)}`", lambda r=r: guard.expr(r)), format_expr(r)) for r in fn.requires]
        wrappers.append(guard.wrapper(fn, clauses))

    # Each spec fn is written once, so this reaches a fixed point.
    done: dict[str, str] = {}
    while pending := [name for name in guard.needed if name not in done]:
        for name in pending:
            spec = spec_fns[name]
            user = next((fn for fn in guarded if fn.requires), guarded[0])
            done[name] = attempt(user, spec.span, f"spec fn '{name}'", lambda spec=spec: guard.spec_fn(spec))
    if findings:
        return PluginOutput(findings)
    return PluginOutput(
        details={"guards": {fn.name: guard_name(fn.name) for fn in guarded}, "max_steps": MAX_GUARD_STEPS},
        code=guard.assemble(list(done.values()), wrappers))

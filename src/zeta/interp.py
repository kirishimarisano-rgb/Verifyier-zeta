"""Reference semantics: runs Zeta contracts and implementations on plain values, without Z3 and without generated code.

It answers questions of the form "what happens for these values?". Three parts of the system rely on that:
  - review.py asks what a contract, or a wrong variant of it, says about one concrete situation,
  - translation_check.py compares the generated Python and Rust with it,
  - both use it to double-check answers that came from a solver.

Values are bool, int, list and dict (struct fields by name). Nothing here proves anything; a result is exact
for its input and says nothing about other inputs. Whatever has no meaning raises instead of guessing.
"""

from __future__ import annotations

import contextlib
import copy
import itertools
import sys
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any, Iterable, Iterator, Optional

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayLit,
    ArrayType,
    AssertStmt,
    AssignStmt,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
    EnumDecl,
    EnumLit,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDecl,
    IfExpr,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MapLit,
    MapType,
    MatchExpr,
    OldExpr,
    PrimitiveType,
    QuantifierExpr,
    ReturnStmt,
    SpecFnDecl,
    Stmt,
    StructDecl,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    calls_itself,
    is_bool_type,
    type_to_str,
)

if TYPE_CHECKING:
    from zeta.boundary import Near

Env = dict[str, Any]
DEFAULT_FUEL = 2_000_000
MAX_DEPTH = 200  # calls inside calls; what is deeper stays undecided
MAX_SPEC_DEPTH = 1000  # the same for spec fns that call themselves


class EvalError(Exception):
    """The value of an expression could not be determined."""


class Undefined(EvalError):
    """The expression has no meaning here: index out of range, zero divisor, bad cast or unmet spec fn requires."""


class Undecided(EvalError):
    """The evaluation gave up: out of fuel, or a quantifier without a finite range."""


class Fault(Exception):
    """An implementation broke one of the rules that `zeta verify` proves. `rule` uses the verifier's names."""

    def __init__(self, rule: str, message: str, line: int = 0) -> None:
        super().__init__(message)
        self.rule, self.line = rule, line


def trunc_div(a: int, b: int) -> int:
    """Division that rounds toward zero, on integers of any size."""
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def trunc_rem(a: int, b: int) -> int:
    """The remainder that belongs to trunc_div; it has the sign of `a`."""
    r = abs(a) % abs(b)
    return r if a >= 0 else -r


def same(a: Any, b: Any) -> bool:
    """Structural equality that keeps bool and int apart (in Python, True == 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(map(same, a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    return a == b


def conforms(value: Any, t: TypeNode, structs: dict[str, StructDecl], enums: Optional[dict[str, EnumDecl]] = None) -> bool:
    """Does a plain value belong to a declared type, range included?"""
    if isinstance(t, ArrayType):
        return isinstance(value, list) and all(conforms(v, t.elem, structs, enums) for v in value)
    if isinstance(t, MapType):
        return isinstance(value, dict) and all(
            conforms(k, t.key, structs, enums) and conforms(v, t.val, structs, enums) for k, v in value.items()
        )
    if isinstance(t, StructType):
        if enums and t.name in enums:
            return isinstance(value, str) and value in {f"{t.name}::{v}" for v in enums[t.name].variants}
        fields = structs[t.name].fields
        return (isinstance(value, dict) and value.keys() == {f.name for f in fields}
                and all(conforms(value[f.name], f.type_ann, structs, enums) for f in fields))
    if is_bool_type(t):
        return isinstance(value, bool)
    if not isinstance(value, int) or isinstance(value, bool):
        return False
    assert isinstance(t, PrimitiveType)
    lo, hi = INT_BOUNDS.get(t.name, (value, value))
    return lo <= value <= hi


def _arrays(value: Any) -> Iterable[list[Any]]:
    if isinstance(value, dict):
        for item in value.values():
            yield from _arrays(item)
    elif isinstance(value, list):
        yield value


@contextlib.contextmanager
def _room() -> Iterator[None]:
    """Enough Python stack for MAX_DEPTH calls, whoever asks. An expression that needs more than that stays undecided."""
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(max(before, 20_000))
    try:
        yield
    except RecursionError as exc:
        raise Undecided("the evaluation is nested too deeply") from exc
    finally:
        sys.setrecursionlimit(before)


class _Return(Exception):
    def __init__(self, value: Any) -> None:
        self.value = value


@dataclass
class CallOutcome:
    result: Any  # None for a function without a return value
    mut: Env  # final value of every `mut` parameter


class Interpreter:
    """Evaluates one typechecked program. `fuel` bounds the number of steps of each public call."""

    def __init__(self, items: Iterable[object], fuel: int = DEFAULT_FUEL) -> None:
        self.at_loop: Any = None  # called as at_loop(statement, frame, first) each time a loop condition is about to be tested
        items = list(items)
        self.structs = {it.name: it for it in items if isinstance(it, StructDecl)}
        self.enums = {it.name: it for it in items if isinstance(it, EnumDecl)}
        self.spec_fns = {it.name: it for it in items if isinstance(it, SpecFnDecl)}
        self.fns = {it.name: it for it in items if isinstance(it, FnDecl)}
        self._recursive = {name for name, fn in self.spec_fns.items() if calls_itself(fn)}
        self._open: dict[str, list[int]] = {}  # of each recursive spec fn: the measures of the calls that are not finished
        self.fuel = fuel
        self._left = fuel
        self._depth = 0
        self.branches: dict[tuple[int, int, bool], int] = {}  # line, column and way of every branch, and how often it was taken
        self.wide = False  # an `int` left the range of 64 bits, where generated Rust stops on purpose
        self._plans: dict[int, tuple[Any, Any]] = {}  # id(quantifier) -> (quantifier, plan); keeps the node alive

    # ------------------------------------------------------------------
    # Contracts
    # ------------------------------------------------------------------

    def value(self, expr: Expr, env: Env, old: Optional[Env] = None) -> Any:
        self._left, self._open = self.fuel, {}
        with _room():
            return self._spec(expr, env, env if old is None else old)

    def first_false(self, clauses: list[Expr], env: Env, old: Optional[Env] = None) -> Optional[Expr]:
        """The first clause that does not hold, reading left to right like the contract, or None if all hold."""
        for clause in clauses:
            if not self.value(clause, env, old):
                return clause
        return None

    def accepts_input(self, fn: FnDecl, inputs: Env) -> bool:
        return self.first_false(fn.requires, inputs) is None

    def accepts_outcome(self, fn: FnDecl, inputs: Env, outcome: Env) -> bool:
        """`outcome` holds `result` (unless void) and the final value of each `mut` parameter."""
        return self.first_false(fn.ensures, {**inputs, **outcome}, inputs) is None

    def _tick(self) -> None:
        self._left -= 1
        if self._left < 0:
            raise Undecided("the evaluation took too many steps")

    def _spec(self, e: Expr, env: Env, old: Env) -> Any:
        self._left -= 1
        if self._left < 0:
            raise Undecided("the evaluation took too many steps")
        return _SPEC[type(e)](self, e, env, old)

    def _s_literal(self, e: IntLit | BoolLit, env: Env, old: Env) -> Any:
        return e.value

    def _s_name(self, e: VarExpr, env: Env, old: Env) -> Any:
        return env[e.name]

    def _s_old(self, e: OldExpr, env: Env, old: Env) -> Any:
        return self._spec(e.expr, old, old)

    def _s_binary(self, e: BinOp, env: Env, old: Env) -> Any:
        left = self._spec(e.left, env, old)
        if e.op == "&&":
            return left and self._spec(e.right, env, old)
        if e.op == "||":
            return left or self._spec(e.right, env, old)
        if e.op == "==>":
            return not left or self._spec(e.right, env, old)
        return _binary(e.op, left, self._spec(e.right, env, old))

    def _s_unary(self, e: UnaryOp, env: Env, old: Env) -> Any:
        v = self._spec(e.operand, env, old)
        return (not v) if e.op == "!" else -v

    def _s_field(self, e: FieldExpr, env: Env, old: Env) -> Any:
        return self._spec(e.target, env, old)[e.field]

    def _s_index(self, e: IndexExpr, env: Env, old: Env) -> Any:
        target, index = self._spec(e.target, env, old), self._spec(e.index, env, old)
        if isinstance(target, dict):
            if index not in target:
                raise Undefined(f"key {index!r} is not present in map")
            return target[index]
        if not 0 <= index < len(target):
            raise Undefined(f"index {index} is outside an array of length {len(target)}")
        return target[index]

    def _s_cast(self, e: CastExpr, env: Env, old: Env) -> Any:
        return _cast(self._spec(e.expr, env, old), e.target_type)

    def _s_if(self, e: IfExpr, env: Env, old: Env) -> Any:
        return self._spec(e.then_expr if self._spec(e.cond, env, old) else e.else_expr, env, old)

    def _s_enum(self, e: EnumLit, env: Env, old: Env) -> Any:
        return f"{e.enum_name}::{e.variant}"

    def _s_map(self, e: MapLit, env: Env, old: Env) -> Any:
        made = {self._spec(k, env, old): self._spec(v, env, old) for k, v in e.entries}
        t = e.inferred_type
        if isinstance(t, MapType) and not all(conforms(k, t.key, self.structs, self.enums) for k in made):
            raise Undefined(f"a key does not fit into {type_to_str(t)}")
        return made

    def _s_match(self, e: MatchExpr, env: Env, old: Env) -> Any:
        scrut = self._spec(e.scrutinee, env, old)
        for arm in e.arms:
            if arm.pattern is None or f"{arm.pattern[0]}::{arm.pattern[1]}" == scrut:
                return self._spec(arm.body, env, old)
        raise Undefined(f"non-exhaustive match on {scrut!r}")

    def _s_struct(self, e: StructLit, env: Env, old: Env) -> Any:
        return {name: self._spec(value, env, old) for name, value in e.fields}

    def _s_array(self, e: ArrayLit, env: Env, old: Env) -> Any:
        return [self._spec(value, env, old) for value in e.elements]

    def _s_call(self, e: CallExpr, env: Env, old: Env) -> Any:
        args = [self._spec(a, env, old) for a in e.args]
        if e.callee == "len":
            return len(args[0])
        if e.callee == "has_key":
            return args[1] in args[0]
        if e.callee == "get_or":
            return args[0].get(args[1], args[2])
        if e.callee == "remove":
            return {k: v for k, v in args[0].items() if k != args[1]}
        fn = self.spec_fns[e.callee]
        scope = {p.name: v for p, v in zip(fn.params, args)}
        if not all(self._spec(r, scope, scope) for r in fn.requires):
            raise Undefined(f"the requires clause of spec fn '{fn.name}' does not hold")
        return self._recursion(fn, scope) if fn.name in self._recursive else self._spec(fn.body, scope, scope)

    def _recursion(self, fn: SpecFnDecl, scope: Env) -> Any:
        """Defined as in verifier.py: the numbers fit their types, and an inner call has a smaller measure that is not negative."""
        for p in fn.params:
            if isinstance(p.type_ann, PrimitiveType) and not conforms(scope[p.name], p.type_ann, self.structs, self.enums):
                raise Undefined(f"{scope[p.name]!r} is not a {type_to_str(p.type_ann)}, as '{p.name}' of spec fn '{fn.name}' has to be")
        measures = self._open.setdefault(fn.name, [])
        measure = self._spec(fn.decreases, scope, scope) if fn.decreases is not None else 0
        if measures and not 0 <= measure < measures[-1]:
            raise Undefined(f"spec fn '{fn.name}' calls itself, and its measure goes from {measures[-1]} to {measure}")
        if len(measures) >= MAX_SPEC_DEPTH:
            raise Undecided(f"spec fn '{fn.name}' has more than {MAX_SPEC_DEPTH} calls inside each other")
        measures.append(measure)
        try:
            return self._spec(fn.body, scope, scope)
        finally:
            measures.pop()

    def _quantifier(self, q: QuantifierExpr, env: Env, old: Env) -> bool:
        from zeta.boundary import NotExecutable, plan_loops

        if id(q) not in self._plans:
            try:
                self._plans[id(q)] = (q, plan_loops(q, self.enums))
            except NotExecutable as exc:
                self._plans[id(q)] = (q, exc)
        plan = self._plans[id(q)][1]
        universal = q.kind == "forall"
        if isinstance(plan, NotExecutable):
            return self._unbounded(q, env, old, str(plan))
        outside, loops, body = plan

        def visit(depth: int, scope: Env, before: Env) -> bool:
            if depth == len(loops):
                return bool(self._spec(body, scope, before))
            loop = loops[depth]
            if loop.values is not None:
                values: Iterable[Any] = loop.values
            elif loop.keys is not None:
                values = list(self._spec(loop.keys, scope, before))
            elif loop.near is not None:
                values = self._near(loop.near, scope, before)
            else:
                values = range(max(self._spec(x, scope, before) for x in loop.lowers),
                               min(self._spec(x, scope, before) for x in loop.uppers))
            for v in values:
                self._tick()
                inner, prior = {**scope, loop.name: v}, {**before, loop.name: v}
                if all(self._spec(f, inner, prior) for f in loop.filters) and visit(depth + 1, inner, prior) != universal:
                    return not universal
            return universal

        if not all(self._spec(c, env, old) for c in outside):
            return universal
        return visit(0, env, old)

    def _near(self, near: Near, env: Env, old: Env) -> list[int]:
        found = {0}
        for e in [*near.points, *near.maps]:
            try:
                value = self._spec(e, env, old)
            except Undefined:
                continue  # it has no value for any number, and whoever needs it finds that out
            for point in value if isinstance(value, dict) else [value]:
                found |= {point - 1, point, point + 1}
        return sorted(v for v in found if (near.low is None or near.low <= v) and (near.high is None or v <= near.high))

    def _unbounded(self, q: QuantifierExpr, env: Env, old: Env, why: str) -> bool:
        """No finite range. One instance can still settle it: a false one for forall, a true one for exists."""
        universal, always = q.kind == "forall", self._whatever(q.body, {name for name, _ in q.binders}, env, old)
        if always is not None:
            return always
        lengths = [len(v) for v in _arrays(env)]
        near = range(-2, max(lengths, default=2) + 3)
        for values in itertools.product(*[(False, True) if is_bool_type(t) else near for _, t in q.binders]):
            self._tick()
            bound = {name: v for (name, _), v in zip(q.binders, values)}
            if all(conforms(v, t, self.structs, self.enums) for v, (_, t) in zip(values, q.binders)) \
                    and bool(self._spec(q.body, {**env, **bound}, {**old, **bound})) != universal:
                return not universal
        raise Undecided(why)

    def _whatever(self, e: Expr, bound: set[str], env: Env, old: Env) -> Optional[bool]:
        """The value of a condition that comes out the same for all bound values, or None."""
        if isinstance(e, BinOp) and e.op in ("&&", "||", "==>"):
            left = self._whatever(e.left, bound, env, old)
            if left is not None and left != (e.op != "||"):
                return e.op != "&&"  # the right side is not even looked at
            right = self._whatever(e.right, bound, env, old)
            if left is not None:
                return right
            return right if right is not None and right == (e.op != "&&") else None
        if isinstance(e, UnaryOp) and e.op == "!":
            inner = self._whatever(e.operand, bound, env, old)
            return None if inner is None else not inner
        from zeta.boundary import _names

        if _names(e) & bound:
            return None
        try:
            return bool(self._spec(e, env, old))
        except (Undefined, Undecided):
            return None

    # ------------------------------------------------------------------
    # Implementations
    # ------------------------------------------------------------------

    def call(self, name: str, inputs: Env, *, check: bool = True) -> CallOutcome:
        """Run a function. With `check`, every rule the verifier claims to have proved is tested on the way."""
        self._left, self._depth, self._open = self.fuel, 0, {}
        with _room():
            return self._call(self.fns[name], copy.deepcopy(inputs), check)

    def _call(self, fn: FnDecl, inputs: Env, check: bool) -> CallOutcome:
        if fn.body is None:
            raise Fault("UNIMPLEMENTED_FUNCTION", f"'{fn.name}' has no body")
        if self._depth >= MAX_DEPTH:
            raise Undecided(f"more than {MAX_DEPTH} calls inside each other")
        self._depth += 1
        old = copy.deepcopy(inputs)
        if check:
            self._clauses(fn.requires, old, old, "call_precondition")
            if fn.decreases is not None:
                mval = self._spec(fn.decreases, old, old)
                if mval < 0:
                    raise Fault("fn_decreases_nonneg", f"termination measure of '{fn.name}' is negative ({mval})", fn.decreases.span.line)
        frame = _Frame(self, fn, inputs, old, check)
        result = None
        try:
            frame.block(fn.body)
        except _Return as done:
            result = done.value
        self._depth -= 1
        outcome = CallOutcome(result, {p.name: frame.env[p.name] for p in fn.params if p.mutable})
        if check:
            env = {**old, **outcome.mut, **({} if result is None else {"result": result})}
            self._clauses(fn.ensures, env, old, "postcondition")
        return outcome

    def _clauses(self, clauses: list[Expr], env: Env, old: Env, rule: str) -> None:
        for clause in clauses:
            try:
                holds = self._spec(clause, env, old)
            except Undefined as exc:
                raise Fault("spec_domain", str(exc), clause.span.line) from exc
            if not holds:
                raise Fault(rule, f"the clause on line {clause.span.line} is false", clause.span.line)


_NOTHING = object()

_SPEC: dict[type, Any] = {
    IntLit: Interpreter._s_literal, BoolLit: Interpreter._s_literal, VarExpr: Interpreter._s_name, OldExpr: Interpreter._s_old,
    BinOp: Interpreter._s_binary, UnaryOp: Interpreter._s_unary, FieldExpr: Interpreter._s_field, IndexExpr: Interpreter._s_index,
    CastExpr: Interpreter._s_cast, IfExpr: Interpreter._s_if, EnumLit: Interpreter._s_enum, MapLit: Interpreter._s_map,
    MatchExpr: Interpreter._s_match, StructLit: Interpreter._s_struct, ArrayLit: Interpreter._s_array,
    CallExpr: Interpreter._s_call, QuantifierExpr: Interpreter._quantifier,
}


class _Frame:
    """One running call. Variables hold independent copies, because assignment copies in Zeta."""

    def __init__(self, owner: Interpreter, fn: FnDecl, env: Env, old: Env, check: bool) -> None:
        self.owner, self.fn, self.env, self.old, self.check = owner, fn, env, old, check

    def block(self, stmts: list[Stmt]) -> None:
        hidden: Env = {}  # what the names that are declared here meant outside
        try:
            for s in stmts:
                self.owner._tick()
                if isinstance(s, LetStmt):
                    value = self.effect(s.value)
                    hidden.setdefault(s.name, self.env.get(s.name, _NOTHING))
                    self.env[s.name] = value
                else:
                    self.statement(s)
        finally:  # a return leaves the block as well
            for name, value in hidden.items():
                if value is _NOTHING:
                    del self.env[name]
                else:
                    self.env[name] = value

    def statement(self, s: Stmt) -> None:
        if isinstance(s, AssignStmt):
            self.assign(s.target, self.effect(s.value))
        elif isinstance(s, IfStmt):
            self.block(s.then_block if self.branch(s) else s.else_block or [])
        elif isinstance(s, WhileStmt):
            self.loop(s)
        elif isinstance(s, AssertStmt):
            if self.check:
                self.owner._clauses([s.expr], self.env, self.old, "assert")
        elif isinstance(s, ReturnStmt):
            raise _Return(None if s.value is None else self.effect(s.value))
        elif isinstance(s, ExprStmt):
            self.effect(s.expr)
        else:
            raise EvalError(f"cannot run {type(s).__name__}")

    def branch(self, node: IfStmt | WhileStmt | IfExpr) -> bool:
        way = bool(self.expr(node.cond))
        place = (node.span.line, node.span.col, way)
        self.owner.branches[place] = self.owner.branches.get(place, 0) + 1
        return way

    def fits(self, value: Any, t: Optional[TypeNode], e: Expr) -> Any:
        if isinstance(t, PrimitiveType) and t.name in INT_BOUNDS:
            lo, hi = INT_BOUNDS[t.name]
            if not lo <= value <= hi:
                raise Fault("int_overflow", f"{value} does not fit into {t.name}", e.span.line)
        elif not -(2**63) <= value < 2**63:
            self.owner.wide = True
        return value

    def loop(self, s: WhileStmt) -> None:
        if self.check:
            self.owner._clauses(s.invariants, self.env, self.old, "loop_invariant_entry")
        first = True
        while True:
            if self.owner.at_loop is not None:
                self.owner.at_loop(s, self, first)
            first = False
            if not self.branch(s):
                break
            before = self.measure(s)
            self.block(s.body)
            if self.check:
                self.owner._clauses(s.invariants, self.env, self.old, "loop_invariant_preserve")
                after = self.measure(s)
                if before is not None and not (before >= 0 and after < before):
                    raise Fault("loop_decreases_strict", f"the measure went from {before} to {after}", s.span.line)

    def measure(self, s: WhileStmt) -> Any:
        return self.owner._spec(s.decreases, self.env, self.old) if self.check and s.decreases is not None else None

    def effect(self, e: Expr) -> Any:
        """An expression in a position where a call may write back to its `mut` arguments."""
        if isinstance(e, CallExpr) and e.callee in self.owner.fns:
            fn = self.owner.fns[e.callee]
            values = [copy.deepcopy(self.expr(a)) for a in e.args]
            outcome = self.owner._call(fn, {p.name: v for p, v in zip(fn.params, values)}, self.check)
            for p, a in zip(fn.params, e.args):
                if p.mutable and isinstance(a, VarExpr):
                    self.env[a.name] = outcome.mut[p.name]
            return outcome.result
        return copy.deepcopy(self.expr(e))

    def assign(self, target: Expr, value: Any) -> None:
        if isinstance(target, VarExpr):
            self.env[target.name] = value
        elif isinstance(target, FieldExpr):
            self.expr(target.target)[target.field] = value
        elif isinstance(target, IndexExpr):
            container, index = self.expr(target.target), self.expr(target.index)
            if isinstance(container, dict):
                container[index] = value
                return
            self.in_bounds(container, index, target)
            container[index] = value
        else:
            raise EvalError(f"cannot assign to {type(target).__name__}")

    @staticmethod
    def in_bounds(array: list[Any], index: int, e: Expr) -> None:
        if not 0 <= index < len(array):
            raise Fault("array_bounds", f"index {index} is outside an array of length {len(array)}", e.span.line)

    def expr(self, e: Expr) -> Any:
        """The value of an executable expression. Lists and dicts are the live objects, so assign() can write to them."""
        self.owner._tick()
        if isinstance(e, (IntLit, BoolLit)):
            return e.value
        if isinstance(e, VarExpr):
            return self.env[e.name]
        if isinstance(e, BinOp):
            left = self.expr(e.left)
            if e.op == "&&":
                return left and self.expr(e.right)
            if e.op == "||":
                return left or self.expr(e.right)
            right = self.expr(e.right)
            if e.op in ("/", "%") and right == 0:
                raise Fault("div_by_zero", "division by zero", e.span.line)
            value = _binary(e.op, left, right)
            if e.op == "%":
                self.fits(trunc_div(left, right), e.inferred_type, e)
            return value if isinstance(value, bool) else self.fits(value, e.inferred_type, e)
        if isinstance(e, UnaryOp):
            v = self.expr(e.operand)
            return (not v) if e.op == "!" else self.fits(-v, e.inferred_type, e)
        if isinstance(e, FieldExpr):
            return self.expr(e.target)[e.field]
        if isinstance(e, IndexExpr):
            container, index = self.expr(e.target), self.expr(e.index)
            if isinstance(container, dict):
                if index not in container:
                    raise Fault("map_key_present", f"key {index!r} is not present in map", e.span.line)
                return container[index]
            self.in_bounds(container, index, e)
            return container[index]
        if isinstance(e, EnumLit):
            return f"{e.enum_name}::{e.variant}"
        if isinstance(e, MapLit):
            return {copy.deepcopy(self.expr(k)): copy.deepcopy(self.expr(v)) for k, v in e.entries}
        if isinstance(e, MatchExpr):
            scrut = self.expr(e.scrutinee)
            for arm in e.arms:
                if arm.pattern is None or f"{arm.pattern[0]}::{arm.pattern[1]}" == scrut:
                    return self.expr(arm.body)
            raise EvalError(f"non-exhaustive match on {scrut!r}")
        if isinstance(e, CastExpr):
            return self.fits(self.expr(e.expr), e.target_type, e)
        if isinstance(e, IfExpr):
            return self.expr(e.then_expr if self.branch(e) else e.else_expr)
        if isinstance(e, StructLit):
            return {name: copy.deepcopy(self.expr(value)) for name, value in e.fields}
        if isinstance(e, ArrayLit):
            return [copy.deepcopy(self.expr(value)) for value in e.elements]
        if isinstance(e, CallExpr):
            if e.callee == "len":
                return len(self.expr(e.args[0]))
            if e.callee == "has_key":
                return self.expr(e.args[1]) in self.expr(e.args[0])
            if e.callee == "get_or":
                return self.expr(e.args[0]).get(self.expr(e.args[1]), self.expr(e.args[2]))
            if e.callee == "remove":
                whole, key = self.expr(e.args[0]), self.expr(e.args[1])
                return {k: copy.deepcopy(v) for k, v in whole.items() if k != key}
            fn = self.owner.fns[e.callee]
            values = [copy.deepcopy(self.expr(a)) for a in e.args]
            return self.owner._call(fn, {p.name: v for p, v in zip(fn.params, values)}, self.check).result
        raise EvalError(f"cannot run {type(e).__name__}")


def _binary(op: str, a: Any, b: Any) -> Any:
    if op == "+":
        return a + b
    if op == "-":
        return a - b
    if op == "*":
        return a * b
    if op in ("/", "%"):
        if b == 0:
            raise Undefined("division by zero")
        return trunc_div(a, b) if op == "/" else trunc_rem(a, b)
    if op == "==":
        return same(a, b)
    if op == "!=":
        return not same(a, b)
    if op == "<":
        return a < b
    if op == "<=":
        return a <= b
    if op == ">":
        return a > b
    if op == ">=":
        return a >= b
    raise EvalError(f"unknown operator {op}")


def _cast(value: int, t: TypeNode) -> int:
    lo, hi = INT_BOUNDS.get(t.name, (value, value)) if isinstance(t, PrimitiveType) else (value, value)
    if not lo <= value <= hi:
        raise Undefined(f"{value} does not fit into {t.name}")
    return value

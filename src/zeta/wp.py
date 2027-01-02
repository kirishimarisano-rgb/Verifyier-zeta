"""The second frontend: proof obligations of a program from weakest preconditions, written independently of verifier.py.

verifier.py runs a program forwards, splits its paths, and hands Z3 terms to Z3. A mistake in it can make a wrong program
pass, and asking a second solver the same questions cannot find that mistake. This file works the questions out again:

  - It goes by what every statement S does to the truth of a claim Q about the state after it:

        wp(S, Q)  =  A  and  (H  implies  Q[E])

    A is what has to be proved inside S (an index is in range, a callee's requires holds), H is what may be relied on
    afterwards (the callee's ensures, "S did not return"), and E is the state after S in terms of the state before it.
    Both branches of an `if` end in one E with a choice in it, so 20 branches in a row are 20 choices, not 2^20 paths.
  - It has its own meaning of every expression, in plain logic (logic.py): no Z3, no datatypes, no SMT arrays.
  - cvc5 answers, writes its proof down in the Alethe format, and with `--proof-checker` another program checks it.

What both frontends share is the parser, the type checker and the syntax tree.
"""

from __future__ import annotations

import hashlib
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any, Iterator, Optional

from zeta.anticheat import check_forbidden
from zeta.ast_nodes import (
    INT_BOUNDS,
    SIGNED_FIXED_INT_TYPES,
    ArrayLit,
    ArrayType,
    AssertStmt,
    AssignStmt,
    BinOp,
    BoolLit,
    CallExpr,
    CastExpr,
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
    Program,
    QuantifierExpr,
    ReturnStmt,
    Span,
    SpecFnDecl,
    Stmt,
    StructLit,
    StructType,
    TypeNode,
    UnaryOp,
    VarExpr,
    WhileStmt,
    calls_itself,
    expressions_in,
    is_fixed_int_type,
    type_to_str,
)
from zeta.logic import BOOL, INT, Meaning, NotExpressible, Query, Question, Range, Sort, Term, Terms, digest, goals, named
from zeta.proof_checker import CheckerProblem, ProofChecker
from zeta.typecheck import TypeCheckError, typecheck_program

if TYPE_CHECKING:
    from zeta.plugins import PluginContext, PluginOutput

Value = tuple[Term, ...]  # one term for each part of the type, see Layout
Env = dict[str, Value]
MAX_SPELLED_OUT = 16  # two arrays of a known, small length are compared place by place


class WPUnsupported(Exception):
    """No set of obligations exists for this program."""


# ---------------------------------------------------------------------------
# What a type consists of
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Part:
    sort: Sort
    limits: Range = Range()

    def under(self, index: str) -> Part:
        """The same part, once for every position or key."""
        return Part((index, *self.sort), self.limits)


class Layout:
    """Scalars have one part. Struct: the parts of its fields. Array: length, then the parts of an element, each as a
    function of the position. Map: "is this key there?", then the parts of a value, each as a function of the key."""

    def __init__(self, structs: dict[str, Any], enums: dict[str, Any], ranges: bool = True) -> None:
        self.structs, self.enums, self.ranges = structs, enums, ranges
        self._parts: dict[str, tuple[Part, ...]] = {}

    def scalar_limits(self, t: TypeNode) -> Range:
        if isinstance(t, PrimitiveType) and t.name in INT_BOUNDS:
            return Range(*INT_BOUNDS[t.name]) if self.ranges else Range()
        if isinstance(t, StructType) and t.name in self.enums:
            return Range(0, len(self.enums[t.name].variants) - 1)
        return Range()

    def index(self, key: TypeNode) -> str:
        if isinstance(key, PrimitiveType):
            return BOOL if key.name == "bool" else INT
        if isinstance(key, StructType) and key.name in self.enums:
            return INT
        raise WPUnsupported(f"{type_to_str(key)} cannot be the key of a map")

    def parts(self, t: TypeNode) -> tuple[Part, ...]:
        name = type_to_str(t)
        if name not in self._parts:
            self._parts[name] = self._work_out(t)
        return self._parts[name]

    def _work_out(self, t: TypeNode) -> tuple[Part, ...]:
        if isinstance(t, ArrayType):
            return Part((INT,), Range(0)), *(p.under(INT) for p in self.parts(t.elem))
        if isinstance(t, MapType):
            index, limits = self.index(t.key), self.scalar_limits(t.key)
            there = Part((index, BOOL), Range() if limits == Range() else Range(key=limits))
            return there, *(p.under(index) for p in self.parts(t.val))
        if isinstance(t, StructType) and t.name not in self.enums:
            return tuple(p for f in self.structs[t.name].fields for p in self.parts(f.type_ann))
        if isinstance(t, PrimitiveType) and t.name == "void":
            return ()
        boolean = isinstance(t, PrimitiveType) and t.name == "bool"
        return (Part((BOOL,) if boolean else (INT,), self.scalar_limits(t)),)

    def field(self, struct: str, name: str) -> tuple[slice, TypeNode]:
        start = 0
        for f in self.structs[struct].fields:
            size = len(self.parts(f.type_ann))
            if f.name == name:
                return slice(start, start + size), f.type_ann
            start += size
        raise WPUnsupported(f"struct {struct} has no field {name}")


# ---------------------------------------------------------------------------
# Obligations
# ---------------------------------------------------------------------------

Facts = Optional[tuple[Any, Term]]  # a linked list, newest first: a branch or a loop body can go on from any point of it


def _listed(facts: Facts) -> list[Term]:
    found = []
    while facts is not None:
        facts, fact = facts
        found.append(fact)
    return found[::-1]


@dataclass
class Recursion:
    """What a spec fn that calls itself means here, for one choice of the arrays and maps among its arguments. Those are handed
    on as they are, so they belong to the name of the function, and it is a function of numbers and truth values.

    An inner call only counts as `value` if the measure went down and was not negative. Otherwise it is `other`, about which
    nothing is known. So a function with this meaning exists whatever the body says; see the class of this name in verifier.py."""

    fn: SpecFnDecl
    given: list[Value]  # the arguments of the first call
    value: Term
    other: Term

    def scalars(self, args: list[Value]) -> list[Term]:
        return [part for value in args for part in value if len(part.sort) == 1]

    def arguments(self, places: tuple[Term, ...]) -> list[Value]:
        """All arguments, if these are the scalars among them."""
        rest = iter(places)
        return [tuple(next(rest) if len(part.sort) == 1 else part for part in value) for value in self.given]


@dataclass
class Obligation:
    rule: str
    message: str
    span: Span
    facts: Facts
    given: tuple[Term, ...]
    claim: Term


class WPGenerator:
    def __init__(self, program: Program) -> None:
        self.program = program
        self.terms = Terms()
        self.obligations: list[Obligation] = []
        self._facts: Facts = None
        self._given: tuple[Term, ...] = ()
        self._effect: Optional[Expr] = None
        self._inlined: dict[tuple[Any, ...], tuple[Value, Term]] = {}
        self._recursions: dict[tuple[Any, ...], Recursion] = {}
        self._by_name: dict[object, Recursion] = {}
        self._reading: Optional[tuple[Recursion, Term]] = None  # the recursive spec fn whose body is being read, and its measure

    def generate(self) -> list[Query]:
        if check_forbidden(self.program):
            raise WPUnsupported("the program contains forbidden constructs")
        try:
            checker = typecheck_program(self.program)
        except TypeCheckError as exc:
            raise WPUnsupported(f"type check failed: {exc}") from exc
        self.layout = Layout(checker.structs, checker.enums)
        self.loose = Layout(checker.structs, checker.enums, ranges=False)
        self.spec_fns, self.fns = checker.spec_fns, checker.fns
        self._cycle = self._cycles()
        for fn in self.fns.values():
            if fn.body is None:
                raise WPUnsupported(f"'{fn.name}' has no body")
            if fn.name in self._cycle and fn.decreases is None:
                raise WPUnsupported(f"'{fn.name}' calls itself and has no `decreases`")
        found: list[Query] = []
        for item in (*self.fns.values(), *self.spec_fns.values()):
            found += self._questions(item)
        return found

    def _cycles(self) -> dict[str, frozenset[str]]:
        """For every fn that can reach itself: all fns that it reaches and that reach it."""
        def called(fn: FnDecl) -> set[str]:
            return {e.callee for e in expressions_in(fn.body or []) if isinstance(e, CallExpr) and e.callee in self.fns}

        direct = {name: called(fn) for name, fn in self.fns.items()}
        reach: dict[str, set[str]] = {}
        for name in direct:
            seen: set[str] = set()
            todo = list(direct[name])
            while todo:
                if (other := todo.pop()) not in seen:
                    seen.add(other)
                    todo += direct[other]
            reach[name] = seen
        return {name: frozenset(o for o in seen if name in reach[o]) for name, seen in reach.items() if name in seen}

    # -- what is known and what has to be proved ---------------------------

    def _assume(self, fact: Term) -> None:
        fact = self.terms.implies(self.terms.and_(*self._given), fact)
        if fact is not self.terms.true:
            self._facts = (self._facts, fact)

    def _prove(self, rule: str, message: str, span: Span, claim: Term, *given: Term) -> None:
        if claim is not self.terms.true:
            self.obligations.append(Obligation(rule, message, span, self._facts, (*self._given, *given), claim))

    @contextmanager
    def _when(self, condition: Term) -> Iterator[None]:
        before, self._given = self._given, (*self._given, condition)
        yield
        self._given = before

    def _questions(self, item: FnDecl | SpecFnDecl) -> list[Query]:
        self.obligations, self._facts, self._given = [], None, ()
        self._types: dict[str, TypeNode] = {p.name: p.type_ann for p in item.params}  # of what is in scope
        recursive = isinstance(item, SpecFnDecl) and item.decreases is not None and calls_itself(item)
        # Who calls a recursive spec fn proves the ranges of the numbers among its arguments, and nothing about those inside an array.
        inputs = {p.name: self._any(p.name, p.type_ann, self.loose if recursive and not isinstance(p.type_ann, PrimitiveType) else self.layout)
                  for p in item.params}
        self._claims("requires", item.requires, inputs, inputs, prove=False)
        requires = self._facts
        if isinstance(item, SpecFnDecl):
            if item.decreases is not None:
                (measure,), defined = self._spec(item.decreases, inputs, inputs)
                self._prove("spec_domain", "decreases has a meaning", item.decreases.span, defined)
                self._reading = (self._recursion(item, list(inputs.values())), measure) if recursive else None
            value, defined = self._spec(item.body, inputs, inputs)
            self._reading = None
            self._prove("spec_domain", f"the body of spec fn '{item.name}' has a value", item.body.span, defined)
            self._claims("postcondition", item.ensures, {**inputs, "result": value}, inputs)
        else:
            self._function(item, inputs)
        found = []
        if item.requires:
            found.append(Query(item.name, "requires", "some input satisfies the requires clauses", item.span.line, item.span.col,
                               tuple(Question(self.terms, _listed(requires)).scripts())))
        for ob in self.obligations:
            facts = [*_listed(ob.facts), *ob.given]
            for more, goal in goals(self.terms, ob.claim):
                scripts = Question(self.terms, [*facts, *more, self.terms.not_(goal)]).scripts()
                found.append(Query(item.name, ob.rule, ob.message, ob.span.line, ob.span.col, tuple(scripts)))
        return found

    def _claims(self, rule: str, clauses: list[Expr], env: Env, old: Env, prove: bool = True) -> None:
        """Clauses are read from left to right, so each may rely on the ones before it. Only what was given stays known."""
        before, t = self._facts, self.terms
        for i, clause in enumerate(clauses, start=1):
            (truth,), defined = self._spec(clause, env, old)
            self._prove("spec_domain", f"{rule} #{i} has a meaning", clause.span, defined)
            if prove:
                self._prove(rule, f"{rule} #{i} holds", clause.span, truth)
            self._assume(t.and_(defined, truth))
        if prove:
            self._facts = before

    def _function(self, fn: FnDecl, inputs: Env) -> None:
        t = self.terms
        self._fn, self._old = fn, inputs
        self._measure: Optional[Term] = None
        if fn.decreases is not None:
            (self._measure,), defined = self._spec(fn.decreases, inputs, inputs)
            self._prove("spec_domain", "decreases has a meaning", fn.decreases.span, defined)
            self._prove("fn_decreases_nonneg", "decreases is not negative", fn.decreases.span, t.le(t.int(0), self._measure))
        env = dict(inputs)
        if not self._block(fn.body or [], env) and _is_void(fn.return_type):
            self._return(None, env)

    def _return(self, result: Optional[Value], env: Env) -> None:
        # A parameter that is not `mut` keeps the caller's value in ensures, even where the body hides its name.
        after = {p.name: env[p.name] if p.mutable else self._old[p.name] for p in self._fn.params}
        if result is not None:
            after["result"] = result
        self._claims("postcondition", self._fn.ensures, after, self._old)

    # -- values ------------------------------------------------------------

    def _any(self, label: str, t: TypeNode, layout: Optional[Layout] = None) -> Value:
        return tuple(self.terms.fresh(label, p.sort, p.limits) for p in (layout or self.layout).parts(t))

    def _default(self, t: TypeNode) -> Value:
        """Fills the places of an array or map that hold nothing. No rule ever looks at them."""
        found = []
        for p in self.layout.parts(t):
            value = self.terms.false if p.sort[-1] == BOOL else self.terms.int(0)
            for index in reversed(p.sort[:-1]):
                value = self.terms.constant(index, value)
            found.append(value)
        return tuple(found)

    def _at(self, parts: Value, place: Term) -> Value:
        return tuple(self.terms.apply(f, place) for f in parts)

    def _with(self, parts: Value, place: Term, new: Value) -> Value:
        return tuple(self.terms.store(f, place, v) for f, v in zip(parts, new))

    def _choice(self, condition: Term, a: Value, b: Value) -> Value:
        return tuple(self.terms.ite(condition, x, y) for x, y in zip(a, b))

    def _inside(self, array: Value, place: Term) -> Term:
        return self.terms.and_(self.terms.le(self.terms.int(0), place), self.terms.lt(place, array[0]))

    def _equal(self, a: Value, b: Value, t: TypeNode) -> Term:
        """The same value, whatever is in the places that hold nothing."""
        terms = self.terms
        if all(x is y for x, y in zip(a, b)):
            return terms.true
        if isinstance(t, ArrayType):
            same_length = terms.eq(a[0], b[0])
            for known in (a[0], b[0]):
                if known.op == "int" and known.data <= MAX_SPELLED_OUT:
                    return terms.and_(same_length, *(
                        self._equal(self._at(a[1:], terms.int(i)), self._at(b[1:], terms.int(i)), t.elem) for i in range(known.data)))
            place = terms.binder(INT)
            same = self._equal(self._at(a[1:], place), self._at(b[1:], place), t.elem)
            return terms.and_(same_length, terms.forall([place], terms.implies(self._inside(a, place), same)))
        if isinstance(t, MapType):
            key = terms.binder(self.layout.index(t.key))
            there, also = terms.apply(a[0], key), terms.apply(b[0], key)
            same = self._equal(self._at(a[1:], key), self._at(b[1:], key), t.val)
            limits = self.layout.scalar_limits(t.key)
            possible = terms.within(key, limits) if limits != Range() else terms.true
            return terms.forall([key], terms.implies(possible, terms.and_(terms.eq(there, also), terms.implies(there, same))))
        if isinstance(t, StructType) and t.name not in self.layout.enums:
            fields = [(self.layout.field(t.name, f.name)) for f in self.layout.structs[t.name].fields]
            return terms.and_(*(self._equal(a[where], b[where], of) for where, of in fields))
        return terms.eq(a[0], b[0])

    def _variant(self, e: tuple[str, str] | EnumLit) -> Term:
        enum, variant = (e.enum_name, e.variant) if isinstance(e, EnumLit) else e
        return self.terms.int(self.layout.enums[enum].variants.index(variant))

    # -- contract expressions ----------------------------------------------

    def _spec(self, e: Expr, env: Env, old: Env) -> tuple[Value, Term]:
        """The value, and the condition under which the expression has one at all.

        `a && b`, `a || b`, `a ==> b`, `if` and `match` only need the parts that they look at. Numbers have no size limit."""
        t = self.terms

        def each(*parts: Expr) -> tuple[list[Value], Term]:
            found = [self._spec(p, env, old) for p in parts]
            return [v for v, _ in found], t.and_(*(d for _, d in found))

        if isinstance(e, IntLit):
            return (t.int(e.value),), t.true
        if isinstance(e, BoolLit):
            return (t.bool(e.value),), t.true
        if isinstance(e, EnumLit):
            return (self._variant(e),), t.true
        if isinstance(e, VarExpr):
            return env[e.name], t.true
        if isinstance(e, OldExpr):
            return self._spec(e.expr, old, old)
        if isinstance(e, CastExpr):
            [value], ok = each(e.expr)
            return value, t.and_(ok, t.within(value[0], self.layout.scalar_limits(e.target_type)))
        if isinstance(e, UnaryOp):
            [(value,)], ok = each(e.operand)
            return (t.not_(value) if e.op == "!" else t.sub(t.int(0), value),), ok
        if isinstance(e, BinOp) and e.op in ("&&", "||", "==>"):
            (a,), ok = self._spec(e.left, env, old)
            (b,), also = self._spec(e.right, env, old)
            looked_at = t.not_(a) if e.op == "||" else a
            value = t.and_(a, b) if e.op == "&&" else t.or_(a, b) if e.op == "||" else t.implies(a, b)
            return (value,), t.and_(ok, t.implies(looked_at, also))
        if isinstance(e, BinOp):
            [a, b], ok = each(e.left, e.right)
            if e.op in ("/", "%"):
                ok = t.and_(ok, t.not_(t.eq(b[0], t.int(0))))
            return (self._operation(e, a, b),), ok
        if isinstance(e, IndexExpr):
            [container, (place,)], ok = each(e.target, e.index)
            held = t.apply(container[0], place) if isinstance(_type(e.target), MapType) else self._inside(container, place)
            return self._at(container[1:], place), t.and_(ok, held)
        if isinstance(e, FieldExpr):
            [value], ok = each(e.target)
            return value[self._field(e)], ok
        if isinstance(e, StructLit):
            values, ok = each(*(v for _, v in e.fields))
            return self._struct(e, values), ok
        if isinstance(e, ArrayLit):
            values, ok = each(*e.elements)
            return self._array(e, values), ok
        if isinstance(e, MapLit):
            keys, ok = each(*(k for k, _ in e.entries))
            values, also = each(*(v for _, v in e.entries))
            limits = self.layout.scalar_limits(_map(e).key)
            return self._mapping(e, [k[0] for k in keys], values), t.and_(ok, also, *(t.within(k[0], limits) for k in keys if limits != Range()))
        if isinstance(e, IfExpr):
            (c,), ok = self._spec(e.cond, env, old)
            (a, first), (b, second) = self._spec(e.then_expr, env, old), self._spec(e.else_expr, env, old)
            return self._choice(c, a, b), t.and_(ok, t.implies(c, first), t.implies(t.not_(c), second))
        if isinstance(e, MatchExpr):
            (subject,), ok = self._spec(e.scrutinee, env, old)
            arms = [(self._hits(subject, arm.pattern), *self._spec(arm.body, env, old)) for arm in e.arms]
            value, defined = arms[-1][1:]
            for hit, this, its in reversed(arms[:-1]):
                value, defined = self._choice(hit, this, value), t.ite(hit, its, defined)
            return value, t.and_(ok, defined)
        if isinstance(e, CallExpr):
            args, ok = each(*e.args)
            if e.callee in self.spec_fns:
                value, defined = self._inline(self.spec_fns[e.callee], args)
                return value, t.and_(ok, defined)
            return self._builtin(e, args), ok
        if isinstance(e, QuantifierExpr):
            return self._quantified(e, env, old)
        raise WPUnsupported(f"{type(e).__name__} in a contract")

    def _quantified(self, e: QuantifierExpr, env: Env, old: Env) -> tuple[Value, Term]:
        t, binders, possible, scope = self.terms, [], [], {}
        for name, of in e.binders:
            parts = self.layout.parts(of)
            if any(len(p.sort) > 1 for p in parts):
                raise NotExpressible(f"`{e.kind}` over {type_to_str(of)}: plain logic only ranges over numbers, flags, enums and structs of them")
            scope[name] = tuple(t.binder(p.sort[0]) for p in parts)
            binders += scope[name]
            possible += [t.within(v, p.limits) for v, p in zip(scope[name], parts) if p.limits != Range()]
        (body,), defined = self._spec(e.body, {**env, **scope}, {**old, **scope})
        inside = t.and_(*possible)
        value = t.forall(binders, t.implies(inside, body)) if e.kind == "forall" else t.exists(binders, t.and_(inside, body))
        return (value,), t.forall(binders, t.implies(inside, defined))

    def _inline(self, fn: SpecFnDecl, args: list[Value]) -> tuple[Value, Term]:
        if fn.decreases is not None and calls_itself(fn):
            return self._recursive_call(fn, args)
        key = (fn.name, *(x.number for v in args for x in v))
        if key not in self._inlined:
            scope, t = dict(zip((p.name for p in fn.params), args)), self.terms
            defined = self._acceptable(fn, scope, t.true)
            value, ok = self._spec(fn.body, scope, scope)
            self._inlined[key] = value, t.and_(defined, t.implies(defined, ok))
        return self._inlined[key]

    def _acceptable(self, fn: SpecFnDecl, scope: Env, defined: Term) -> Term:
        t = self.terms
        for clause in fn.requires:
            (truth,), ok = self._spec(clause, scope, scope)
            defined = t.and_(defined, t.implies(defined, t.and_(ok, truth)))
        return defined

    def _recursion(self, fn: SpecFnDecl, args: list[Value]) -> Recursion:
        key = (fn.name, *(part.number for value in args for part in value if len(part.sort) > 1))
        if key not in self._recursions:
            [result] = self.layout.parts(fn.return_type)
            sort = (*(part.sort[0] for value in args for part in value if len(part.sort) == 1), *result.sort)
            found = self._recursions[key] = Recursion(fn, args, self.terms.fresh(fn.name, sort), self.terms.fresh(f"{fn.name} otherwise", sort))
            self._by_name[found.value.data] = found

            def same_as(places: tuple[Term, ...], other: str, its: tuple[Term, ...]) -> Optional[Term]:
                return self._same_arguments(found, places, self._by_name[other], its)

            self.terms.meanings[found.value.data] = Meaning(lambda places: self._body(found, places), same_as)  # type: ignore[index]
        return self._recursions[key]

    def _body(self, recursion: Recursion, places: tuple[Term, ...]) -> Term:
        fn, outside = recursion.fn, self._reading
        scope = dict(zip((p.name for p in fn.params), recursion.arguments(places)))
        assert fn.decreases is not None
        self._reading = recursion, self._spec(fn.decreases, scope, scope)[0][0]
        (value,), _ = self._spec(fn.body, scope, scope)
        self._reading = outside
        return value

    def _same_arguments(self, one: Recursion, places: tuple[Term, ...], other: Recursion, its: tuple[Term, ...]) -> Optional[Term]:
        """A condition under which both calls have the same arguments, so that they have the same value.

        `forall k. a[k] == b[k]` is there as `a[c] == b[c]` for a new name c. That may be used in this place, because if the two
        differ anywhere, c can be such a position, and then nothing is said."""
        if one.fn is not other.fn:
            return None
        t, found = self.terms, self.terms.true
        for p, a, b in zip(one.fn.params, one.arguments(places), other.arguments(its)):
            same = self._equal(a, b, p.type_ann)
            for part in same.args if same.op == "and" else (same,):
                found = t.and_(found, named(t, part) if part.op == "forall" else part)
        return found

    def _recursive_call(self, fn: SpecFnDecl, args: list[Value]) -> tuple[Value, Term]:
        t, recursion, scope = self.terms, self._recursion(fn, args), dict(zip((p.name for p in fn.params), args))
        numbers = (t.within(v[0], self.layout.scalar_limits(p.type_ann)) for p, v in zip(fn.params, args) if isinstance(p.type_ann, PrimitiveType) and v[0].sort == (INT,))
        defined = self._acceptable(fn, scope, t.and_(*numbers))
        value, other = recursion.value, recursion.other
        for place in recursion.scalars(args):
            value, other = t.apply(value, place), t.apply(other, place)
        if self._reading is not None and self._reading[0] is recursion:
            assert fn.decreases is not None
            (measure,), ok = self._spec(fn.decreases, scope, scope)
            smaller = t.and_(t.le(t.int(0), measure), t.lt(measure, self._reading[1]))
            defined, value = t.and_(defined, t.implies(defined, t.and_(ok, smaller))), t.ite(smaller, value, other)
        return (value,), defined

    # -- what contracts and programs have in common --------------------------

    def _operation(self, e: BinOp, left: Value, right: Value) -> Term:
        t = self.terms
        if e.op in ("==", "!="):
            same = self._equal(left, right, _type(e.left))
            return same if e.op == "==" else t.not_(same)
        (a,), (b,) = left, right
        make = {"+": t.add, "-": t.sub, "*": t.mul, "/": t.quotient, "%": t.remainder, "<": t.lt, "<=": t.le}
        if e.op in (">", ">="):
            return t.lt(b, a) if e.op == ">" else t.le(b, a)
        if e.op not in make:
            raise WPUnsupported(f"operator {e.op}")
        return make[e.op](a, b)

    def _field(self, e: FieldExpr) -> slice:
        of = _type(e.target)
        assert isinstance(of, StructType)
        return self.layout.field(of.name, e.field)[0]

    def _struct(self, e: StructLit, values: list[Value]) -> Value:
        given = dict(zip((name for name, _ in e.fields), values))
        return tuple(x for f in self.layout.structs[e.struct_name].fields for x in given[f.name])

    def _array(self, e: ArrayLit, values: list[Value]) -> Value:
        of, t = _type(e), self.terms
        assert isinstance(of, ArrayType)
        parts = tuple(t.constant(INT, v) for v in self._default(of.elem))
        for i, value in enumerate(values):
            parts = self._with(parts, t.int(i), value)
        return (t.int(len(values)), *parts)

    def _mapping(self, e: MapLit, keys: list[Term], values: list[Value]) -> Value:
        found = self._default(_map(e))
        for key, value in zip(keys, values):
            found = self._with(found, key, (self.terms.true, *value))
        return found

    def _hits(self, subject: Term, pattern: Optional[tuple[str, str]]) -> Term:
        return self.terms.true if pattern is None else self.terms.eq(subject, self._variant(pattern))

    def _builtin(self, e: CallExpr, args: list[Value]) -> Value:
        t = self.terms
        if e.callee == "len":
            return args[0][:1]
        if e.callee == "has_key":
            return (t.apply(args[0][0], args[1][0]),)
        if e.callee == "get_or":
            return self._choice(t.apply(args[0][0], args[1][0]), self._at(args[0][1:], args[1][0]), args[2])
        if e.callee == "remove":  # what the other parts say about a key that is not there means nothing
            return (t.store(args[0][0], args[1][0], t.false), *args[0][1:])
        raise WPUnsupported(f"call of '{e.callee}'")

    # -- program expressions -------------------------------------------------

    def _run(self, e: Expr, env: Env) -> Value:
        """The value of an expression in a program. Everything that could go wrong becomes an obligation."""
        t = self.terms
        if isinstance(e, IntLit):
            return (t.int(e.value),)
        if isinstance(e, BoolLit):
            return (t.bool(e.value),)
        if isinstance(e, EnumLit):
            return (self._variant(e),)
        if isinstance(e, VarExpr):
            return env[e.name]
        if isinstance(e, CastExpr):
            value = self._run(e.expr, env)
            self._fits(value[0], e.target_type, e)
            return value
        if isinstance(e, UnaryOp):
            (value,) = self._run(e.operand, env)
            if e.op == "!":
                return (t.not_(value),)
            result = t.sub(t.int(0), value)
            self._fits(result, _type(e), e)
            return (result,)
        if isinstance(e, BinOp) and e.op in ("&&", "||"):
            (a,) = self._run(e.left, env)
            with self._when(a if e.op == "&&" else t.not_(a)):
                (b,) = self._run(e.right, env)
            return (t.and_(a, b) if e.op == "&&" else t.or_(a, b),)
        if isinstance(e, BinOp):
            left, right = self._run(e.left, env), self._run(e.right, env)
            if e.op in ("/", "%"):
                self._prove("div_by_zero", f"the right side of `{e.op}` is not zero", e.span, t.not_(t.eq(right[0], t.int(0))))
                of = _type(e)
                if isinstance(of, PrimitiveType) and of.name in SIGNED_FIXED_INT_TYPES:
                    lowest = t.eq(left[0], t.int(INT_BOUNDS[of.name][0]))
                    self._prove("int_overflow", f"`{e.op}` fits into {of.name}", e.span, t.not_(t.and_(lowest, t.eq(right[0], t.int(-1)))))
            result = self._operation(e, left, right)
            if e.op in ("+", "-", "*"):
                self._fits(result, _type(e), e)
            return (result,)
        if isinstance(e, IndexExpr):
            container, (place,) = self._run(e.target, env), self._run(e.index, env)
            self._reach(e, container, place)
            return self._at(container[1:], place)
        if isinstance(e, FieldExpr):
            return self._run(e.target, env)[self._field(e)]
        if isinstance(e, StructLit):
            return self._struct(e, [self._run(v, env) for _, v in e.fields])
        if isinstance(e, ArrayLit):
            return self._array(e, [self._run(v, env) for v in e.elements])
        if isinstance(e, MapLit):
            entries = [(self._run(k, env)[0], self._run(v, env)) for k, v in e.entries]
            return self._mapping(e, [k for k, _ in entries], [v for _, v in entries])
        if isinstance(e, IfExpr):
            (c,) = self._run(e.cond, env)
            with self._when(c):
                a = self._run(e.then_expr, env)
            with self._when(t.not_(c)):
                b = self._run(e.else_expr, env)
            return self._choice(c, a, b)
        if isinstance(e, MatchExpr):
            (subject,) = self._run(e.scrutinee, env)
            arms, missed = [], t.true
            for arm in e.arms:
                hit = self._hits(subject, arm.pattern)
                with self._when(t.and_(missed, hit)):
                    arms.append((hit, self._run(arm.body, env)))
                missed = t.and_(missed, t.not_(hit))
            value = arms[-1][1]
            for hit, this in reversed(arms[:-1]):
                value = self._choice(hit, this, value)
            return value
        if isinstance(e, CallExpr):
            args = [self._run(a, env) for a in e.args]
            return self._call(self.fns[e.callee], e, args, env) if e.callee in self.fns else self._builtin(e, args)
        raise WPUnsupported(f"{type(e).__name__} in a program")

    def _fits(self, value: Term, of: TypeNode, e: Expr) -> None:
        if is_fixed_int_type(of):
            self._prove("int_overflow", f"the value fits into {type_to_str(of)}", e.span, self.terms.within(value, self.layout.scalar_limits(of)))

    def _reach(self, e: IndexExpr, container: Value, place: Term) -> None:
        if isinstance(_type(e.target), MapType):
            self._prove("map_key_present", "the key is in the map", e.span, self.terms.apply(container[0], place))
        else:
            self._prove("array_bounds", "the index is inside the array", e.span, self._inside(container, place))

    def _call(self, callee: FnDecl, e: CallExpr, args: list[Value], env: Env) -> Value:
        t, before = self.terms, dict(zip((p.name for p in callee.params), args))
        known = []  # that a clause has a meaning follows from the ones before it; the callee's own obligations say so
        for i, clause in enumerate(callee.requires, start=1):
            (truth,), defined = self._spec(clause, before, before)
            self._prove("call_precondition", f"requires #{i} of '{callee.name}' holds here", e.span, truth, *known)
            known += [defined, truth]
        if callee.name in self._cycle.get(self._fn.name, ()):
            assert callee.decreases is not None and self._measure is not None
            (measure,), defined = self._spec(callee.decreases, before, before)
            known.append(defined)  # for the same reason
            self._prove("fn_decreases_nonneg", f"decreases of '{callee.name}' is not negative here", e.span, t.le(t.int(0), measure), *known)
            self._prove("fn_decreases_strict", f"decreases of '{callee.name}' is smaller than that of '{self._fn.name}'", e.span,
                        t.lt(measure, self._measure), *known)
        after = dict(before)
        for p, a in zip(callee.params, e.args):
            if p.mutable:
                if e is not self._effect or not isinstance(a, VarExpr):
                    raise WPUnsupported(f"the call of '{callee.name}' changes a variable in the middle of an expression")
                after[p.name] = env[a.name] = self._any(a.name, p.type_ann)
        result = self._any(callee.name, callee.return_type)
        if not _is_void(callee.return_type):
            after["result"] = result
        for clause in callee.ensures:
            (truth,), defined = self._spec(clause, after, before)
            self._assume(t.and_(defined, truth))
        return result

    # -- statements ----------------------------------------------------------

    def _whole(self, e: Expr, env: Env) -> Value:
        """An expression in a place where a call may change variables: the whole right side of a statement."""
        self._effect = e
        value = self._run(e, env)
        self._effect = None
        return value

    def _block(self, stmts: list[Stmt], env: Env) -> bool:
        """Updates `env`. True if no run gets past the block, because every one has returned."""
        hidden: dict[str, Optional[Value]] = {}  # what a name meant outside, if the block declares it again
        types, self._types = self._types, dict(self._types)
        gone = False
        for s in stmts:
            if isinstance(s, LetStmt):
                value = self._whole(s.value, env)
                hidden.setdefault(s.name, env.get(s.name))
                env[s.name] = value
                self._types[s.name] = s.inferred_type or _type(s.value)
            elif gone := self._statement(s, env):
                break
        self._types = types
        for name, value in hidden.items():
            if value is None:
                del env[name]
            else:
                env[name] = value
        return gone

    def _statement(self, s: Stmt, env: Env) -> bool:
        t = self.terms
        if isinstance(s, AssignStmt):
            value = self._whole(s.value, env)  # first: it may change what the left side means
            self._assign(s.target, value, env)
        elif isinstance(s, ExprStmt):
            self._whole(s.expr, env)
        elif isinstance(s, AssertStmt):
            (truth,), defined = self._spec(s.expr, env, self._old)
            self._prove("spec_domain", "the assertion has a meaning", s.span, defined)
            self._prove("assert", "the assertion holds", s.span, truth, defined)
            self._assume(t.and_(defined, truth))
        elif isinstance(s, ReturnStmt):
            self._return(None if s.value is None else self._whole(s.value, env), env)
            self._assume(t.false)
            return True
        elif isinstance(s, IfStmt):
            return self._if(s, env)
        elif isinstance(s, WhileStmt):
            self._while(s, env)
        else:
            raise WPUnsupported(type(s).__name__)
        return False

    def _if(self, s: IfStmt, env: Env) -> bool:
        (condition,) = self._whole(s.cond, env)
        first, second = dict(env), dict(env)
        with self._when(condition):
            gone = self._block(s.then_block, first)
        with self._when(self.terms.not_(condition)):
            also_gone = self._block(s.else_block or [], second)
        for name in env:
            env[name] = second[name] if gone else first[name] if also_gone else self._choice(condition, first[name], second[name])
        return gone and also_gone

    def _assign(self, target: Expr, value: Value, env: Env) -> None:
        steps: list[tuple[Value, Any]] = []  # from the variable inwards: the whole, and where in it the next part is
        path: list[Expr] = []
        while isinstance(target, (IndexExpr, FieldExpr)):
            path.append(target)
            target = target.target
        if not isinstance(target, VarExpr):
            raise WPUnsupported("assignment to something that is not a variable or a part of one")
        inner = env[target.name]
        for i, step in enumerate(reversed(path)):
            if isinstance(step, FieldExpr):
                where: Any = self._field(step)
                steps.append((inner, where))
                inner = inner[where]
                continue
            assert isinstance(step, IndexExpr)
            (where,) = self._run(step.index, env)
            last = i == len(path) - 1
            if not (last and isinstance(_type(step.target), MapType)):  # writing a new key is what maps are for
                self._reach(step, inner, where)
            steps.append((inner, where))
            inner = self._at(inner[1:], where)
        for whole, where in reversed(steps):
            if isinstance(where, slice):
                value = (*whole[:where.start], *value, *whole[where.stop:])
            elif len(whole[0].sort) == 1:
                value = (whole[0], *self._with(whole[1:], where, value))  # an array keeps its length
            else:
                value = self._with(whole, where, (self.terms.true, *value))  # a map has the key from now on
        env[target.name] = value

    def _while(self, s: WhileStmt, env: Env) -> None:
        t = self.terms
        if s.decreases is None:
            self._prove("loop_decreases_missing", "the loop says why it ends", s.span, t.false)
            s_decreases: Expr = IntLit(0, s.span)
        else:
            s_decreases = s.decreases
        self._claims("loop_invariant_entry", s.invariants, env, self._old)
        named = self._changed([s], frozenset())
        changed = [name for name in env if name in named]
        start = self._facts

        def any_state() -> Env:
            """Some state in which the loop condition is looked at."""
            state = {**env, **{name: self._any(name, self._types[name]) for name in changed}}
            for clause in s.invariants:
                (truth,), defined = self._spec(clause, state, self._old)
                self._assume(t.and_(defined, truth))
            return state

        state = any_state()
        (condition,) = self._whole(s.cond, state)
        with self._when(condition):
            (before,), defined = self._spec(s_decreases, state, self._old)
            self._prove("spec_domain", "decreases has a meaning", s_decreases.span, defined)
            self._prove("loop_decreases_nonneg", "decreases is not negative", s_decreases.span, t.le(t.int(0), before))
            if not self._block(s.body, state):
                self._claims("loop_invariant_preserve", s.invariants, state, self._old)
                invariants = []
                for clause in s.invariants:
                    (truth,), defined = self._spec(clause, state, self._old)
                    invariants += [defined, truth]
                (after,), defined = self._spec(s_decreases, state, self._old)
                self._prove("spec_domain", "decreases has a meaning after the body", s_decreases.span, defined, *invariants)
                self._prove("loop_decreases_strict", "decreases gets smaller", s_decreases.span, t.lt(after, before), *invariants)
        self._facts = start
        env.update(any_state())
        proved, self.obligations = self.obligations, []  # the condition was checked above, for every state
        (condition,) = self._whole(s.cond, env)
        self.obligations = proved
        self._assume(t.not_(condition))

    def _changed(self, stmts: list[Stmt], local: frozenset[str]) -> set[str]:
        """The variables from outside that these statements may write to. `local` hides the ones with the same name."""
        found: set[str] = set()
        for s in stmts:
            for e in expressions_in([v for v in vars(s).values() if isinstance(v, Expr)]):
                if isinstance(e, CallExpr) and e.callee in self.fns:
                    found |= {a.name for a, p in zip(e.args, self.fns[e.callee].params) if p.mutable and isinstance(a, VarExpr)} - local
            if isinstance(s, LetStmt):
                local |= {s.name}
            elif isinstance(s, AssignStmt):
                target = s.target
                while isinstance(target, (IndexExpr, FieldExpr)):
                    target = target.target
                if isinstance(target, VarExpr) and target.name not in local:
                    found.add(target.name)
            elif isinstance(s, IfStmt):
                found |= self._changed(s.then_block, local) | self._changed(s.else_block or [], local)
            elif isinstance(s, WhileStmt):
                found |= self._changed(s.body, local)
        return found


def _is_void(t: TypeNode) -> bool:
    return isinstance(t, PrimitiveType) and t.name == "void"


def _type(e: Expr) -> TypeNode:
    if isinstance(e, (BoolLit, QuantifierExpr)):
        return PrimitiveType("bool", e.span)
    found = getattr(e, "inferred_type", None)
    if found is None:
        raise WPUnsupported(f"{type(e).__name__} without a type")
    return found


def _map(e: MapLit) -> MapType:
    found = _type(e)
    assert isinstance(found, MapType)
    return found


def wp_queries(program: Program) -> list[Query]:
    return WPGenerator(program).generate()


PROOF_TRIES_MS = (300, 3_000)


def wp_cross_check(ctx: PluginContext) -> PluginOutput:
    """Built-in plugin `wp-cross-check`: everything is proved a second time, from obligations that were worked out a second time."""
    from zeta.cross_check import NoSolver, ask
    from zeta.plugins import Finding, PluginOutput

    try:
        found = wp_queries(ctx.program)
    except (WPUnsupported, NotExpressible) as exc:
        return PluginOutput([Finding("ERROR", "WP_CROSS_CHECK_UNDECIDED", f"the second frontend cannot express this program: {exc}")])
    obligations = [i for i, q in enumerate(found) if q.rule != "requires"]
    details: dict[str, Any] = {"frontend": "backward-wp", "wp_smt2_sha256": digest(found), "proofs": len(obligations)}
    program = getattr(ctx, "proof_checker", None)
    try:
        checker = ProofChecker(program, ctx.budget) if program is not None else None
        with tempfile.TemporaryDirectory() as name:
            solver, replies = ask(found, ctx.budget, proof_tries=PROOF_TRIES_MS, proof_folder=Path(name) if checker else None)
            complete = [i for i in obligations if "sha256" in replies[i].get("proof", {})]
            opinions = checker.check_all([(found[i].scripts[replies[i]["script"]], Path(name) / f"{i}.alethe") for i in complete]) if checker else []
    except NoSolver as exc:
        return PluginOutput([Finding("ERROR", "WP_CROSS_CHECK_UNAVAILABLE", str(exc))], details)
    except CheckerProblem as exc:
        return PluginOutput([Finding("ERROR", "PROOF_CHECKER_UNAVAILABLE", f"--proof-checker: {exc}")],
                            {**details, "third_party_check": {"status": "failed"}})

    findings = [f for f in map(_verdict, found, replies) if f is not None]
    confirmed = [i for i in obligations if replies[i]["answer"] == "unsat"]
    unproved = [i for i in confirmed if i not in complete]
    accepted = [i for i, opinion in zip(complete, opinions) if opinion == "valid"]
    third_party: dict[str, Any] = {"status": "not requested"}

    def report(severity: str, rule: str, i: int, message: str) -> None:
        q = found[i]
        findings.append(Finding(severity, rule, message, function=q.fn_name, line=q.line, col=q.col))

    if checker is not None:
        third_party = {"status": "done", **checker.about, "accepted": len(accepted), "rejected": len(complete) - len(accepted), "no_proof": len(unproved)}
        for i, opinion in zip(complete, opinions):
            if opinion != "valid":
                report("ERROR", "PROOF_REJECTED", i, f"{checker.about['checker']} does not accept the proof that {found[i].message}: {opinion}")
        for i in unproved:
            report("ERROR", "PROOF_MISSING", i, f"cvc5 agrees that {found[i].message}, but has no proof that could be checked: {replies[i]['proof']['problem']}")
    elif unproved:
        report("WARNING", "PROOF_MISSING", unproved[0],
               f"cvc5 agrees with all of them, but for {len(unproved)} of {len(obligations)} obligations it has no complete proof: "
               f"{replies[unproved[0]]['proof']['problem']}")
    return PluginOutput(findings, {
        **details,
        "solver": solver,
        "confirmed": len(confirmed),
        # A complete Alethe proof exists. cvc5 checked it itself, before the translation to Alethe; nobody else did, unless third_party_check says so.
        "alethe_proof_checked": len(complete),
        "alethe_proof_sha256": hashlib.sha256("\n".join(replies[i]["proof"]["sha256"] for i in complete).encode()).hexdigest() if complete else None,
        "third_party_check": third_party,
        "requires_satisfiable": {q.fn_name: r["answer"] == "sat" for q, r in zip(found, replies) if q.rule == "requires"},
    })


def _verdict(query: Query, reply: dict[str, Any]) -> Optional[Finding]:
    from zeta.plugins import Finding

    where: dict[str, Any] = {"function": query.fn_name, "line": query.line, "col": query.col}
    if query.rule == "requires":  # asked the other way round: `unsat` means that every proof about this function is empty
        if reply["answer"] == "unsat":
            return Finding("ERROR", "WP_VACUOUS", f"no input satisfies the requires clauses of '{query.fn_name}'", **where)
        return None
    if reply["answer"] == "unsat":
        return None
    if reply["answer"] == "sat":
        return Finding("ERROR", "WP_FRONTENDS_DISAGREE", f"The second frontend has a counterexample to this: {query.message}", **where)
    return Finding("ERROR", "WP_CROSS_CHECK_UNDECIDED", f"The second frontend could not prove this: {query.message} ({reply.get('detail', '')})", **where)

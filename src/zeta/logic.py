"""Plain logic for the second frontend (wp.py): truth values, integers and functions between them, and nothing else.

There are no datatypes and no SMT arrays. A struct is its fields, an array is its length and one function from positions
to each part of an element, a map is "is this key there?" and one function from keys to each part of a value. So every
question that is asked here lies in the part of SMT-LIB2 for which cvc5 writes proofs that another program can check.

Nothing in this file or in wp.py uses Z3 or the symbolic executor in verifier.py. A mistake would have to be made twice.

The constructors simplify, but only with steps that are true for every value. They are the trusted part of this file,
together with `Question`, which writes the SMT-LIB2 text.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Callable, Iterable, Iterator, Optional, Sequence

MAX_TEXT = 20_000_000
UNFOLDED = 3  # how often the meaning of a recursive function is written out around the values that a question is about

BOOL, INT = "Bool", "Int"
Sort = tuple[str, ...]  # ("Int",) is an integer, ("Int", "Bool") a function from integers to truth values


class NotExpressible(Exception):
    """This cannot be said in plain logic. It counts as an open question, never as a proof."""


@dataclass(frozen=True)
class Query:
    """One question for a solver, as text. Both frontends ask in this form."""

    fn_name: str
    rule: str  # the verifier's rule, or "requires" for the question whether any input satisfies the requires clauses
    message: str
    line: int
    col: int
    scripts: tuple[str, ...]  # only the last one says everything; the others are weaker, so only their `unsat` counts


def digest(found: list[Query]) -> str:
    """Identifies the set of questions, so that two reports can be compared."""
    total = hashlib.sha256()
    for q in found:
        total.update(f"{q.fn_name}\0{q.rule}\0{q.line}\0{q.col}\0{len(q.scripts)}\0".encode())
        for text in q.scripts:
            total.update(hashlib.sha256(text.encode()).digest())
    return total.hexdigest()


class Term:
    """One node of a shared formula. Two nodes with the same content are the same object (see Terms)."""

    __slots__ = ("op", "args", "data", "sort", "number", "open")

    def __init__(self, op: str, args: tuple[Term, ...], data: object, sort: Sort, number: int, is_open: bool) -> None:
        self.op, self.args, self.data, self.sort, self.number, self.open = op, args, data, sort, number, is_open

    def __repr__(self) -> str:
        return f"<{self.op}#{self.number}>"


@dataclass(frozen=True)
class Range:
    """What the declared type says about a variable, or about every value of a function."""

    low: Optional[int] = None
    high: Optional[int] = None
    key: Optional[Range] = None  # for "is this key there?": only keys in this range can be


FREE = Range()


@dataclass
class Meaning:
    """A function that is defined in terms of itself: for all `places`, its value is `body(places)`.

    Whoever makes one has to see to it that such a function exists, see Recursion in wp.py."""

    body: Callable[[tuple[Term, ...]], Term]
    same_as: Callable[[tuple[Term, ...], str, tuple[Term, ...]], Optional[Term]]  # places, another function and its places: why the values are equal


class Terms:
    def __init__(self) -> None:
        self._known: dict[tuple[object, ...], Term] = {}
        self._applied: dict[tuple[int, int], Term] = {}
        self._fresh = 0
        self.ranges: dict[str, Range] = {}
        self.meanings: dict[str, Meaning] = {}  # of variables with a function sort
        self.true = self._make("true", (), None, (BOOL,))
        self.false = self._make("false", (), None, (BOOL,))

    def _make(self, op: str, args: tuple[Term, ...], data: object, sort: Sort, is_open: Optional[bool] = None) -> Term:
        key = (op, data, sort, *(a.number for a in args))
        term = self._known.get(key)
        if term is None:
            term = self._known[key] = Term(op, args, data, sort, len(self._known), any(a.open for a in args) if is_open is None else is_open)
        return term

    # -- variables ---------------------------------------------------------

    def fresh(self, label: str, sort: Sort, limits: Range = FREE) -> Term:
        self._fresh += 1
        name = f"{''.join(c if c.isascii() and c.isalnum() else '_' for c in label)}.{self._fresh}"
        self.ranges[name] = limits
        return self._make("var", (), name, sort)

    def binder(self, kind: str) -> Term:
        self._fresh += 1
        return self._make("bound", (), f"q.{self._fresh}", (kind,), True)

    # -- truth values ------------------------------------------------------

    def bool(self, value: bool) -> Term:
        return self.true if value else self.false

    def not_(self, a: Term) -> Term:
        if a.op in ("true", "false"):
            return self.bool(a is self.false)
        return a.args[0] if a.op == "not" else self._make("not", (a,), None, (BOOL,))

    def _join(self, op: str, parts: Iterable[Term], neutral: Term, absorbing: Term) -> Term:
        found: dict[int, Term] = {}
        for p in parts:
            for q in p.args if p.op == op else (p,):
                if q is absorbing:
                    return absorbing
                if q is not neutral:
                    found.setdefault(q.number, q)
        if len(found) < 2:
            return next(iter(found.values()), neutral)
        return self._make(op, tuple(found.values()), None, (BOOL,))

    def and_(self, *parts: Term) -> Term:
        return self._join("and", parts, self.true, self.false)

    def or_(self, *parts: Term) -> Term:
        return self._join("or", parts, self.false, self.true)

    def implies(self, a: Term, b: Term) -> Term:
        if a is self.true:
            return b
        if a is self.false or b is self.true or a is b:
            return self.true
        return self.not_(a) if b is self.false else self._make("=>", (a, b), None, (BOOL,))

    def forall(self, variables: list[Term], body: Term) -> Term:
        return self._quantifier("forall", variables, body)

    def exists(self, variables: list[Term], body: Term) -> Term:
        return self._quantifier("exists", variables, body)

    def _quantifier(self, op: str, variables: list[Term], body: Term) -> Term:
        # Leaving out a binder that is not used is right because every type has a value.
        used = {t.number for t in walk([body]) if t.op == "bound"}
        variables = [v for v in variables if v.number in used]
        if not variables:
            return body
        return self._make(op, (body, *variables), None, (BOOL,), bool(used - {v.number for v in variables} - _bound_inside(body)))

    # -- integers ----------------------------------------------------------

    def int(self, value: int) -> Term:
        return self._make("int", (), value, (INT,))

    def eq(self, a: Term, b: Term) -> Term:
        assert a.sort == b.sort and len(a.sort) == 1
        if a is b:
            return self.true
        if a.op == "int" == b.op:
            return self.false
        for one, other in ((a, b), (b, a)):
            if one is self.true:
                return other
            if one is self.false:
                return self.not_(other)
        return self._make("=", (a, b) if a.number < b.number else (b, a), None, (BOOL,))

    def le(self, a: Term, b: Term) -> Term:
        if a is b:
            return self.true
        if a.op == "int" == b.op:
            return self.bool(a.data <= b.data)  # type: ignore[operator]
        return self._make("<=", (a, b), None, (BOOL,))

    def lt(self, a: Term, b: Term) -> Term:
        return self.not_(self.le(b, a))

    def add(self, a: Term, b: Term) -> Term:
        if a.op == "int" == b.op:
            return self.int(a.data + b.data)  # type: ignore[operator]
        if b.op == "int" and b.data == 0:
            return a
        return b if a.op == "int" and a.data == 0 else self._make("+", (a, b), None, (INT,))

    def sub(self, a: Term, b: Term) -> Term:
        if a.op == "int" == b.op:
            return self.int(a.data - b.data)  # type: ignore[operator]
        if b.op == "int" and b.data == 0:
            return a
        return self._make("-", (a, b), None, (INT,))

    def mul(self, a: Term, b: Term) -> Term:
        if a.op == "int" == b.op:
            return self.int(a.data * b.data)  # type: ignore[operator]
        return self._make("*", (a, b), None, (INT,))

    def quotient(self, a: Term, b: Term) -> Term:
        """Zeta's `/`: rounds towards zero. Says nothing if b is 0; the caller has to rule that out."""
        return self._make("quotient", (a, b), None, (INT,))

    def remainder(self, a: Term, b: Term) -> Term:
        """Zeta's `%`: has the sign of a."""
        return self._make("remainder", (a, b), None, (INT,))

    def within(self, a: Term, limits: Range) -> Term:
        return self.and_(self.le(self.int(limits.low), a) if limits.low is not None else self.true,
                         self.le(a, self.int(limits.high)) if limits.high is not None else self.true)

    # -- choice and functions ----------------------------------------------

    def ite(self, c: Term, a: Term, b: Term) -> Term:
        assert a.sort == b.sort
        if a is b or c is self.true:
            return a
        if c is self.false:
            return b
        if c.op == "not":
            c, a, b = c.args[0], b, a
        if a.sort == (BOOL,):
            if a is self.true:
                return self.or_(c, b)
            if a is self.false:
                return self.and_(self.not_(c), b)
            if b is self.true:
                return self.or_(self.not_(c), a)
            if b is self.false:
                return self.and_(c, a)
        return self._make("ite", (c, a, b), None, a.sort)

    def constant(self, index: str, value: Term) -> Term:
        """The function with this value everywhere."""
        return self._make("constant", (value,), None, (index, *value.sort))

    def store(self, f: Term, at: Term, value: Term) -> Term:
        """The function that differs from f at one place."""
        assert f.sort == (*at.sort, *value.sort)
        return self._make("store", (f, at, value), None, f.sort)

    def apply(self, f: Term, at: Term) -> Term:
        """f(at). Everything but variables is resolved here, so no `store` or `constant` is left in a question."""
        key = (f.number, at.number)
        if key not in self._applied:
            self._applied[key] = self._apply(f, at)
        return self._applied[key]

    def _apply(self, f: Term, at: Term) -> Term:
        passed: list[tuple[Term, Term]] = []  # stores that may or may not be the place
        while True:
            if f.op == "store":
                same = self.eq(f.args[1], at)
                if same is self.true:
                    value = f.args[2]
                    break
                if same is not self.false:
                    passed.append((same, f.args[2]))
                f = f.args[0]
            elif f.op == "constant":
                value = f.args[0]
                break
            elif f.op == "ite":
                value = self.ite(f.args[0], self.apply(f.args[1], at), self.apply(f.args[2], at))
                break
            else:
                assert f.op in ("var", "apply")
                value = self._make("apply", (f, at), None, f.sort[1:])
                break
        for same, stored in reversed(passed):
            value = self.ite(same, stored, value)
        return value


def spine(t: Term) -> tuple[Term, tuple[Term, ...]]:
    """The function and the places that it is applied to."""
    places = []
    while t.op == "apply":
        places.append(t.args[1])
        t = t.args[0]
    return t, tuple(reversed(places))


def walk(roots: Iterable[Term]) -> Iterator[Term]:
    """Every node once, arguments first."""
    seen: set[int] = set()
    stack = [(t, False) for t in reversed(list(roots))]
    while stack:
        term, ready = stack.pop()
        if ready:
            yield term
        elif term.number not in seen:
            seen.add(term.number)
            stack.append((term, True))
            stack.extend((a, False) for a in reversed(term.args) if a.number not in seen)


def _bound_inside(body: Term) -> set[int]:
    return {v.number for t in walk([body]) if t.op in ("forall", "exists") for v in t.args[1:]}


def replace(terms: Terms, root: Term, by: dict[int, Term]) -> Term:
    """Put other terms in the place of variables. Names of binders are never used twice, so nothing can be captured."""
    done: dict[int, Term] = dict(by)
    for t in walk([root]):
        if t.number not in done:
            args = tuple(done[a.number] for a in t.args)
            done[t.number] = t if all(a is b for a, b in zip(args, t.args)) else _again(terms, t, args)
    return done[root.number]


def _again(terms: Terms, t: Term, args: tuple[Term, ...]) -> Term:
    if t.op in ("and", "or"):
        return terms.and_(*args) if t.op == "and" else terms.or_(*args)
    if t.op in ("forall", "exists"):
        return terms._quantifier(t.op, list(args[1:]), args[0])
    make: dict[str, Callable[..., Term]] = {
        "not": terms.not_, "=>": terms.implies, "=": terms.eq, "<=": terms.le, "+": terms.add, "-": terms.sub, "*": terms.mul,
        "quotient": terms.quotient, "remainder": terms.remainder, "ite": terms.ite, "store": terms.store, "apply": terms.apply}
    if t.op == "constant":
        return terms.constant(t.sort[0], args[0])
    return make[t.op](*args)


# ---------------------------------------------------------------------------
# From a claim to a question without the outer logic
# ---------------------------------------------------------------------------


def assumed(terms: Terms, fact: Term) -> Iterator[Term]:
    """The facts that together say the same as this one. `exists` at the top gets a name for the thing that exists."""
    stack = [fact]
    while stack:
        f = stack.pop()
        if f.op == "and":
            stack.extend(reversed(f.args))
        elif f.op == "not" and f.args[0].op == "or":
            stack.extend(terms.not_(a) for a in reversed(f.args[0].args))
        elif f.op == "not" and f.args[0].op == "=>":
            stack += [terms.not_(f.args[0].args[1]), f.args[0].args[0]]
        elif f.op == "exists":
            stack.append(named(terms, f))
        elif f.op == "not" and f.args[0].op == "forall":
            stack.append(terms.not_(named(terms, f.args[0])))
        elif f is not terms.true:
            yield f


def named(terms: Terms, quantifier: Term) -> Term:
    return replace(terms, quantifier.args[0], {v.number: terms.fresh("any", v.sort) for v in quantifier.args[1:]})


def goals(terms: Terms, claim: Term) -> Iterator[tuple[list[Term], Term]]:
    """Split a claim into (extra assumptions, smaller claim). All of them together are the claim."""
    stack: list[tuple[list[Term], Term]] = [([], claim)]
    while stack:
        given, goal = stack.pop()
        if goal.op == "and":
            stack.extend((given, part) for part in reversed(goal.args))
        elif goal.op == "=>":
            stack.append(([*given, goal.args[0]], goal.args[1]))
        elif goal.op == "forall":
            stack.append((given, named(terms, goal)))
        elif goal is not terms.true:
            yield given, goal


# ---------------------------------------------------------------------------
# SMT-LIB2
# ---------------------------------------------------------------------------

_WRITTEN = {"not": "not", "and": "and", "or": "or", "=>": "=>", "=": "=", "<=": "<=", "+": "+", "-": "-", "*": "*", "ite": "ite"}


class Question:
    """Can all these facts be true together? `unsat` means: no."""

    def __init__(self, terms: Terms, facts: Iterable[Term]) -> None:
        self.terms = terms
        self.recursive: dict[str, Term] = {}  # the functions with a meaning that occur here
        self._unique: dict[int, Term] = {}
        self._values: dict[int, Term] = {}
        self._learn(facts)
        seen: dict[int, tuple[str, tuple[Term, ...]]] = {}
        for _ in range(UNFOLDED):
            self._learn([fact for t in list(walk(self._unique.values())) if t.number not in seen for fact in self._unfolded(t, seen)])
        self.facts = list(self._unique.values())
        self.nodes = list(walk(self.facts))
        for t in self.nodes:
            if t.op == "var" and t.data in terms.meanings:
                self.recursive[t.data] = t  # type: ignore[index]
        self.quantified = bool(self.recursive) or any(t.op in ("forall", "exists") for t in self.nodes)

    def _learn(self, facts: Iterable[Term]) -> None:
        for fact in facts:
            for part in assumed(self.terms, fact):
                self._unique.setdefault(part.number, part)

    def _unfolded(self, t: Term, seen: dict[int, tuple[str, tuple[Term, ...]]]) -> Iterator[Term]:
        """What the meaning of a recursive function says about this value of it."""
        if t.open or len(t.sort) > 1 or t.op not in ("var", "apply"):
            return
        function, places = spine(t)
        if (meaning := self.terms.meanings.get(function.data)) is None:  # type: ignore[call-overload]
            return
        for number, (other, its) in seen.items():
            if other != function.data and (reason := meaning.same_as(places, other, its)) is not None:
                yield self.terms.implies(reason, self.terms.eq(t, self._values[number]))
        seen[t.number] = function.data, places  # type: ignore[assignment]
        self._values[t.number] = t
        yield self.terms.eq(t, meaning.body(places))

    def _definitions(self) -> Iterator[Term]:
        for name, function in self.recursive.items():
            places = [self.terms.binder(s) for s in function.sort[:-1]]
            value = function
            for p in places:
                value = self.terms.apply(value, p)
            yield self.terms.forall(places, self.terms.eq(value, self.terms.meanings[name].body(tuple(places))))

    def scripts(self) -> list[str]:
        """The last text says everything. The ones before it leave something out, so only `unsat` counts for them."""
        division = [t for t in self.nodes if t.op in ("quotient", "remainder")]
        loose = any(t.open for t in division)  # no fact can be stated about a division inside a quantifier
        if not self.quantified:
            # Every value that the facts look at has its range stated, and the rest of a function can be anything in range.
            return [self._text(exact_division=False, everywhere=False)]
        texts = [self._text(exact_division=False, everywhere=False), self._text(exact_division=loose, everywhere=True)]
        return texts if texts[0] != texts[1] else texts[1:]

    def _ranges(self, everywhere: bool) -> Iterator[Term]:
        terms, functions = self.terms, {}
        for t in self.nodes:
            f, places = spine(t)
            if f.op != "var" or len(t.sort) > 1:
                if f.op == "var" and t.op == "var":
                    functions[f.number] = f
                continue
            if not t.open:
                yield self._in_range(t, terms.ranges[f.data], places)  # type: ignore[index]
        if everywhere:
            for f in functions.values():
                limits = terms.ranges[f.data]  # type: ignore[index]
                places = [terms.binder(s) for s in f.sort[:-1]]
                value = f
                for p in places:
                    value = terms.apply(value, p)
                yield terms.forall(places, self._in_range(value, limits, places))

    def _in_range(self, value: Term, limits: Range, places: Sequence[Term]) -> Term:
        terms = self.terms
        if limits.key is not None:
            return terms.implies(value, terms.within(places[-1], limits.key))
        return terms.within(value, limits) if value.sort == (INT,) else terms.true

    def _division_facts(self) -> Iterator[Term]:
        """What a quotient and a remainder are, for each pair of numbers that is divided somewhere in the question."""
        t, seen = self.terms, set()
        for node in self.nodes:
            if node.op not in ("quotient", "remainder") or node.open or (pair := tuple(a.number for a in node.args)) in seen:
                continue
            seen.add(pair)
            a, b = node.args
            q, r, zero = t.quotient(a, b), t.remainder(a, b), t.int(0)
            negative = t.lt(a, zero)
            defined = t.not_(t.eq(b, zero))
            size = t.ite(negative, t.sub(zero, r), r)
            yield t.implies(defined, t.eq(a, t.add(t.mul(b, q), r)))
            yield t.implies(defined, t.le(zero, size))
            yield t.implies(defined, t.lt(size, t.ite(t.lt(b, zero), t.sub(zero, b), b)))

    def _text(self, exact_division: bool, everywhere: bool) -> str:
        facts = {f.number: f for f in self.facts}
        extra = [*self._ranges(everywhere), *(() if exact_division else self._division_facts()), *(self._definitions() if everywhere else ())]
        for fact in extra:
            for part in assumed(self.terms, fact):
                facts.setdefault(part.number, part)
        return _write(list(facts.values()), exact_division)


def _write(facts: list[Term], exact_division: bool) -> str:
    uses: dict[int, int] = {}
    order = list(walk(facts))
    for t in order:
        for a in t.args:
            uses[a.number] = uses.get(a.number, 0) + 1
    head: list[str] = []
    lines: list[str] = []
    text: dict[int, str] = {}
    names: dict[object, str] = {}
    size = 0
    if not exact_division and any(t.op in ("quotient", "remainder") for t in order):
        head += ["(declare-fun quotient (Int Int) Int)", "(declare-fun remainder (Int Int) Int)"]

    def call(t: Term) -> str:
        f, places = t, []
        while f.op == "apply":
            places.insert(0, text[f.args[1].number])
            f = f.args[0]
        return f"({text[f.number]} {' '.join(places)})"

    for t in order:
        args = [text[a.number] for a in t.args]
        if t.op == "var":
            names[t.data] = written = f"{'f' if len(t.sort) > 1 else 'x'}{len(names) + 1}"
            head.append(f"(declare-fun {written} ({' '.join(t.sort[:-1])}) {t.sort[-1]})")
        elif t.op == "bound":
            names[t.data] = written = f"q{len(names) + 1}"
        elif t.op == "int":
            written = str(t.data) if t.data >= 0 else f"(- {-t.data})"  # type: ignore[operator]
        elif t.op in ("true", "false"):
            written = t.op
        elif t.op == "apply":
            written = call(t) if len(t.sort) == 1 else ""
        elif t.op in ("forall", "exists"):
            written = f"({t.op} ({' '.join(f'({text[v.number]} {v.sort[0]})' for v in t.args[1:])}) {args[0]})"
        elif t.op in ("quotient", "remainder"):
            written = _divided(t.op, *args) if exact_division else f"({t.op} {args[0]} {args[1]})"
        elif t.op in _WRITTEN and len(t.sort) == 1:
            written = f"({_WRITTEN[t.op]} {' '.join(args)})"
        elif t.op in ("store", "constant", "ite"):
            written = ""  # a function; only its values are ever written, and apply() has worked them out
        else:
            raise NotExpressible(t.op)
        # Shared parts get a name, so a formula stays as small as it is in memory.
        if not t.open and uses.get(t.number, 0) > 1 and len(written) > 12 and len(t.sort) == 1:
            name = f"t{t.number}"
            lines += [f"(declare-fun {name} () {t.sort[0]})", f"(assert (= {name} {written}))"]
            written = name
        size += len(written)
        if size > MAX_TEXT:
            raise NotExpressible("the formula is too large")
        text[t.number] = written
    return "\n".join(["(set-logic ALL)", *head, *lines, *(f"(assert {text[f.number]})" for f in facts), "(check-sat)", ""])


def _divided(op: str, a: str, b: str) -> str:
    """The same two operations in terms of SMT-LIB2's, which round so that the remainder is never negative."""
    if op == "remainder":
        return f"(ite (<= 0 {a}) (mod {a} {b}) (- (mod (- {a}) {b})))"
    return f"(ite (<= 0 {a}) (div {a} {b}) (- (div (- {a}) {b})))"

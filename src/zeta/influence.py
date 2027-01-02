"""Which inputs can make a difference at all?

Near misses are made from what a contract says, so they are weakest where it says nothing. If nobody thought of the rule
"no sales to people under 18", then no clause mentions `age`, every question shows some harmless age, and the page looks
fine. The question that helps does not need a lucky number: "Can the age make a difference?" The person says yes, and it is
certain that this contract never looks at the age. For each input there are three answers:

  RESULT  if only this input were different, something else could come out,
  VALID   some values are not acceptable, but that is all,
  NOTHING it makes no difference.

RESULT and VALID are kept apart because a contract can check that an action is one of the known ones and then ignore it.
An array is asked about twice: as a whole, and what is in it if the number of items stays the same. "Somebody has the
right skill" and "somebody is there" differ only in the second answer.

An input that only keeps its own value afterwards (`a.age == old(a.age)`), or is overwritten whatever it was, makes no
difference. Where people cannot be expected to see it the way the contract does, more than one answer is right:
  - the input is only copied somewhere else (`result.id == id`): RESULT is as good as the others,
  - a clause looks at it, but whenever it is different some other input has to be different as well: RESULT is right,
    since the clause says so, and the others are not wrong. An order that is not paid can have no captured amount,
  - all other inputs together leave one acceptable value, so that nothing can be compared: RESULT is as good as VALID,
  - it only has to be valid: NOTHING is as good as VALID. Which values are valid is what other questions ask.

A second question is about validity alone: "Which of these have to be compared with each other before anybody can say
whether the data is valid?" Without it nobody notices that "country 3 only up to 700" is missing: every country is fine and
every amount is fine, only not together. An input takes part if one of its values is fine in one situation and refused in
another one, where a different value would be fine. The solver finds two such situations or proves that there are none.

A third question is only for functions that do more than one thing: "Which of these can change the answer?", and the same for
everything else that the function can change. Whoever lends a book counts it, so the number of books matters in any case, also
if the contract forgot that nobody can have more than 20. Here YES is right as well if a clause about nothing else says so when
it is read alone, or if nothing can be compared. It is not asked where the contract permits several values, because then there
is no "the answer". What never changes at all is left out, so that is asked first: "Which of these can be different afterwards?"

Whatever the solver cannot settle is reported as undecided, never as agreement.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Iterable, Optional

import z3

from zeta.ast_nodes import ArrayType, BinOp, CallExpr, Expr, FieldExpr, FnDecl, IndexExpr, OldExpr, QuantifierExpr, SpecFnDecl, StructType, TypeNode, VarExpr
from zeta.contract_checks import FEW_ITEMS, ContractModel, Leaf, Outcome, Typed, differ
from zeta.mutate import children

if TYPE_CHECKING:
    from zeta.scenes import Explorer

RESULT, VALID, NOTHING = "result", "valid", "nothing"
Path = tuple[str, ...]
Place = tuple[str, Path]  # ("in" or "out", path): the value before the call, or after it
_ANSWER: Path = ("result",)
_LENGTH, _ELEMENT = "#", "[]"  # further steps of a path into an array: its length says nothing about its elements


def aspects(leaves: Iterable[tuple[Path, TypeNode]]) -> list[Path]:
    """What people are asked about: every input, and for an array also what is in it, apart from how many items there are."""
    return [p for path, t in leaves for p in ([path, (*path, _ELEMENT)] if isinstance(t, ArrayType) else [path])]


def whole(path: Path) -> Path:
    return path[:-1] if path[-1] == _ELEMENT else path


def named(path: Path) -> str:
    if path[-1] == _ELEMENT:
        return f"the items in {'.'.join(whole(path))}"
    if path[-1] == _LENGTH:
        return f"the length of {'.'.join(path[:-1])}"
    return ".".join(path)


# ---------------------------------------------------------------------------
# What the clauses look at
# ---------------------------------------------------------------------------


@dataclass
class Mentions:
    """Inputs by how the clauses use them. What is in none of these sets has no influence, whatever the solver thinks."""

    requires: set[Path] = field(default_factory=set)
    ensures: set[Path] = field(default_factory=set)
    copied: set[Path] = field(default_factory=set)  # stands on one side of `==`, with a part of the outcome on the other
    compared: set[Path] = field(default_factory=set)  # stands in a requires clause that looks at another input as well


class _Reader:
    def __init__(self, fn: FnDecl, spec_fns: dict[str, SpecFnDecl], leaves: list[Path]) -> None:
        self.spec_fns, self.leaves, self.found = spec_fns, leaves, Mentions()
        self.afterwards: set[Path] = set()  # parts of the outcome that a clause looks at
        self.copies: list[tuple[Path, Path]] = []  # (input, part of the outcome that is equal to it)
        before: dict[str, Optional[Place]] = {p.name: ("in", (p.name,)) for p in fn.params}
        after: dict[str, Optional[Place]] = {**before, **{p.name: ("out", (p.name,)) for p in fn.params if p.mutable}, "result": ("out", ("result",))}
        self.before = before
        for clause in fn.requires:
            self.into = set()
            self.visit(clause, before)
            self.found.requires |= self.into
            self.found.compared |= self.into if len({whole(p) for p in self.into}) > 1 else set()
        self.into = self.found.ensures
        for clause in fn.ensures:
            self.visit(clause, after)
        # `a.limit == old(a.limit); result == (x <= a.limit)` looks at the limit after the call, and so at the one before.
        # `a.role == old(a.role); a.role == b.role` says something about the input, although each half only passes a value along.
        for source, target in self.copies:
            if self._overlaps(target, self.afterwards) or source == target and any(self._conflict((source, target), c) for c in self.copies):
                self.found.ensures |= self._under(source)

    @staticmethod
    def _conflict(one: tuple[Path, Path], two: tuple[Path, Path]) -> bool:
        """Do two copies give different sources for the same part of the outcome?"""
        (_, short), (_, long) = one, two = sorted((one, two), key=lambda c: len(c[1]))
        return long[:len(short)] == short and (*one[0], *long[len(short):]) != two[0]

    @staticmethod
    def _overlaps(path: Path, others: Iterable[Path]) -> bool:
        return any(path[:len(other)] == other or other[:len(path)] == path for other in others)

    def _under(self, path: Path) -> set[Path]:
        """All inputs that are part of `path`, or the one that `path` is a part of."""
        return {leaf for leaf in self.leaves if leaf[:len(path)] == path or path[:len(leaf)] == leaf}

    def place(self, e: Expr, env: dict[str, Optional[Place]]) -> Optional[Place]:
        """The value that `e` names, if it is nothing but the name of a value."""
        if isinstance(e, OldExpr):
            return self.place(e.expr, {**env, **self.before})
        if isinstance(e, VarExpr):
            return env.get(e.name)
        if isinstance(e, FieldExpr) and (base := self.place(e.target, env)) is not None:
            return base[0], (*base[1], e.field)
        return None

    def part(self, e: Expr, env: dict[str, Optional[Place]]) -> Optional[tuple[Place, list[tuple[Expr, dict[str, Optional[Place]]]]]]:
        """Like place(), but also for elements and lengths of arrays, together with the index expressions on the way."""
        if isinstance(e, OldExpr):
            return self.part(e.expr, {**env, **self.before})
        if isinstance(e, CallExpr) and e.callee == "len":
            base, step, index = e.args[0], _LENGTH, []
        elif isinstance(e, IndexExpr):
            base, step, index = e.target, _ELEMENT, [(e.index, env)]
        elif isinstance(e, FieldExpr):
            base, step, index = e.target, e.field, []
        else:
            place = self.place(e, env)
            return None if place is None else (place, [])
        inner = self.part(base, env)
        return None if inner is None else ((inner[0][0], (*inner[0][1], step)), [*inner[1], *index])

    def visit(self, e: Expr, env: dict[str, Optional[Place]], inside: frozenset[str] = frozenset()) -> None:
        found = self.part(e, env)
        if found is not None:
            (when, path), indexes = found
            if when == "in":
                self.into |= self._under(path)
            else:
                self.afterwards.add(path)
            for index, scope in indexes:
                self.visit(index, scope, inside)
            return
        if isinstance(e, OldExpr):
            return self.visit(e.expr, {**env, **self.before}, inside)
        if isinstance(e, BinOp) and e.op == "==":
            left, right = self.part(e.left, env), self.part(e.right, env)
            if left is not None and right is not None and {left[0][0], right[0][0]} == {"in", "out"}:
                (_, source), (_, target) = (left[0], right[0]) if left[0][0] == "in" else (right[0], left[0])
                self.copies.append((source, target))
                if source != target or left[1] or right[1]:
                    self.found.copied |= self._under(source)
                for index, scope in (*left[1], *right[1]):
                    self.visit(index, scope, inside)
                return
        if isinstance(e, CallExpr) and e.callee in self.spec_fns:
            callee = self.spec_fns[e.callee]
            if e.callee not in inside:
                scope = {p.name: self.place(arg, env) for p, arg in zip(callee.params, e.args)}
                for arg, p in zip(e.args, callee.params):
                    if scope[p.name] is None:
                        self.visit(arg, env, inside)
                for clause in (callee.body, *callee.requires, *callee.ensures):
                    self.visit(clause, scope, inside | {e.callee})
                return
            # a call of itself: whatever it is given may matter
        scope = {**env, **{name: None for name, _ in e.binders}} if isinstance(e, QuantifierExpr) else env
        for _, child in children(e):
            self.visit(child, scope, inside)


# ---------------------------------------------------------------------------
# What makes a difference
# ---------------------------------------------------------------------------


def _not(answer: Optional[bool]) -> Optional[bool]:
    return None if answer is None else not answer


def _any(answers: Iterable[Optional[bool]]) -> Optional[bool]:
    """True as soon as one is. None if none is, but one is unknown."""
    result: Optional[bool] = False
    for answer in answers:
        if answer:
            return True
        result = None if answer is None else result
    return result


def _outcomes(e: Expr, fn: FnDecl) -> set[Path]:
    """The parts of the outcome that a clause speaks about."""
    changed = {"result", *(p.name for p in fn.params if p.mutable)}
    steps, base = [], e
    while isinstance(base, FieldExpr):
        steps, base = [base.field, *steps], base.target
    if isinstance(base, OldExpr):
        return set()
    if isinstance(base, VarExpr):
        return {(base.name, *steps)} if base.name in changed else set()
    return set().union(*(_outcomes(child, fn) for _, child in children(e)))


def _only_about(clause: Expr, fn: FnDecl, output: Path) -> bool:
    """The clause speaks about this part of the outcome and about no other one."""
    found = _outcomes(clause, fn)
    return bool(found) and all(path[:len(output)] == output for path in found)


class Influence:
    """Answers for one contract, remembered per input."""

    def __init__(self, explorer: Explorer) -> None:
        self.explorer = explorer
        self._mentions: dict[str, Mentions] = {}
        self._known: dict[tuple[str | int | Path, ...], Optional[bool]] = {}
        self._outputs: dict[str, list[Path]] = {}

    def mentions(self, function: str) -> Mentions:
        if function not in self._mentions:
            model = self.explorer.models[function]
            self._mentions[function] = _Reader(model.fn, model.spec_fns, aspects(self.explorer._leaves(model))).found
        return self._mentions[function]

    def agrees(self, function: str, path: Path, says: str) -> Optional[bool]:
        """Is this answer true of the contract? None if that could not be determined."""
        seen = self.mentions(function)
        if says == RESULT:
            ways = [lambda: self.changes(function, path)]
            if path in seen.requires:  # a value that cannot vary alone
                ways.append(lambda: _not(self.exists("both", function, path)))
            return _any(way() for way in ways)
        changes = self.exists("outcome", function, path) if path in seen.ensures else False
        if changes is not False:
            return None if changes is None else False
        return True if says == NOTHING else path in seen.requires and self.exists("valid", function, path)

    def changes(self, function: str, path: Path) -> Optional[bool]:
        """Can something else come out, or does at least one clause say so when it is read alone?"""
        seen = self.mentions(function)
        if path not in seen.ensures | seen.copied:
            return False
        return _any(self.exists(what, function, path) for what in (*range(len(self.explorer.models[function].fn.ensures)), "outcome"))

    def expected(self, function: str, path: Path) -> str:
        """What somebody would say who wants exactly this contract."""
        seen = self.mentions(function)
        if path in seen.ensures and self.changes(function, path) is not False:
            return RESULT
        return VALID if path in seen.requires and self.exists("valid", function, path) is not False else NOTHING

    def exists(self, what: str | int, function: str, path: Path) -> Optional[bool]:
        """Are there two such situations that differ only at `path`? See pairs()."""
        key = (function, path, what)
        if key not in self._known:
            model = self.explorer.models[function]
            self._known[key] = self._exists(model, *self.pairs(model, path, what))
        return self._known[key]

    def outputs(self, function: str) -> list[Path]:
        """What people are asked about one by one: every part of the outcome that is not always the same as before. Nothing if
        there is only one, because then `matters` is about it already."""
        if function not in self._outputs:
            model = self.explorer.models[function]
            varying = [path for path, _ in self.explorer._output_leaves(model) if path[0] not in model.param_types or self.changes_data(function, path) is not False]
            self._outputs[function] = [path for path in varying if self.one_answer(function, path) is not False] if len(varying) > 1 else []
        return self._outputs[function]

    def changes_data(self, function: str, path: Path) -> Optional[bool]:
        """Can this item be another one after the call than before it?"""
        key = (function, path, "changes")
        if key not in self._known:
            model = self.explorer.models[function]
            self._known[key] = self._exists(model, *self.changed(model, path))
        return self._known[key]

    def changed(self, model: ContractModel, path: Path) -> tuple[Typed, list[z3.BoolRef]]:
        """An acceptable situation, and an outcome with another value at `path`."""
        post = model.outcome("c")
        return [*model.typed(model.inputs), *model.typed(post)], [model.requires, model.ensures(post), self._differs(model, path, model.inputs, post)]

    def _differs(self, model: ContractModel, path: Path, one: Outcome, two: Outcome) -> z3.BoolRef:
        t: TypeNode = {**model.param_types, **model.output_types}[path[0]]
        a, b = one[path[0]], two[path[0]]
        for name in path[1:]:
            assert isinstance(t, StructType)
            info = self.explorer.reg.struct_sort_info(t.name)
            a, b, t = info.accessors[name](a), info.accessors[name](b), next(f.type_ann for f in info.decl.fields if f.name == name)
        return differ(self.explorer.reg, a, b, t)

    def one_answer(self, function: str, output: Path = _ANSWER) -> Optional[bool]:
        """Is there at most one right value for this part of the outcome, whatever happens to the rest?"""
        return _not(self._different_answers(function, None, output))

    def decides(self, function: str, path: Path, output: Path = _ANSWER) -> Optional[bool]:
        """Can this part of the outcome be another one if only this input is different?"""
        seen = self.mentions(function)
        used = path in seen.ensures | seen.copied or whole(path) == output  # what only keeps its value is in neither set
        return self._different_answers(function, path, output) if used else False

    def answers(self, model: ContractModel, path: Optional[Path], clauses: list[Expr], output: Path = _ANSWER) -> tuple[Typed, list[z3.BoolRef]]:
        """Two acceptable situations that differ only at `path`, or not at all, and a different `output` for each that these
        ensures clauses permit."""
        other, variables, claims = model.inputs, model.typed(model.inputs), [model.requires]
        if path is not None:
            _, _, other, variables, apart = self._twins(model, path)
            claims += [apart, *(model.clause(r, other, other) for r in model.fn.requires)]
        one, two = model.outcome("a"), model.outcome("b")
        claims.append(self._differs(model, output, one, two))
        claims += [model.clause(e, {**inputs, **outcome}, inputs) for inputs, outcome in ((model.inputs, one), (other, two)) for e in clauses]
        return [*variables, *model.typed(one), *model.typed(two)], claims

    def _different_answers(self, function: str, path: Optional[Path], output: Path) -> Optional[bool]:
        key = (function, path or (), "answer", output)
        if key not in self._known:
            model = self.explorer.models[function]
            # What cannot be found with fewer promises cannot be found with all of them, and that is often much easier to prove.
            few = [e for e in model.fn.ensures if _only_about(e, model.fn, output)]
            variables, claims = self.answers(model, path, few, output)
            never = bool(few) and self.explorer._impossible(variables, *claims)
            self._known[key] = False if never else self._exists(model, *self.answers(model, path, model.fn.ensures, output))
        return self._known[key]

    def agrees_about_answer(self, function: str, path: Path, says: bool, output: Path = _ANSWER) -> Optional[bool]:
        """Is it true of the contract that this input can change that part of the outcome, or that it cannot? None if that
        could not be determined."""
        seen, model = self.mentions(function), self.explorer.models[function]
        if not says:
            return _not(self.decides(function, path, output))
        ways = [lambda: self.decides(function, path, output)]
        if path in seen.ensures:
            ways += [lambda i=i: self._exists(model, *self.pairs(model, path, i, valid_only=True))
                     for i, clause in enumerate(model.fn.ensures) if _only_about(clause, model.fn, output)]
        if path in seen.requires:
            ways.append(lambda: _not(self.exists("both", function, path)))
        return _any(way() for way in ways)

    def compared(self, function: str, path: Path) -> Optional[bool]:
        """Does it depend on other inputs which values are acceptable here? None if the solver cannot tell."""
        if path not in self.mentions(function).compared:
            return False
        key = (function, path, "compared")
        if key not in self._known:
            model = self.explorer.models[function]
            self._known[key] = self._exists(model, *self.mixtures(model, path))
        return self._known[key]

    def mixtures(self, model: ContractModel, path: Path) -> tuple[Typed, list[z3.BoolRef]]:
        """Two acceptable situations such that the first one is refused with the value that the second one has at `path`."""
        reg, t = self.explorer.reg, dict(self.explorer._leaves(model))[path]
        leaf, elsewhere = Leaf(path[0], path[1:], t), {n: reg.fresh_const(reg.fresh_name("elsewhere"), u) for n, u in model.param_types.items()}
        mixed = model.replace(model.inputs, leaf, model.get(elsewhere, leaf))
        fine, refused = (z3.And(*[model.clause(r, env, env) for r in model.fn.requires]) for env in (elsewhere, mixed))
        return [*model.typed(model.inputs), *model.typed(elsewhere)], [model.requires, fine, z3.Not(refused)]

    def _twins(self, model: ContractModel, path: Path) -> tuple[Leaf, z3.ExprRef, Outcome, Typed, z3.BoolRef]:
        """Two inputs that differ only at `path`: the place, its other value, the second input, the variables of both, and
        the claim that the two values are different."""
        reg, place = self.explorer.reg, whole(path)
        t = dict(self.explorer._leaves(model))[place]
        leaf = Leaf(place[0], place[1:], t)
        one, two = model.get(model.inputs, leaf), reg.fresh_const(reg.fresh_name("else"), t)
        apart = differ(reg, one, two, t)
        if place != path:
            length = reg.array_sort_info(t).len_acc
            apart = z3.And(apart, length(one) == length(two))
        return leaf, two, model.replace(model.inputs, leaf, two), [*model.typed(model.inputs), (two, t)], apart

    def pairs(self, model: ContractModel, path: Path, what: str | int, *, valid_only: bool = False) -> tuple[Typed, list[z3.BoolRef]]:
        """Pairs of situations that differ only at `path`, as variables and claims.

        "both": both are acceptable. "valid": only one is. "outcome": both are, but something may come out in the first
        one that may not in the second, and this is still so if the two values are exchanged in what comes out.
        Otherwise the input only keeps its value. A number: the same for this ensures clause alone. Decides requires both inputs to be valid.
        """
        reg = self.explorer.reg
        leaf, two, changed, both, apart = self._twins(model, path)
        one, t = model.get(model.inputs, leaf), leaf.type_ann
        accepted = z3.And(*[model.clause(r, changed, changed) for r in model.fn.requires])
        if what == "both":
            return both, [apart, model.requires, accepted]
        if what == "valid":
            return both, [apart, z3.Xor(model.requires, accepted)]
        clauses = model.fn.ensures if what == "outcome" else [model.fn.ensures[int(what)]]

        def permits(outcome: Outcome, inputs: Outcome) -> z3.BoolRef:
            return z3.And(*[model.clause(e, {**inputs, **outcome}, inputs) for e in clauses])

        post = model.outcome("y")
        variables, claims = [*both, *model.typed(post)], [apart, permits(post, model.inputs), z3.Not(permits(post, changed))]
        if what == "outcome" or valid_only:
            claims += [model.requires, accepted]
        if path[0] in post:
            other = model.outcome("z")
            own = model.get(other, leaf)
            moved = model.replace(other, leaf, z3.If(own == one, two, z3.If(own == two, one, own)))
            variables += model.typed(other)
            claims += [z3.Or(own == one, own == two, z3.And(differ(reg, own, one, t), differ(reg, own, two, t))),
                       z3.Xor(permits(other, model.inputs), permits(moved, changed))]
        return variables, claims

    def _exists(self, model: ContractModel, variables: Typed, claims: list[z3.BoolRef]) -> Optional[bool]:
        quick = self.explorer._attempts(variables, claims, [(0, 100), (FEW_ITEMS, 300)])
        if quick != z3.unknown:
            return quick == z3.sat
        # Around a concrete situation the question is much easier. A difference found there is as good as any.
        for inputs in self._situations(model):
            here = [(model.inputs[name], term) for name, term in self.explorer.constants(model, inputs).items()]
            if self.explorer._attempts(variables[len(here):], [z3.simplify(z3.substitute(c, *here)) for c in claims], [(0, 200)]) == z3.sat:
                return True
        found = _not(self.explorer._never(variables, *claims))
        # With arrays of a given length there is nothing left to say about "every index". What is found is checked again.
        return True if found is None and isinstance(self.explorer._find(variables, *claims), list) else found

    def _situations(self, model: ContractModel) -> Iterable[dict]:
        example = self.explorer.examples[model.fn.name]
        if example is not None:
            yield example
        yield from self.explorer._corners(model)

"""`zeta review repair`: which contract did these people mean?

A review can end with "the reviewer disagrees with the contract". The reviewer cannot read the contract, and whoever can
read it now has to find the clause that is wrong. This module turns the answers around: it searches the neighbourhood of
the contract for versions that agree with every answer. Constants, limits, comparisons, names and conditions are changed,
clauses are added and removed, up to three changes at once.

Sometimes a rule is missing altogether, and only the reviewer knows it. Then no version fits, and `follow_ups()` asks what
the rule is: "it depends on the country, you said: for which countries is the answer yes?", and if there are exceptions,
"for country 3, which amounts are fine?". The answers are the rule, and the next search only has to write it down.

Several versions may agree with everything that was said. Then the answers do not settle the matter, and `questions()`
returns the situations that tell most of these versions apart. Each round of answers removes at least one of them.

Nothing here decides anything. The result is a proposal in a new file. The lockfile does not fit it, the implementation
has to be verified again, and the review has to be completed for it like for any other contract.
"""

from __future__ import annotations

import functools
import itertools
import json
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Iterator, Optional

from zeta.ast_nodes import (
    ArrayType,
    BinOp,
    BoolLit,
    CallExpr,
    EnumLit,
    Expr,
    FieldExpr,
    FnDecl,
    IfExpr,
    IntLit,
    Item,
    MapType,
    OldExpr,
    PrimitiveType,
    Program,
    StructDecl,
    TypeNode,
    UnaryOp,
    VarExpr,
    is_bool_type,
    is_int_type,
    types_equal,
)
from zeta.contract_checks import ContractModel
from zeta.contract_diff import Comparison, _compare
from zeta.edges import Aim, Edges
from zeta.influence import RESULT
from zeta.interp import Env, Undecided
from zeta.lexer import LexError, _normalize, tokenize
from zeta.mutate import Mutant, _edits, _finish, _output_gaps, _Scope, _type_of, amount_mutants, contract_items, edit_mutants, gap_mutants, inner_gap_mutants, leaves, walk
from zeta.parser import ParseError, parse_source
from zeta.registry import ReviewError
from zeta.review import Given, Record, contract_sha256, fits, opinion_of, question_id, says, standing
from zeta.scenes import (
    Answer, Choice, Code, Contract, Explorer, Fact, Limit, Path, Question, Span, affected, facts_of, get, numbers, put, scalar_paths, type_range, variants,
)
from zeta.typecheck import TypeCheckError, typecheck_program

MAX_CHANGES = 3
_BEAM = 6
_GENERAL = ("reach", "matters", "changes", "decides", "compared")  # facts about all situations at once: the quick search leaves them to Z3
_COMPARISONS = ("<", "<=", "==", "!=", ">=", ">")


@dataclass
class Repair:
    changes: tuple[Mutant, ...]
    explorer: Optional[Explorer] = None  # set as soon as Z3 has confirmed every answer
    twins: dict[str, ContractModel] = field(default_factory=dict)

    @property
    def items(self) -> list[Item]:
        return list(self.changes[-1].items)

    def expects(self, question: Question) -> str:
        """What someone would say who wants this version."""
        assert self.explorer is not None
        asked = self.explorer.ask(question.function, question.inputs)
        if asked is None:
            return "?"
        if isinstance(question, Choice) and asked[1].allowed:
            return says(question, self.explorer.reply(question))
        return says(*asked)


@dataclass
class Proposal:
    disagreeing: list[Given]  # answers the contract does not agree with
    explorer: Explorer
    given: list[tuple[Question, Answer]] = field(default_factory=list)  # everything that was said
    repairs: list[Repair] = field(default_factory=list)  # with different meanings, the most likely first
    tried: int = 0
    more: bool = False  # there are further versions with yet another meaning
    finished: bool = True  # False if the time ran out, so there may be more

    @property
    def settled(self) -> bool:
        """The answers leave one version only."""
        return self.finished and not self.more and len(self.repairs) == 1

    def questions(self, most: int = 3) -> list[Question]:
        """The situations that tell most of the proposals apart."""
        asked: list[Question] = []
        for i, a in enumerate(self.repairs):
            for b in self.repairs[i + 1:]:
                for name, twin in a.twins.items():
                    if not self.explorer._same_meaning(twin, b.twins[name]):
                        one = Comparison(explorers={"A": a.explorer, "B": b.explorer})  # type: ignore[dict-item]
                        _compare(self.explorer, twin, b.twins[name], one)
                        asked += one.questions()
        chosen: list[Question] = []
        groups = [list(self.repairs)]
        expected = [(q, {id(r): r.expects(q) for r in self.repairs}) for q in asked]

        def split(says_: dict[int, str]) -> list[list[Repair]]:
            return [[r for r in g if says_[id(r)] == text] for g in groups for text in dict.fromkeys(says_[id(r)] for r in g)]

        while expected and len(chosen) < most and any(len(g) > 1 for g in groups):
            question, answers = max(expected, key=lambda e: (len(split(e[1])), -max(map(len, split(e[1])))))
            if len(split(answers)) == len(groups):
                break
            groups = split(answers)
            chosen.append(question)
        return chosen

    def follow_ups(self, most: int = 8) -> list[Question]:
        """If no version fits, a rule is missing that only the reviewer knows. These questions make them say what it is."""
        explorer, found, known = self.explorer, [], {question_id(q) for q, _ in self.given}
        facts = [f for g in self.disagreeing if g.answer is not None and fits(explorer, g.question, g.answer)
                 for f in facts_of(g.question, explorer.settled(g.question, g.answer)) if explorer.agrees(f) is False]
        for name, model in explorer.models.items():
            found += self._about_validity(name, [f for f in facts if f.function == name and f.kind in ("compared", "limit")], known)
            here = [f for f in facts if f.function == name and f.kind in ("matters", "span")]
            try:
                aims = explorer.edges.aims(name) if here else []
                corners = {aim: found_ for aim in dict.fromkeys([*aims, *(f.aim for f in here if f.kind == "span")])
                           if (found_ := explorer.edges.corners(name, aim))}
                codes, used = explorer.codes(name), explorer.edges.paths(name) if here else []
            except Undecided:
                continue
            if not corners:
                continue
            types = _single(explorer, model)

            def about(inputs: Env, path: Path, aim: Aim) -> Span:
                flag = is_bool_type(types[path])
                return Span(name, inputs, path, [0, 1] if flag else explorer.edges.shown(codes[path], types[path]) if path in codes else None, aim)

            unknown = [f.path for f in here if f.kind == "matters" and f.says == RESULT and f.path in types and f.path not in used]
            for path in unknown:  # it matters, and the contract never uses it: how?
                found += [q for aim in corners for q in (about(corners[aim][0], path, aim), about({}, path, aim))]
            if all(question_id(q) in known for q in found):  # that was no help: try the other unknown ones at both ends
                for path, end, aim in itertools.product(unknown, (0, 1), corners):
                    there = corners[aim][0]
                    for other in unknown:
                        if other != path:
                            t = types[other]
                            there = put(there, other, named[-end] if (named := variants(t, explorer.enums)) else bool(end) if is_bool_type(t) else 10**6 if end else type_range(t)[0] or 0)
                    if explorer._accepts(name, there):
                        found.append(about(there, path, aim))
            for f in here:
                if f.kind == "span" and f.aim in corners and (v := self._differs(f)) is not None:
                    if f.inputs and not any(self.said(about({}, f.path, f.aim), v)):
                        found.append(about({}, f.path, f.aim))  # is that so whatever the rest is?
                    if not f.inputs or True in self.said(about({}, f.path, f.aim), v):
                        there = put(f.inputs or corners[f.aim][0], f.path, bool(v) if is_bool_type(types[f.path]) else v)
                        found += [about(there, path, f.aim) for path in dict.fromkeys([*used, *unknown]) if path != f.path]
        return list({i: q for q in found if (i := question_id(q)) not in known}.values())[:most]

    def _about_validity(self, name: str, facts: list[Fact], known: set[str]) -> list[Question]:
        """Some data is only wrong together, and the contract does not know that. First: which values are acceptable if all
        the others are as large or as small as they can be? Then, with one of the values that are refused: what about the rest?"""
        explorer, model, example = self.explorer, self.explorer.models[name], self.explorer.examples[name]
        types = _single(explorer, model)
        together = [f.path for f in facts if f.kind == "compared" and f.says and f.path in types]
        if example is None or len(together) < 2:
            return []

        def ends(path: Path) -> list[Any]:
            if is_bool_type(types[path]):
                return [False, True]
            if named := variants(types[path], explorer.enums):
                return [named[0], named[-1]]
            line = explorer.edges.line(name, example, path, valid=True)
            low, high = (line.low, line.high) if line is not None and line.allowed and not line.other else (None, None)
            bottom = type_range(types[path])[0]
            return [low if low is not None else bottom if bottom is not None else -10**6, high if high is not None else 10**6]

        def limits(there: Env, skip: Path = ()) -> list[Question]:
            return [Limit(name, there, path) for path in together if path != skip and is_int_type(types[path])] if explorer._accepts(name, there) else []

        found: list[Question] = []
        for f in facts:
            if f.kind == "limit" and f.path in together and (v := self._differs(f)) is not None:
                found += limits(put(f.inputs, f.path, v), f.path)
        try:
            corners = list(itertools.islice(itertools.product(*map(ends, together)), 8))
        except Undecided:
            corners = []
        if all(question_id(q) in known for q in found):
            for values in sorted(corners, reverse=True, key=lambda c: [(isinstance(v, str), v if isinstance(v, str) else int(v)) for v in c]):
                there = example
                for path, value in zip(together, values):
                    there = put(there, path, value)
                found += limits(there)
        return found

    def said(self, question: Span, value: Code) -> list[bool]:
        """Did anybody say whether this value can be right, in this situation?"""
        return [Edges.claims(a, value, q.values) for q, a in self.given if question_id(q) == question_id(question)
                and (q.values is None or value in q.values)]  # type: ignore[union-attr]

    def _differs(self, fact: Fact) -> Optional[Code]:
        """A value close to the borderline case for which the person says something else than the contract."""
        try:
            mine = self.explorer.edges.line(fact.function, fact.inputs, fact.path, None if fact.of is None else list(fact.of), valid=fact.kind == "limit", aim=fact.aim)
        except Undecided:
            return None
        if mine is None or mine.other or fact.says.other:
            return None
        if fact.of is not None and isinstance(fact.of[0], str):
            return next((v for v in fact.of if Edges.claims(mine, v, fact.of) != Edges.claims(fact.says, v, fact.of)), None)
        start = int(get(fact.inputs, fact.path)) if fact.inputs else 0
        ends = {v + d for a in (mine, fact.says) for v in (a.low, a.high, *a.gaps) if v is not None for d in (-1, 0, 1)}
        bottom = 0 if fact.path[-1] == "#" else type_range(_single(self.explorer, self.explorer.models[fact.function])[fact.path])[0]
        return min((v for v in (fact.of if fact.of is not None else {start, *ends}) if (bottom is None or v >= bottom)
                    and Edges.claims(mine, v, fact.of) != Edges.claims(fact.says, v, fact.of)), key=lambda v: (abs(v - start), v), default=None)


def _single(explorer: Explorer, model: ContractModel) -> dict[Path, TypeNode]:
    """Every input that is one number, flag or code; the length of an array is a number as well."""
    size = PrimitiveType("int", model.fn.span)
    return {(*path, "#") if isinstance(t, ArrayType) else path: size if isinstance(t, ArrayType) else t
            for path, t in explorer._leaves(model) if not isinstance(t, MapType)}


# ---------------------------------------------------------------------------
# Possible corrections
# ---------------------------------------------------------------------------


def _literal(value: Code, like: Expr) -> Expr:
    if isinstance(value, str):
        return EnumLit(*value.split("::"), like.span)
    return IntLit(value, like.span) if value >= 0 else UnaryOp("-", IntLit(-value, like.span), like.span)


def _corrections(said: set[int], named: Iterable[int] = ()) -> Callable[..., Iterator[tuple[str, Expr]]]:
    """The near misses in reverse, and more: a mistake may be far from the truth, and the answers say how far. A result that
    people named (`named`) may be a cap or a minimum of what the contract calculates."""
    named = sorted(set(named))

    def rule(e: Expr, scope: _Scope, old: bool, bound: tuple[str, ...], parent: Optional[Expr]) -> Iterator[tuple[str, Expr]]:
        yield from _edits(e, scope, old, bound, parent)
        span, t = e.span, _type_of(e)
        if parent is None:
            yield "removed", BoolLit(True, span)
        if isinstance(e, IntLit):
            for value in sorted({*said, e.value * 10, e.value // 10, e.value * 2, e.value // 2} - {e.value}):
                yield "constant", _literal(value, e)
        elif isinstance(e, BinOp) and e.op in _COMPARISONS and (left := _type_of(e.left)) is not None and is_int_type(left):
            for op in _COMPARISONS:
                yield "comparison", BinOp(op, e.left, e.right, span)
        elif isinstance(e, BinOp) and e.op in ("&&", "||", "==>"):
            for op in ("&&", "||", "==>"):
                yield "connective", BinOp(op, e.left, e.right, span)
        if t is not None and is_bool_type(t) and not isinstance(e, (UnaryOp, BoolLit)) and not isinstance(parent, UnaryOp):
            yield "negation", UnaryOp("!", e, span)
        if isinstance(parent, BinOp) and parent.op in _COMPARISONS and t is not None and is_int_type(t) and not isinstance(e, IntLit):
            for p in scope.item.params:
                for value, u in leaves(VarExpr(p.name, span), p.type_ann, scope.structs):
                    if types_equal(t, u):
                        value = OldExpr(value, span) if p.name in scope.mutable and not old else value
                        yield "forgotten-term", BinOp("+", e, value, span)
                        yield "forgotten-term", BinOp("-", e, value, span)
            if parent.op == "==" and e is parent.right and any(isinstance(n, VarExpr) and n.name == "result" for _, n, _, _ in walk(parent.left)):
                for value in named:
                    for name, op in (("cap", ">"), ("minimum", "<")):
                        yield name, IfExpr(BinOp(op, e, _literal(value, e), span), _literal(value, e), e, span)
            yield "forgotten-term", BinOp("+", e, IntLit(1, span), span)
            yield "forgotten-term", BinOp("-", e, IntLit(1, span), span)

    return rule


def _limits(items: list[Item], facts: Iterable[Fact]) -> Iterator[Mutant]:
    """Someone named the lowest or highest acceptable value: write it down."""
    seen: set[str] = set()
    for index, item in enumerate(items):
        if isinstance(item, FnDecl):
            for fact in facts:
                if fact.kind == "limit" and fact.function == item.name and fact.says.allowed and not fact.says.other:
                    e: Expr = VarExpr(fact.path[0], item.span)
                    for name in fact.path[1:]:
                        e = CallExpr("len", [e], item.span) if name == "#" else FieldExpr(e, name, item.span)
                    for op, end in ((">=", fact.says.low), ("<=", fact.says.high)):
                        if end is not None:
                            new = BinOp(op, e, _literal(end, e), item.span)
                            yield from _finish(items, index, "requires", -1, None, new, "gap", "missing-limit", new, None, seen)


def _conditions(item: FnDecl, fact: Fact, structs: dict[str, StructDecl]) -> list[Expr]:
    """What somebody said about the values of one input, written as conditions."""
    param, span = next(p for p in item.params if p.name == fact.path[0]), item.span
    e: Expr = VarExpr(param.name, span)
    e = OldExpr(e, span) if param.mutable and fact.kind == "span" else e
    for name in fact.path[1:]:
        e = CallExpr("len", [e], span) if name == "#" else FieldExpr(e, name, span)
    answer = fact.says
    if any(path == fact.path and is_bool_type(t) for path, t in scalar_paths(param.name, param.type_ann, structs)):
        return [e if answer.values == {1} else UnaryOp("!", e, span)] if len(answer.values) == 1 else []
    if fact.of is None and answer.low is not None and answer.low == answer.high:
        ends = [("==", answer.low)]
    elif fact.of is None:
        ends = [*((op, end) for op, end in ((">=", answer.low), ("<=", answer.high)) if end is not None), *(("!=", v) for v in sorted(answer.gaps))]
    else:
        ends = [("!=", v) for v in sorted(set(fact.of) - answer.values)] if answer.values else []
        ends += [("==", v) for v in answer.values if len(answer.values) == 1]
    return [BinOp(op, e, _literal(end, e), span) for op, end in ends]


def _further_rules(items: list[Item], facts: Iterable[Fact]) -> Iterator[Mutant]:
    """Someone said for which values the answer is yes. As a further rule that turns `result == E` into `result == (E && rule)`;
    as an exception that turns a condition of E into `(condition || exception)`. The same for `(result == 2) == E`."""
    seen: set[str] = set()
    facts, structs = [f for f in facts if f.kind == "span"], {it.name: it for it in items if isinstance(it, StructDecl)}
    for index, item in enumerate(items):
        if not isinstance(item, FnDecl):
            continue
        said = [(f.path, c) for f in facts if f.function == item.name for c in _conditions(item, f, structs)][:12]
        either = [functools.reduce(lambda a, b: BinOp("||", a, b, item.span), [c for _, c in some])
                  for n in (2, 3) for some in itertools.combinations(said, n) if len({p for p, _ in some}) == n]
        for position, clause in enumerate(item.ensures):
            if isinstance(clause, BinOp) and clause.op == "==" and _is_answer(clause.left):
                for rule in [*(c for _, c in said), *either]:
                    new = BinOp("==", clause.left, BinOp("&&", clause.right, rule, item.span), clause.span)
                    yield from _finish(items, index, "ensures", position, clause, new, "gap", "missing-rule", rule, None, seen)
                for exception in [c for _, c in said]:
                    for changed in _loosened(clause.right, exception):
                        yield from _finish(items, index, "ensures", position, clause, BinOp("==", clause.left, changed, clause.span),
                                           "gap", "missing-exception", exception, None, seen)


def _valid_together(items: list[Item], facts: Iterable[Fact]) -> Iterator[Mutant]:
    """Someone said for which values the data is acceptable, in two situations: `country != 3 || amount <= 700`."""
    seen: set[str] = set()
    facts, structs = [f for f in facts if f.kind == "limit" and f.says.allowed and not f.says.other], {it.name: it for it in items if isinstance(it, StructDecl)}
    for index, item in enumerate(items):
        if not isinstance(item, FnDecl):
            continue
        said = [(f.path, c) for f in facts if f.function == item.name for c in _conditions(item, f, structs)][:12]
        for p in item.params:  # a flag has no limits, but it may be the exception
            for path, t in scalar_paths(p.name, p.type_ann, structs):
                if is_bool_type(t):
                    said += [(path, _conditions(item, Fact("limit", item.name, {}, Answer(True, values=frozenset({v})), path=path), structs)[0]) for v in (0, 1)]
        for n in (2, 3):
            for some in itertools.combinations(said, n):
                if len({path for path, _ in some}) == n:
                    new = functools.reduce(lambda a, b: BinOp("||", a, b, item.span), [c for _, c in some])
                    yield from _finish(items, index, "requires", -1, None, new, "gap", "missing-condition", new, None, seen)


def _is_answer(e: Expr) -> bool:
    """`result`, or `result == 2`"""
    e = e.left if isinstance(e, BinOp) and e.op == "==" and isinstance(e.right, IntLit) else e
    return isinstance(e, VarExpr) and e.name == "result"


def _loosened(e: Expr, exception: Expr) -> Iterator[Expr]:
    """`e` with an alternative next to one of its conditions."""
    if isinstance(e, BinOp) and e.op in ("&&", "||"):
        yield from (BinOp(e.op, part, e.right, e.span) for part in _loosened(e.left, exception))
        yield from (BinOp(e.op, e.left, part, e.span) for part in _loosened(e.right, exception))
    yield BinOp("||", e, exception, e.span)


def _promises(items: list[Item]) -> Iterator[Mutant]:
    """Something stays as it was, but only if the call succeeds, or only if it fails."""
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    seen: set[str] = set()
    for index, item in enumerate(items):
        if isinstance(item, FnDecl) and is_bool_type(item.return_type):
            result = VarExpr("result", item.span)
            for _, promise in _output_gaps(item, structs):
                for condition in (UnaryOp("!", result, item.span), result):
                    new = BinOp("==>", condition, promise, item.span)
                    yield from _finish(items, index, "ensures", -1, None, new, "gap", "missing-promise", new, None, seen)


def _candidates(items: list[Item], wrong: list[Fact]) -> Iterator[Mutant]:
    said = set()
    for f in wrong:
        near = numbers({"o": f.outcome or {}, **({} if f.path else f.inputs)}) if f.kind not in _GENERAL else set()
        named = [f.says.low, f.says.high, *f.says.gaps, *f.says.values] if f.kind in ("span", "limit") else (f.says or []) if f.kind == "reach" else []
        ends = {v for v in named if isinstance(v, int)}
        example = numbers(get(f.inputs, f.path)) if f.kind in ("limit", "span") and f.inputs else set()
        said |= near | {v + d for v in ends for d in (-1, 0, 1)} | example
    yield from _limits(items, wrong)
    yield from _valid_together(items, wrong)
    yield from _further_rules(items, wrong)
    yield from edit_mutants(items, _corrections(said, (n for f in wrong if f.kind == "case" and f.says for n in numbers(f.outcome or {}))))
    yield from gap_mutants(items)
    yield from inner_gap_mutants(items)
    yield from amount_mutants(items)
    yield from _promises(items)


# ---------------------------------------------------------------------------
# Search
# ---------------------------------------------------------------------------


def _likely(repair: Repair) -> tuple:
    """Prefer few changes, then changes that keep the length of the clause, then changes to existing clauses."""
    last = repair.changes
    return (len(last), sum(m.after == "true" for m in last), sum(abs(len(m.after) - len(m.before)) if m.before else len(m.after) for m in last),
            [m.after for m in last])


def _plain(repair: Repair) -> tuple:
    """Among versions with the same meaning, prefer the one that is easiest to read."""
    return (len(repair.changes), sum(0 if m.after == "true" else 1 + len(m.after) + 40 * m.after.count("!") for m in repair.changes),
            [m.after for m in repair.changes])


def propose(program: Program, record: Record, *, limit_s: float = 120.0, most: int = 5) -> Proposal:
    ends_at = time.monotonic() + limit_s
    items = contract_items(program)
    explorer = Explorer(items)
    opinions = [opinion_of(explorer, standing(sessions)) for sessions in record.people().values()]
    wrong = [g for o in opinions for g in o.against]
    result = Proposal(wrong, explorer)
    if not wrong:
        return result
    given = [*wrong, *(g for o in opinions for g in [*o.usable, *o.unclear])]
    result.given = [(g.question, g.answer) for g in given if g.answer is not None]
    facts = [f for g in given if g.answer is not None for f in facts_of(g.question, explorer.settled(g.question, g.answer) if fits(explorer, g.question, g.answer) else g.answer)]
    # "No limit" can end at another number once a contract promises something else. The quick search leaves these to confirmed().
    unlimited = {json.dumps(g.question.to_dict(), sort_keys=True) for g in given if g.answer is not None and g.answer.allowed and None in (g.answer.low, g.answer.high)}

    def depends(fact: Fact, changes: Iterable[Mutant]) -> bool:
        return (fact.kind == "limit" and any(m.part != "requires" for m in changes)
                and json.dumps(Limit(fact.function, fact.inputs, fact.path).to_dict(), sort_keys=True) in unlimited)

    def learn(there: Explorer, against: Iterable[Given]) -> None:
        """A version that permits too much looks fine in the quick search. Name one outcome that it should not permit."""
        for fact in [f for g in against if g.answer is not None for f in facts_of(g.question, g.answer) if f.kind == "case"]:
            other = there.also_permitted(fact)
            if other is not None and (new := Fact("outcome", fact.function, fact.inputs, False, other)) not in facts:
                facts.append(new)

    def failing(contract: Contract, changes: tuple[Mutant, ...] = ()) -> set[int]:
        return {i for i, f in enumerate(facts) if f.kind not in _GENERAL and not depends(f, changes) and contract.agrees(f) is False}

    learn(explorer, wrong)
    codes = [f for f in facts if f.kind == "reach" and explorer.agrees(f) is False]

    def failures(changes: tuple[Mutant, ...], before: set[int], most_allowed: int) -> Optional[set[int]]:
        """The answers this version contradicts; None as soon as there are more than allowed."""
        mutant = changes[-1]
        contract, now = Contract(mutant.items), set()
        touched = {id(f) for f in affected(mutant, facts)}
        for i in [*sorted(before), *(i for i in range(len(facts)) if i not in before)]:
            f = facts[i]
            if f.kind in _GENERAL or depends(f, changes):
                bad = False  # a statement about all inputs, for confirmed()
            else:  # what a change cannot influence still agrees
                bad = (i in before or id(f) in touched) and contract.agrees(f) is False
            if bad:
                now.add(i)
                if len(now) > most_allowed:
                    return None
        return now

    def confirmed(repair: Repair) -> bool:
        """The quick search tries values. Before anything is proposed, Z3 has to confirm every answer."""
        there = repair.explorer = Explorer(repair.items)
        for sessions in record.people().values():
            opinion = opinion_of(there, standing(sessions))
            if opinion.against:
                learn(there, opinion.against)
            if opinion.against or opinion.unclear or opinion.obsolete:
                return False
        return there._undefined(there.models) is False

    states: list[tuple[tuple[Mutant, ...], list[Item], set[int]]] = [((), items, failing(Contract(items)))]
    seen_sets: set[tuple] = set()
    for _ in range(MAX_CHANGES):
        complete: list[Repair] = []
        partial: list[tuple[tuple[Mutant, ...], list[Item], set[int]]] = []
        for changes, current, bad in states:
            for mutant in _candidates(current, [*codes, *(facts[i] for i in sorted(bad))]):
                if time.monotonic() > ends_at:
                    result.finished = False
                    break
                result.tried += 1
                now = failures((*changes, mutant), bad, len(bad) - 1 if bad else 0)
                if now is None:
                    continue
                if now:
                    partial.append(((*changes, mutant), list(mutant.items), now))
                else:
                    complete.append(Repair((*changes, mutant)))
        refused: list[Repair] = []
        for repair in sorted(complete, key=_likely):
            if time.monotonic() > ends_at:
                result.finished = False
                break
            repair.twins = {name: explorer._twin(model, repair.items) for name, model in explorer.models.items()}
            known = next((r for r in [*result.repairs, *refused] if all(explorer._same_meaning(r.twins[n], t) for n, t in repair.twins.items())), None)
            if known is not None:
                if _plain(repair) < _plain(known):
                    known.changes = repair.changes
            elif failing(Contract(repair.items), repair.changes):
                pass  # by what was learned since
            elif len(result.repairs) < most or any(m.after == "true" for m in repair.changes):
                (result.repairs if confirmed(repair) else refused).append(repair)
            else:
                result.more = True
        if result.repairs or not result.finished:
            break
        # Continue with the most promising ones, but not with several that solve the same part of the problem.
        worst = max(len(failing(Contract(current))) for _, current, _ in states)
        again = [(changes, current, failing(Contract(current))) for changes, current, _ in
                 [*partial, *((r.changes, r.items, set()) for r in complete)]]
        partial = [s for s in again if 0 < len(s[2]) < worst]
        partial.sort(key=lambda s: (len(s[2]), _likely(Repair(s[0]))))
        states, kinds = [], {}
        for state in partial:
            key = tuple(sorted(state[2]))
            if key not in seen_sets and kinds.get(key, 0) < 2 and len(states) < _BEAM:
                kinds[key] = kinds.get(key, 0) + 1
                states.append(state)
        seen_sets.update(kinds)
        if not states:
            break
    return result


# ---------------------------------------------------------------------------
# Writing the proposal down
# ---------------------------------------------------------------------------


def _places(text: str) -> tuple[dict[tuple[str, str, Optional[int]], tuple[int, int]], dict[tuple[str, str], tuple[int, int]], dict[str, int]]:
    """Where each clause stands: (fn, part, index) -> (start, end); the first keyword and last closing brace of each part; the end of each fn's header."""
    starts = [0]
    for line in text.split("\n"):
        starts.append(starts[-1] + len(line) + 1)
    tokens = [(t.kind, starts[t.line - 1] + t.col - 1, t.value) for t in tokenize(text)]
    clauses: dict[tuple[str, str, Optional[int]], tuple[int, int]] = {}
    blocks: dict[tuple[str, str], tuple[int, int]] = {}
    headers: dict[str, int] = {}
    i = 0

    def closing(k: int) -> int:
        depth = 0
        while True:
            depth += {"LBRACE": 1, "LPAREN": 1, "LBRACKET": 1, "RBRACE": -1, "RPAREN": -1, "RBRACKET": -1}.get(tokens[k][0], 0)
            if depth == 0:
                return k
            k += 1

    while i < len(tokens):
        if tokens[i][0] != "FN":
            i = closing(i) + 1 if tokens[i][0] == "LBRACE" else i + 1
            continue
        spec, name = i > 0 and tokens[i - 1][0] == "SPEC", tokens[i + 1][2]
        i = closing(i + 2) + 1
        while tokens[i][0] not in ("REQUIRES", "ENSURES", "LBRACE", "SEMI"):
            i += 1
        count = {"requires": 0, "ensures": 0}
        while tokens[i][0] in ("REQUIRES", "ENSURES"):
            part, end = tokens[i][0].lower(), closing(i + 1)
            k = first = i + 2
            while k <= end:
                if k == end or tokens[k][0] in ("SEMI", "COMMA"):
                    if k > first:
                        clauses[name, part, count[part]] = (tokens[first][1], tokens[k][1])
                        count[part] += 1
                    first = k + 1
                k = closing(k) + 1 if k < end and tokens[k][0] in ("LBRACE", "LPAREN", "LBRACKET") else k + 1
            start = blocks[name, part][0] if (name, part) in blocks else tokens[i][1]
            blocks[name, part] = (start, tokens[end][1])
            i = end + 1
        headers[name] = tokens[i][1]
        if tokens[i][0] == "LBRACE":
            end = closing(i)
            if spec:
                first = i + 2 if tokens[i + 1][0] == "RETURN" else i + 1
                last = end - 1 if tokens[end - 1][0] == "SEMI" else end
                clauses[name, "body", None] = (tokens[first][1], tokens[last][1])
            i = end
        i += 1
    return clauses, blocks, headers


def rewrite(text: str, repair: Repair) -> str:
    """The contract file with these changes. Everything else, comments included, stays as it is."""
    text = _normalize(text)
    for change in repair.changes:
        clauses, blocks, headers = _places(text)
        if change.position == -1:
            if (block := blocks.get((change.owner, change.part))) is not None:
                at = block[1]
                before = text[:at].rstrip()
                gap = "" if before.endswith(("{", ";", ",")) else ";"
                line = before.rsplit("\n", 1)[-1]
                indent = line[:len(line) - len(line.lstrip())] if not before.endswith("{") else line[:len(line) - len(line.lstrip())] + "    "
                text = f"{before}{gap}\n{indent}{change.after};{text[len(before):at] if chr(10) in text[len(before):at] else chr(10) + indent[4:]}{text[at:]}"
            else:
                at = headers[change.owner]
                if change.part == "requires" and (change.owner, "ensures") in blocks:
                    at = blocks[change.owner, "ensures"][0]
                text = f"{text[:at].rstrip()}\n    {change.part} {{ {change.after}; }}\n    {text[at:]}"
        else:
            start, end = clauses[change.owner, change.part, change.position]
            text = f"{text[:start]}{change.after}{' ' if change.position is None else ''}{text[end:]}"
    try:
        program = parse_source(text)
        typecheck_program(program)
    except (LexError, ParseError, TypeCheckError) as exc:
        raise ReviewError(f"Invalid repair proposal: {exc}") from exc
    if contract_sha256(program) != contract_sha256(Program(repair.items)):
        raise ReviewError("The proposal could not be written into the file; apply it by hand")
    return text

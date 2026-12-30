"""`zeta review repair`: which contract did these people mean?

A review can end with "the reviewer disagrees with the contract". The reviewer cannot read the contract, and whoever can
read it now has to find the clause that is wrong. This module turns the answers around: it searches the neighbourhood of
the contract for versions that agree with every answer. Constants, limits, comparisons, names and conditions are changed,
clauses are added and removed, up to three changes at once.

Several versions may agree with everything that was said. Then the answers do not settle the matter, and `questions()`
returns the situations that tell most of these versions apart. Each round of answers removes at least one of them.

Nothing here decides anything. The result is a proposal in a new file. The lockfile does not fit it, the implementation
has to be verified again, and the review has to be completed for it like for any other contract.
"""

from __future__ import annotations

import json
import time
from dataclasses import dataclass, field
from typing import Callable, Iterable, Iterator, Optional

from zeta.ast_nodes import (
    BinOp,
    BoolLit,
    Expr,
    FieldExpr,
    FnDecl,
    IntLit,
    Item,
    OldExpr,
    PrimitiveType,
    Program,
    StructDecl,
    UnaryOp,
    VarExpr,
    is_bool_type,
    is_int_type,
    types_equal,
)
from zeta.contract_checks import ContractModel
from zeta.contract_diff import Comparison, _compare
from zeta.lexer import _normalize, tokenize
from zeta.mutate import Mutant, _edits, _finish, _output_gaps, _Scope, _type_of, contract_items, edit_mutants, gap_mutants, inner_gap_mutants, leaves
from zeta.parser import parse_source
from zeta.registry import ReviewError
from zeta.review import Given, Record, contract_sha256, fits, opinion_of, says, standing
from zeta.scenes import Choice, Contract, Explorer, Fact, Limit, Question, affected, facts_of, get, numbers
from zeta.typecheck import typecheck_program

MAX_CHANGES = 3
_BEAM = 6
_GENERAL = ("reach", "matters")  # facts about all situations at once: the quick search leaves them to Z3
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
    repairs: list[Repair] = field(default_factory=list)  # with different meanings, the most likely first
    tried: int = 0
    more: bool = False  # there are further versions with yet another meaning
    finished: bool = True  # False if the time ran out, so there may be more

    @property
    def settled(self) -> bool:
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


# ---------------------------------------------------------------------------
# Possible corrections
# ---------------------------------------------------------------------------


def _literal(value: int, like: Expr) -> Expr:
    return IntLit(value, like.span) if value >= 0 else UnaryOp("-", IntLit(-value, like.span), like.span)


def _corrections(said: set[int]) -> Callable[..., Iterator[tuple[str, Expr]]]:
    """The near misses in reverse, and more: a mistake may be far from the truth, and the answers say how far."""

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
            yield "forgotten-term", BinOp("+", e, IntLit(1, span), span)
            yield "forgotten-term", BinOp("-", e, IntLit(1, span), span)

    return rule


def _limits(items: list[Item], facts: Iterable[Fact]) -> Iterator[Mutant]:
    """Someone named the lowest or highest acceptable value: write it down."""
    seen: set[str] = set()
    for index, item in enumerate(items):
        if isinstance(item, FnDecl):
            for fact in facts:
                if fact.kind == "limit" and fact.function == item.name and fact.says:
                    e: Expr = VarExpr(fact.path[0], item.span)
                    for name in fact.path[1:]:
                        e = FieldExpr(e, name, item.span)
                    for op, end in ((">=", fact.says[0]), ("<=", fact.says[1])):
                        if end is not None:
                            new = BinOp(op, e, _literal(end, e), item.span)
                            yield from _finish(items, index, "requires", -1, None, new, "gap", "missing-limit", new, None, seen)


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
        ends = {v for v in (f.says or []) if v is not None} if f.kind in ("limit", "reach") else set()
        example = {get(f.inputs, f.path)} if f.kind == "limit" else set()
        said |= near | {v + d for v in ends for d in (-1, 0, 1)} | example
    yield from _limits(items, wrong)
    yield from edit_mutants(items, _corrections(said))
    yield from gap_mutants(items)
    yield from inner_gap_mutants(items)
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
        return not there._undefined(there.models)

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


def _places(text: str) -> tuple[dict[tuple[str, str, Optional[int]], tuple[int, int]], dict[tuple[str, str], int], dict[str, int]]:
    """Where each clause stands: (fn, part, index) -> (start, end); the end of each block; the end of each fn's header."""
    starts = [0]
    for line in text.split("\n"):
        starts.append(starts[-1] + len(line) + 1)
    tokens = [(t.kind, starts[t.line - 1] + t.col - 1, t.value) for t in tokenize(text)]
    clauses: dict[tuple[str, str, Optional[int]], tuple[int, int]] = {}
    blocks: dict[tuple[str, str], int] = {}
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
            blocks[name, part] = tokens[end][1]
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
            if (at := blocks.get((change.owner, change.part))) is not None:
                before = text[:at].rstrip()
                gap = "" if before.endswith(("{", ";", ",")) else ";"
                line = before.rsplit("\n", 1)[-1]
                indent = line[:len(line) - len(line.lstrip())] if not before.endswith("{") else line[:len(line) - len(line.lstrip())] + "    "
                text = f"{before}{gap}\n{indent}{change.after};{text[len(before):at] if chr(10) in text[len(before):at] else chr(10) + indent[4:]}{text[at:]}"
            else:
                at = headers[change.owner]
                if change.part == "requires" and (change.owner, "ensures") in blocks:
                    at = text.rindex("ensures", 0, blocks[change.owner, "ensures"])
                text = f"{text[:at].rstrip()}\n    {change.part} {{ {change.after}; }}\n    {text[at:]}"
        else:
            start, end = clauses[change.owner, change.part, change.position]
            text = f"{text[:start]}{change.after}{' ' if change.position is None else ''}{text[end:]}"
    program = parse_source(text)
    typecheck_program(program)
    if contract_sha256(program) != contract_sha256(Program(repair.items)):
        raise ReviewError("The proposal could not be written into the file; apply it by hand")
    return text

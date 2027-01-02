"""Questions about concrete situations that tell a contract from its near misses.

A question shows plain values and never the contract. There are six kinds:
  - Case:   one call. "Should this be accepted? If so, what has to come out?" The person writes the outcome down.
  - Limit:  one number is left open. "What is the smallest and the largest value that is acceptable here?"
  - Reach:  "Which of these codes can occur here at all?" for small sets such as the states of an order.
  - Choice: one call with several outcomes, for contracts that permit more than one. "Which of these are right?"
  - Span:   "Nothing else changes. For which ages is the answer still yes?" for one more rule, and "for which ages can it be
            yes at all?" for a rule that is too strict; see edges.py.
  - Matters: "Which of these inputs can change what comes out?" for requirements the contract never mentions.
  - Changes: "Which data can be different after the call?"
  - Decides: "Which of them can change the answer?" where the function does more than one thing; the same for everything that it changes.
  - Compared: "Which of these have to be compared with each other to see whether the data is valid?" for the same reason.

Each answer yields facts, such as "refund(o, 0) must be refused". A fact mentions no contract, so it can be held
against any contract: this one, a near miss of it, or next year's version. A person whose facts agree with the
contract and contradict every near miss has checked the contract without ever reading it.

For every near miss from mutate.py the Explorer finds a question that tells it apart, or lets Z3 prove that none
exists. Anything in between is reported as undecided, never as covered.
"""

from __future__ import annotations

import copy
import json
import random
from dataclasses import dataclass, field, replace
from types import SimpleNamespace
from typing import Any, Callable, Iterable, Iterator, Mapping, Optional

import z3

from zeta.ast_nodes import (
    INT_BOUNDS,
    ArrayType,
    CallExpr,
    EnumDecl,
    Expr,
    FnDecl,
    IntLit,
    Item,
    MapType,
    PrimitiveType,
    Program,
    SpecFnDecl,
    StructDecl,
    StructType,
    TypeNode,
    calls_itself,
    is_bool_type,
    is_int_type,
    type_to_str,
    types_equal,
)
from zeta.contract_checks import (
    FEW_ITEMS, MAX_CASE_ARRAY, MAX_LONG_ARRAY, ContractModel, Leaf, Outcome, Typed, ValueMismatch, differ, equals, find, fits_in_small, from_model, has_items, to_z3, with_text_keys, with_typed_keys
)
from zeta.edges import Edges, has_result
from zeta.influence import NOTHING, RESULT, VALID, Influence, aspects
from zeta.instances import ground, limit_work
from zeta.interp import Env, Interpreter, Undecided, Undefined, conforms, same
from zeta.mutate import Mutant, amount_mutants, edge_mutants, edit_mutants, exception_mutants, gap_mutants, inner_gap_mutants, walk
from zeta.plugins import Budget
from zeta.scales import Scales
from zeta.typecheck import typecheck_program
from zeta.verifier import Verifier, Z3TypeRegistry, same_by_induction

MAX_OPTIONS = 4
_MANY = 16  # items of an array that nobody wants to choose one by one
MAX_ITEMS = MAX_LONG_ARRAY  # nobody has to read them one by one: the page shows how many there are, and equal ones together
MAX_CODES = 12  # a number that can only take this many values is treated as a code, such as the state of an order
_FUEL = 200_000
_VAST = 10**15  # nobody expects a limit up here; where a 64-bit number ends is a matter for the system, not for a reviewer
_FAR = 10**30  # stands for "any size" when a value has no limit and its type has none either
_NICE = (100, 200, 500, 1000, 2000, 5000, 10_000)
_SMALL = (2, 1, 3, 0, 4, 5)

# (use a plain SMT solver, its options)
_STRATEGIES: tuple[tuple[bool, dict[str, Any]], ...] = (
    (False, {}), (True, {"smt.mbqi": False}), (False, {"smt.random_seed": 7}), (True, {}), (False, {"smt.arith.solver": 2}), (False, {"auto_config": False}))

Path = tuple[str, ...]  # a parameter name followed by struct field names
Code = int | str  # a small number, or a value of an enum such as "State::Open": its name, because its position can change


# ---------------------------------------------------------------------------
# Questions, answers and facts
# ---------------------------------------------------------------------------


@dataclass
class Case:
    function: str
    inputs: Env

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "case", "function": self.function, "inputs": with_text_keys(self.inputs)}


@dataclass
class Choice:
    function: str
    inputs: Env
    options: list[Env] = field(default_factory=list)  # {"result": value, "mut": {name: value}}, either may be absent

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "choice", "function": self.function, "inputs": with_text_keys(self.inputs), "options": with_text_keys(self.options)}


@dataclass
class Limit:
    function: str
    inputs: Env  # one acceptable input; the value at `path` is only an example
    path: Path

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "limit", "function": self.function, "inputs": with_text_keys(self.inputs), "path": list(self.path)}


@dataclass
class Reach:
    function: str
    path: Path
    values: list[int] | list[str]  # all values that can occur under the contract, and their neighbours; every value of an enum

    inputs: Env = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "reach", "function": self.function, "path": list(self.path), "values": self.values}


@dataclass
class Matters:
    function: str
    paths: list[Path]  # every input of the function, or those that nobody was asked about yet; see influence.py

    inputs: Env = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "matters", "function": self.function, "paths": [list(p) for p in self.paths]}


@dataclass
class Compared:
    function: str
    paths: list[Path]  # like Matters

    inputs: Env = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "compared", "function": self.function, "paths": [list(p) for p in self.paths]}


@dataclass
class Changes:
    function: str
    paths: list[Path]  # all data that the function could change, or the part that nobody was asked about yet

    inputs: Env = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "changes", "function": self.function, "paths": [list(p) for p in self.paths]}


@dataclass
class Decides:
    function: str
    paths: list[Path]  # like Matters
    output: Path = ("result",)  # the part of the outcome that is asked about

    inputs: Env = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "decides", "function": self.function, "paths": [list(p) for p in self.paths], **({} if self.output == ("result",) else {"output": list(self.output)})}


@dataclass
class Span:
    function: str
    inputs: Env  # a borderline situation in which the answer is yes; empty: everything else is as favourable as can be
    path: Path
    values: Optional[list[int] | list[str]] = None  # for codes: judge each of these; otherwise people give a range with exceptions
    aim: Optional[Code] = None  # the result that is asked about, for a function that answers with a code instead of yes or no

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "span", "function": self.function, "inputs": with_text_keys(self.inputs), "path": list(self.path), "values": self.values,
                **({} if self.aim is None else {"result": self.aim})}


Question = Case | Choice | Limit | Reach | Matters | Changes | Decides | Compared | Span
GENERAL = (Reach, Matters, Changes, Decides, Compared)  # about all situations at once


@dataclass(frozen=True)
class Answer:
    allowed: bool
    outcome: Optional[Env] = None  # Case: what comes out; the values at `open` are only examples
    open: frozenset[Path] = frozenset()  # Case: parts of the outcome that do not matter
    right: frozenset[int] = frozenset()  # Choice: indices of the options that are right
    low: Optional[int] = None  # Limit: None is "no limit, as far as the system can store the result"; see Explorer.settled
    high: Optional[int] = None
    values: frozenset[Any] = frozenset()  # Reach, and Span for codes
    matters: frozenset[Path] = frozenset()  # Matters: the inputs that can change what comes out
    limited: frozenset[Path] = frozenset()  # Matters: the others of which some values are not acceptable
    gaps: frozenset[int] = frozenset()  # Limit and Span: exceptions between `low` and `high`
    other: bool = False  # Limit and Span: "it is more complicated than a range with exceptions"
    compared: frozenset[Path] = frozenset()  # Compared: the inputs that cannot be judged without looking at others
    changes: frozenset[Path] = frozenset()  # Changes: the data that can be different afterwards
    decides: frozenset[Path] = frozenset()  # Decides: the inputs that can change this part of the outcome


@dataclass
class Fact:
    kind: str  # "input" | "case" | "outcome" | "limit" | "reach" | "matters" | "changes" | "decides" | "compared" | "span"
    function: str
    inputs: Env
    says: Any  # bool; for reach the possible values; for a limit and a span the answer itself
    outcome: Optional[Env] = None
    open: frozenset[Path] = frozenset()  # "case": the outcome is the only right one, except for these parts
    path: Path = ()
    of: Optional[tuple[Code, ...]] = None  # "span" about codes: the values that were judged
    aim: Optional[Code] = None  # "span" about a result that is a code
    output: Path = ("result",)  # "decides": the part of the outcome


def facts_of(question: Question, answer: Answer) -> list[Fact]:
    f, inputs = question.function, question.inputs
    if isinstance(question, Limit):
        return [Fact("limit", f, inputs, answer, path=question.path)]
    if isinstance(question, Reach):
        return [Fact("reach", f, {}, sorted(answer.values), path=question.path)]
    if isinstance(question, Span):
        return [Fact("span", f, question.inputs, answer, path=question.path, of=None if question.values is None else tuple(question.values), aim=question.aim)]
    if isinstance(question, Matters):
        return [Fact("matters", f, {}, RESULT if path in answer.matters else VALID if path in answer.limited else NOTHING, path=path) for path in question.paths]
    if isinstance(question, Changes):
        return [Fact("changes", f, {}, path in answer.changes, path=path) for path in question.paths]
    if isinstance(question, Decides):
        return [Fact("decides", f, {}, path in answer.decides, path=path, output=question.output) for path in question.paths]
    if isinstance(question, Compared):
        return [Fact("compared", f, {}, path in answer.compared, path=path) for path in question.paths]
    facts = [Fact("input", f, inputs, answer.allowed)]
    if answer.allowed and isinstance(question, Choice):
        facts += [Fact("outcome", f, inputs, i in answer.right, option) for i, option in enumerate(question.options)]
    elif answer.allowed and answer.outcome is not None:
        facts.append(Fact("case", f, inputs, True, answer.outcome, answer.open))
    return facts


# ---------------------------------------------------------------------------
# Plain values
# ---------------------------------------------------------------------------


def get(values: Env, path: Path) -> Any:
    if path and path[-1] == "#":
        return len(get(values, path[:-1]))
    value: Any = values
    for name in path:
        value = value[name]
    return value


def blank(t: TypeNode, structs: Mapping[str, StructDecl], enums: Mapping[str, EnumDecl]) -> Any:
    """A value of the type with nothing in it."""
    if isinstance(t, ArrayType):
        return []
    if isinstance(t, MapType):
        return {}
    if isinstance(t, StructType):
        if t.name in enums:
            return f"{t.name}::{enums[t.name].variants[0]}"
        return {f.name: blank(f.type_ann, structs, enums) for f in structs[t.name].fields}
    return False if is_bool_type(t) else 0


def variants(t: TypeNode, enums: Mapping[str, EnumDecl]) -> list[str]:
    """All values of an enum, in the order of their declaration. Nothing for any other type."""
    return [f"{t.name}::{v}" for v in enums[t.name].variants] if isinstance(t, StructType) and t.name in enums else []


def put(values: Env, path: Path, new: Any, *, fill: Any = 0) -> Env:
    if not path:
        return new
    if path[-1] == "#":
        base = path[:-1]
        arr = list(get(values, base))
        n = max(0, int(new))
        if n > max(len(arr), MAX_CASE_ARRAY):
            raise Undecided(f"nobody writes down {n} items")  # somebody's answer may name any number
        if n <= len(arr):
            resized = arr[:n]
        else:
            pad_item = arr[0] if arr else fill
            resized = arr + [copy.deepcopy(pad_item) for _ in range(n - len(arr))]
        return put(values, base, resized)
    return {**values, path[0]: put(values[path[0]], path[1:], new, fill=fill)}


def flat(outcome: Env) -> Env:
    return {**({"result": outcome["result"]} if "result" in outcome else {}), **outcome.get("mut", {})}


def shaped(values: Env) -> Env:
    mut = {k: v for k, v in values.items() if k != "result"}
    return {**({"result": values["result"]} if "result" in values else {}), **({"mut": mut} if mut else {})}


def scalar_paths(name: str, t: TypeNode, structs: dict[str, StructDecl]) -> Iterator[tuple[Path, TypeNode]]:
    """The scalars, arrays and maps of a value, reached through struct fields. A value of an enum is a scalar."""
    if isinstance(t, StructType) and t.name in structs:
        for f in structs[t.name].fields:
            for path, inner in scalar_paths(f.name, f.type_ann, structs):
                yield (name, *path), inner
    else:
        yield (name,), t


@dataclass(frozen=True)
class Kinds:
    """What the names of types stand for. Plain values alone do not say which other keys or variants there are."""

    structs: Mapping[str, StructDecl]
    enums: Mapping[str, EnumDecl]


def variations(value: Any, others: Iterable[int] = (), t: Optional[TypeNode | Mapping[str, TypeNode]] = None, kinds: Optional[Kinds] = None) -> Iterator[Any]:
    """Copies of a plain value with one thing changed: a flag flipped, a number off by one or mixed up with another, an entry
    that is missing or that should not be there. `t` is its type, or the type of each name if it is a record of values."""
    if isinstance(value, bool):
        yield not value
    elif isinstance(value, int):
        yield from sorted({value - 1, value + 1, 0, -value, *others} - {value})
    elif isinstance(value, str):
        yield from (v for v in variants(t, kinds.enums) if v != value) if isinstance(t, TypeNode) and kinds is not None else ()
    elif isinstance(t, MapType):
        assert isinstance(value, dict)
        yield from _other_entries(value, list(others), t, kinds)
    elif isinstance(value, dict):
        types: Mapping[str, TypeNode] = t if isinstance(t, Mapping) else {
            f.name: f.type_ann for f in kinds.structs[t.name].fields} if isinstance(t, StructType) and kinds is not None else {}
        for name, item in value.items():
            for changed in variations(item, others, types.get(name), kinds):
                yield {**value, name: changed}
    elif value:
        yield value[:-1]
        yield [*value, value[-1]]
        yield value[::-1]
        for i, item in enumerate(value[:4]):
            for changed in variations(item, others, t.elem if isinstance(t, ArrayType) else None, kinds):
                yield [*value[:i], changed, *value[i + 1:]]


def _other_entries(value: dict[Any, Any], others: list[int], t: MapType, kinds: Optional[Kinds]) -> Iterator[dict[Any, Any]]:
    """A map without one of its entries, with a wrong value in one, under another key, and with one more."""
    keys: list[Any] = [False, True] if is_bool_type(t.key) else variants(t.key, kinds.enums) if kinds is not None else []
    free = [k for k in keys or sorted({*others, *(k + 1 for k in value)} or {0, 1}) if k not in value][:4]
    for key, item in list(value.items())[:4]:
        rest = {k: v for k, v in value.items() if k != key}
        yield rest
        for changed in variations(item, others, t.val, kinds):
            yield {**value, key: changed}
        for other in free[:2]:
            yield {**rest, other: item}
    new = next(iter(value.values())) if value else None if kinds is None else blank(t.val, kinds.structs, kinds.enums)
    if new is not None:
        for other in free:
            yield {**value, other: new}


def numbers(value: Any) -> set[int]:
    if isinstance(value, dict):  # the names of fields are strings, and so are the values of enums
        return set().union(*map(numbers, value.values()), *map(numbers, value))
    if isinstance(value, list):
        return set().union(*map(numbers, value))
    return set() if isinstance(value, (bool, str)) else {value}


def type_range(t: TypeNode) -> tuple[Optional[int], Optional[int]]:
    assert isinstance(t, PrimitiveType)
    return INT_BOUNDS.get(t.name, (None, None))


# ---------------------------------------------------------------------------
# A contract that can be asked
# ---------------------------------------------------------------------------


class Contract:
    def __init__(self, items: Iterable[Item]) -> None:
        self.interp = Interpreter(items, fuel=_FUEL)

    def agrees(self, fact: Fact) -> Optional[bool]:
        """Is the fact true under this contract? None if that could not be computed.

        A limit is tried at and around its ends. False is therefore certain, True is strong evidence only.
        """
        fn = self.interp.fns.get(fact.function)
        if fn is None:
            return False
        try:
            if fact.kind in ("reach", "matters", "changes", "decides", "compared"):
                return None  # a statement about all inputs, see Explorer.agrees
            if fact.kind == "limit":
                return self._agrees_limit(fn, fact)
            if fact.kind == "span":
                return self._agrees_span(fn, fact)
            accepted = self.interp.accepts_input(fn, fact.inputs)
            if fact.kind == "input":
                return accepted == fact.says
            assert fact.outcome is not None  # for "case" this tests the outcome itself, see also Explorer.tells_apart
            return accepted and self.interp.accepts_outcome(fn, fact.inputs, flat(fact.outcome)) == fact.says
        except Undefined:
            return False  # a contract without a meaning here cannot be the one the person has in mind
        except Undecided:
            return None

    def _agrees_limit(self, fn: FnDecl, fact: Fact) -> Optional[bool]:
        if fact.says.other:
            return None
        sizes = fact.path[-1] == "#"
        bottom, top = (0, MAX_ITEMS) if sizes else type_range(next(
            t for p in fn.params for path, t in scalar_paths(p.name, p.type_ann, self.interp.structs) if path == fact.path))
        if sizes and not get(fact.inputs, fact.path[:-1]):
            return None  # nobody said which items there would be, see Edges._any_items()
        low, high = fact.says.low, fact.says.high
        low_end = low if low is not None else bottom if bottom is not None else -_FAR
        high_end = high if high is not None else top if top is not None else _FAR
        example = get(fact.inputs, fact.path)
        probes = {example, 0, 1, -1, example - 1, example + 1, (low_end + high_end) // 2, -10**9, 10**9,
                  *(end + d for end in (low_end, high_end) for d in (-2, -1, 0, 1, 2)), *(g + d for g in fact.says.gaps for d in (-1, 0, 1))}
        for v in sorted(probes):
            if (bottom is None or bottom <= v) and (top is None or v <= top):
                if self.interp.accepts_input(fn, put(fact.inputs, fact.path, v)) != Edges.claims(fact.says, v, None):
                    return False
        return None if sizes else True

    def _agrees_span(self, fn: FnDecl, fact: Fact) -> Optional[bool]:
        """False if one of a few values is certainly treated otherwise. The outcome is not known, so nothing else is certain."""
        return False if any(self.refutes(fn, *probe) for probe in self.probes(fn, fact)) else None

    def refutes(self, fn: FnDecl, inputs: Env, yes: bool, others: list[Env]) -> bool:
        """The person says yes to inputs that are refused, or one of these outcomes is permitted although they rule it out."""
        return any(self.interp.accepts_outcome(fn, inputs, o) for o in others) if self.interp.accepts_input(fn, inputs) else yes

    def probes(self, fn: FnDecl, fact: Fact) -> Iterator[tuple[Env, bool, list[Env]]]:
        """Inputs with some of the values that a range is about, whether the person says yes to them, and outcomes that this rules out."""
        if not fact.inputs:
            return
        is_len = bool(fact.path) and fact.path[-1] == "#"
        if is_len:
            arr_t = next(t for p in fn.params for path, t in scalar_paths(p.name, p.type_ann, self.interp.structs) if path == fact.path[:-1])
            assert isinstance(arr_t, ArrayType)
            t: TypeNode = PrimitiveType("int", None)  # type: ignore[arg-type]
            bottom, top = 0, MAX_ITEMS
            fill = blank(arr_t.elem, self.interp.structs, self.interp.enums)
        else:
            t = next(t for p in fn.params for path, t in scalar_paths(p.name, p.type_ann, self.interp.structs) if path == fact.path)
            bottom, top = type_range(t) if isinstance(t, PrimitiveType) else (None, None)
            fill = 0
        made_up = is_len and not get(fact.inputs, fact.path[:-1])  # see Edges._any_items()
        ends = {v for v in (get(fact.inputs, fact.path), fact.says.low, fact.says.high, *fact.says.gaps, *numbers(fact.inputs)) if isinstance(v, int)}
        for v in sorted(fact.of if fact.of is not None else {v + d for v in ends for d in (-1, 0, 1)}):
            if fact.says.other or not isinstance(v, str) and (abs(v) >= _VAST or bottom is not None and v < bottom or top is not None and v > top):
                continue
            inputs, yes = put(fact.inputs, fact.path, bool(v) if is_bool_type(t) else v, fill=fill), Edges.claims(fact.says, v, fact.of)
            if made_up and yes and v:
                continue  # with these items the answer may be no, but there may be others
            others = [not yes] if fact.aim is None else [fact.aim] if not yes else [
                r for r in variants(fn.return_type, self.interp.enums) or range(-1, MAX_CODES + 1)
                if r != fact.aim and conforms(r, fn.return_type, self.interp.structs, self.interp.enums)]
            after = {p.name: inputs[p.name] for p in fn.params if p.mutable}
            yield inputs, yes, [{**after, "result": r} for r in others]

    def contradicts(self, facts: Iterable[Fact]) -> bool:
        return any(self.agrees(f) is False for f in facts)


def users_of(items: Iterable[Item], owner: str) -> list[str]:
    """The fns whose contract depends on `owner`, which is a fn or a spec fn."""
    items = list(items)
    reaches = _reaching(items, owner)
    return [it.name for it in items if isinstance(it, FnDecl) and (it.name == owner or any(map(reaches, (*it.requires, *it.ensures))))]


def _reaching(items: Iterable[Item], owner: str) -> Callable[[Expr], bool]:
    """Does an expression call the spec fn `owner`, directly or through others?"""
    spec_fns = {it.name: it for it in items if isinstance(it, SpecFnDecl)}

    def reaches(e: Expr, seen: frozenset[str] = frozenset()) -> bool:
        called = {n.callee for _, n, _, _ in walk(e) if isinstance(n, CallExpr)}
        return owner in called or any(
            reaches(c, seen | {name}) for name in called - seen if name in spec_fns
            for c in (*spec_fns[name].requires, *spec_fns[name].ensures, spec_fns[name].body))

    return reaches


def affected(mutant: Mutant, facts: Iterable[Fact]) -> list[Fact]:
    """The facts that a change in this place can influence at all. The others still agree."""
    if mutant.part == "ensures":
        return [f for f in facts if f.kind in ("outcome", "case", "span")]
    if mutant.part == "requires" and any(isinstance(it, FnDecl) and it.name == mutant.owner for it in mutant.items):
        return [f for f in facts if f.kind in ("input", "limit", "span")]
    return list(facts)


def near_misses(items: list[Item]) -> list[Mutant]:
    return [*edit_mutants(items), *gap_mutants(items), *inner_gap_mutants(items), *exception_mutants(items), *amount_mutants(items), *edge_mutants(items)]


# ---------------------------------------------------------------------------
# The Explorer
# ---------------------------------------------------------------------------


@dataclass
class Coverage:
    """How each near miss was dealt with."""

    separated: dict[str, int] = field(default_factory=dict)  # mutant id -> index of the question that tells it apart
    equivalent: list[str] = field(default_factory=list)  # proved to mean the same
    undefined: list[str] = field(default_factory=list)  # has no meaning for some input, so nobody can have meant it
    undecided: list[str] = field(default_factory=list)


class Explorer:
    """Finds questions for one contract. `items` are contract_items() of a typechecked program.

    `examples` are typical inputs by function name. They only make the questions easier to read.
    """

    def __init__(self, items: list[Item], query_ms: int = 3000, examples: Optional[dict[str, Env]] = None) -> None:
        self.items, self.query_ms = items, query_ms
        self.checker = typecheck_program(Program(list(items)))
        self.structs, self.enums = self.checker.structs, self.checker.enums
        self.kinds = Kinds(self.structs, self.enums)
        self.reg = Z3TypeRegistry.of(self.checker)
        self._recursions: dict[tuple[int, ...], tuple[Optional[bool], list[SpecFnDecl]]] = {}
        self._compared: set[tuple[int, ...]] = set()  # definitions that _recognize() has looked at; _recursions keeps the objects
        self.models = {fn.name: ContractModel(fn, self.checker, self.reg) for fn in self.checker.fns.values()}
        self.contract = Contract(items)
        self.questions: list[Question] = []
        self.facts: list[list[Fact]] = []  # what this contract answers to each question
        self.answered = 0  # so many questions at the start have been answered by a person and must stay as they are
        self.again: list[Question] = []  # will be asked once more, but the old answers do not count
        self._users: dict[str, list[str]] = {}
        self._pool: dict[str, list[Env]] = {}
        self._inputs_near: dict[str, list[tuple[Env, bool]]] = {}
        self._outcomes_near: dict[str, list[tuple[Env, frozenset[int]]]] = {}
        self._touched: dict[str, dict[str, frozenset[int]]] = {}
        self._apart: dict[tuple[str, str], bool] = {}
        self._ruled_out: dict[int, tuple[Fact, list[tuple[Env, Env, frozenset[int]]]]] = {}  # with the fact, so its id stays taken
        self._answers: dict[str, Optional[tuple[Question, Answer]]] = {}
        self._storable: dict[str, Optional[int]] = {}
        self._bounds: dict[tuple[int, str], tuple[z3.ExprRef, list[z3.BoolRef]]] = {}
        self.influence, self.edges, self.scales = Influence(self), Edges(self), Scales(self)
        self.must: set[int] = set()  # questions that look for errors of another kind than the near misses
        self.examples = {name: self._example(model, (examples or {}).get(name)) for name, model in self.models.items()}

    # ------------------------------------------------------------------
    # Solver questions
    # ------------------------------------------------------------------

    def _find(self, variables: Typed, *claims: z3.BoolRef) -> Any:
        if self._impossible(variables, *claims):
            return z3.unsat
        return find(self.reg, variables, list(claims), Budget(self.query_ms))

    def _impossible(self, variables: Typed, *claims: z3.BoolRef) -> bool:
        """A quick proof that no values satisfy the claims. False means nothing."""
        return self._grounded(variables, claims) or self._attempts(variables, claims, [(0, 200), (1, 200), (2, 200)]) == z3.unsat

    def _never(self, variables: Typed, *claims: z3.BoolRef) -> Optional[bool]:
        """Can no values satisfy the claims? None if the solver cannot tell."""
        if self._grounded(variables, claims):
            return True
        rounds = [(i, ms) for ms in (300, self.query_ms // 2, 2 * self.query_ms) for i in range(len(_STRATEGIES))]
        answer = self._attempts(variables, claims, [*rounds[:1], (FEW_ITEMS, 300), *rounds[1:]])
        return True if answer == z3.unsat else False if answer == z3.sat else None

    def bounds(self, variables: Typed) -> list[z3.BoolRef]:
        """What the types say about the values."""
        found = []
        for v, t in variables:
            key = (v.get_id(), type_to_str(t))
            if key not in self._bounds:
                self._bounds[key] = v, self.reg.type_bounds(v, t)  # `v` is kept, so its id stays taken
            found += self._bounds[key][1]
        return found

    def _grounded(self, variables: Typed, claims: Iterable[z3.BoolRef]) -> bool:
        """The claims are already impossible for a few obvious values of what they say about all k. False means nothing."""
        simpler = ground(self.bounds(variables) + list(claims))
        return simpler is not None and self._attempts([], simpler, [(0, 300)]) == z3.unsat

    def _attempts(self, variables: Typed, claims: Iterable[z3.BoolRef], rounds: Iterable[tuple[int, int]]) -> z3.CheckSatResult:
        """Try several strategies in turn. A proof that one of them misses for seconds often takes another no time."""
        formulas = self.bounds(variables) + list(claims)
        for i, timeout_ms in rounds:
            if i == FEW_ITEMS:
                if any(has_items(self.reg, t) for _, t in variables) and fits_in_small(self.reg, variables, list(claims), timeout_ms):
                    return z3.sat
                continue
            simple, options = _STRATEGIES[i]
            solver = z3.SimpleSolver() if simple else z3.Solver()
            limit_work(solver, timeout_ms)
            for name, value in options.items():
                solver.set(name, value)
            solver.add(*formulas)
            if (answer := solver.check()) != z3.unknown:
                return answer
        return z3.unknown

    def _template(self, t: TypeNode, guide: Any, leaves: list[tuple[z3.ExprRef, TypeNode, Any]], apart: list[z3.BoolRef],
                  alike: bool = False) -> tuple[z3.ExprRef, Any]:
        """A term with the sizes of `guide` and a fresh variable for every scalar, plus the same as plain values. `apart` gets
        the claims that the keys of a map are different. `alike`: the items of a long array are all the same."""
        if isinstance(t, ArrayType):
            info = self.reg.array_sort_info(t)
            data, plain = z3.K(z3.IntSort(), self.reg.default_value(t.elem)), []
            one = self._template(t.elem, guide[0], leaves, apart, alike) if alike and len(guide) > _MANY else None
            for i, item in enumerate(guide):
                term, inner = one or self._template(t.elem, item, leaves, apart, alike)
                data = z3.Store(data, i, term)
                plain.append(inner)
            return info.ctor(data, z3.IntVal(len(guide))), plain
        if isinstance(t, MapType):
            minfo, made, pairs, keys = self.reg.map_sort_info(t), self.reg.default_value(t), [], []
            for key_guide, item in guide.pairs if isinstance(guide, _Entries) else guide.items():
                key, plain_key = self._template(t.key, key_guide, leaves, apart)
                term, inner = self._template(t.val, item, leaves, apart, alike)
                made = minfo.put(made, key, term)
                pairs.append((plain_key, inner))
                keys.append(key)
            apart += [z3.Distinct(*keys)] if len(keys) > 1 else []
            return made, _Entries(pairs)
        if isinstance(t, StructType) and t.name not in self.enums:
            info = self.reg.struct_sort_info(t.name)
            if not info.decl.fields:
                return self.reg.default_value(t), {}
            parts = {f.name: self._template(f.type_ann, guide[f.name], leaves, apart, alike) for f in info.decl.fields}
            return info.ctor(*[term for term, _ in parts.values()]), {name: plain for name, (_, plain) in parts.items()}
        term = self.reg.fresh_const(self.reg.fresh_name("near"), t)
        leaves.append((term, t, guide))
        return term, (term, t)

    def near(self, variables: Typed, claims: list[z3.BoolRef], guide: list[Any]) -> Any:
        """Like find(), but as close to `guide` as the claims allow. Every scalar of `guide` may be a tuple of wishes."""
        found = self._find(variables, *claims)
        if not isinstance(found, list) or not variables:
            return found
        merged = [_merge(f, g, t, self.kinds) for f, g, (_, t) in zip(found, guide, variables)]
        for wish, alike in ((guide, False), *([(merged, True)] if any(map(_is_long, merged)) else []), (merged, False)):
            leaves: list[tuple[z3.ExprRef, TypeNode, Any]] = []
            apart: list[z3.BoolRef] = []
            shape = [self._template(t, w, leaves, apart, alike) for (_, t), w in zip(variables, wish)]
            solver = z3.Solver()
            limit_work(solver, 300)
            solver.add(*[b for term, t, _ in leaves for b in self.reg.type_bounds(term, t)], *apart)
            solver.add(*[z3.simplify(z3.substitute(c, *[(v, term) for (v, _), (term, _) in zip(variables, shape)])) for c in claims])
            if solver.check() != z3.sat:
                continue
            model = solver.model()
            for term, t, wishes in leaves:
                model = self._wish(solver, model, term, t, wishes if isinstance(wishes, tuple) else (wishes,))
            try:
                values = [self._read(model, plain) for _, plain in shape]
                constants = [(v, to_z3(self.reg, value, t, "value")) for value, (v, t) in zip(values, variables)]
            except ValueMismatch:
                continue
            exact = z3.Solver()
            limit_work(exact, self.query_ms)
            exact.add(*[z3.simplify(z3.substitute(c, *constants)) for c in claims])
            if exact.check() == z3.sat:
                return values
        return found

    @staticmethod
    def _wish(solver: z3.Solver, model: z3.ModelRef, term: z3.ExprRef, t: TypeNode, wishes: tuple[Any, ...]) -> z3.ModelRef:
        """Fix `term` to the first wish that is still possible, or at least close to one."""
        def holds(claim: z3.BoolRef) -> bool:
            return z3.is_true(model.eval(claim, model_completion=True))

        claims = [equals(term, w) for w in wishes]
        if is_int_type(t):
            claims += [z3.And(w - d <= term, term <= w + d) for w in wishes[:1] for d in (1, 10)]
            claims += [z3.And(-limit <= term, term <= limit) for limit in (10, 1000, 1_000_000)]
        for claim in claims:
            if holds(claim):
                solver.add(claim)
                return model
            solver.push()
            solver.add(claim)
            if solver.check() == z3.sat:
                return solver.model()
            solver.pop()
        return model

    def _read(self, model: z3.ModelRef, plain: Any) -> Any:
        if isinstance(plain, list):
            return [self._read(model, item) for item in plain]
        if isinstance(plain, dict):
            return {name: self._read(model, item) for name, item in plain.items()}
        if isinstance(plain, _Entries):
            return dict(sorted(((self._read(model, k), self._read(model, v)) for k, v in plain.pairs), key=lambda entry: entry[0]))
        term, t = plain
        return from_model(self.reg, model, term, t)

    def constants(self, model: ContractModel, inputs: Env) -> Outcome:
        return {name: to_z3(self.reg, value, model.param_types[name], name) for name, value in inputs.items()}

    # ------------------------------------------------------------------
    # Inputs
    # ------------------------------------------------------------------

    def _wishes(self, t: TypeNode, number: Iterator[int], choose: Any) -> Any:
        """A guide for near(): `choose(type, k)` lists the wishes for the k-th scalar."""
        if isinstance(t, ArrayType):
            return [self._wishes(t.elem, number, choose) for _ in range(3)]
        if isinstance(t, MapType):  # small keys, which are easy to tell from amounts
            keys = [False, True] if is_bool_type(t.key) else variants(t.key, self.enums) or [1, 2, 3, 4, 5, 6]
            return _Entries([((*keys[i:], *keys[:i]), self._wishes(t.val, number, choose)) for i in range(min(2, len(keys)))])
        if isinstance(t, StructType):
            if named := variants(t, self.enums):
                k = next(number) % len(named)
                return (*named[k:], *named[:k])
            return {f.name: self._wishes(f.type_ann, number, choose) for f in self.structs[t.name].fields}
        return (False, True) if is_bool_type(t) else choose(t, next(number))

    def _inputs(self, model: ContractModel, choose: Any, *claims: z3.BoolRef) -> Optional[Env]:
        number = iter(range(10_000))
        guide = [self._wishes(t, number, choose) for t in model.param_types.values()]
        found = self.near(model.typed(model.inputs), [model.requires, *claims], guide)
        return dict(zip(model.inputs, found)) if isinstance(found, list) else None

    def _example(self, model: ContractModel, hint: Optional[Env]) -> Optional[Env]:
        """A typical acceptable input with different round numbers, so that mixed-up fields become visible."""
        if hint is not None:
            hint = {n: with_typed_keys(v, model.param_types[n], self.structs) if n in model.param_types else v for n, v in hint.items()}
            if self._accepts(model.fn.name, hint):
                return copy.deepcopy(hint)
        return self._inputs(model, lambda t, k: (*_NICE[k % 7:], *_NICE[:k % 7], *_SMALL[k % 4:], *_SMALL[:k % 4]))

    def _accepts(self, function: str, inputs: Env) -> Optional[bool]:
        try:
            return self.contract.interp.accepts_input(self.contract.interp.fns[function], inputs)
        except Undefined:
            return False
        except Undecided:
            return None

    def _corners(self, model: ContractModel) -> Iterator[Env]:
        """Acceptable inputs in which as many numbers as possible are extreme."""
        def high(t: TypeNode, _: int) -> tuple[int, ...]:
            return (type_range(t)[1] or 10**9, *_NICE)

        def low(t: TypeNode, _: int) -> tuple[int, ...]:
            bottom = type_range(t)[0]
            return (-10**9 if bottom is None else bottom, -1, 0, 1)

        for choose in (high, low, lambda t, k: (0, 1, 2), lambda t, k: (1, 0, 2)):
            if (inputs := self._inputs(model, choose)) is not None:
                yield inputs

    # ------------------------------------------------------------------
    # Limits
    # ------------------------------------------------------------------

    def interval(self, function: str, inputs: Env, path: Path) -> Optional[tuple[Optional[int], Optional[int]]]:
        """(low, high) if the acceptable values at `path` are exactly those in between; proved by Z3, otherwise None."""
        model, leaf = self.models[function], Leaf(path[0], path[1:], PrimitiveType("int", None))  # type: ignore[arg-type]
        t = next(t for p, t in self._leaves(model) if p == path)
        bottom, top = type_range(t)
        start = get(inputs, path)
        if not self._accepts(function, inputs):
            return None

        def last_accepted(direction: int, end: Optional[int]) -> Optional[int]:
            """Double the distance until a value is refused, then halve the gap."""
            limit = abs(end - start) if end is not None else _FAR
            good, step = 0, 1
            while good < limit and self._accepts(function, put(inputs, path, start + direction * min(step, limit))):
                good, step = min(step, limit), step * 2
            if good >= limit:
                return None
            bad = min(step, limit)
            while bad - good > 1:
                middle = (good + bad) // 2
                if self._accepts(function, put(inputs, path, start + direction * middle)):
                    good = middle
                else:
                    bad = middle
            return start + direction * good

        low, high = last_accepted(-1, bottom), last_accepted(1, top)
        x = z3.Int(self.reg.fresh_name("open"))
        env = model.replace(self.constants(model, inputs), leaf, x)
        inside = z3.And(*([x >= low] if low is not None else []), *([x <= high] if high is not None else []))
        solver = z3.Solver()
        limit_work(solver, self.query_ms)
        solver.add(*self.reg.type_bounds(x, t), z3.Xor(z3.simplify(z3.And(*[model.clause(r, env, env) for r in model.fn.requires])), inside))
        return (low, high) if solver.check() == z3.unsat else None

    def _leaves(self, model: ContractModel) -> list[tuple[Path, TypeNode]]:
        return [leaf for name, t in model.param_types.items() for leaf in scalar_paths(name, t, self.structs)]

    def reach(self, function: str, path: Path) -> Optional[list[Any]]:
        """All values that occur at `path` in acceptable inputs, or None if they are many. Raises Undecided."""
        model = self.models[function]
        x = model.get(model.inputs, Leaf(path[0], path[1:], PrimitiveType("int", None)))  # type: ignore[arg-type]
        inputs = model.typed(model.inputs)
        if named := variants(dict(self._leaves(model))[path], self.enums):
            missing = {v: self._never(inputs, model.requires, equals(x, v)) for v in named}
            if None in missing.values():
                raise Undecided(f"Z3 cannot tell which values of {'.'.join(path)} occur in {function}")
            return [v for v in named if not missing[v]]
        if any(not -1 <= get(known, path) <= MAX_CODES and self._accepts(function, known) for known in self._known_inputs(function)):
            return None
        few = self._never(inputs, model.requires, z3.Or(x < -1, x > MAX_CODES))
        if few is False or few is None and any(self._never(inputs, model.requires, x == v) is False for v in (13, 100, 10**6)):
            return None
        values = []
        for v in range(-1, MAX_CODES + 1):
            absent = self._never(inputs, model.requires, x == v)
            if few is None or absent is None:
                raise Undecided(f"Z3 cannot tell which values of {'.'.join(path)} occur in {function}")
            if not absent:
                values.append(v)
        return values

    def codes(self, function: str) -> dict[Path, list[Any]]:
        """The inputs of a fn that can only take a few values, such as the state of an order. Raises Undecided."""
        found = {path: self.reach(function, path) for path, t in self._leaves(self.models[function])
                 if is_int_type(t) or variants(t, self.enums)}
        return {path: values for path, values in found.items() if values}

    def _limits(self, model: ContractModel, example: Env) -> Iterator[tuple[Limit, Answer]]:
        """One question for each number that can vary while everything else stays as it is."""
        for path, t in self._leaves(model):
            if isinstance(t, ArrayType):
                yield from self._limits_of_length(model, example, (*path, "#"))
            if not is_int_type(t):
                continue
            inputs: Optional[Env] = example
            limits = self.interval(model.fn.name, example, path)
            if limits is not None and limits[0] is not None and limits[0] == limits[1]:
                leaf, second = Leaf(path[0], path[1:], t), z3.Int(self.reg.fresh_name("second"))
                other = model.replace(model.inputs, leaf, second)
                found = self.near([*model.typed(model.inputs), (second, t)], [
                    model.requires, z3.And(*[model.clause(r, other, other) for r in model.fn.requires]),
                    second > model.get(model.inputs, leaf) + 1], [*example.values(), 10])
                inputs = dict(zip(model.inputs, found)) if isinstance(found, list) else None
                limits = self.interval(model.fn.name, inputs, path) if inputs is not None else None
            if inputs is not None and limits is not None:
                yield Limit(model.fn.name, inputs, path), Answer(True, low=limits[0], high=limits[1])

    def _limits_of_length(self, model: ContractModel, example: Env, path: Path) -> Iterator[tuple[Limit, Answer]]:
        """How many items there may be, if that is more than anybody can be shown. For less, _resized() shows them."""
        if max(self._named(), default=0) <= MAX_ITEMS or path[:-1] not in self.influence.mentions(model.fn.name).requires:
            return
        for items in ([item] * len(get(example, path[:-1])) for item in get(example, path[:-1])[:3]):  # equal ones say nothing about the end
            if self._accepts(model.fn.name, alike := put(example, path[:-1], items)):
                example = alike
                break
        try:
            limits = self.edges.line(model.fn.name, example, path, valid=True)
        except Undecided:
            return
        if limits is not None and limits.allowed and not limits.other and max(limits.low or 0, limits.high or 0) > MAX_ITEMS:
            yield Limit(model.fn.name, example, path), limits

    def _named(self) -> set[int]:
        """The numbers that say what is acceptable."""
        clauses = [c for item in self.items for c in ([item.body] if isinstance(item, SpecFnDecl) else item.requires if isinstance(item, FnDecl) else [])]
        return {node.value for c in clauses for _, node, _, _ in walk(c) if isinstance(node, IntLit)}

    # ------------------------------------------------------------------
    # Outcomes
    # ------------------------------------------------------------------

    def _guess(self, t: TypeNode, inputs: Env, model: ContractModel) -> Any:
        """A first idea of an outcome: something of the same type that went in, or zeros."""
        for name, u in model.param_types.items():
            if types_equal(t, u) and not isinstance(t, PrimitiveType):
                return inputs[name]
        if isinstance(t, StructType) and t.name in self.structs:
            return {f.name: self._guess(f.type_ann, inputs, model) for f in self.structs[t.name].fields}
        return blank(t, self.structs, self.enums)

    def right_outcome(self, model: ContractModel, inputs: Env) -> Optional[Env]:
        """An outcome this contract permits. What the contract leaves open stays as it was."""
        guide = {name: inputs[name] if name != "result" else self._guess(t, inputs, model) for name, t in model.output_types.items()}
        known = numbers(inputs)
        for values in [guide, *variations(guide, {*range(-1, 6), *known}, model.output_types, self.kinds)] if guide else []:
            if self._permits(model.fn.name, inputs, values):
                return shaped(values)
        return self._outcome(model, inputs, [model], guide)

    def _possible(self, function: str, outcome: Env) -> bool:
        types = self.models[function].output_types
        return outcome.keys() == types.keys() and all(conforms(outcome[n], t, self.structs, self.enums) for n, t in types.items())

    def _permits(self, function: str, inputs: Env, outcome: Env) -> Optional[bool]:
        """Whether this contract permits a complete outcome for acceptable inputs; None if it is not a possible value."""
        if not self._possible(function, outcome):
            return None
        try:
            return self.contract.interp.accepts_outcome(self.contract.interp.fns[function], inputs, outcome)
        except (Undecided, Undefined):
            return None

    def _outcome(self, model: ContractModel, inputs: Env, permit: list[ContractModel], guide: Env,
                 forbid: Iterable[ContractModel] = (), avoid: Iterable[Env] = ()) -> Optional[Env]:
        """An outcome that all of `permit` allow and all of `forbid` refuse, close to `guide`."""
        if not model.output_types:
            return None
        try:
            old, post = self.constants(model, inputs), model.after
            claims = [m.ensures(post, old) for m in permit] + [z3.Not(m.ensures(post, old)) for m in forbid]
            for other in avoid:
                values = flat(other)
                claims.append(z3.Or(*[differ(self.reg, term, to_z3(self.reg, values[n], model.output_types[n], n), model.output_types[n])
                                      for n, term in post.items()]))
            found = self.near(model.typed(post), claims, [guide[name] for name in post])
        except (ValueMismatch, z3.Z3Exception):
            return None
        return shaped(dict(zip(post, found))) if isinstance(found, list) else None

    # ------------------------------------------------------------------
    # One near miss
    # ------------------------------------------------------------------

    def _twin(self, model: ContractModel, items: Iterable[Item]) -> ContractModel:
        """The near miss over the same symbolic inputs."""
        items = list(items)
        fn = next(it for it in items if isinstance(it, FnDecl) and it.name == model.fn.name)
        spec_fns = {it.name: it for it in items if isinstance(it, SpecFnDecl)}
        self._recognize(spec_fns)
        return ContractModel(fn, SimpleNamespace(spec_fns=spec_fns), self.reg, beside=model)  # type: ignore[arg-type]

    def add(self, question: Question, answer: Answer) -> int:
        self.questions.append(question)
        self.facts.append(facts_of(question, answer))
        return len(self.questions) - 1

    def users(self, owner: str) -> list[str]:
        if owner not in self._users:
            self._users[owner] = users_of(self.items, owner)
        return self._users[owner]

    def separate(self, mutant: Mutant, extend: bool = True) -> int | str:
        """The index of a question that tells `mutant` apart, or why there is none.

        With `extend` a question is added when the known ones are not enough. Without it the answer is
        "undecided" for every near miss that is neither told apart nor proved harmless.
        """
        other, users = Contract(mutant.items), self.users(mutant.owner)
        relevant = [i for i, q in enumerate(self.questions) if q.function in users]
        for i in relevant:
            if self.tells_apart(i, mutant, other):
                return i
        if extend and not self.answered and (i := self._nearby(relevant, users, mutant, other)) is not None:
            return i
        twins = {name: self._twin(self.models[name], mutant.items) for name in users}
        twins = {name: twin for name, twin in twins.items() if not self._same_meaning(self.models[name], twin)}
        if not twins:
            return "equivalent"
        if self._undefined(twins):
            return "undefined"
        for i in relevant:
            if (twin := twins.get(self.questions[i].function)) is not None and (self._looser(i, twin, mutant.part) or self._opposite(i, twin, other)):
                return i
        if not extend:
            harmless = all(self._never(variables, *claims) for name, twin in twins.items() for variables, claims in self._differences(self.models[name], twin))
            return "equivalent" if harmless else "undecided"
        if self.answered and (i := self._nearby(relevant, users, mutant, other)) is not None:
            return i  # only after every use of the answers that exist
        certain = True
        for name, twin in twins.items():
            model = self.models[name]
            if mutant.part != "requires" and (i := self._widen(relevant, model, twin, other)) is not None:
                return i
            found = self._new(model, twin, mutant, other)
            if not isinstance(found, int):
                certain = certain and found == z3.unsat
                found = None if found == z3.unsat else self._small(model, mutant, other)
            if found is not None:
                return found
        return "equivalent" if certain else "undecided"

    def tells_apart(self, i: int, mutant: Mutant, other: Contract) -> bool:
        """Do the facts of question `i` contradict the near miss? Quick and certain if True."""
        facts = self.facts[i]
        if facts[-1].kind == "span" and self._same_inputs(mutant, facts[-1].function):
            return self._span_tells(facts[-1], mutant, other)
        if other.contradicts(affected(mutant, facts)):
            return True
        if facts[-1].kind != "case" or mutant.part == "requires":
            return False
        # The person said that no other outcome is right. The near miss can only permit one that fails nothing
        # but clauses it has changed.
        touched, function, inputs = self._touched_clauses(mutant, facts[-1].function), facts[-1].function, facts[-1].inputs
        return any(other.agrees(Fact("outcome", function, inputs, not broken, shaped(values))) is False
                   for values, broken in self._near_outcomes(facts[-1]) if broken <= touched)

    def _same_inputs(self, mutant: Mutant, function: str) -> bool:
        """The near miss accepts exactly the same inputs, because no requires clause has anything to do with the change."""
        if mutant.part == "ensures":
            return True
        if any(isinstance(it, SpecFnDecl) and it.name == mutant.owner for it in self.items):
            if (mutant.owner, function) not in self._apart:
                reaches = _reaching(self.items, mutant.owner)
                self._apart[mutant.owner, function] = not any(map(reaches, self.models[function].fn.requires))
            return self._apart[mutant.owner, function]
        return False

    def _span_tells(self, fact: Fact, mutant: Mutant, other: Contract) -> bool:
        """Like Contract.agrees() for a range, for a near miss that accepts the same inputs. An outcome that a clause refuses
        which is the same in both contracts does not have to be looked at. False means nothing."""
        if id(fact) not in self._ruled_out:
            self._ruled_out[id(fact)] = fact, self._outcomes_ruled_out(fact)
        touched, fn = self._touched_clauses(mutant, fact.function), other.interp.fns[fact.function]
        try:
            return any(other.interp.accepts_outcome(fn, inputs, outcome) for inputs, outcome, broken in self._ruled_out[id(fact)][1] if broken <= touched)
        except Undefined:
            return True
        except Undecided:
            return False

    def _outcomes_ruled_out(self, fact: Fact) -> list[tuple[Env, Env, frozenset[int]]]:
        """Acceptable inputs and an outcome that is wrong according to the fact, with the ensures clauses that refuse it."""
        interp, fn, found = self.contract.interp, self.models[fact.function].fn, []
        for inputs, _, outcomes in self.contract.probes(fn, fact):
            for outcome in outcomes if self._accepts(fact.function, inputs) else ():
                try:
                    broken = frozenset(i for i, clause in enumerate(fn.ensures) if not interp.value(clause, {**inputs, **outcome}, inputs))
                except (Undefined, Undecided):
                    broken = frozenset()  # it has to be looked at every time
                found.append((inputs, outcome, broken))
        return found

    def _touched_clauses(self, mutant: Mutant, function: str) -> frozenset[int]:
        if mutant.part == "ensures" and mutant.owner == function:
            return frozenset() if mutant.position is None or mutant.position < 0 else frozenset({mutant.position})
        if function not in self._touched.setdefault(mutant.owner, {}):
            reaches = _reaching(self.items, mutant.owner)
            self._touched[mutant.owner][function] = frozenset(
                i for i, clause in enumerate(self.models[function].fn.ensures) if reaches(clause))
        return self._touched[mutant.owner][function]

    def _near_outcomes(self, fact: Fact) -> list[tuple[Env, frozenset[int]]]:
        """Variations of the right outcome and the ensures clauses each one breaks (none: it is right as well).

        Those that take too long to judge are left out: "too long" is not "wrong"."""
        assert fact.outcome is not None
        key = json.dumps([fact.function, fact.inputs, fact.outcome], sort_keys=True)
        if key not in self._outcomes_near:
            right, interp, fn = flat(fact.outcome), self.contract.interp, self.models[fact.function].fn
            found = self._outcomes_near[key] = []
            for values in variations(right, numbers(fact.inputs) | numbers(right), self.models[fact.function].output_types, self.kinds):
                if not self._possible(fact.function, values):
                    continue
                broken = set()
                try:
                    for i, clause in enumerate(fn.ensures):
                        try:
                            if not interp.value(clause, {**fact.inputs, **values}, fact.inputs):
                                broken.add(i)
                        except Undefined:
                            broken.add(i)
                except Undecided:
                    continue
                found.append((values, frozenset(broken)))
        return self._outcomes_near[key]

    def _spans_tell(self, mutant: Mutant, among: Iterable[int]) -> bool:
        """What people say about ranges is hard to compare without the solver, so this is only tried for few near misses."""
        users = self.users(mutant.owner)
        return any(self.facts[i][-1].kind == "span" and self.questions[i].function in users
                   and self._looser(i, self._twin(self.models[self.questions[i].function], mutant.items)) for i in among)

    def _looser(self, i: int, twin: ContractModel, part: str = "") -> bool:
        """Ask Z3 for another outcome that the near miss permits although the person said there is only one."""
        fact = self.facts[i][-1]
        if fact.kind == "span" or fact.kind == "limit" and fact.path[-1] == "#":
            return self.edges.agrees(fact, twin) is False
        if fact.kind != "case" or part == "requires":
            return False
        assert fact.outcome is not None
        model, right = self.models[fact.function], flat(fact.outcome)
        old, post = self.constants(model, fact.inputs), model.after
        found = self._find(model.typed(post), twin.ensures(post, old), self._unlike(model, post, right, fact.open))
        return isinstance(found, list)

    def _opposite(self, i: int, twin: ContractModel, other: Contract) -> bool:
        """Does the near miss say the opposite, provably, where trying values does not help?"""
        return any(other.agrees(f) is None and self._refuted(f, twin) for f in self.facts[i] if f.kind in ("input", "outcome", "case"))

    def _unlike(self, model: ContractModel, post: Outcome, right: Env, open_: frozenset[Path] = frozenset()) -> z3.BoolRef:
        """`post` differs from `right` in a part that is not open."""
        parts = []
        for path, t in self._output_leaves(model):
            if path not in open_:
                term, u = post[path[0]], model.output_types[path[0]]
                for name in path[1:]:
                    info = self.reg.struct_sort_info(u.name)  # type: ignore[attr-defined]
                    term, u = info.accessors[name](term), next(f.type_ann for f in info.decl.fields if f.name == name)
                parts.append(differ(self.reg, term, to_z3(self.reg, get(right, path), t, ".".join(path)), t))
        return z3.Or(*parts)

    def _output_leaves(self, model: ContractModel) -> list[tuple[Path, TypeNode]]:
        return [leaf for name, t in model.output_types.items() for leaf in scalar_paths(name, t, self.structs)]

    # ------------------------------------------------------------------
    # Turning inputs into a question
    # ------------------------------------------------------------------

    def ask(self, function: str, inputs: Env) -> Optional[tuple[Question, Answer]]:
        """The question about these inputs and what this contract answers, or None if that cannot be determined."""
        key = json.dumps([function, inputs], sort_keys=True)
        if key not in self._answers:
            self._answers[key] = self._ask(function, inputs)
        return self._answers[key]

    def _ask(self, function: str, inputs: Env) -> Optional[tuple[Question, Answer]]:
        accepted, model = self._accepts(function, inputs), self.models[function]
        if accepted is None:
            return None
        if not accepted:
            return Case(function, inputs), Answer(False)
        if not model.output_types:
            return Case(function, inputs), Answer(True)
        right = self.right_outcome(model, inputs)
        old, post = self.constants(model, inputs), model.after
        if right is None:
            # A contract that accepts these inputs but permits no outcome is wrong. Whoever says what should come out proves it.
            return (Case(function, inputs), Answer(True)) if self._impossible(model.typed(post), model.ensures(post, old)) else None
        values = flat(right)
        if self._impossible(model.typed(post), model.ensures(post, old), self._unlike(model, post, values)):
            return Case(function, inputs), Answer(True, right)
        # Which parts are fixed, and which can be anything without affecting the rest?
        open_: set[Path] = set()
        for path, t in self._output_leaves(model):
            if self._impossible(model.typed(post), model.ensures(post, old), self._unlike(model, post, values, frozenset(
                    p for p, _ in self._output_leaves(model) if p != path))):
                continue
            if not self._free(model, values, [path], old):
                open_.clear()
                break
            open_.add(path)
        if open_ and self._free(model, values, open_, old) is True:
            return Case(function, inputs), Answer(True, right, frozenset(open_))
        second = self._outcome(model, inputs, [model], values, avoid=[right])
        options = [right] if second is None else [right, second]
        return Choice(function, inputs, options), Answer(True, right=frozenset(range(len(options))))

    def _replace(self, terms: Outcome, types: dict[str, TypeNode], path: Path, new: z3.ExprRef) -> Outcome:
        def rebuild(term: z3.ExprRef, t: TypeNode, rest: Path) -> z3.ExprRef:
            if not rest:
                return new
            info = self.reg.struct_sort_info(t.name)  # type: ignore[attr-defined]
            return info.ctor(*[rebuild(info.accessors[f.name](term), f.type_ann, rest[1:]) if f.name == rest[0]
                               else info.accessors[f.name](term) for f in info.decl.fields])
        return {**terms, path[0]: rebuild(terms[path[0]], types[path[0]], path[1:])}

    def _keep(self, function: str, inputs: Env, mutant: Mutant, other: Contract, twin: Optional[ContractModel] = None) -> Optional[int]:
        """Add the question about these inputs, provided that it tells the near miss apart."""
        asked = self.ask(function, inputs)
        if asked is None:
            return None
        question, answer = asked
        if answer.allowed and answer.outcome is None and isinstance(question, Case) and self.models[function].output_types:
            # The contract accepts this but permits no outcome. Whatever people say comes out, they contradict it.
            return self.add(question, answer)
        if isinstance(question, Choice) and twin is not None:
            question, answer = self._with_options(question, answer, twin)
        self.questions.append(question)
        self.facts.append(facts_of(question, answer))
        i = len(self.questions) - 1
        if self.tells_apart(i, mutant, other) or (twin is not None and (self._looser(i, twin) or self._opposite(i, twin, other))):
            return i
        self.questions.pop()
        self.facts.pop()
        return None

    def _with_options(self, choice: Choice, answer: Answer, twin: ContractModel) -> tuple[Choice, Answer]:
        """Add outcomes about which the contract and the near miss disagree."""
        model, options, right = self.models[choice.function], list(choice.options), set(answer.right)
        for permit, forbid in ((model, twin), (twin, model)):
            option = self._outcome(model, choice.inputs, [permit], flat(options[0]), [forbid])
            if option is not None and not any(same(option, o) for o in options):
                if permit is model:
                    right.add(len(options))
                options.append(option)
        return Choice(choice.function, choice.inputs, options), Answer(True, right=frozenset(right))

    def _nearby(self, relevant: list[int], users: list[str], mutant: Mutant, other: Contract) -> Optional[int]:
        """Look at small changes of known situations. They need no solver and make natural questions."""
        if mutant.part != "requires":
            for i in (i for i in relevant if i >= self.answered):
                choice = self.questions[i]
                if isinstance(choice, Choice) and len(choice.options) < MAX_OPTIONS and other.agrees(self.facts[i][0]) is True:
                    for values, broken in self._near_outcomes(self.facts[i][1]):
                        fact = Fact("outcome", choice.function, choice.inputs, not broken, shaped(values))
                        if other.agrees(fact) is False:
                            self.questions[i] = Choice(choice.function, choice.inputs, [*choice.options, shaped(values)])
                            self.facts[i] = [*self.facts[i], fact]
                            return i
        if mutant.part != "ensures":
            for name in users:
                for inputs, says in self._near_inputs(name):
                    if other.agrees(Fact("input", name, inputs, says)) is False:
                        return self._keep(name, inputs, mutant, other)
            for name in users:  # "at most 100 items": such long arrays are easy to write down, and hard for the solver
                for inputs in self._resized(name):
                    says = self._accepts(name, inputs)
                    if says is not None and other.agrees(Fact("input", name, inputs, says)) is False:
                        return self._keep(name, inputs, mutant, other)
        return None

    def _resized(self, function: str) -> Iterator[Env]:
        """The typical example with one array as long as a number in the contract, or longer or shorter by one."""
        example, model = self.examples[function], self.models[function]
        sizes = sorted({n + d for n in self._named() for d in (-1, 0, 1) if 0 <= n + d <= MAX_ITEMS})
        for path, t in self._leaves(model) if example is not None else ():
            if isinstance(t, ArrayType):
                items = get(example, path) or [self._random(t.elem, random.Random(0))]
                yield from (put(example, path, [*items[:size], *items[-1:] * (size - len(items))]) for size in sizes)

    def _known_inputs(self, function: str) -> list[Env]:
        return [q.inputs for q in self.questions if q.function == function and q.inputs.keys() == self.models[function].param_types.keys()]

    def _near_inputs(self, function: str) -> list[tuple[Env, bool]]:
        if function not in self._inputs_near:
            model, seen = self.models[function], []
            for inputs in self._known_inputs(function):
                if not any(same(inputs, other) for other in seen):
                    seen.append(inputs)
            found = self._inputs_near[function] = []
            for base in seen:
                for inputs in variations(base, numbers(base), model.param_types, self.kinds):
                    if all(conforms(inputs[n], t, self.structs, self.enums) for n, t in model.param_types.items()):
                        accepted = self._accepts(function, inputs)
                        if accepted is not None:
                            found.append((inputs, accepted))
        return self._inputs_near[function]

    def _same_meaning(self, model: ContractModel, twin: ContractModel) -> bool:
        """One quick proof for the whole contract of one fn. False means nothing."""
        post = model.after
        return self._impossible(model.typed(model.inputs) + model.typed(post), z3.Or(
            z3.Xor(model.requires, twin.requires), z3.And(model.requires, z3.Xor(model.ensures(post), twin.ensures(post)))))

    @staticmethod
    def _differences(model: ContractModel, twin: ContractModel) -> list[tuple[Typed, list[z3.BoolRef]]]:
        """Claims that are all impossible exactly if both contracts mean the same for this fn."""
        inputs, post = model.typed(model.inputs), model.after
        both, mine, theirs = inputs + model.typed(post), model.ensures(post), twin.ensures(post)
        return [(inputs, [z3.Xor(model.requires, twin.requires)]),
                (both, [model.requires, twin.requires, mine, z3.Not(theirs)]),
                (both, [model.requires, twin.requires, theirs, z3.Not(mine)])]

    def _undefined(self, twins: dict[str, ContractModel]) -> Optional[bool]:
        """Is there an input for which a clause of the near miss has no meaning, although all earlier clauses hold? None if
        the solver cannot tell."""
        result: Optional[bool] = False
        for twin in twins.values():
            if (broken_recursion := self._never_ends(twin)) is not False:
                if broken_recursion:
                    return True
                result = None
            post = twin.after
            for clauses, env, variables, known in (
                    (twin.fn.requires, twin.inputs, twin.typed(twin.inputs), []),
                    (twin.fn.ensures, {**twin.inputs, **post}, twin.typed(twin.inputs) + twin.typed(post), [twin.requires])):
                broken: list[z3.BoolRef] = []
                for clause in clauses:
                    checks: list[z3.BoolRef] = []
                    value = twin.clause(clause, env, twin.inputs, checks)
                    if checks:
                        broken.append(z3.And(*known, z3.Not(z3.And(*checks))))
                    known = [*known, value]
                if broken:
                    found = self._find(variables, z3.Or(*broken))
                    if isinstance(found, list):
                        return True
                    result = result if found == z3.unsat else None
        return result

    def _never_ends(self, twin: ContractModel) -> Optional[bool]:
        """Is there a recursive spec fn in the near miss whose body has no value, or that calls itself without getting nearer to
        an end? Other spec fns are looked at where they are called."""
        answers = [self._broken_recursion(fn, twin.spec_fns) for fn in twin.spec_fns.values()]
        return True if True in answers else None if None in answers else False

    def _broken_recursion(self, fn: SpecFnDecl, spec_fns: dict[str, SpecFnDecl]) -> Optional[bool]:
        """False if it has a value wherever it may be called. The recursive spec fns of the contract itself are not the question."""
        if not calls_itself(fn):
            return False
        meaning, objects = self.reg.meaning_of(fn, spec_fns)
        key = (*meaning, *map(id, fn.requires))
        if key not in self._recursions:
            prover = Verifier(Program([]), timeout_ms=1000)
            prover.load(SimpleNamespace(structs=self.structs, enums=self.enums, spec_fns=spec_fns, fns={}), self.reg)  # type: ignore[arg-type]
            rules = [failure.rule for failure in prover.verify_spec_fn(fn).failures]
            self._recursions[key] = (None if rules and all(r.endswith("_unknown") for r in rules) else bool(rules)), objects
        return self._recursions[key][0]

    def _recognize(self, spec_fns: dict[str, SpecFnDecl]) -> None:
        """Z3 cannot see that two recursive definitions have the same values. If induction can, they get the same name."""
        ours = self.checker.spec_fns
        for name, fn in spec_fns.items():
            own = ours.get(name)
            if own is None or not calls_itself(own) or not calls_itself(fn) or len(own.requires) != len(fn.requires) or own.decreases is not fn.decreases:
                continue
            meaning, _ = self.reg.meaning_of(fn, spec_fns)
            if meaning == self.reg.meaning_of(own, ours)[0] or meaning in self._compared or any(a is not b for a, b in zip(own.requires, fn.requires)):
                continue
            self._compared.add(meaning)
            like = self.reg.recursion(own, ours)
            if like is not None and self._broken_recursion(own, ours) is False and same_by_induction(own, fn, ours, spec_fns, self.reg, 500):
                self.reg.adopt(fn, spec_fns, like)

    def _widen(self, relevant: list[int], model: ContractModel, twin: ContractModel, other: Contract) -> Optional[int]:
        """One more outcome in a situation that is already part of the review is easier to judge than a new situation."""
        for i in (i for i in relevant if i >= self.answered):
            choice = self.questions[i]
            if not isinstance(choice, Choice) or choice.function != model.fn.name or len(choice.options) >= MAX_OPTIONS \
                    or other.agrees(self.facts[i][0]) is not True:
                continue
            option = self._outcome(model, choice.inputs, [twin], flat(choice.options[0]), [model], choice.options)
            if option is not None:
                self.questions[i] = Choice(choice.function, choice.inputs, [*choice.options, option])
                self.facts[i] = [*self.facts[i], Fact("outcome", choice.function, choice.inputs, False, option)]
                return i
        return None

    def _new(self, model: ContractModel, twin: ContractModel, mutant: Mutant, other: Contract) -> int | z3.CheckSatResult:
        """A new question, or z3.unsat if both contracts provably mean the same for this fn, or z3.unknown."""
        inputs, example = model.typed(model.inputs), self.examples[model.fn.name]
        guide = list(example.values()) if example is not None else None

        def solve(claims: list[z3.BoolRef], variables: Typed, wishes: Optional[list[Any]]) -> Any:
            return self.near(variables, claims, wishes) if wishes is not None else self._find(variables, *claims)

        certain = True
        if not twin.requires.eq(model.requires):
            answer = solve([z3.Xor(model.requires, twin.requires)], inputs, guide) if inputs else z3.unknown
            if isinstance(answer, list):
                if (i := self._keep(model.fn.name, dict(zip(model.inputs, answer)), mutant, other, twin)) is not None:
                    return i
                answer = z3.unknown
            certain = answer == z3.unsat
        if model.output_types:
            post = model.after
            mine, theirs = model.ensures(post), twin.ensures(post)
            if not mine.eq(theirs):
                for claim in (z3.And(mine, z3.Not(theirs)), z3.And(theirs, z3.Not(mine))):
                    answer = self._find(inputs + model.typed(post), model.requires, twin.requires, claim)
                    if isinstance(answer, list):
                        found = dict(zip(model.inputs, answer))
                        for values in (self._closer(model, twin, found, post, claim), found):
                            if values is not None and (i := self._keep(model.fn.name, values, mutant, other, twin)) is not None:
                                return i
                        answer = z3.unknown
                    certain = certain and answer == z3.unsat
        return z3.unsat if certain else z3.unknown

    def _closer(self, model: ContractModel, twin: ContractModel, found: Env, post: Outcome, claim: z3.BoolRef) -> Optional[Env]:
        """Inputs like `found`, but as close as possible to the typical example."""
        example = self.examples[model.fn.name]
        if example is None:
            return None
        free = [self._guess(t, found, model) for t in model.output_types.values()]
        answer = self.near(model.typed(model.inputs) + model.typed(post), [model.requires, twin.requires, claim], [*example.values(), *free])
        return dict(zip(model.inputs, answer)) if isinstance(answer, list) else None

    # ------------------------------------------------------------------
    # Small values, for questions that are too hard for the solver
    # ------------------------------------------------------------------

    def _random(self, t: TypeNode, rng: random.Random) -> Any:
        if isinstance(t, ArrayType):
            return [self._random(t.elem, rng) for _ in range(rng.randint(0, 3))]
        if isinstance(t, MapType):
            return {self._random(t.key, rng): self._random(t.val, rng) for _ in range(rng.randint(0, 3))}
        if named := variants(t, self.enums):
            return rng.choice(named)
        if isinstance(t, StructType):
            return {f.name: self._random(f.type_ann, rng) for f in self.structs[t.name].fields}
        if is_bool_type(t):
            return rng.random() < 0.5
        return rng.choice((0, 1, 2, 3) if type_range(t)[0] == 0 else (0, 1, 2, 3, -1))

    def _small_inputs(self, model: ContractModel) -> list[Env]:
        """Acceptable inputs with small numbers: known ones, random ones, and small changes of both."""
        name = model.fn.name
        if name not in self._pool:
            rng, seen = random.Random(name), set()
            found = self._pool[name] = []

            def keep(inputs: Env) -> None:
                key = json.dumps(inputs, sort_keys=True)
                if key not in seen and len(found) < 400 and all(conforms(inputs[n], t, self.structs, self.enums) for n, t in model.param_types.items()):
                    seen.add(key)
                    if self._accepts(name, inputs):
                        found.append(inputs)

            for inputs in self._known_inputs(name):
                keep(inputs)
            for _ in range(5000):
                keep({n: self._random(t, rng) for n, t in model.param_types.items()})
            for inputs in found:  # grows while it is read
                if len(found) >= 400:
                    break
                for changed in variations(inputs, numbers(inputs), model.param_types, self.kinds):
                    keep(changed)
        return self._pool[name]

    def _small(self, model: ContractModel, mutant: Mutant, other: Contract) -> Optional[int]:
        """Try small inputs and outcomes one by one. Finding nothing proves nothing."""
        rng, name = random.Random(model.fn.name), model.fn.name
        for inputs in self._small_inputs(model):
            differs = other.agrees(Fact("input", name, inputs, True)) is False
            for _ in range(20 if model.output_types and not differs else 0):
                values = {n: self._random(t, rng) for n, t in model.output_types.items()}
                says = self._permits(name, inputs, values)
                differs = differs or says is not None and other.agrees(Fact("outcome", name, inputs, says, shaped(values))) is False
            if differs and (i := self._keep(name, inputs, mutant, other, self._twin(model, mutant.items))) is not None:
                return i
        return None

    # ------------------------------------------------------------------
    # The whole contract
    # ------------------------------------------------------------------

    def ambiguous(self, model: ContractModel) -> Optional[Env]:
        """Inputs for which the contract permits several outcomes."""
        if not model.output_types:
            return None
        a, b = model.outcome("a"), model.outcome("b")
        variables, example = model.typed(model.inputs) + model.typed(a) + model.typed(b), self.examples[model.fn.name]
        claims = [model.requires, model.ensures(a), model.ensures(b), z3.Or(*[differ(self.reg, a[n], b[n], t) for n, t in model.output_types.items()])]
        guess = [self._guess(t, example, model) for t in model.output_types.values()] if example is not None else []
        found = self.near(variables, claims, [*example.values(), *guess, *guess]) if example is not None else self._find(variables, *claims)
        return dict(zip(model.inputs, found)) if isinstance(found, list) else None

    def start(self) -> None:
        """Questions that are useful for every contract, before looking at any near miss."""
        for name, model in self.models.items():
            example = self.examples[name]
            for kind in (Matters, Changes, Compared):
                if (left := self.unasked(name, [*self.questions, *self.again], kind)) and (answer := self.reply(general := kind(name, left))) is not None:
                    self.must.add(self.add(general, answer))
            if example is not None:
                for limit, answer in self._limits(model, example):
                    self.add(limit, answer)
                for question, answer in self._reaches(name):
                    self.must.add(self.add(question, answer))
            try:
                for general in self.decisions(name, [*self.questions, *self.again]):
                    if (answer := self.reply(general)) is not None:
                        self.must.add(self.add(general, answer))
                for more in (self.edges, self.scales):
                    for question, answer in more.missing(name, [f for facts in self.facts for f in facts]):
                        self.must.add(self.add(question, answer))
            except Undecided:
                pass  # then the check cannot tell either, and says so
            for inputs in (example, *self._corners(model), self.ambiguous(model)):
                if inputs is not None and not any(
                        not isinstance(q, (Limit, *GENERAL)) and q.function == name and same(q.inputs, inputs) for q in self.questions):
                    asked = self.ask(name, inputs)
                    if asked is not None:
                        self.add(*asked)

    def unasked(self, function: str, questions: Iterable[Question], kind: type) -> list[Path]:
        """The inputs of a fn about which nobody was asked whether they matter, whether they can change, or whether they have to
        be compared. With one input there is nothing to compare, and it matters or the function is pointless."""
        model = self.models[function]
        leaves = [leaf for leaf in self._leaves(model) if kind is not Changes or leaf[0][0] in model.output_types]
        paths = aspects(leaves) if kind is Matters else [path for path, _ in leaves]
        known = {path for q in questions if isinstance(q, kind) and q.function == function for path in q.paths}
        return [path for path in paths if path not in known] if kind is Changes or len(paths) > 1 and (model.output_types or kind is Compared) else []

    def decisions(self, function: str, questions: Iterable[Question]) -> list[Decides]:
        """For each part of the outcome that is asked about alone: the inputs which make a difference elsewhere, but not here.
        That is where a forgotten rule hides, because "it matters" is right anyway. As many inputs that do change this
        part are mixed in, or the question would give the answer away. What somebody was asked before is left out."""
        paths, given, found = aspects(self._leaves(self.models[function])), list(questions), []
        for output in self.influence.outputs(function) if len(paths) > 1 else []:
            known = {path for q in given if isinstance(q, Decides) and q.function == function and q.output == output for path in q.paths}
            hidden = [path for path in paths if self.influence.agrees_about_answer(function, path, True, output) is not True and self.influence.agrees(function, path, RESULT) is not False]
            if left := [path for path in hidden if path not in known]:
                shown = {*left, *[path for path in paths if path not in known and self.influence.decides(function, path, output)][:len(left)]}
                found.append(Decides(function, [path for path in paths if path in shown], output))
        return found

    def reply(self, question: Question) -> Optional[Answer]:
        """What someone would answer who wants exactly this contract. None if the question cannot express it."""
        name = question.function
        if isinstance(question, Span):
            try:
                return self.edges.line(name, question.inputs, question.path, question.values, aim=question.aim)
            except Undecided:
                return None
        if isinstance(question, Matters):
            said = {path: self.influence.expected(name, path) for path in question.paths}
            return Answer(True, matters=frozenset(p for p in said if said[p] == RESULT), limited=frozenset(p for p in said if said[p] == VALID))
        if isinstance(question, Changes):
            moves = {path: self.influence.changes_data(name, path) for path in question.paths}
            return None if None in moves.values() else Answer(True, changes=frozenset(p for p in moves if moves[p]))
        if isinstance(question, Decides):
            told = {path: self.influence.decides(name, path, question.output) for path in question.paths} if self.influence.one_answer(name, question.output) else {(): None}
            return None if None in told.values() else Answer(True, decides=frozenset(p for p in told if told[p]))
        if isinstance(question, Compared):
            found = {path: self.influence.compared(name, path) for path in question.paths}
            return None if None in found.values() else Answer(True, compared=frozenset(p for p in found if found[p]))
        if isinstance(question, Reach):
            return Answer(True, values=frozenset(self.reach(name, question.path) or ()) & frozenset(question.values))
        if isinstance(question, Limit) and question.path[-1] == "#":
            try:
                return self.edges.line(name, question.inputs, question.path, valid=True)
            except Undecided:
                return None
        if isinstance(question, Limit):
            model, types = self.models[name], dict(self._leaves(self.models[name]))
            for value in (get(question.inputs, question.path), 0, 1, *self._ends(model, question)):
                inputs = put(question.inputs, question.path, value)
                if conforms(value, types[question.path], self.structs, self.enums) and self._accepts(name, inputs):
                    limits = self.interval(name, inputs, question.path)
                    if limits is not None:
                        return Answer(True, low=limits[0], high=limits[1])
                    try:
                        return self.edges.line(name, inputs, question.path, valid=True)
                    except Undecided:
                        return None
            return Answer(False)
        asked = self.ask(name, question.inputs)
        if asked is None or not asked[1].allowed:
            return None if asked is None else Answer(False)
        if isinstance(question, Choice):
            return Answer(True, right=frozenset(i for i, o in enumerate(question.options) if self._permits(name, question.inputs, flat(o))))
        return asked[1] if isinstance(asked[0], Case) else Answer(True)  # acceptable, but there is more than one right outcome

    def _ends(self, model: ContractModel, limit: Limit) -> list[int]:
        """Some acceptable value for the number a limit asks about, if there is one."""
        x = z3.Int(self.reg.fresh_name("open"))
        env = model.replace(self.constants(model, limit.inputs), Leaf(limit.path[0], limit.path[1:], PrimitiveType("int", None)), x)  # type: ignore[arg-type]
        found = self._find([(x, dict(self._leaves(model))[limit.path])], z3.simplify(z3.And(*[model.clause(r, env, env) for r in model.fn.requires])))
        return found if isinstance(found, list) else []

    def settled(self, question: Question, answer: Answer) -> Answer:
        """The answer with a number in place of "no limit" where a 64-bit result has no room for more.

        A person who says that an account can receive any amount does not mean that 9223372036854775807 + 1 has to
        work, and cannot be asked to work out where that happens. The number comes from the outcomes the contract
        promises, never from what it accepts, so a limit that somebody wrote into `requires` is still contradicted.
        """
        if isinstance(question, Span) and answer.allowed and question.values is None and None in (answer.low, answer.high):
            try:
                mine = self.edges.line(question.function, question.inputs, question.path, aim=question.aim)
            except Undecided:
                return answer
            if mine is None:
                return answer

            def storage(theirs: Optional[int], own: Optional[int], up: bool) -> Optional[int]:
                if theirs is not None or own is None or abs(own) < _VAST or not question.inputs:
                    return theirs
                return own if self._last_storable(question, up) == own else None

            return replace(answer, low=storage(answer.low, mine.low, False), high=storage(answer.high, mine.high, True))
        if not isinstance(question, Limit) or not answer.allowed or answer.other:
            return answer
        low = answer.low if answer.low is not None else self._last_storable(question, up=False)
        high = answer.high if answer.high is not None else self._last_storable(question, up=True)
        return replace(answer, low=low, high=high)

    def _last_storable(self, limit: Limit | Span, up: bool) -> Optional[int]:
        key = json.dumps([limit.to_dict(), up], sort_keys=True)
        if key not in self._storable:
            self._storable[key] = self._find_last_storable(limit, up)
        return self._storable[key]

    def _find_last_storable(self, limit: Limit | Span, up: bool) -> Optional[int]:
        """The last value with an outcome that fits. None if the type is the only limit, or if it is not proved to be one of storage."""
        if limit.path and limit.path[-1] == "#":
            return None
        model = self.models[limit.function]
        t = next(t for path, t in self._leaves(model) if path == limit.path)
        end, start = type_range(t)[up], get(limit.inputs, limit.path)
        if end is None or abs(end) < 2**63 - 1 or not model.output_types:
            return None
        post, sign = model.after, 1 if up else -1
        terms = model.typed(post)
        wide = [b for v, vt in terms for b in self._roomy(v, vt)]

        def possible(value: int, *, roomy: bool = False) -> z3.CheckSatResult:
            env = self.constants(model, put(limit.inputs, limit.path, value))
            claims = [z3.simplify(model.ensures(post, env)), *(wide if roomy else [])]
            if roomy and isinstance(limit, Span):
                # The requested outcome itself must remain possible with wider storage.
                claims.append(post["result"] if limit.aim is None else equals(post["result"], limit.aim))
            return self._attempts([] if roomy else terms, claims, [(0, 200), (1, 200), (2, 200)])

        if possible(end) != z3.unsat or possible(start) != z3.sat:
            return None
        good, bad = 0, abs(end - start)
        while bad - good > 1:
            middle = (good + bad) // 2
            good, bad = (middle, bad) if possible(start + sign * middle) == z3.sat else (good, middle)
        last = start + sign * good
        if abs(last) < _VAST or possible(last + sign, roomy=True) != z3.sat or possible(end, roomy=True) != z3.sat:
            return None  # something else ends here: a limit that people know about, or an outcome that is wrong at any size
        x = z3.Int(self.reg.fresh_name("open"))
        env = model.replace(self.constants(model, limit.inputs), Leaf(limit.path[0], limit.path[1:], PrimitiveType("int", None)), x)  # type: ignore[arg-type]
        beyond = x > last if up else x < last
        return last if self._never([(x, t), *terms], beyond, model.ensures(post, env)) else None

    def _roomy(self, v: z3.ExprRef, t: TypeNode) -> list[z3.BoolRef]:
        """The bounds of a type, without the size of 64-bit numbers. That an amount cannot be negative stays: it says something."""
        if isinstance(t, StructType) and t.name in self.structs:
            info = self.reg.struct_sort_info(t.name)
            return [b for f in info.decl.fields for b in self._roomy(info.accessors[f.name](v), f.type_ann)]
        if isinstance(t, PrimitiveType) and t.name in ("i64", "u64"):
            return [v >= 0] if t.name == "u64" else []
        return self.reg.type_bounds(v, t)

    def _reaches(self, function: str) -> Iterator[tuple[Reach, Answer]]:
        try:
            codes = self.codes(function)
        except Undecided:
            return
        types = dict(self._leaves(self.models[function]))
        for path, values in codes.items():
            # The list goes on for a while after the last code, so that its end gives nothing away.
            yield Reach(function, path, self.edges.shown(values, types[path])), Answer(True, values=frozenset(values))

    def agrees(self, fact: Fact) -> Optional[bool]:
        """Is the fact true under this contract? Proved by Z3 where trying values is not enough; None if undecided."""
        try:
            if fact.kind == "reach":
                return sorted(self.reach(fact.function, fact.path) or []) == fact.says
            if fact.kind == "matters":
                return self.influence.agrees(fact.function, fact.path, fact.says)
            if fact.kind == "changes":
                moves = self.influence.changes_data(fact.function, fact.path)
                return None if moves is None else moves == fact.says
            if fact.kind == "decides":
                return self.influence.agrees_about_answer(fact.function, fact.path, fact.says, fact.output)
            if fact.kind == "compared":
                mine = self.influence.compared(fact.function, fact.path)
                return None if mine is None else mine == fact.says
            if fact.kind == "span" and has_result(self.models[fact.function], fact.aim) or fact.kind == "limit" and fact.path[-1] == "#":
                return self.edges.agrees(fact) if self.contract.agrees(fact) is not False else False
            if fact.kind == "limit" and fact.says.other:
                return self.edges.agrees(fact)
            quick = self.contract.agrees(fact)
            if quick is None and self._refuted(fact, self.models.get(fact.function)):
                return False
            if quick is not True or fact.kind in ("input", "outcome"):
                return quick
            return self._proves_limit(fact) if fact.kind == "limit" else self._proves_only(fact)
        except (Undecided, ValueMismatch):
            return None

    def _refuted(self, fact: Fact, model: Optional[ContractModel]) -> bool:
        """The interpreter cannot evaluate every quantifier. Z3 may still prove that the contract says the opposite."""
        if model is None or fact.kind not in ("input", "outcome", "case"):
            return False
        inputs = self.constants(model, fact.inputs)
        says = z3.And(*[model.clause(r, inputs, inputs) for r in model.fn.requires])
        if fact.outcome is not None:
            outcome = flat(fact.outcome)
            if outcome.keys() != model.output_types.keys():
                return False
            says = z3.And(says, model.ensures({n: to_z3(self.reg, outcome[n], t, n) for n, t in model.output_types.items()}, inputs))
        return self._impossible([], says if fact.says else z3.Not(says))

    def _proves_limit(self, fact: Fact) -> Optional[bool]:
        """Exactly the values that were named are acceptable."""
        model, leaf = self.models[fact.function], Leaf(fact.path[0], fact.path[1:], PrimitiveType("int", None))  # type: ignore[arg-type]
        t = next(t for path, t in self._leaves(model) if path == fact.path)
        x = z3.Int(self.reg.fresh_name("open"))
        env = model.replace(self.constants(model, fact.inputs), leaf, x)
        return self._never([(x, t)], z3.Xor(z3.simplify(z3.And(*[model.clause(r, env, env) for r in model.fn.requires])), Edges.inside(x, fact.says)))

    def _proves_only(self, fact: Fact) -> Optional[bool]:
        """The outcome is the only right one, except that its open parts can be anything at all."""
        assert fact.outcome is not None
        model, right = self.models[fact.function], flat(fact.outcome)
        old, post = self.constants(model, fact.inputs), model.after
        only = self._never(model.typed(post), model.ensures(post, old), self._unlike(model, post, right, fact.open))
        return only and self._free(model, right, fact.open, old) if fact.open else only

    def also_permitted(self, fact: Fact) -> Optional[Env]:
        """An outcome that this contract permits although it is not the one in the fact."""
        assert fact.kind == "case" and fact.outcome is not None
        model, right = self.models[fact.function], flat(fact.outcome)
        try:
            old, post = self.constants(model, fact.inputs), model.after
            found = self.near(model.typed(post), [model.ensures(post, old), self._unlike(model, post, right, fact.open)], [right[n] for n in post])
        except (ValueMismatch, z3.Z3Exception):
            return None
        return shaped(dict(zip(post, found))) if isinstance(found, list) else None

    def _free(self, model: ContractModel, right: Env, open_: Iterable[Path], old: Outcome) -> Optional[bool]:
        """Can all open parts be anything, in any combination?"""
        types = dict(self._output_leaves(model))
        changed = {n: to_z3(self.reg, v, model.output_types[n], n) for n, v in right.items()}
        free: Typed = []
        for path in open_:
            free.append((self.reg.fresh_const(self.reg.fresh_name("free"), types[path]), types[path]))
            changed = self._replace(changed, model.output_types, path, free[-1][0])
        return self._never(free, z3.Not(model.ensures(changed, old)))

    def explore(self, mutants: Iterable[Mutant]) -> Coverage:
        coverage = Coverage()
        for mutant in mutants:
            verdict = self.separate(mutant)
            if isinstance(verdict, int):
                coverage.separated[mutant.id] = verdict
            else:
                getattr(coverage, verdict).append(mutant.id)
        return coverage

    def smallest_set(self, mutants: Iterable[Mutant], coverage: Coverage) -> list[int]:
        """Few questions that still tell every separable near miss apart (greedy set cover).

        Questions that have been answered already cost nothing and are left out of the result.
        """
        mutants, known, given = list(mutants), coverage.separated, self.answered
        kills: list[set[int]] = [set() for _ in self.questions]
        for j, mutant in enumerate(mutants):
            other, users = Contract(mutant.items), self.users(mutant.owner)
            hits = [i for i, question in enumerate(self.questions) if question.function in users and self.tells_apart(i, mutant, other)]
            if not hits and mutant.id in known:  # only the solver sees the difference
                twins = {name: self._twin(self.models[name], mutant.items) for name in users}
                hits = [known[mutant.id], *(i for i, q in enumerate(self.questions) if i != known[mutant.id] and q.function in twins
                                            and self._looser(i, twins[q.function], mutant.part))]
            for i in hits:
                kills[i].add(j)
        effort = [_effort(q) for q in self.questions]
        chosen = sorted(i for i in self.must if i >= given)
        left = (set().union(*kills) if kills else set()) - set().union(*kills[:given], *(kills[i] for i in chosen))
        while left:
            best = max((i for i in range(len(kills)) if i not in chosen), key=lambda i: (len(kills[i] & left) / effort[i], -i))
            chosen.append(best)
            left -= kills[best]
        # A question chosen early can become redundant once the later ones are in.
        for i in sorted(chosen, key=lambda i: len(kills[i]) / effort[i]):
            rest = [j for j in chosen if j != i]
            alone = kills[i] - set().union(*kills[:given], *(kills[j] for j in rest))
            if i not in self.must and all(self._spans_tell(mutants[j], [*range(given), *rest]) for j in sorted(alone)):
                chosen = rest
        return sorted(chosen)


@dataclass
class _Entries:
    """The entries of a map whose keys are wishes, or terms, and so no keys of a dict yet."""

    pairs: list[tuple[Any, Any]]


def _merge(found: Any, guide: Any, t: TypeNode, kinds: Kinds) -> Any:
    """`guide` with the sizes of `found`."""
    if isinstance(t, ArrayType):
        return [_merge(item, guide[min(i, len(guide) - 1)], t.elem, kinds) if isinstance(guide, list) and guide else item for i, item in enumerate(found)]
    if isinstance(t, MapType):
        pairs = guide.pairs if isinstance(guide, _Entries) else list(guide.items()) if isinstance(guide, dict) else []
        return _Entries([(pairs[i][0], _merge(item, pairs[i][1], t.val, kinds)) if i < len(pairs) else (key, item) for i, (key, item) in enumerate(found.items())])
    if isinstance(t, StructType) and t.name in kinds.structs:
        return {f.name: _merge(found[f.name], guide[f.name], f.type_ann, kinds) for f in kinds.structs[t.name].fields}
    return guide


def _is_long(value: Any) -> bool:
    return isinstance(value, list) and len(value) > _MANY or isinstance(value, dict) and any(map(_is_long, value.values()))


def _effort(question: Question) -> float:
    """Roughly how much a person has to read and decide, for choosing between equally useful questions."""
    if isinstance(question, (Limit, Span, *GENERAL)):
        return 1.5
    options = question.options if isinstance(question, Choice) else []
    values = len(json.dumps(with_text_keys(question.inputs))) + sum(len(json.dumps(o)) for o in options)
    # Equal numbers hide a mix-up: if both roles are 2, nobody can tell which one was meant.
    repeated = list(_scalars(question.inputs))
    return 2 + 0.5 * len(options) + values / 200 + 0.3 * (len(repeated) - len(set(repeated)))


def _scalars(value: Any) -> Iterator[Code]:
    if isinstance(value, dict):
        for item in value.values():
            yield from _scalars(item)
    elif isinstance(value, list):
        for item in value:
            yield from _scalars(item)
    elif not isinstance(value, bool):
        yield value

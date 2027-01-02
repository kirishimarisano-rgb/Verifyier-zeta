"""Human review of a contract, recorded as answers and checked without trusting whoever wrote the questions.

A person never confirms the contract itself. They say what should happen in concrete situations, and each answer
is a fact that mentions no contract (see scenes.py). A contract passes for a reviewer if

  1. it agrees with every fact, and
  2. the facts contradict every near miss of it that is not proved to mean the same.

Both are computed here from the contract and the answers alone. Badly chosen questions, a missing question or a
forged list of near misses can therefore make a review fail, but never pass.

A record file holds sessions. A session is the text a reviewer produced, byte for byte, and may carry an Ed25519
signature over that text. Answers are never overwritten: a changed answer is a new session that names the earlier
ones, so the history of a review stays visible.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field, replace
from pathlib import Path as File
from typing import Any, Iterable, Optional

from zeta.anticheat import extract_contract_surface, sha256_canonical
from zeta.ast_nodes import ArrayType, PrimitiveType, Program, TypeNode, is_bool_type
from zeta.cases import strict_json
from zeta.contract_checks import with_text_keys, with_typed_keys
from zeta.edges import has_result
from zeta.influence import NOTHING, RESULT, VALID, aspects, named
from zeta.interp import Env, Undecided, conforms
from zeta.keys import REVIEW_DOMAIN, Signer, Signers, load_signers, person, valid
from zeta.mutate import Mutant, contract_items
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput
from zeta.registry import ReviewError
from zeta.scenes import (
    GENERAL, Answer, Case, Changes, Choice, Compared, Coverage, Decides, Explorer, Fact, Limit, Matters, Path, Question, Reach, Span, facts_of, flat, near_misses, scalar_paths,
    variants,
)

RECORD_VERSION = "zeta-review-v0.3"
SESSION_VERSION = "zeta-review-session-v0.3"
MAX_SHOWN = 20  # findings of one kind; the rest is counted


# ---------------------------------------------------------------------------
# Records
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Given:
    id: str
    question: Question
    answer: Optional[Answer]  # None: the reviewer does not know
    note: str


@dataclass(frozen=True)
class Session:
    digest: str  # SHA-256 of the payload
    payload: str
    reviewer: str
    date: str  # as claimed by the reviewer
    contract_sha256: str  # the contract the questions were made for
    words_sha256: Optional[str]
    follows: tuple[str, ...]
    given: tuple[Given, ...]
    key: Optional[str]
    signature: Optional[str]

    @property
    def person(self) -> str:
        return person(self.reviewer)


@dataclass(frozen=True)
class Record:
    sessions: tuple[Session, ...]
    files: tuple[tuple[File, bytes], ...] = ()

    @property
    def sha256(self) -> str:
        return sha256_canonical(sorted(s.digest for s in self.sessions))

    def people(self) -> dict[str, list[Session]]:
        found: dict[str, list[Session]] = {}
        for session in self.sessions:
            found.setdefault(session.person, []).append(session)
        return dict(sorted(found.items()))


def question_id(question: Question) -> str:
    return sha256_canonical(question.to_dict())


def _expect(condition: bool, message: str) -> None:
    if not condition:
        raise ReviewError(message)


def _keys(raw: Any, required: set[str], optional: set[str], where: str) -> dict[str, Any]:
    _expect(isinstance(raw, dict), f"{where} must be an object")
    _expect(required <= raw.keys() <= required | optional, f"{where} must have the keys {', '.join(sorted(required))}"
            + (f" and may have {', '.join(sorted(optional))}" if optional else ""))
    return raw


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_variant(raw: Any) -> bool:
    """A value of an enum, such as "State::Open"."""
    return isinstance(raw, str) and raw.count("::") == 1 and all(part.isidentifier() for part in raw.split("::"))


def _are_codes(raw: Any) -> bool:
    """Small numbers, or values of an enum."""
    return isinstance(raw, list) and (all(map(_is_int, raw)) or all(map(_is_variant, raw)))


def _path(raw: Any, where: str) -> Path:
    _expect(isinstance(raw, list) and bool(raw) and all(isinstance(n, str) for n in raw), f"{where} must be a list of names")
    return tuple(raw)


def _outcome(raw: Any, where: str) -> Env:
    _keys(raw, set(), {"result", "mut"}, where)
    _expect(isinstance(raw.get("mut", {}), dict), f"{where}: mut must be an object")
    return raw


def read_question(raw: Any, where: str = "question") -> Question:
    _expect(isinstance(raw, dict) and isinstance(raw.get("function"), str), f"{where} must be an object with a function name")
    kind, function = raw.get("kind"), raw["function"]
    keys = {"case": {"inputs"}, "choice": {"inputs", "options"}, "limit": {"inputs", "path"}, "reach": {"path", "values"}, "matters": {"paths"}, "changes": {"paths"}, "decides": {"paths"}, "compared": {"paths"},
            "span": {"inputs", "path", "values"}}
    _expect(isinstance(kind, str) and kind in keys, f"{where} has an unknown kind")
    _keys(raw, {"kind", "function"} | keys[kind], {"span": {"result"}, "decides": {"output"}}.get(kind, set()), where)
    _expect(isinstance(raw.get("inputs", {}), dict), f"{where}: inputs must be an object")
    if kind == "case":
        return Case(function, raw["inputs"])
    if kind == "choice":
        _expect(isinstance(raw["options"], list) and bool(raw["options"]), f"{where}: options must be a non-empty list")
        return Choice(function, raw["inputs"], [_outcome(o, f"{where}: option") for o in raw["options"]])
    if kind == "limit":
        return Limit(function, raw["inputs"], _path(raw["path"], f"{where}: path"))
    if kind in ("matters", "changes", "decides", "compared"):
        _expect(isinstance(raw["paths"], list) and bool(raw["paths"]), f"{where}: paths must be a non-empty list")
        paths = [_path(p, f"{where}: path") for p in raw["paths"]]
        _expect(len(set(paths)) == len(paths), f"{where}: a path appears twice")
        if kind == "decides":
            output = _path(raw.get("output", ["result"]), f"{where}: output")
            _expect("output" not in raw or output != ("result",), f"{where}: output is only given if it is not the whole result")
            return Decides(function, paths, output)
        return {"matters": Matters, "changes": Changes, "compared": Compared}[kind](function, paths)
    values, aim = raw["values"], raw.get("result")
    _expect("result" not in raw or _is_int(aim) or _is_variant(aim), f"{where}: result must be an integer, or a value of an enum")
    if kind == "span" and values is None:
        return Span(function, raw["inputs"], _path(raw["path"], f"{where}: path"), None, aim)
    _expect(_are_codes(values) and bool(values), f"{where}: values must be a list of integers, or of values of an enum")
    path = _path(raw["path"], f"{where}: path")
    return Reach(function, path, values) if kind == "reach" else Span(function, raw["inputs"], path, values, aim)


def read_answer(question: Question, raw: Any, where: str = "answer") -> Optional[Answer]:
    """Every part has to be spelled out. A missing part is an error and not a "no"."""
    _expect(isinstance(raw, dict), f"{where} must be an object")
    if "unsure" in raw:
        _keys(raw, {"unsure"}, set(), where)
        _expect(raw["unsure"] is True, f"{where}: unsure can only be true")
        return None
    if isinstance(question, Reach) or isinstance(question, Span) and question.values is not None:
        values = _keys(raw, {"values"}, set(), where)["values"]
        assert question.values is not None
        _expect(_are_codes(values) and set(values) <= set(question.values)
                and len(set(values)) == len(values), f"{where}: values must be some of the values in the question")
        return Answer(True, values=frozenset(values))
    if isinstance(question, Matters):
        both = _keys(raw, {"matters", "limited"}, set(), where)
        _expect(all(isinstance(v, list) for v in both.values()), f"{where}: matters and limited must be lists of paths")
        matters, limited = ([_path(p, f"{where}: {k}") for p in both[k]] for k in ("matters", "limited"))
        listed = [*matters, *limited]
        _expect(set(listed) <= set(question.paths) and len(set(listed)) == len(listed), f"{where}: matters and limited must list some of the paths in the question, each one once")
        return Answer(True, matters=frozenset(matters), limited=frozenset(limited))
    if isinstance(question, (Changes, Decides, Compared)):
        name = {Changes: "changes", Decides: "decides", Compared: "compared"}[type(question)]
        listed = _keys(raw, {name}, set(), where)[name]
        _expect(isinstance(listed, list), f"{where}: {name} must be a list of paths")
        listed = [_path(p, f"{where}: {name}") for p in listed]
        _expect(set(listed) <= set(question.paths) and len(set(listed)) == len(listed), f"{where}: {name} must list some of the paths in the question, each one once")
        return Answer(True, **{name: frozenset(listed)})
    if isinstance(question, (Limit, Span)) and "other" in raw:
        _keys(raw, {"other"}, set(), where)
        _expect(raw["other"] is True, f"{where}: other can only be true")
        return Answer(True, other=True)
    _expect(isinstance(raw.get("allowed"), bool), f"{where} must say whether the call is allowed")
    if not raw["allowed"]:
        _keys(raw, {"allowed"}, set(), where)
        return Answer(False)
    if isinstance(question, (Limit, Span)):
        _keys(raw, {"allowed", "low", "high", "gaps"}, set(), where)
        low, high = raw["low"], raw["high"]
        _expect(all(v is None or _is_int(v) for v in (low, high)), f"{where}: low and high must be integers or null")
        _expect(low is None or high is None or low <= high, f"{where}: low is larger than high")
        gaps = raw["gaps"]
        _expect(isinstance(gaps, list) and all(map(_is_int, gaps)) and len(set(gaps)) == len(gaps)
                and all((low is None or low < g) and (high is None or g < high) for g in gaps), f"{where}: gaps must be integers between low and high")
        return Answer(True, low=low, high=high, gaps=frozenset(gaps))
    if isinstance(question, Choice):
        right = _keys(raw, {"allowed", "right"}, set(), where)["right"]
        _expect(isinstance(right, list) and all(_is_int(i) and 0 <= i < len(question.options) for i in right)
                and len(set(right)) == len(right), f"{where}: right must list positions of options")
        return Answer(True, right=frozenset(right))
    _keys(raw, {"allowed"}, {"outcome", "open"}, where)
    if "outcome" not in raw:
        _expect("open" not in raw, f"{where}: open needs an outcome")
        return Answer(True)
    open_ = raw.get("open", [])
    _expect(isinstance(open_, list), f"{where}: open must be a list")
    return Answer(True, _outcome(raw["outcome"], f"{where}: outcome"), frozenset(_path(p, f"{where}: open") for p in open_))


def answer_to_dict(question: Question, answer: Optional[Answer]) -> dict[str, Any]:
    if answer is None:
        return {"unsure": True}
    if isinstance(question, Reach) or isinstance(question, Span) and question.values is not None:
        return {"values": sorted(answer.values)}
    if isinstance(question, Matters):
        return {"matters": sorted(map(list, answer.matters)), "limited": sorted(map(list, answer.limited))}
    if isinstance(question, Changes):
        return {"changes": sorted(map(list, answer.changes))}
    if isinstance(question, Decides):
        return {"decides": sorted(map(list, answer.decides))}
    if isinstance(question, Compared):
        return {"compared": sorted(map(list, answer.compared))}
    if answer.other:
        return {"other": True}
    if not answer.allowed:
        return {"allowed": False}
    if isinstance(question, (Limit, Span)):
        return {"allowed": True, "low": answer.low, "high": answer.high, "gaps": sorted(answer.gaps)}
    if isinstance(question, Choice):
        return {"allowed": True, "right": sorted(answer.right)}
    if answer.outcome is None:
        return {"allowed": True}
    return {"allowed": True, "outcome": with_text_keys(answer.outcome), "open": sorted(map(list, answer.open))}


_HEX = set("0123456789abcdef")


def _is_sha256(value: Any) -> bool:
    return isinstance(value, str) and len(value) == 64 and set(value) <= _HEX


def read_session(raw: Any, where: str) -> Session:
    _keys(raw, {"payload"}, {"key", "signature"}, where)
    payload, key, signature = raw["payload"], raw.get("key"), raw.get("signature")
    _expect(isinstance(payload, str), f"{where}: payload must be a string")
    _expect((key is None) == (signature is None), f"{where}: key and signature belong together")
    for value, size in ((key, 64), (signature, 128)):
        _expect(value is None or isinstance(value, str) and len(value) == size and set(value) <= _HEX,
                f"{where}: key and signature must be lower-case hexadecimal Ed25519 values")
    try:
        data = payload.encode("utf-8")
        body = strict_json(payload)
    except ValueError as exc:
        raise ReviewError(f"{where}: the payload is not valid JSON: {exc}") from exc
    _keys(body, {"schema_version", "reviewer", "date", "contract_sha256", "words_sha256", "follows", "answers"}, set(), f"{where}: payload")
    _expect(body["schema_version"] == SESSION_VERSION, f"{where}: unsupported schema_version {body['schema_version']!r}; expected {SESSION_VERSION!r}")
    _expect(isinstance(body["reviewer"], str) and bool(person(body["reviewer"])), f"{where}: reviewer must be a name")
    _expect(isinstance(body["date"], str), f"{where}: date must be a string")
    _expect(_is_sha256(body["contract_sha256"]), f"{where}: contract_sha256 must be a SHA-256 value")
    _expect(body["words_sha256"] is None or _is_sha256(body["words_sha256"]), f"{where}: words_sha256 must be a SHA-256 value or null")
    follows = body["follows"]
    _expect(isinstance(follows, list) and all(map(_is_sha256, follows)), f"{where}: follows must list SHA-256 values")
    _expect(isinstance(body["answers"], list) and bool(body["answers"]), f"{where}: answers must be a non-empty list")
    given = []
    for i, entry in enumerate(body["answers"], start=1):
        here = f"{where}: answer {i}"
        _keys(entry, {"question", "answer"}, {"note"}, here)
        _expect(isinstance(entry.get("note", ""), str), f"{here}: note must be a string")
        question = read_question(entry["question"], here)
        given.append(Given(question_id(question), question, read_answer(question, entry["answer"], here), entry.get("note", "")))
    ids = [g.id for g in given]
    _expect(len(set(ids)) == len(ids), f"{where} answers a question twice")
    return Session(hashlib.sha256(data).hexdigest(), payload, body["reviewer"], body["date"], body["contract_sha256"], body["words_sha256"],
                   tuple(follows), tuple(given), key, signature)


def read_record(data: bytes, where: str) -> list[Session]:
    try:
        document = strict_json(data.decode("utf-8-sig"))
    except ValueError as exc:  # includes UnicodeDecodeError and JSONDecodeError
        raise ReviewError(f"{where} is not a valid review record: {exc}") from exc
    _keys(document, {"schema_version", "sessions"}, set(), where)
    _expect(document["schema_version"] == RECORD_VERSION, f"{where}: unsupported schema_version {document['schema_version']!r}; expected {RECORD_VERSION!r}")
    _expect(isinstance(document["sessions"], list) and bool(document["sessions"]), f"{where} must list at least one session")
    return [read_session(raw, f"{where}: session {i}") for i, raw in enumerate(document["sessions"], start=1)]


def load_record(paths: Iterable[File]) -> Record:
    """All sessions of several files. The same session in two files counts once."""
    files, sessions = [], {}
    for path in paths:
        try:
            data = path.read_bytes()
        except OSError as exc:
            raise ReviewError(f"Cannot read {path}: {exc.strerror or exc}") from exc
        files.append((path, data))
        for session in read_record(data, str(path)):
            known = sessions.setdefault(session.digest, session)
            _expect(known.signature is None or session.signature is None or known.signature == session.signature,
                    f"{path}: the same answers carry two different signatures")
            if known.signature is None:
                sessions[session.digest] = session
    return Record(tuple(sessions.values()), tuple(files))


def record_text(sessions: Iterable[Session]) -> str:
    return json.dumps({"schema_version": RECORD_VERSION, "sessions": [
        {"payload": s.payload, **({"key": s.key, "signature": s.signature} if s.signature is not None else {})} for s in sessions]},
        indent=2, ensure_ascii=False) + "\n"


def sign(session: Session, signer: Signer) -> Session:
    return replace(session, key=signer.public, signature=signer.sign(REVIEW_DOMAIN, session.payload.encode("utf-8")))


def make_session(reviewer: str, contract_sha256: str, answers: Iterable[tuple[Question, Optional[Answer]]], *,
                 follows: Iterable[str] = (), date: str = "", words_sha256: Optional[str] = None, notes: Optional[dict[str, str]] = None) -> Session:
    """The session a review page would export for these answers."""
    entries = []
    for question, answer in answers:
        note = (notes or {}).get(question_id(question), "")
        entries.append({"question": question.to_dict(), "answer": answer_to_dict(question, answer), **({"note": note} if note else {})})
    payload = json.dumps({"schema_version": SESSION_VERSION, "reviewer": reviewer, "date": date, "contract_sha256": contract_sha256,
                          "words_sha256": words_sha256, "follows": list(follows), "answers": entries}, ensure_ascii=False)
    return read_session({"payload": payload}, "session")


# ---------------------------------------------------------------------------
# What one person says now
# ---------------------------------------------------------------------------


@dataclass
class Standing:
    """The answers of one person that no later session of theirs replaced."""

    name: str
    sessions: list[Session]
    given: list[Given] = field(default_factory=list)
    revised: int = 0  # answers that were changed later
    problems: list[Finding] = field(default_factory=list)

    @property
    def latest(self) -> list[str]:
        """The sessions a new one has to name."""
        named = {d for s in self.sessions for d in s.follows}
        return sorted(s.digest for s in self.sessions if s.digest not in named)


def standing(sessions: list[Session]) -> Standing:
    by_digest = {s.digest: s for s in sessions}
    result = Standing(sessions[-1].reviewer, sessions)

    def earlier(session: Session) -> set[str]:
        found: set[str] = set()
        queue = list(session.follows)
        while queue:
            digest = queue.pop()
            if digest not in found:
                found.add(digest)
                queue += by_digest[digest].follows if digest in by_digest else ()
        return found

    before = {s.digest: earlier(s) for s in sessions}
    for digest in sorted(set().union(*before.values()) - by_digest.keys()):
        result.problems.append(Finding("ERROR", "REVIEW_HISTORY_MISSING",
                                       f"{result.name}: a later session builds on session {digest[:12]}, which is not in the record"))
    answers: dict[str, list[tuple[Session, Given]]] = {}
    choice_sessions_by_call: dict[str, list[Session]] = {}
    for session in sessions:
        for given in session.given:
            answers.setdefault(given.id, []).append((session, given))
            if isinstance(given.question, Choice):
                call_key = sha256_canonical({"function": given.question.function, "inputs": given.question.inputs})
                choice_sessions_by_call.setdefault(call_key, []).append(session)
    for entries in answers.values():
        current = [(s, g) for s, g in entries if not any(s.digest in before[t.digest] for t, _ in entries)]
        # A later Choice for the exact same (function, inputs) in a following session supersedes an earlier Case
        # when a contract was revised from deterministic to non-deterministic.
        if current and isinstance(current[0][1].question, Case):
            call_key = sha256_canonical({"function": current[0][1].question.function, "inputs": current[0][1].question.inputs})
            later_choices = choice_sessions_by_call.get(call_key, [])
            remaining = [(s, g) for s, g in current if not any(s.digest in before[cs.digest] for cs in later_choices)]
            if not remaining:
                result.revised += len(current)
                continue
            current = remaining
        said = {json.dumps(answer_to_dict(g.question, g.answer), sort_keys=True) for _, g in current}
        result.revised += len({json.dumps(answer_to_dict(g.question, g.answer), sort_keys=True) for _, g in entries} - said)
        if len(said) > 1:
            result.problems.append(Finding("ERROR", "REVIEW_CONTRADICTION",
                                           f"{result.name} answered the same question in two ways, and neither session follows the other: "
                                           f"{describe(current[0][1].question)}", function=current[0][1].question.function))
        result.given.append(current[0][1])
    return result


# ---------------------------------------------------------------------------
# Facts against a contract
# ---------------------------------------------------------------------------


def _short(value: Any) -> str:
    text = json.dumps(with_text_keys(value), ensure_ascii=False)
    return text if len(text) <= 400 else text[:400] + "..."


def _names(paths: Iterable[Path]) -> str:
    return ", ".join(sorted(map(named, paths))) or "nothing"


def _part(question: Decides) -> str:
    return "the answer" if question.output == ("result",) else ".".join(question.output)


def describe(question: Question) -> str:
    if isinstance(question, Matters):
        return f"what makes a difference in {question.function}"
    if isinstance(question, Changes):
        return f"which data {question.function} can change"
    if isinstance(question, Decides):
        return f"what can change {_part(question)} of {question.function}"
    if isinstance(question, Compared):
        return f"what has to be compared to see whether the data for {question.function} is valid"
    call = f"{question.function}({', '.join(f'{n}={_short(v)}' for n, v in question.inputs.items())})"
    if isinstance(question, Limit):
        return f"limits of {'.'.join(question.path)} in {call}"
    if isinstance(question, Span):
        return f"the values of {'.'.join(question.path)} for which " + (
            f"{call} {'says yes' if question.aim is None else f'gives {question.aim}'}" if question.inputs
            else f"{question.function} can {'say yes' if question.aim is None else f'give {question.aim}'} at all")
    if isinstance(question, Reach):
        return f"possible values of {'.'.join(question.path)} in {question.function}"
    return call


def says(question: Question, answer: Optional[Answer]) -> str:
    if answer is None:
        return "does not know"
    yes = "yes" if not isinstance(question, Span) or question.aim is None else f"the result {question.aim}"
    if isinstance(question, Reach):
        return f"only {_short(sorted(answer.values))} can occur"
    if isinstance(question, Matters):
        return (f"{_names(answer.matters)} can change what comes out, {_names(answer.limited)} only has to be valid, "
                f"{_names(set(question.paths) - answer.matters - answer.limited)} makes no difference")
    if isinstance(question, Changes):
        return f"{_names(answer.changes)} can be different afterwards, {_names(set(question.paths) - answer.changes)} cannot"
    if isinstance(question, Decides):
        return f"{_names(answer.decides)} can change {_part(question)}, {_names(set(question.paths) - answer.decides)} cannot"
    if isinstance(question, Compared):
        return f"{_names(answer.compared)} can only be judged together" if answer.compared else "every item can be judged on its own"
    if isinstance(question, Span) and question.values is not None:
        asked = f"{question.values[0]} to {question.values[-1]}" if _is_int(question.values[0]) else ", ".join(map(str, question.values))
        return f"{yes} only for {_names((str(v),) for v in sorted(answer.values))} of {asked}"
    if answer.other:
        return (f"{yes} for " if isinstance(question, Span) else "") + "something other than a range with exceptions"
    if not answer.allowed:
        return f"never {yes}" if isinstance(question, Span) else "must be refused"
    if isinstance(question, (Limit, Span)):
        low, high = ("without a limit" if end is None else str(end) for end in (answer.low, answer.high))
        text = f"downwards {low}, upwards {high}" if None in (answer.low, answer.high) else f"from {low} to {high}"
        return text + (f", except {', '.join(map(str, sorted(answer.gaps)))}" if answer.gaps else "")
    if isinstance(question, Choice):
        return f"right outcomes: {_short([question.options[i] for i in sorted(answer.right)])}"
    if answer.outcome is None:
        return "must be accepted"
    open_ = f", but {', '.join('.'.join(p) for p in sorted(answer.open))} can be anything" if answer.open else ""
    return f"must be accepted and give {_short(answer.outcome)}{open_}"


def fits(explorer: Explorer, question: Question, answer: Optional[Answer]) -> bool:
    """Do the values have the types this contract uses? Facts about another interface say nothing here."""
    model = explorer.models.get(question.function)
    if model is None:
        return False
    leaves = {path: t for name, t in model.param_types.items() for path, t in scalar_paths(name, t, explorer.structs)}
    if isinstance(question, (Limit, Reach, Span)):
        if not isinstance(question, Reach) and question.path[-1] == "#":
            if not isinstance(leaves.get(question.path[:-1]), ArrayType):
                return False
        else:
            t = leaves.get(question.path)
            values = None if isinstance(question, Limit) else question.values
            if named := variants(t, explorer.enums) if t is not None else []:
                if values is None or not set(values) <= set(named):
                    return False
            elif t is None or not isinstance(t, PrimitiveType) or is_bool_type(t) and not (isinstance(question, Span) and values == [0, 1]):
                return False
            elif values is not None and not all(map(_is_int, values)):
                return False
    if isinstance(question, Reach):
        return True
    if isinstance(question, Decides) and not (model.returns_value and len(model.output_types) > 1 if question.output == ("result",)
                                              else question.output in {path for path, _ in explorer._output_leaves(model)}):
        return False
    if isinstance(question, (Matters, Decides)):
        return set(question.paths) <= set(aspects(leaves.items()))
    if isinstance(question, Changes):
        return set(question.paths) <= {path for path in leaves if path[0] in model.output_types}
    if isinstance(question, Compared):
        return set(question.paths) <= leaves.keys()
    if isinstance(question, Span) and not question.inputs:
        return has_result(model, question.aim)
    if question.inputs.keys() != model.param_types.keys() or not all(
            conforms(question.inputs[n], t, explorer.structs, explorer.enums) for n, t in model.param_types.items()):
        return False
    if isinstance(question, Span):
        return has_result(model, question.aim)
    if isinstance(question, Choice):
        return bool(model.output_types) and all(explorer._possible(question.function, flat(o)) for o in question.options)
    if isinstance(question, Case) and answer is not None and answer.allowed:
        if not model.output_types or answer.outcome is None:  # "it must be accepted, I cannot say what comes out"
            return answer.outcome is None
        parts = {path for path, _ in explorer._output_leaves(model)}
        return explorer._possible(question.function, flat(answer.outcome)) and answer.open <= parts
    return True


def contract_sha256(program: Program) -> str:
    return sha256_canonical(extract_contract_surface(program)[0])


@dataclass
class Opinion:
    """One person's answers, held against one contract."""

    standing: Standing
    usable: list[Given] = field(default_factory=list)  # they agree with the contract
    against: list[Given] = field(default_factory=list)
    unclear: list[Given] = field(default_factory=list)  # the solver cannot tell
    unsure: list[Given] = field(default_factory=list)
    obsolete: list[Given] = field(default_factory=list)  # about functions or fields that no longer exist


def _typed(explorer: Explorer, given: Given) -> Given:
    """The same answer with the keys of maps as this contract types them. In a file they are text."""
    model, question, answer = explorer.models.get(given.question.function), given.question, given.answer
    if model is None or not isinstance(question, (Case, Choice, Limit, Span)):
        return given

    def values(raw: Env, types: dict[str, TypeNode]) -> Env:
        return {n: with_typed_keys(v, types[n], explorer.structs) if n in types else v for n, v in raw.items()}

    def outcome(raw: Env) -> Env:
        return {**values({k: v for k, v in raw.items() if k != "mut"}, model.output_types), **({"mut": values(raw["mut"], model.output_types)} if "mut" in raw else {})}

    question = replace(question, inputs=values(question.inputs, model.param_types))
    if isinstance(question, Choice):
        question = replace(question, options=[outcome(o) for o in question.options])
    if answer is not None and answer.outcome is not None:
        answer = replace(answer, outcome=outcome(answer.outcome))
    return replace(given, question=question, answer=answer)


def opinion_of(explorer: Explorer, now: Standing, known: Optional[dict[str, Optional[bool]]] = None) -> Opinion:
    now = replace(now, given=[_typed(explorer, g) for g in now.given])
    result, known = Opinion(now), {} if known is None else known
    for given in now.given:
        if not fits(explorer, given.question, given.answer):
            # The outcome is about another interface. What was said about the input still counts against the contract.
            inputs = Case(given.question.function, given.question.inputs)
            disagrees = (isinstance(given.question, (Case, Choice)) and given.answer is not None and fits(explorer, inputs, None)
                         and explorer.agrees(Fact("input", inputs.function, inputs.inputs, given.answer.allowed)) is not True)
            (result.against if disagrees else result.obsolete).append(given)
        elif given.answer is None:
            result.unsure.append(given)
        else:
            key = json.dumps([given.id, answer_to_dict(given.question, given.answer)], sort_keys=True)
            if key not in known:
                verdicts = [explorer.agrees(f) for f in facts_of(given.question, explorer.settled(given.question, given.answer))]
                known[key] = False if False in verdicts else None if None in verdicts else True
            {True: result.usable, False: result.against, None: result.unclear}[known[key]].append(given)
    return result


def open_ends(explorer: Explorer, usable: list[Given]) -> list[str]:
    """What every review needs, whatever the near misses are. Raises Undecided."""
    missing = []
    for name in explorer.models:
        about = [g for g in usable if g.question.function == name]
        if not any(isinstance(g.question, (Case, Choice)) and g.answer is not None and g.answer.allowed for g in about):
            missing.append(f"{name}: no call that should be accepted")
        answered = {g.question.path for g in about if isinstance(g.question, Reach)}
        if left := explorer.unasked(name, [g.question for g in about], Matters):
            missing.append(f"{name}: whether these make a difference: {_names(left)}")
        if left := explorer.unasked(name, [g.question for g in about], Changes):
            if explorer.reply(Changes(name, left)) is None:
                raise Undecided(f"Z3 cannot tell which data {name} can change")
            missing.append(f"{name}: whether these can be different afterwards: {_names(left)}")
        for general in explorer.decisions(name, [g.question for g in about]):
            if explorer.reply(general) is None:
                raise Undecided(f"Z3 cannot tell {describe(general)}")
            missing.append(f"{name}: whether these can change {_part(general)}: {_names(general.paths)}")
        if left := explorer.unasked(name, [g.question for g in about], Compared):
            if explorer.reply(Compared(name, left)) is None:
                raise Undecided(f"Z3 cannot tell which inputs of {name} have to be compared with each other")
            missing.append(f"{name}: whether these have to be compared with each other: {_names(left)}")
        missing += [f"{name}: which values of {'.'.join(path)} are possible" for path in explorer.codes(name) if path not in answered]
        facts = [f for g in about if g.answer is not None for f in facts_of(g.question, explorer.settled(g.question, g.answer))]
        missing += [describe(q) if isinstance(q, Span) else f"{describe(q)}, which only just passes" for q, _ in explorer.edges.missing(name, facts)]
        missing += [f"{describe(q)}, for numbers of another size" for q, _ in explorer.scales.missing(name, facts)]
    return missing


def _limited(findings: list[Finding], more: str) -> list[Finding]:
    if len(findings) <= MAX_SHOWN:
        return findings
    return [*findings[:MAX_SHOWN], Finding("ERROR", findings[0].rule, f"{len(findings) - MAX_SHOWN} more {more}")]


def authenticate(record: Record, signers: Optional[Signers]) -> list[Finding]:
    """Who wrote the sessions? Without a signers file names are only claims, but a wrong signature still counts."""
    findings = []

    def problem(rule: str, session: Session, text: str) -> None:
        findings.append(Finding("ERROR", rule, f"Session {session.digest[:12]} of {session.reviewer}: {text}"))

    owners: dict[str, str] = {}
    for session in record.sessions:
        if session.key is None or session.signature is None:
            if signers is not None:
                problem("REVIEW_UNSIGNED", session, "it carries no signature")
            continue
        try:
            good = valid(session.key, session.signature, REVIEW_DOMAIN, session.payload.encode("utf-8"))
        except ReviewError as exc:  # no way to check it
            problem("REVIEW_SIGNATURE_INVALID", session, str(exc))
            continue
        if not good:
            problem("REVIEW_SIGNATURE_INVALID", session, "the signature does not belong to these answers")
        elif owners.setdefault(session.key, session.person) != session.person:
            problem("REVIEW_KEY_SHARED", session, "another reviewer signed with the same key")
        elif signers is not None and signers.is_revoked(session.key):
            problem("REVIEW_KEY_REVOKED", session, "this auditor key has been revoked in the signers file")
        elif signers is not None and session.key not in signers.auditors.get(session.person, ()):
            problem("REVIEW_UNKNOWN_KEY", session, "the signers file does not list this key for this auditor")
    return findings


@dataclass(frozen=True)
class ReviewRequest:
    """What one zeta command was told about the review."""

    record: Record
    reviewers: int = 1
    signers: Optional[Signers] = None

    @staticmethod
    def load(paths: Iterable[File], reviewers: Optional[int], signers_path: Optional[File], signers_sha256: Optional[str]) -> ReviewRequest:
        signers = load_signers(signers_path, signers_sha256) if signers_path is not None else None
        return ReviewRequest(load_record(paths), max(reviewers or 1, signers.min_reviewers if signers is not None else 1), signers)

    def files(self) -> dict[str, tuple[File, bytes]]:
        found = {f"review{i}": entry for i, entry in enumerate(self.record.files, start=1)}
        return {**found, "signers": (self.signers.path, self.signers.data)} if self.signers is not None else found

    def lock_entry(self) -> dict[str, Any]:
        """What the lockfile remembers. A later command has to present the same answers and the same signers file."""
        return {"sha256": self.record.sha256, "sessions": len(self.record.sessions), "reviewers": list(self.record.people()),
                "required": self.reviewers, "signers_sha256": self.signers.sha256 if self.signers is not None else None}


def valid_lock_entry(entry: Any) -> bool:
    return (isinstance(entry, dict) and entry.keys() == {"sha256", "sessions", "reviewers", "required", "signers_sha256"}
            and _is_sha256(entry["sha256"]) and (entry["signers_sha256"] is None or _is_sha256(entry["signers_sha256"]))
            and _is_int(entry["sessions"]) and _is_int(entry["required"]) and 1 <= entry["required"] <= entry["sessions"]
            and isinstance(entry["reviewers"], list) and all(isinstance(n, str) for n in entry["reviewers"])
            and entry["required"] <= len(set(entry["reviewers"])) == len(entry["reviewers"]))


def compare_with_lock(request: ReviewRequest, entry: Optional[dict[str, Any]]) -> list[tuple[str, str]]:
    """(rule, message) for every way in which this review is not the one the lockfile was written with."""
    if entry is None:
        return [("REVIEW_NOT_LOCKED", "The lockfile records no review; run zeta lock --review first")]
    mine, problems = request.lock_entry(), []
    if any(mine[k] != entry[k] for k in ("sha256", "sessions", "reviewers")):
        problems.append(("REVIEW_LOCK_MISMATCH", "The review record is not the one in the lockfile (record or lockfile was modified)"))
    if mine["signers_sha256"] != entry["signers_sha256"]:
        problems.append(("REVIEW_LOCK_MISMATCH", "The lockfile was written with another signers file, or without one"))
    if mine["required"] < entry["required"]:
        problems.append(("REVIEW_LOCK_MISMATCH", f"The lockfile requires {entry['required']} reviewer(s), this command only {mine['required']}"))
    return problems + [(f.rule, f.message) for f in authenticate(request.record, request.signers)]


def check(program: Program, record: Record, *, reviewers: int = 1, signers: Optional[Signers] = None, budget: Optional[Budget] = None) -> PluginOutput:
    """Does this contract follow from the answers of at least `reviewers` people, each on their own?"""
    budget = budget or Budget(600_000)
    explorer = Explorer(contract_items(program))
    mutants = near_misses(explorer.items)
    findings = authenticate(record, signers)
    details: dict[str, Any] = {"contract_sha256": contract_sha256(program), "record_sha256": record.sha256, "required_reviewers": reviewers,
                               "signers_sha256": signers.sha256 if signers is not None else None, "near_misses": len(mutants), "reviewers": []}
    if (undefined := explorer._undefined(explorer.models)) is not False:  # then most near misses have none either, and nobody would have to rule them out
        findings.append(Finding("ERROR", "REVIEW_NO_MEANING", ("Some clauses of this contract have" if undefined else "The solver cannot rule out that some clauses of this contract have")
                                + " no meaning in some situations, so it cannot be reviewed; zeta audit says which"))
    known: dict[str, Optional[bool]] = {}
    harmless: dict[str, str] = {}
    opinions = [opinion_of(explorer, standing(sessions), known) for sessions in record.people().values()]
    for opinion in opinions:
        report, problems = _judge(explorer, mutants, opinion, harmless, budget)
        report["contract_seen"] = any(s.contract_sha256 == details["contract_sha256"] for s in opinion.standing.sessions)
        details["reviewers"].append(report)
        findings += problems
    findings += _disagreements(explorer, opinions)
    complete = sum(1 for report in details["reviewers"] if report["complete"])
    if complete < reviewers:
        findings.append(Finding("ERROR", "REVIEW_TOO_FEW", f"{complete} complete review(s), {reviewers} required"))
    return PluginOutput(findings, details)


def _judge(explorer: Explorer, mutants: list[Mutant], opinion: Opinion, harmless: dict[str, str], budget: Budget) -> tuple[dict[str, Any], list[Finding]]:
    now, name = opinion.standing, opinion.standing.name

    def about(rule: str, given: Given, text: str) -> Finding:
        note = f" (note: {given.note[:200]})" if given.note else ""
        return Finding("ERROR", rule, f"{name}: {describe(given.question)}: {text}{note}", function=given.question.function)

    def against(given: Given) -> str:
        if isinstance(given.question, Matters) and given.answer is not None:
            wrong = [f for f in facts_of(given.question, given.answer) if explorer.agrees(f) is False]
            used = [f for f in wrong if explorer.influence.agrees(f.function, f.path, NOTHING) is False]
            texts = [("the reviewer says that {} can change what comes out, but in this contract it never does", [f for f in wrong if f.says == RESULT]),
                     ("the reviewer says that some values of {} are not valid, but this contract accepts all of them", [f for f in wrong if f.says == VALID and f not in used]),
                     ("the reviewer says that {} cannot change what comes out, but in this contract it does", used)]
            return "; ".join(text.format(_names(f.path for f in facts)) for text, facts in texts if facts)
        if isinstance(given.question, Changes) and given.answer is not None:
            wrong = [f for f in facts_of(given.question, given.answer) if explorer.agrees(f) is False]
            texts = [("the reviewer says that {} can be different afterwards, but in this contract it always stays as it is", [f for f in wrong if f.says]),
                     ("the reviewer says that {} never changes, but this contract permits it", [f for f in wrong if not f.says])]
            return "; ".join(text.format(_names(f.path for f in facts)) for text, facts in texts if facts)
        if isinstance(given.question, Decides) and given.answer is not None:
            wrong = [f for f in facts_of(given.question, given.answer) if explorer.agrees(f) is False]
            part = _part(given.question)
            texts = [(f"the reviewer says that {{}} can change {part}, but in this contract it can only change other things", [f for f in wrong if f.says]),
                     (f"the reviewer says that {{}} cannot change {part}, but in this contract it does", [f for f in wrong if not f.says])]
            return "; ".join(text.format(_names(f.path for f in facts)) for text, facts in texts if facts)
        if isinstance(given.question, Compared) and given.answer is not None:
            wrong = [f for f in facts_of(given.question, given.answer) if explorer.agrees(f) is False]
            texts = [("the reviewer says that some values of {} are only valid together with certain other data, but this contract has no such rule", [f for f in wrong if f.says]),
                     ("the reviewer says that {} can be judged without looking at anything else, but this contract refuses some values only because of other data", [f for f in wrong if not f.says])]
            return "; ".join(text.format(_names(f.path for f in facts)) for text, facts in texts if facts)
        it = "" if isinstance(given.question, (Limit, Reach, Span)) else "it "
        return f"the reviewer says {it}{says(given.question, given.answer)}; the contract does not agree"

    findings = list(now.problems)
    findings += _limited([about("REVIEW_DISAGREES", g, against(g)) for g in opinion.against], "answers do not agree with the contract")
    findings += _limited([about("REVIEW_UNSURE", g, "the reviewer does not know, so the requirement is not settled") for g in opinion.unsure],
                         "questions were left open")
    findings += _limited([about("REVIEW_UNDECIDED", g, "it could not be determined whether the contract agrees") for g in opinion.unclear],
                         "answers could not be compared")
    if opinion.obsolete:
        findings.append(Finding("INFO", "REVIEW_OBSOLETE", f"{name}: {len(opinion.obsolete)} answer(s) are about another interface and were not used"))

    explorer.questions = [g.question for g in opinion.usable]
    explorer.facts = [facts_of(g.question, explorer.settled(g.question, g.answer)) for g in opinion.usable if g.answer is not None]
    coverage, late = Coverage(), False
    for mutant in mutants:
        verdict = harmless.get(mutant.id)
        if verdict is None and budget.left_ms() == 0:
            late, verdict = True, "undecided"
        if verdict is None:
            separated = explorer.separate(mutant, extend=False)
            if isinstance(separated, int):
                coverage.separated[mutant.id] = separated
                continue
            verdict = separated
            if verdict != "undecided":
                harmless[mutant.id] = verdict
        getattr(coverage, verdict).append(mutant.id)
    if coverage.undecided:
        by_id = {m.id: m for m in mutants}
        some = "; ".join(f"{m.owner}: {m.after}"[:160] for m in (by_id[i] for i in coverage.undecided[:3]))
        findings.append(Finding(
            "ERROR", "REVIEW_UNDECIDED" if late else "REVIEW_INCOMPLETE",
            f"{name}: the answers do not rule out {len(coverage.undecided)} of {len(mutants)} contracts that are almost like this one, such as {some}. "
            + ("The time limit was reached; raise --plugin-timeout-ms" if late else "Run zeta review ask to get the missing questions")))
    try:
        missing = open_ends(explorer, opinion.usable)
    except Undecided as exc:
        findings.append(Finding("ERROR", "REVIEW_UNDECIDED", f"{name}: {exc}"))
    else:
        if missing:
            findings.append(Finding("ERROR", "REVIEW_INCOMPLETE", f"{name}: nothing was said about {len(missing)} basic point(s): {'; '.join(missing[:5])}"))
    report = {
        "name": name, "keys": sorted({s.key for s in now.sessions if s.key is not None}), "sessions": [s.digest for s in now.sessions],
        "answers": len(now.given), "revised": now.revised, "ruled_out": len(coverage.separated),
        "same_meaning": len(coverage.equivalent), "no_meaning": len(coverage.undefined), "not_ruled_out": len(coverage.undecided),
        "complete": not any(f.severity == "ERROR" for f in findings),
    }
    return report, findings


def _disagreements(explorer: Explorer, opinions: list[Opinion]) -> list[Finding]:
    """The same question, two people, two answers. Then the requirement is unclear, whatever the contract says."""
    said: dict[str, list[tuple[str, Given]]] = {}
    for opinion in opinions:
        for given in opinion.standing.given:
            q, answer = given.question, given.answer
            if isinstance(q, (Matters, Changes, Decides)) and answer is not None:
                # A later deck may ask only a subset. Compare the shared paths separately.
                for path in q.paths:
                    if isinstance(q, Matters) and q.function in explorer.models:
                        seen = explorer.influence.mentions(q.function)
                        if path in seen.copied and path not in seen.ensures:
                            continue
                    part = replace(q, paths=[path])
                    fields = {k: getattr(answer, k) & {path} for k in ("matters", "limited", "changes", "decides")}
                    item = Given(question_id(part), part, replace(answer, **fields), given.note)
                    said.setdefault(item.id, []).append((opinion.standing.name, item))
                continue
            said.setdefault(given.id, []).append((opinion.standing.name, given))
    findings = []
    for entries in said.values():
        answers = {name: says(g.question, g.answer) for name, g in entries if g.answer is not None}
        meant = {says(g.question, explorer.settled(g.question, g.answer) if fits(explorer, g.question, g.answer) else g.answer)
                 for _, g in entries if g.answer is not None}
        if len(meant) > 1:
            question = entries[0][1].question
            findings.append(Finding("ERROR", "REVIEWERS_DISAGREE", f"{describe(question)}: " + "; ".join(f"{n}: {t}" for n, t in answers.items()),
                                    function=question.function))
    return _limited(findings, "questions were answered differently")


def human_review(ctx: PluginContext) -> PluginOutput:
    """Built-in plugin `human-review`."""
    assert ctx.review is not None  # guaranteed by PluginConfig.names()
    return check(ctx.program, ctx.review.record, reviewers=ctx.review.reviewers, signers=ctx.review.signers, budget=ctx.budget)


# ---------------------------------------------------------------------------
# What to ask next
# ---------------------------------------------------------------------------


def unhinted(question: Question) -> Question:
    """The outcomes to choose from in an order that says nothing about which of them the contract permits."""
    if not isinstance(question, Choice):
        return question
    options = sorted(question.options, key=lambda o: hashlib.sha256(json.dumps(with_text_keys([question.function, question.inputs, o]), sort_keys=True).encode()).hexdigest())
    return Choice(question.function, question.inputs, options)


@dataclass
class Deck:
    questions: list[Question]
    contract_sha256: str
    follows: list[str]
    new: int
    again: int  # earlier answers that no longer agree with the contract, or were open
    decoys: int  # earlier answers that do agree, asked again so that "again" gives nothing away
    kept: int  # earlier answers that are still good
    undecided: list[str]  # near misses for which no question was found


def deck(program: Program, record: Optional[Record] = None, reviewer: str = "", examples: Optional[dict[str, Env]] = None) -> Deck:
    """The questions one person still has to answer for this contract."""
    explorer = Explorer(contract_items(program), examples=examples)
    mutants = near_misses(explorer.items)
    who = person(reviewer)
    sessions = record.people().get(who, []) if record is not None else []
    opinion = opinion_of(explorer, standing(sessions)) if sessions else None
    kept = opinion.usable if opinion is not None else []
    again = [*opinion.against, *opinion.unsure, *opinion.unclear] if opinion is not None else []
    for given in kept:
        assert given.answer is not None
        explorer.add(given.question, explorer.settled(given.question, given.answer))
    explorer.answered, explorer.again = len(kept), [g.question for g in again]
    explorer.start()
    coverage = explorer.explore(mutants)
    chosen = explorer.smallest_set(mutants, coverage)
    def _reask_question(g: Given) -> Question:
        # If a previously deterministic Case now admits multiple outcomes under a revised contract,
        # upgrade the re-asked question to a Choice so the reviewer can confirm non-determinism
        # instead of deadlocking on Case.
        if (
            isinstance(g.question, Case)
            and g.answer is not None
            and g.answer.allowed
            and g.answer.outcome is not None
            and fits(explorer, g.question, g.answer)
            and explorer._accepts(g.question.function, g.question.inputs) is True
            and explorer._permits(g.question.function, g.question.inputs, flat(g.answer.outcome)) is True
        ):
            alt = explorer.also_permitted(Fact("case", g.question.function, g.question.inputs, True, g.answer.outcome, g.answer.open))
            if alt is not None:
                asked_pair = explorer.ask(g.question.function, g.question.inputs)
                if asked_pair is not None and isinstance(asked_pair[0], Choice):
                    opts = list(asked_pair[0].options)
                    if g.answer.outcome not in opts:
                        opts.insert(0, g.answer.outcome)
                    return unhinted(Choice(g.question.function, g.question.inputs, opts))
                return unhinted(Choice(g.question.function, g.question.inputs, [g.answer.outcome, alt]))
        return g.question

    known = {g.id for g in kept}
    asked = {question_id(q): q for g in again for q in [_reask_question(g)]}
    fresh = {question_id(q): q for q in (unhinted(explorer.questions[i]) for i in chosen if question_id(explorer.questions[i]) not in known)}
    names = {it: i for i, it in enumerate(explorer.models)}
    digest = contract_sha256(program)

    def mixed(question: Question) -> str:
        """A fixed order that depends on nothing a reviewer could use as a hint."""
        return hashlib.sha256(f"{digest}|{who}|{question_id(question)}".encode()).hexdigest()

    decoys = {}
    if asked:
        old = sorted((g for g in kept if not isinstance(g.question, GENERAL)), key=lambda g: mixed(g.question))
        decoys = {g.id: g.question for g in old[:max(2, len(asked))]}
    kinds = {Matters: 0, Changes: 1, Decides: 2, Case: 3, Choice: 3, Limit: 4, Span: 5, Reach: 6, Compared: 7}
    questions = sorted({**decoys, **asked, **fresh}.values(), key=lambda q: (names[q.function], kinds[type(q)], mixed(q)))
    by_id = {m.id: m for m in mutants}
    return Deck(questions, digest, standing(sessions).latest if sessions else [], len(fresh.keys() - asked.keys()), len(asked), len(decoys),
                len(kept) - len(decoys), [f"{by_id[i].owner}: {by_id[i].after}" for i in coverage.undecided])

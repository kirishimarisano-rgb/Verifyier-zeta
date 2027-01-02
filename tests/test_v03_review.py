"""v0.3: reviews by people. Whatever is wrong with a record, a key or a contract, the answer has to be FAIL."""

from __future__ import annotations

import base64
import hashlib
import json
import re
import shutil
import subprocess
import sys
from dataclasses import replace
from pathlib import Path

import pytest
import z3

from v03_shared import ACCOUNT, BODY, SPEC, all_rules, doubt_the_meaning, ideal, load, pems, project, questions, rules, run, session, write_signers  # noqa: F401
from zeta import keys, review, review_page
from zeta.ast_nodes import Program
from zeta.edges import Edges
from zeta.interp import Undecided
from zeta.keys import RECEIPT_DOMAIN, REVIEW_DOMAIN, load_signers, new_key, valid
from zeta.mutate import contract_items, edit_mutants
from zeta.registry import ReviewError
from zeta.review import Record, check, deck, make_session, read_record, record_text, sign
from zeta.scenes import Answer, Case, Changes, Choice, Compared, Decides, Explorer, Limit, Matters, Reach, Span, flat, get

ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------------------
# The verdict
# ---------------------------------------------------------------------------


def test_a_complete_review_passes(session, questions):
    output = check(SPEC, Record((session,)))
    assert not output.findings
    report = output.details["reviewers"][0]
    assert report["complete"] and report["not_ruled_out"] == 0
    assert report["ruled_out"] + report["same_meaning"] + report["no_meaning"] == output.details["near_misses"] > 50
    assert {type(q) for q in questions} >= {Case, Limit}


def test_every_question_is_needed(session, questions):
    for i in range(len(questions)):
        shorter = make_session("Ming", session.contract_sha256, [(g.question, g.answer) for j, g in enumerate(session.given) if j != i])
        assert "REVIEW_INCOMPLETE" in rules(check(SPEC, Record((shorter,)))), review.describe(questions[i])


def test_answers_for_the_right_contract_refuse_every_near_miss(session):
    """The point of the whole thing: the reviewer knows what they want, and the contract says something else."""
    mutants = list(edit_mutants(contract_items(SPEC)))
    explorer, checked = Explorer(contract_items(SPEC)), 0
    for mutant in mutants[::9]:
        twins = {"withdraw": explorer._twin(explorer.models["withdraw"], mutant.items)}
        if explorer._same_meaning(explorer.models["withdraw"], twins["withdraw"]):
            continue
        assert rules(check(Program(mutant.items), Record((session,)))), (mutant.before, mutant.after)
        checked += 1
    assert checked >= 5


@pytest.mark.parametrize("change, rule", [
    (lambda q, a: Answer(not a.allowed) if isinstance(q, Case) and not a.allowed else None, "REVIEW_DISAGREES"),
    (lambda q, a: Answer(False) if isinstance(q, Case) and a.allowed else None, "REVIEW_DISAGREES"),
    (lambda q, a: replace(a, outcome={**a.outcome, "result": not a.outcome["result"]}) if isinstance(q, Case) and a.allowed else None, "REVIEW_DISAGREES"),
    (lambda q, a: replace(a, open=frozenset({("result",)})) if isinstance(q, Case) and a.allowed else None, "REVIEW_DISAGREES"),
    (lambda q, a: replace(a, high=499) if isinstance(q, Limit) and a.high == 500 else None, "REVIEW_DISAGREES"),
    (lambda q, a: replace(a, high=None) if isinstance(q, Limit) and a.high == 500 else None, "REVIEW_DISAGREES"),
    (lambda q, a: "unsure" if isinstance(q, Case) else None, "REVIEW_UNSURE"),
])
def test_one_different_answer_blocks(session, change, rule):
    answers, changed = [], False
    for g in session.given:
        new = None if changed else change(g.question, g.answer)
        changed = changed or new is not None
        answers.append((g.question, g.answer if new is None else None if new == "unsure" else new))
    if not changed:  # the deck needed no such question: ask one
        explorer = Explorer(contract_items(SPEC))
        inputs = {"a": {"balance": 9, "open": True}, "amount": 3}
        question = Limit("withdraw", inputs, ("amount",)) if "high" in change.__code__.co_names or 499 in change.__code__.co_consts else Case(
            "withdraw", inputs if rule != "REVIEW_DISAGREES" or change(Case("withdraw", inputs), Answer(False)) is None else {**inputs, "amount": 0})
        reply = explorer.reply(question)
        new = change(question, reply) or Answer(True, {"result": False, "mut": {"a": question.inputs["a"]}})
        assert new != reply
        answers.append((question, None if new == "unsure" else new))
    assert rule in rules(check(SPEC, Record((make_session("Ming", session.contract_sha256, answers),))))


def test_a_contract_that_permits_more_than_the_reviewer_said_is_refused(session):
    loose = load(ACCOUNT.replace("!result ==> a.balance == old(a.balance);", "") + ";")
    output = check(loose, Record((session,)))
    assert "REVIEW_DISAGREES" in rules(output)


def test_a_clause_that_nobody_was_asked_about_is_noticed(session):
    """A hidden exception has to be written down in the contract, and then its near misses need an answer."""
    hidden = load(ACCOUNT.replace("result == (old(a.open) && amount <= old(a.balance));",
                                  "result == (old(a.open) && (amount <= old(a.balance) || amount == 437));") + ";")
    assert "REVIEW_INCOMPLETE" in rules(check(hidden, Record((session,))))


def test_answers_about_another_interface_are_not_used(session):
    renamed = load(ACCOUNT.replace("fn withdraw", "fn take") + ";")
    output = check(renamed, Record((session,)))
    assert "REVIEW_INCOMPLETE" in rules(output) and any(f.rule == "REVIEW_OBSOLETE" for f in output.findings)


def test_an_answer_without_an_outcome_is_not_ignored(session):
    """`allowed` alone does not say enough to be used, but it can still contradict the contract."""
    for amount, rule in ((0, {"REVIEW_DISAGREES", "REVIEW_TOO_FEW"}), (3, set())):
        question = Case("withdraw", {"a": {"balance": 9, "open": True}, "amount": amount})
        more = make_session("Ming", session.contract_sha256, [(question, Answer(True))])
        assert rules(check(SPEC, Record((session, more)))) == rule


def test_what_was_said_about_the_input_survives_another_result_type(session):
    """The function now returns a number. "Yes" as an outcome says nothing about that, but 500 still has to be accepted."""
    changed = ACCOUNT.replace("-> bool", "-> int").replace("result ==>", "result == 1 ==>").replace("!result == 1", "result != 1").replace(
        "result == (old(a.open) && amount <= old(a.balance));", "result == 1 || result == 0; (result == 1) == (old(a.open) && amount <= old(a.balance));")
    same, stricter = load(changed + ";"), load(changed.replace("amount <= 500", "amount <= 499") + ";")
    said = [(g.question, g.answer) for g in session.given if isinstance(g.question, Case)]
    said.append((Case("withdraw", {"a": {"balance": 900, "open": True}, "amount": 500}), Answer(True, {"result": True, "mut": {"a": {"balance": 400, "open": True}}})))
    record = Record((make_session("Ming", session.contract_sha256, said),))
    assert "REVIEW_DISAGREES" not in rules(check(same, record))
    assert "REVIEW_DISAGREES" in rules(check(stricter, record))


def test_a_contract_without_a_meaning_is_refused():
    """A real miss of the benchmark: nothing says that the size stays, so `a.items[old(a.next)]` may lie outside. The audit finds
    that, and the near misses are just as meaningless. A review that skips them all would be complete."""
    text = """struct Ring { items: Array<i64>, next: int, }
fn push(mut a: Ring, x: i64) -> bool requires { 0 <= a.next; a.next < len(a.items); }
    ensures { result; KEEPS a.items[old(a.next)] == x; 0 <= a.next; a.next < len(a.items); };"""
    good, bad = load(text.replace("KEEPS", "len(a.items) == old(len(a.items));")), load(text.replace("KEEPS", ""))
    for program, expected in ((good, False), (bad, True)):
        asked, explorer = deck(program), Explorer(contract_items(good))
        output = check(program, Record((make_session("Ming", asked.contract_sha256, [(q, explorer.reply(q)) for q in asked.questions]),)))
        assert ("REVIEW_NO_MEANING" in rules(output)) == expected


def test_a_contract_that_may_have_no_meaning_is_refused_too(monkeypatch):
    program = load("fn first(a: Array<i64>) -> i64 requires { len(a) >= 1; } ensures { result == a[0]; };")
    asked, itself = deck(program), Explorer(contract_items(program))
    record = Record((make_session("Ming", asked.contract_sha256, [(q, itself.reply(q)) for q in asked.questions]),))
    assert not check(program, record).findings
    doubt_the_meaning(monkeypatch)
    assert any(f.rule == "REVIEW_NO_MEANING" and f.severity == "ERROR" and "cannot rule out" in f.message for f in check(program, record).findings)


def test_an_undecided_solver_never_passes(session, monkeypatch):
    monkeypatch.setattr(Explorer, "_attempts", lambda *a: z3.unknown)
    monkeypatch.setattr("zeta.scenes.find", lambda *a: z3.unknown)
    assert "REVIEW_UNDECIDED" in rules(check(SPEC, Record((session,))))


def test_an_empty_time_budget_never_passes(session):
    assert "REVIEW_UNDECIDED" in rules(check(SPEC, Record((session,)), budget=review.Budget(0)))


SALE = """
struct Buyer { id: i64, country: u32, age: u32, blocked: bool, }
fn sell(b: Buyer, amount: i64) -> bool
    requires { amount >= 0; }
    ensures { result == (RULES); };
"""


def test_checking_an_input_is_not_using_it():
    """The contract knows which actions exist and then ignores the action. A real miss of the benchmark."""
    source = """fn allowed(role: u32, action: u32) -> bool requires { role <= 2; action <= 3; }
        ensures { result == (role == 2 || role == 1 && action <= 1); };"""
    meant, wrong = load(source), load(source.replace("role == 1 && action <= 1", "role == 1"))
    asked, person = deck(wrong), Explorer(contract_items(meant))
    general = [(q, person.reply(q)) for q in asked.questions if isinstance(q, Matters)]
    assert [a.matters for _, a in general] == [{("role",), ("action",)}]
    findings = check(wrong, Record((make_session("Ming", asked.contract_sha256, general),))).findings
    assert any("says that action can change what comes out, but in this contract it never does" in f.message for f in findings)


@pytest.mark.parametrize("rule, forgotten", [
    ("b.country != 7", "b.country"), ("b.age >= 18", "b.age"), ("b.country == 1", "b.country"), ("!b.blocked", "b.blocked"),
])
def test_a_rule_that_nobody_wrote_down(rule, forgotten):
    """Nothing in the contract hints at the rule, and no question shows the one country that is special."""
    meant, wrong = load(SALE.replace("RULES", f"amount <= 500 && {rule}")), load(SALE.replace("RULES", "amount <= 500"))
    person = Explorer(contract_items(meant))
    asked = deck(wrong)
    general = [q for q in asked.questions if isinstance(q, Matters)]
    assert len(general) == 1 and len(general[0].paths) == 5
    said = [(q, person.reply(q)) for q in asked.questions]
    findings = check(wrong, Record((make_session("Ming", asked.contract_sha256, said),))).findings
    assert any(f.rule == "REVIEW_DISAGREES" and f"says that {forgotten} can change what comes out, but in this contract it never does" in f.message for f in findings)
    right = Explorer(contract_items(wrong))
    assert not check(wrong, Record((make_session("Ming", asked.contract_sha256, [(q, right.reply(q)) for q in asked.questions]),))).findings


def test_a_contract_that_looks_at_something_it_should_not(session):
    """The other way round, and nobody can leave the question out."""
    picky = load(SALE.replace("RULES", "amount <= 500 && b.age >= 18"))
    asked, explorer = deck(picky), Explorer(contract_items(picky))
    said = [(q, explorer.reply(q)) for q in asked.questions]
    general, answer = next((q, a) for q, a in said if isinstance(q, Matters))
    assert answer.matters == {("b", "age"), ("amount",)} and not answer.limited

    def findings(answers):
        return check(picky, Record((make_session("Ming", asked.contract_sha256, answers),))).findings

    others = [(q, a) for q, a in said if q is not general]
    assert not findings(said)
    changed = findings([*others, (general, replace(answer, matters=frozenset({("amount",)}), limited=frozenset({("b", "country")})))])
    assert any("says that b.age cannot change what comes out, but in this contract it does" in f.message
               and "says that some values of b.country are not valid, but this contract accepts all of them" in f.message for f in changed)
    assert any(f.rule == "REVIEW_INCOMPLETE" and "whether these make a difference: amount, b.age, b.blocked, b.country, b.id" in f.message for f in findings(others))
    assert "REVIEW_UNSURE" in {f.rule for f in findings([*others, (general, None)])}


TICKET = load("""
fn enter(age: u32, zone: u32, day: i64) -> bool
    requires { zone <= 3; day >= 1; }
    ensures { result == (age >= 18 && day <= 365 && day != 100 && (zone != 3 || age >= 21)); };
""")


@pytest.mark.parametrize("rule", ["b.country != 8", "amount % 10 == 0", "amount <= 300 || b.age >= 21", "b.country != 3 || amount <= 50"])
def test_one_more_rule_that_nobody_wrote_down(rule):
    """The contract uses every input, and it is still incomplete. Only a case that is borderline in every way shows it."""
    written = "amount <= 500 && b.age >= 18 && b.country != 7 && !b.blocked && b.score > 20 && b.id > 0"
    sale = SALE.replace("blocked: bool,", "blocked: bool, score: u32,")
    meant, wrong = load(sale.replace("RULES", f"{written} && ({rule})")), load(sale.replace("RULES", written))
    person, itself, asked = Explorer(contract_items(meant)), Explorer(contract_items(wrong)), deck(wrong)
    spans = [q for q in asked.questions if isinstance(q, Span) and q.inputs]
    assert {".".join(q.path) for q in spans} == {"amount", "b.age", "b.country", "b.score", "b.id"} and len(asked.questions) <= 20
    assert all((q.inputs["amount"], q.inputs["b"]["age"], q.inputs["b"]["score"]) == (500, 18, 21) for q in spans)

    def verdict(who):
        return rules(check(wrong, Record((make_session("Ming", asked.contract_sha256, [(q, who.reply(q)) for q in asked.questions]),))))

    assert "REVIEW_DISAGREES" in verdict(person) and not verdict(itself)


@pytest.mark.parametrize("rule, exception, value", [
    ("b.country != 3", "amount <= 50", {"country": 3}), ("b.age >= 18", "b.country == 1", {"age": 17}), ("!b.blocked", "amount <= 20", {"blocked": 1}),
])
def test_a_rule_that_is_too_strict(rule, exception, value):
    """The contract always refuses country 3. The person knows an exception, and no near miss of the contract hints at it."""
    wrong, meant = (load(SALE.replace("RULES", f"amount <= 500 && {r}")) for r in (rule, f"({rule} || {exception})"))
    person, itself, asked = Explorer(contract_items(meant)), Explorer(contract_items(wrong)), deck(wrong)
    ((name, special),) = value.items()
    loose = [q for q in asked.questions if isinstance(q, Span) and not q.inputs]
    assert ("b", name) in {q.path for q in loose}
    told = [(q, person.reply(q)) for q in asked.questions]
    assert Edges.claims(next(a for q, a in told if q in loose and q.path == ("b", name)), special, [0, 1] if name == "blocked" else None)
    found = check(wrong, Record((make_session("Ming", asked.contract_sha256, told),))).findings
    assert any(f.rule == "REVIEW_DISAGREES" and f"the values of b.{name} for which sell can say yes at all" in f.message for f in found)
    right = [(q, itself.reply(q)) for q in asked.questions]
    assert not check(wrong, Record((make_session("Ming", asked.contract_sha256, right),))).findings
    left_out = [(q, a) for q, a in right if not (q in loose and q.path == ("b", name))]
    assert "REVIEW_INCOMPLETE" in rules(check(wrong, Record((make_session("Ming", asked.contract_sha256, left_out),))))


def test_a_question_that_is_not_borderline_does_not_count():
    """Whoever writes the questions could ask about a harmless situation instead. The check finds out."""
    asked, explorer = deck(TICKET), Explorer(contract_items(TICKET))
    said = [(q, explorer.reply(q)) for q in asked.questions]
    spans = [(q, a) for q, a in said if isinstance(q, Span) and q.inputs]
    assert {q.path: q.values for q, _ in spans} == {("age",): None, ("day",): None, ("zone",): [0, 1, 2, 3, 4, 5, 6]}

    def findings(changed):
        rest = [(q, a) for q, a in said if not (isinstance(q, Span) and q.inputs)]
        return check(TICKET, Record((make_session("Ming", asked.contract_sha256, [*rest, *((q, explorer.reply(q)) for q in changed)]),))).findings

    assert not findings([q for q, _ in spans])
    for question, _ in spans:
        others = [q for q, _ in spans if q is not question]
        harmless = replace(question, inputs={"age": 50, "zone": 1, "day": 30})
        # Everybody of 18 is refused in zone 3 anyway, so "never" is a true answer that says nothing about other rules.
        refused = replace(question, inputs={"age": 18, "zone": 3, "day": 365})
        # Both limits are missed by one. That is borderline too, but "never" is the true answer again.
        missed = replace(question, inputs={**question.inputs, "age": 17, "day": 366})
        for bad in ([], [harmless], [refused], [missed], [replace(question, values=question.values[:-1])] if question.values else [replace(question, values=[17, 18, 19])]):
            found = findings([*others, *bad])
            assert {f.rule for f in found} == {"REVIEW_INCOMPLETE", "REVIEW_TOO_FEW"} and any(
                f"the values of {question.path[0]} for which enter(" in f.message for f in found), (question, bad)


def test_no_limit_means_as_far_as_the_system_can_store_it():
    program = load("fn f(x: i64, y: i64) -> bool ensures { result == (x + 5 >= y && x <= 9223372036854775000 && y >= 3); };")
    asked, explorer = deck(program), Explorer(contract_items(program))
    for low, high, good in ((-2, None, False), (-2, 9223372036854775000, True), (-2, 10**14, False), (None, None, False), (-1, None, False)):
        x = next(q for q in asked.questions if isinstance(q, Span) and q.path == ("x",) and q.inputs)
        said = [(q, Answer(True, low=low, high=high) if q is x else explorer.reply(q)) for q in asked.questions]
        assert x.inputs == {"x": -2, "y": 3}
        assert ("REVIEW_DISAGREES" not in rules(check(program, Record((make_session("Ming", asked.contract_sha256, said),))))) == good, (low, high)


def test_a_doubt_about_borderline_cases_blocks(monkeypatch):
    asked, explorer = deck(TICKET), Explorer(contract_items(TICKET))
    record = Record((make_session("Ming", asked.contract_sha256, [(q, explorer.reply(q)) for q in asked.questions]),))
    assert not check(TICKET, record).findings
    for name, broken in (("line", lambda *a, **k: (_ for _ in ()).throw(Undecided("no idea"))), ("corners", lambda *a: (_ for _ in ()).throw(Undecided("no idea"))),
                         ("agrees", lambda *a: None)):
        with monkeypatch.context() as m:
            m.setattr(Edges, name, broken)
            assert "REVIEW_UNDECIDED" in rules(check(TICKET, record)), name


def test_after_a_change_the_borderline_questions_are_new():
    """18 becomes 21: what was said about people of 18 no longer shows the limit."""
    new = load("fn enter(age: u32, zone: u32, day: i64) -> bool requires { zone <= 3; day >= 1; } ensures { result == (age >= 21 && day <= 365 && (zone != 3 || age >= 23)); };")
    asked, explorer = deck(TICKET), Explorer(contract_items(TICKET))
    record = Record((make_session("Ming", asked.contract_sha256, [(q, explorer.reply(q)) for q in asked.questions]),))
    again = [q for q in deck(new, record, "Ming").questions if isinstance(q, Span)]
    assert {q.path for q in again if q.inputs and q.inputs["age"] == 21 and q.inputs["day"] == 365} == {("age",), ("zone",), ("day",)}


@pytest.mark.parametrize("question, answer", [
    ({"values": None}, {"allowed": True, "low": 1, "high": 5}),
    ({"values": None}, {"allowed": True, "low": 1, "high": 5, "gaps": [1]}),
    ({"values": None}, {"allowed": True, "low": 1, "high": 5, "gaps": [3, 3]}),
    ({"values": None}, {"allowed": True, "low": 1, "high": 5, "gaps": [9]}),
    ({"values": None}, {"allowed": True, "low": 5, "high": 1, "gaps": []}),
    ({"values": None}, {"allowed": False, "gaps": []}),
    ({"values": None}, {"other": False}),
    ({"values": None}, {"other": True, "allowed": True}),
    ({"values": None}, {"values": [1]}),
    ({"values": [1, 2]}, {"values": [3]}),
    ({"values": [1, 2]}, {"other": True}),
    ({"values": [1, 2]}, {"allowed": True, "low": 1, "high": 2, "gaps": []}),
    ({"values": []}, {"values": []}),
    ({}, {"other": True}),
])
def test_odd_statements_about_borderline_cases_are_refused(question, answer):
    base = {"kind": "span", "function": "f", "inputs": {"x": 1}, "path": ["x"]}

    def read(q, a):
        payload = {"schema_version": "zeta-review-session-v0.3", "reviewer": "Ming", "date": "2026-12-31", "contract_sha256": "0" * 64, "words_sha256": None,
                   "follows": [], "answers": [{"question": q, "answer": a}]}
        given = review.read_session({"payload": json.dumps(payload)}, "test").given[0]
        assert review.answer_to_dict(given.question, given.answer) == a and given.question.to_dict() == q
        return given

    with pytest.raises(ReviewError):
        read({**base, **question}, answer)
    assert read({**base, "values": None}, {"allowed": True, "low": None, "high": 5, "gaps": [-3, 4]}).answer.gaps == {-3, 4}
    assert read({**base, "values": [1, 2]}, {"values": [2]}).answer.values == {2} and read({**base, "values": None}, {"other": True}).answer.other
    assert not read({**base, "values": None}, {"allowed": False}).answer.allowed


def test_a_new_input_is_asked_about_alone():
    old, new = load(SALE.replace("RULES", "amount <= 500")), load(SALE.replace("RULES", "amount <= 500").replace("amount: i64", "amount: i64, vip: bool"))
    asked, explorer = deck(old), Explorer(contract_items(old))
    record = Record((make_session("Ming", asked.contract_sha256, [(q, explorer.reply(q)) for q in asked.questions]),))
    assert [q.paths for q in deck(new, record, "Ming").questions if isinstance(q, Matters)] == [[("vip",)]]


def test_two_people_may_see_a_copied_value_differently():
    program = load("fn note(id: i64, x: i64) -> i64 ensures { result == id; };")
    asked, explorer = deck(program), Explorer(contract_items(program))
    sessions = []
    for name, matters in (("Ming", {("id",)}), ("Lea", set())):
        said = [(q, Answer(True, matters=frozenset(matters)) if isinstance(q, Matters) else explorer.reply(q)) for q in asked.questions]
        sessions.append(make_session(name, asked.contract_sha256, said))
    assert not check(program, Record(tuple(sessions)), reviewers=2).findings


@pytest.mark.parametrize("question, answer", [
    ({"kind": "matters", "function": "f", "paths": []}, {"matters": [], "limited": []}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["x"]]}, {"matters": [], "limited": []}),
    ({"kind": "matters", "function": "f", "paths": [["x"]], "more": 1}, {"matters": [], "limited": []}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, {"matters": [["z"]], "limited": []}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, {"matters": [["x"], ["x"]], "limited": []}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, {"matters": [["x"]], "limited": [["x"]]}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, {"matters": [["x"]]}),
    ({"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, {"allowed": True}),
])
def test_odd_statements_about_differences_are_refused(question, answer):
    payload = {"schema_version": "zeta-review-session-v0.3", "reviewer": "Ming", "date": "2026-12-30", "contract_sha256": "0" * 64, "words_sha256": None,
               "follows": [], "answers": [{"question": question, "answer": answer}]}
    with pytest.raises(ReviewError):
        review.read_session({"payload": json.dumps(payload)}, "test")
    payload["answers"] = [{"question": {"kind": "matters", "function": "f", "paths": [["x"], ["y"]]}, "answer": {"matters": [["y"]], "limited": [["x"]]}}]
    answer = review.read_session({"payload": json.dumps(payload)}, "test").given[0].answer
    assert answer.matters == {("y",)} and answer.limited == {("x",)}


def test_codes_have_to_be_listed():
    program = load("fn next(state: u32) -> u32 requires { state <= 2; } ensures { result == state + 1; };")
    asked = deck(program).questions
    assert any(isinstance(q, Reach) for q in asked)
    full = ideal(program, asked)
    assert not check(program, Record((full,))).findings
    without = make_session("Ming", full.contract_sha256, [(g.question, g.answer) for g in full.given if not isinstance(g.question, Reach)])
    assert "REVIEW_INCOMPLETE" in rules(check(program, Record((without,))))


def test_several_right_outcomes():
    program = load("fn pick(x: i64) -> i64 requires { x > 0; x < 100; } ensures { result == x || result == 0 - x; };")
    asked = deck(program).questions
    assert any(isinstance(q, Choice) for q in asked)
    full = ideal(program, asked)
    assert not check(program, Record((full,))).findings
    strict = load("fn pick(x: i64) -> i64 requires { x > 0; x < 100; } ensures { result == x; };")
    assert "REVIEW_DISAGREES" in rules(check(strict, Record((full,))))


def everyday(answer: Answer) -> Answer:
    """What people say who do not know where a 64-bit number ends."""
    return replace(answer, high=None) if answer.high is not None and answer.high > 10**15 else answer


def test_nobody_has_to_know_how_large_a_number_can_get():
    """The transfer of the examples: whoever says "no upper limit" must be able to approve it, and to refuse a wrong one."""
    source = (ROOT / "examples/bank_transfer.zeta.spec").read_text(encoding="utf-8")
    good, bad = load(source), load(source.replace("to + amount <= 9223372036854775807", "to + amount < 9223372036854775807"))
    explorer, asked = Explorer(contract_items(good)), deck(good).questions
    given = [(q, everyday(explorer.reply(q))) for q in asked]
    assert any(isinstance(q, Limit) and a.high is None for q, a in given)
    ming = make_session("Ming", review.contract_sha256(good), given)
    assert not check(good, Record((ming,))).findings
    assert "REVIEW_DISAGREES" in rules(check(bad, Record((ming,))))
    # Lan worked it out. The two agree.
    lan = make_session("Lan", review.contract_sha256(good), [(q, explorer.reply(q)) for q in asked])
    assert not check(good, Record((ming, lan)), reviewers=2).findings
    # Kim knows of a limit. The two do not agree.
    kim = make_session("Kim", review.contract_sha256(good), [(q, replace(a, high=10**9) if isinstance(q, Limit) and a.high is None else a) for q, a in given])
    assert "REVIEWERS_DISAGREE" in rules(check(good, Record((ming, kim)), reviewers=2))


# ---------------------------------------------------------------------------
# Several people, several sessions
# ---------------------------------------------------------------------------


def test_reviewers_are_counted_as_people(session, questions):
    second = ideal(SPEC, questions, "Lan")
    again = ideal(SPEC, questions, "  MING ", date="2026-12-31")
    assert "REVIEW_TOO_FEW" in rules(check(SPEC, Record((session,)), reviewers=2))
    assert "REVIEW_TOO_FEW" in rules(check(SPEC, Record((session, again)), reviewers=2))
    assert not check(SPEC, Record((session, second)), reviewers=2).findings


@pytest.mark.parametrize("name", ["LAN", " Lan ", "Lan\u200b", "\uff2can", "L\u00adan"])
def test_another_spelling_is_not_another_person(session, questions, name):
    twice = Record((session, ideal(SPEC, questions, "Lan"), ideal(SPEC, questions, name)))
    assert len(twice.people()) == 2 and "REVIEW_TOO_FEW" in rules(check(SPEC, twice, reviewers=3))


def test_accents_in_two_encodings_are_one_name_and_nothing_is_no_name(questions):
    assert keys.person("Ren\u00e9") == keys.person("Rene\u0301") != keys.person("Rene")
    with pytest.raises(ReviewError):
        ideal(SPEC, questions, "\u200b ")


def test_every_reviewer_counts_even_if_enough_others_agree(session):
    q = session.given[0].question
    wrong = make_session("Lan", session.contract_sha256, [(q, None)])
    assert "REVIEW_UNSURE" in rules(check(SPEC, Record((session, wrong)), reviewers=1))


def test_disagreeing_reviewers_are_reported_as_such(session):
    limit = Limit("withdraw", {"a": {"balance": 5, "open": True}, "amount": 3}, ("amount",))
    one = make_session("Ming", session.contract_sha256, [(limit, Answer(True, low=1, high=500))])
    two = make_session("Lan", session.contract_sha256, [(limit, Answer(True, low=0, high=500))])
    found = [f for f in check(SPEC, Record((one, two))).findings if f.rule == "REVIEWERS_DISAGREE"]
    assert len(found) == 1 and "Ming: from 1 to 500" in found[0].message and "Lan: from 0 to 500" in found[0].message


def test_changed_answers_keep_their_history(session):
    limit = Limit("withdraw", {"a": {"balance": 5, "open": True}, "amount": 3}, ("amount",))
    wrong = make_session("Ming", session.contract_sha256, [(limit, Answer(True, low=0, high=500))])
    right = make_session("Ming", session.contract_sha256, [(limit, Answer(True, low=1, high=500))], follows=[wrong.digest])
    assert "REVIEW_DISAGREES" in rules(check(SPEC, Record((session, wrong))))
    output = check(SPEC, Record((session, wrong, right)))
    assert not output.findings and output.details["reviewers"][0]["revised"] == 1
    assert "REVIEW_HISTORY_MISSING" in rules(check(SPEC, Record((session, right))))
    unordered = make_session("Ming", session.contract_sha256, [(limit, Answer(True, low=1, high=500))])
    assert "REVIEW_CONTRADICTION" in rules(check(SPEC, Record((session, wrong, unordered))))


def test_only_the_difference_is_asked_after_a_change(session, questions):
    record = Record((session,))
    assert deck(SPEC, record, "ming").questions == []
    assert len(deck(SPEC, record, "Lan").questions) == len(questions)  # nobody inherits another person's answers
    changed = load(ACCOUNT.replace("amount <= 500", "amount <= 800") + ";")
    second = deck(changed, record, "Ming")
    assert 0 < second.new + second.again < len(questions) and second.kept > 0
    assert second.follows == [session.digest]
    if second.again:
        assert second.decoys > 0  # being asked again must not mean "you were wrong"
    more = ideal(changed, second.questions, follows=second.follows)
    assert not check(changed, Record((session, more))).findings
    assert rules(check(SPEC, Record((session, more))))  # and the old contract is not what they want any more


# ---------------------------------------------------------------------------
# Record files
# ---------------------------------------------------------------------------


def test_records_survive_a_round_trip(session, tmp_path):
    path = tmp_path / "r.zeta.review.json"
    path.write_text(record_text([session]), encoding="utf-8")
    record = review.load_record([path, path])
    assert record.sessions == (session,)  # the same session in two files counts once


def _payload(session, **changes) -> dict:
    return {**json.loads(session.payload), **changes}


@pytest.mark.parametrize("damage", [
    lambda b: b.update(extra=1), lambda b: b.pop("follows"), lambda b: b.update(schema_version="zeta-review-session-v9"),
    lambda b: b.update(reviewer="  "), lambda b: b.update(answers=[]), lambda b: b.update(follows=["abc"]), lambda b: b.update(contract_sha256="x"),
    lambda b: b.update(answers=b["answers"][:1] * 2), lambda b: b["answers"][0].update(answer={}), lambda b: b["answers"][0].update(answer={"unsure": False}),
    lambda b: b["answers"][0].update(answer={"allowed": 1}), lambda b: b["answers"][0].update(answer={"allowed": False, "outcome": {}}),
    lambda b: b["answers"][0]["question"].update(kind="other"), lambda b: b["answers"][0]["question"].update(kind=["case"]),
    lambda b: b["answers"][0]["question"].update(note="hm"), lambda b: b["answers"][0].update(note=5),
])
def test_malformed_sessions_are_refused(session, damage):
    body = _payload(session)
    damage(body)
    with pytest.raises(ReviewError):
        read_record(json.dumps({"schema_version": review.RECORD_VERSION, "sessions": [{"payload": json.dumps(body)}]}).encode(), "r")


@pytest.mark.parametrize("text", [
    "", "[]", '{"schema_version": "zeta-review-v0.3", "sessions": []}', '{"schema_version": "zeta-review-v9", "sessions": [{}]}',
    '{"schema_version": "zeta-review-v0.3", "schema_version": "zeta-review-v0.3", "sessions": [{}]}', "\udcff",
    '{"schema_version": "zeta-review-v0.3", "sessions": [{"payload": "{\\"a\\": 1, \\"a\\": 1}"}]}',
    '{"schema_version": "zeta-review-v0.3", "sessions": [{"payload": "{\\"a\\": 1.5}"}]}',
])
def test_malformed_records_are_refused(text):
    with pytest.raises(ReviewError):
        read_record(text.encode("utf-8", "surrogateescape"), "r")


# ---------------------------------------------------------------------------
# Signatures and signers
# ---------------------------------------------------------------------------


def test_a_signature_is_bound_to_the_text_the_key_and_the_purpose(pems):
    signature = pems["ming"].sign(REVIEW_DOMAIN, b"text")
    assert valid(pems["ming"].public, signature, REVIEW_DOMAIN, b"text")
    assert not valid(pems["ming"].public, signature, REVIEW_DOMAIN, b"other")
    assert not valid(pems["ming"].public, signature, RECEIPT_DOMAIN, b"text")
    assert not valid(pems["lan"].public, signature, REVIEW_DOMAIN, b"text")
    assert not valid("00" * 31, signature, REVIEW_DOMAIN, b"text")


def test_only_trusted_signatures_count(session, pems, tmp_path):
    signers = load_signers(write_signers(tmp_path / "signers.json", pems))
    good = sign(session, pems["ming"])

    def verdict(*sessions) -> set[str]:
        return rules(check(SPEC, Record(sessions), signers=signers))

    assert verdict(good) == set()
    assert verdict(session) == {"REVIEW_UNSIGNED"}
    assert verdict(sign(session, pems["thief"])) == {"REVIEW_UNKNOWN_KEY"}
    assert verdict(sign(session, pems["lan"])) == {"REVIEW_UNKNOWN_KEY"}  # an auditor's key, but not Ming's
    assert verdict(sign(session, pems["ci"])) == {"REVIEW_UNKNOWN_KEY"}  # a builder cannot approve a contract
    body = session.payload.replace('"date": ""', '"date": "2020-01-01"')
    assert body != session.payload
    forged = review.read_session({"payload": body, "key": good.key, "signature": good.signature}, "s")
    assert verdict(forged) == {"REVIEW_SIGNATURE_INVALID"}
    assert rules(check(SPEC, Record((forged,)))) == {"REVIEW_SIGNATURE_INVALID"}  # also without a signers file


def test_one_key_is_one_person(session, questions, pems):
    ming, lan = sign(session, pems["ming"]), sign(ideal(SPEC, questions, "Lan"), pems["ming"])
    assert "REVIEW_KEY_SHARED" in rules(check(SPEC, Record((ming, lan)), reviewers=2))


def test_without_the_library_nothing_is_verified(session, pems, monkeypatch):
    good = sign(session, pems["ming"])
    monkeypatch.setitem(sys.modules, "cryptography.hazmat.primitives.asymmetric", None)
    assert rules(check(SPEC, Record((good,)))) == {"REVIEW_SIGNATURE_INVALID"}


def test_keys_are_never_overwritten(tmp_path):
    new_key(tmp_path / "k.pem")
    before = (tmp_path / "k.pem").read_bytes()
    with pytest.raises(ReviewError):
        new_key(tmp_path / "k.pem")
    assert (tmp_path / "k.pem").read_bytes() == before


@pytest.mark.parametrize("changes", [
    {"schema_version": "x"}, {"min_reviewers": 0}, {"min_reviewers": 3}, {"min_reviewers": True}, {"auditors": {}}, {"auditors": {"Ming": []}},
    {"auditors": {"Ming": ["AB" * 32]}}, {"auditors": {"Ming": ["ab" * 32], " ming": ["cd" * 32]}}, {"auditors": {"Ming": ["ab" * 32, "ab" * 32]}},
    {"auditors": {"Ming": ["ab" * 32]}, "builders": {"ci": ["ab" * 32]}}, {"builders": []}, {"more": 1},
])
def test_malformed_trust_files_are_refused(pems, tmp_path, changes):
    with pytest.raises(ReviewError):
        load_signers(write_signers(tmp_path / "signers.json", pems, **changes))


def test_the_signers_file_of_the_manual_is_valid(pems, tmp_path):
    manual = (ROOT / "docs/zeta-lang.md").read_text(encoding="utf-8")
    (example,) = re.findall(r'```text\n(\{\n  "schema_version": "zeta-signers.*?)```', manual, re.S)
    for name in ("ming", "lan", "ci"):
        example = example.replace("<公鑰>", pems[name].public, 1)
    (tmp_path / "signers.json").write_text(example, encoding="utf-8")
    signers = load_signers(tmp_path / "signers.json")
    assert signers.min_reviewers == 2 and len(signers.auditors) == 2 and signers.builder_of(pems["ci"].public) == "ci"


def test_the_trust_file_can_be_pinned(pems, tmp_path):
    path = write_signers(tmp_path / "signers.json", pems)
    fingerprint = load_signers(path).sha256
    assert load_signers(path, fingerprint.upper()).sha256 == fingerprint
    write_signers(path, pems, auditors={"Ming": [pems["thief"].public]})
    with pytest.raises(ReviewError, match="fingerprint"):
        load_signers(path, fingerprint)


# ---------------------------------------------------------------------------
# lock, monitor and build
# ---------------------------------------------------------------------------


def test_lock_monitor_and_build_with_a_signed_review(project, tmp_path, capsys):
    p, options = project, ("--review", project["review"], "--signers", project["signers"])
    code, out = run(capsys, "lock", p["spec"], *options)
    assert code == 0 and out["review"]["reviewers"] == ["ming"] and out["review"]["signers_sha256"] == load_signers(p["signers"]).sha256
    three = ("--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"])
    code, out = run(capsys, "monitor", *three, *options)
    assert code == 0 and out["review"]["compared_with_file"] is True
    code, out = run(capsys, "monitor", *three)
    assert code == 0 and out["review"]["compared_with_file"] is False
    for target, suffix in (("python", "py"), ("rust", "rs")):
        made = tmp_path / f"out.{suffix}"
        code, out = run(capsys, "build", *three, "--target", target, "-o", made, "--compile-check", *options, "--receipt", tmp_path / f"{suffix}.receipt.json")
        assert code == 0 and made.exists()
        receipt = json.loads((tmp_path / f"{suffix}.receipt.json").read_text(encoding="utf-8"))
        assert next(x for x in receipt["plugins"] if x["name"] == "human-review")["details"]["reviewers"][0]["complete"] is True


def test_a_wrong_contract_gets_no_lockfile(project, capsys):
    project["spec"].write_text(ACCOUNT.replace("amount <= 500", "amount < 500") + ";", encoding="utf-8")
    code, out = run(capsys, "lock", project["spec"], "--review", project["review"])
    assert code == 1 and not project["lock"].exists() and "REVIEW_DISAGREES" in all_rules(out)


def test_relocking_a_changed_contract_does_not_help(project, tmp_path, capsys):
    """Someone who can edit every file, but has no auditor's key, changes the contract and locks it again."""
    p = project
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--signers", p["signers"])[0] == 0
    entry = json.loads(p["lock"].read_text(encoding="utf-8"))["review"]
    for path, end in ((p["spec"], ";"), (p["impl"], BODY)):
        path.write_text(ACCOUNT.replace("amount <= 500", "amount <= 5000") + end, encoding="utf-8")
    p["lock"].unlink()
    assert run(capsys, "lock", p["spec"])[0] == 0  # a plain lock still works
    lock = json.loads(p["lock"].read_text(encoding="utf-8"))
    p["lock"].write_text(json.dumps({**lock, "review": entry}), encoding="utf-8")
    code, out = run(capsys, "build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "python", "-o", tmp_path / "out.py",
                    "--review", p["review"], "--signers", p["signers"])
    assert code == 1 and not (tmp_path / "out.py").exists() and "REVIEW_DISAGREES" in all_rules(out)


def test_monitor_notices_every_change_of_the_review(project, session, pems, capsys):
    p = project
    three = ("--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"])
    assert run(capsys, "lock", p["spec"])[0] == 0
    assert "REVIEW_NOT_LOCKED" in all_rules(run(capsys, "monitor", *three, "--review", p["review"])[1])
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "--signers", p["signers"])[0] == 0
    assert "REVIEW_LOCK_MISMATCH" in all_rules(run(capsys, "monitor", *three, "--review", p["review"])[1])  # without the signers file
    other = make_session("Ming", session.contract_sha256, [(session.given[0].question, session.given[0].answer)])
    p["review"].write_text(record_text([sign(session, pems["ming"]), sign(other, pems["ming"])]), encoding="utf-8")
    assert "REVIEW_LOCK_MISMATCH" in all_rules(run(capsys, "monitor", *three, "--review", p["review"], "--signers", p["signers"])[1])
    lock = json.loads(p["lock"].read_text(encoding="utf-8"))
    for bad in ({}, None, {**lock["review"], "required": 0}, {**lock["review"], "required": 2}, {**lock["review"], "sha256": "x"}, {**lock["review"], "more": 1}):
        p["lock"].write_text(json.dumps({**lock, "review": bad}), encoding="utf-8")
        assert "LOCK_TAMPERED" in all_rules(run(capsys, "monitor", *three)[1])


def test_two_reviewers_cannot_become_one_after_locking(project, session, questions, tmp_path, capsys):
    p, lan = project, tmp_path / "lan.json"
    lan.write_text(record_text([ideal(SPEC, questions, "Lan")]), encoding="utf-8")
    p["review"].write_text(record_text([session]), encoding="utf-8")
    both = ("--review", p["review"], "--review", lan)
    three = ("--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"])
    assert run(capsys, "lock", p["spec"], *both, "--reviewers", "2")[0] == 0
    assert run(capsys, "monitor", *three, *both, "--reviewers", "2")[0] == 0
    code, out = run(capsys, "monitor", *three, *both)
    assert code == 1 and all_rules(out) == {"REVIEW_LOCK_MISMATCH"}


def test_requests_that_cannot_be_met_fail(project, capsys):
    p = project
    for options in (("--reviewers", "2"), ("--signers", p["signers"]), ("--plugin", "human-review"), ("--review", p["review"], "--signers-sha256", "ab" * 32)):
        assert all_rules(run(capsys, "audit", p["spec"], *options)[1]) == {"PLUGIN_CONFIG_INVALID"}
    assert "REVIEW_INVALID" in all_rules(run(capsys, "audit", p["spec"], "--review", p["spec"])[1])
    assert "REVIEW_INVALID" in all_rules(run(capsys, "audit", p["spec"], "--review", p["review"], "--signers", p["signers"], "--signers-sha256", "ab" * 32)[1])
    assert "PLUGIN_TIMEOUT" in all_rules(run(capsys, "audit", p["spec"], "--review", p["review"], "--plugin-timeout-ms", "1")[1])
    before = p["review"].read_bytes()
    assert run(capsys, "lock", p["spec"], "--review", p["review"], "-o", p["review"])[0] == 1 and p["review"].read_bytes() == before


def test_a_crash_is_a_failure(project, capsys, monkeypatch):
    monkeypatch.setattr(review, "near_misses", lambda items: 1 / 0)
    assert "PLUGIN_CRASHED" in all_rules(run(capsys, "audit", project["spec"], "--review", project["review"])[1])


def test_the_command_line_tells_the_whole_story(project, tmp_path, capsys):
    p = project
    code, out = run(capsys, "review", "check", p["spec"], "--review", p["review"], "--signers", p["signers"])
    assert code == 0 and out["status"] == "PASS", out["errors"]
    assert run(capsys, "review", "check", p["spec"], "--review", p["review"], "--reviewers", "2")[0] == 1
    code, out = run(capsys, "review", "show", p["review"])
    assert code == 0 and out["sessions"][0]["reviewer"] == "Ming" and out["sessions"][0]["key"]
    page = tmp_path / "page.html"
    code, out = run(capsys, "review", "ask", p["spec"], "-o", page)
    assert code == 0 and out["questions"] > 0 and page.exists()
    code, out = run(capsys, "review", "ask", p["spec"], "--review", p["review"], "--reviewer", "Ming", "-o", tmp_path / "second.html")
    assert code == 0 and out["questions"] == 0 and not (tmp_path / "second.html").exists()
    assert run(capsys, "review", "ask", p["spec"], "--review", p["review"])[0] == 1
    assert run(capsys, "review", "ask", p["spec"], "-o", p["spec"])[0] == 1 and "withdraw" in p["spec"].read_text(encoding="utf-8")
    code, out = run(capsys, "key", "new", tmp_path / "new.pem")
    assert code == 0 and run(capsys, "key", "show", tmp_path / "new.pem")[1]["key"] == out["key"]


def test_signing_from_the_command_line(session, questions, tmp_path, pems, capsys):
    path = tmp_path / "both.zeta.review.json"
    path.write_text(record_text([session, ideal(SPEC, questions, "Lan")]), encoding="utf-8")
    code, out = run(capsys, "review", "sign", path, "--key", tmp_path / "ming.pem", "--reviewer", "ming")
    assert code == 0 and out["signed"] == [session.digest]
    ming, lan = review.load_record([path]).sessions
    assert ming.key == pems["ming"].public and lan.signature is None  # nobody signs for somebody else
    assert run(capsys, "review", "sign", path, "--key", tmp_path / "ming.pem", "--reviewer", "Nobody")[0] == 1


def test_plain_commands_do_not_load_any_of_this():
    code = ("import sys; from zeta.cli import main; main(['audit', 'examples/bank_transfer.zeta.spec', '--json']); "
            "sys.exit(any(m in sys.modules for m in ('zeta.review', 'zeta.scenes', 'zeta.keys', 'zeta.plugins', 'cryptography')))")
    assert subprocess.run([sys.executable, "-c", code], cwd=ROOT, capture_output=True, env={**__import__("os").environ, "PYTHONPATH": "src"}).returncode == 0


# ---------------------------------------------------------------------------
# The page
# ---------------------------------------------------------------------------

BIG = load("struct Box { size: u64, label: bool } fn grow(mut b: Box, by: Array<int>, code: u32) -> Box "
           "requires { len(by) <= 2; code <= 3; } ensures { result.size == old(b.size); result.label == !b.label; b.label == old(b.label); };")


def page_data(page: str) -> dict:
    return json.loads(re.search(r'id="data">(.*?)</script>', page, re.S).group(1))


def test_the_page_is_closed_and_gives_nothing_away(questions):
    page = review_page.render(SPEC, deck(SPEC), title="x</title><script>alert(1)</script>")
    script = re.search(r"<script>(.*?)</script>", page, re.S).group(1)
    assert f"'sha256-{base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()}'" in page
    assert page.count("<script") == 2 and "default-src 'none'" in page and "alert(1)</script>" not in page
    assert not re.search(r"https?://|innerHTML|eval\(|fetch\(|XMLHttp", page)
    data = page_data(page)
    assert "requires" not in page and "ensures" not in page and "old(" not in page
    assert data["questions"][0].keys() <= {"kind", "function", "inputs", "options", "path", "paths", "values", "id", "raw"}


def test_the_order_of_the_options_does_not_depend_on_the_contract():
    """Whoever builds a question knows which outcomes the contract permits. The reviewer must not learn it from the order."""
    options = [{"result": n, "mut": {}} for n in range(6)]
    orders = {json.dumps(review.unhinted(Choice("pick", {"x": 5}, some)).options) for some in (options, options[::-1], options[3:] + options[:3])}
    assert len(orders) == 1
    first = {json.dumps(review.unhinted(Choice("pick", {"x": x}, options)).options[0]) for x in range(40)}
    assert len(first) == 6  # no outcome is always at the same place either


def test_words_must_belong_to_the_contract(tmp_path):
    good = {"schema_version": review_page.WORDS_VERSION, "functions": {"withdraw": {"name": "Take money out", "inputs": {"amount": {"unit": "EUR", "scale": 100}}}},
            "structs": {"Account": {"fields": {"open": {"name": "</script><b>"}}}}}
    path = tmp_path / "w.json"
    path.write_text(json.dumps(good), encoding="utf-8")
    words = review_page.load_words(path, SPEC)
    page = review_page.render(SPEC, deck(SPEC), title="t", words=words)
    assert page_data(page)["words_sha256"] == words.sha256 and "</script><b>" not in page
    for wrong in ({**good, "functions": {"withdrw": {}}}, {**good, "structs": {"Account": {"fields": {"opn": {}}}}}, {**good, "more": {}},
                  {**good, "functions": {"withdraw": {"inputs": {"amount": {"scale": 3}}}}}, {**good, "functions": {"withdraw": {"inputs": {"amount": {"values": {"x": "y"}}}}}},
                  {**good, "functions": {"withdraw": {"inputs": {"sum": {}}}}}, {**good, "schema_version": "x"}):
        path.write_text(json.dumps(wrong), encoding="utf-8")
        with pytest.raises(ReviewError):
            review_page.load_words(path, SPEC)


def test_the_page_accepts_only_exceptions_within_the_range(tmp_path):
    """A slip in this field must not turn into another answer."""
    if shutil.which("node") is None:
        pytest.skip("needs Node.js")
    script = (ROOT / "src/zeta/review_page.js").read_text(encoding="utf-8")
    start, end = script.index("const gapsOf"), script.index("function verdict(")
    cases = [["", True], ["5", True], ["５， 6、7", True], ["-5", False], ["1", False], ["9", False], ["5,5", False], ["5,05", False], ["5-6", False], ["5.5", False], ["x", False]]
    code = ("const isInt = s => /^-?\\d+$/.test(s), t = k => k;" + script[start:end]
            + f"console.log(JSON.stringify({json.dumps(cases)}.map(([gaps]) => gapProblem({{ gaps, low: '1', high: '9' }}) === null)));")
    done = subprocess.run(["node", "-e", code], capture_output=True, encoding="utf-8", timeout=60)
    assert json.loads(done.stdout) == [good for _, good in cases], done.stderr


SHIM = """
const fs = require("fs"), node = () => ({ style: {}, append() {}, setAttribute() {}, addEventListener() {}, replaceChildren() {}, querySelector: () => null, focus() {}, textContent: "" });
const parts = {}, page = fs.readFileSync(process.argv[2], "utf8"), pick = r => r.exec(page)[1];
globalThis.document = { getElementById: id => parts[id] || (parts[id] = node()), createElement: node, documentElement: {}, querySelector: node, body: node() };
globalThis.scrollTo = () => {}; globalThis.scrollY = 0;
globalThis.localStorage = { getItem: () => JSON.stringify({ name: "Ming", lang: process.argv[4], answers: JSON.parse(fs.readFileSync(process.argv[3], "utf8")) }), setItem() {} };
document.getElementById("data").textContent = pick(/id="data">(.*?)<\\/script>/s);
eval(pick(/<script>(.*?)<\\/script>/s) + "; for (let i = -1; i <= D.questions.length; i++) { state.at = i; draw(); } "
  + "if (progress() !== 0) throw new Error('incomplete'); process.stdout.write(payload());");
"""


def draft(explorer: Explorer, question, answer: Answer) -> dict:
    """An answer the way the page keeps it while it is being edited."""
    if isinstance(question, Reach):
        return {"codes": {str(v): v in answer.values for v in question.values}}
    if isinstance(question, Span) and question.values is not None:
        return {"codes": {str(v): v in answer.values for v in question.values}}
    if answer.other:
        return {"complex": True, "gaps": "5, x"}
    if isinstance(question, Matters):
        return {"matters": {".".join(p): "result" if p in answer.matters else "valid" if p in answer.limited else "nothing" for p in question.paths}}
    if isinstance(question, Changes):
        return {"moves": {".".join(p): "yes" if p in answer.changes else "no" for p in question.paths}}
    if isinstance(question, Decides):
        return {"answers": {".".join(p): "yes" if p in answer.decides else "no" for p in question.paths}}
    if isinstance(question, Compared):
        return {"links": {".".join(p): "others" if p in answer.compared else "alone" for p in question.paths}}
    if not answer.allowed:
        return {"allowed": False}
    if isinstance(question, (Limit, Span)):
        return {"allowed": True, "gaps": " ，".join(map(str, sorted(answer.gaps))), **{k: None if v is None else str(v) for k, v in (("low", answer.low), ("high", answer.high))},
                "nolow": answer.low is None, "nohigh": answer.high is None}
    if isinstance(question, Choice):
        return {"allowed": True, "right": {str(i): i in answer.right for i in range(len(question.options))}}
    leaves = [path for path, _ in explorer._output_leaves(explorer.models[question.function])]
    return {"allowed": True, "parts": {".".join(p): {"value": review_page._exact(get(flat(answer.outcome), p)), "open": p in answer.open} for p in leaves}}


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
@pytest.mark.parametrize("language", ["zh", "en"])
@pytest.mark.parametrize("program", [SPEC, BIG, TICKET], ids=["account", "big", "ticket"])
def test_the_page_exports_exactly_what_was_answered(program, language, tmp_path):
    asked, explorer = deck(program), Explorer(contract_items(program))
    big = Case("grow", {"b": {"size": 2**64 - 1, "label": True}, "by": [10**30, -5], "code": 3})
    asked.questions += [big] if program is BIG else []
    replies = [explorer.reply(q) for q in asked.questions]
    answers = {review.question_id(q): draft(explorer, q, a) for q, a in zip(asked.questions, replies)}
    vague = Case("grow", {"b": {"size": 1, "label": True}, "by": [], "code": 2})
    if program is BIG:  # "I only know that it is acceptable": nothing is made up about the outcome, whatever was typed before
        asked.questions.append(vague)
        replies.append(Answer(True))
        answers[review.question_id(vague)] = {**draft(explorer, vague, explorer.reply(vague)), "vague": True}
    if program is TICKET:  # the two answers that this contract does not need
        assert {type(q) for q in asked.questions} >= {Span} and any(a.gaps for a in replies) and any(q.values for q in asked.questions if isinstance(q, Span))
        for age, said in ((40, Answer(False)), (41, Answer(True, other=True))):
            asked.questions.append(more := Span("enter", {"age": age, "zone": 1, "day": 1}, ("age",)))
            replies.append(said)
            answers[review.question_id(more)] = draft(explorer, more, said)
    for name, text in (("page.html", review_page.render(program, asked, title="t")), ("answers.json", json.dumps(answers)), ("shim.js", SHIM)):
        (tmp_path / name).write_text(text, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html"), str(tmp_path / "answers.json"), language],
                          capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    session = review.read_session({"payload": done.stdout}, "page")
    assert [(g.question, g.answer) for g in session.given] == list(zip(asked.questions, replies))
    assert session.contract_sha256 == asked.contract_sha256 and session.reviewer == "Ming"
    if program is TICKET:
        assert {f.message.split("; ")[0].split("the reviewer says ")[1] for f in check(program, Record((session,))).findings if f.rule == "REVIEW_DISAGREES"} == {
            "never yes", "yes for something other than a range with exceptions"}
        return
    assert not check(program, Record((session,))).findings

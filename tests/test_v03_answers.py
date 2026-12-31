"""v0.3: what can change each part of what comes out, and what never changes, for functions that do more than one thing."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from collections import Counter
from dataclasses import replace
from pathlib import Path

import pytest
import z3

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))

import forgotten_rules  # noqa: E402
import fuzz_influence  # noqa: E402
from test_v03_review import SHIM, draft  # noqa: E402
from v03_shared import load, rules  # noqa: E402
from zeta import influence, review, review_page  # noqa: E402
from zeta.influence import Influence  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.registry import ReviewError  # noqa: E402
from zeta.review import Record, check, deck, make_session  # noqa: E402
from zeta.scenes import Answer, Changes, Decides, Explorer, Matters  # noqa: E402

LEND = """
struct Reader { books: i64, owes: i64 }
struct Book { loans: i64, lent: bool }
fn lend(mut b: Book, mut r: Reader) -> bool
    requires { b.loans >= 0; b.loans <= 1000; r.books >= 0; r.books <= 50; r.owes >= 0; r.owes <= 900; }
    ensures {
        result == (RULE);
        b.lent == true;
        b.loans == old(b.loans) + (if result { 1 } else { 0 });
        r.books == old(r.books) + (if result { 1 } else { 0 });
        r.owes == old(r.owes);
    };
"""


def contract(rule: str = "!old(b.lent) && old(r.books) < 20"):
    return load(LEND.replace("RULE", rule))


def explorer(program) -> Explorer:
    return Explorer(contract_items(program))


def answered(program, who, change=lambda q, a: a):
    asked = deck(program)
    return Record((make_session("Ming", asked.contract_sha256, [(q, change(q, who.reply(q))) for q in asked.questions]),))


def test_a_rule_about_something_that_is_counted_anyway():
    """Every loan is counted, so the number of books matters whether or not there is a limit."""
    meant, forgotten = contract(), contract("!old(b.lent)")
    both = [explorer(p) for p in (meant, forgotten)]
    assert {e.influence.expected("lend", ("r", "books")) for e in both} == {influence.RESULT}
    findings = check(forgotten, answered(forgotten, both[0])).findings
    assert any(f.rule == "REVIEW_DISAGREES" and "the reviewer says that r.books can change the answer, but in this contract it can only change other things" in f.message for f in findings)
    # The other way round: nobody wants this limit. That is noticed by the questions about the limit, and by this one if it is asked.
    assert "REVIEW_DISAGREES" in rules(check(meant, answered(meant, both[1])))
    asked, row = deck(meant), Decides("lend", [("r", "books")])
    said = [*((q, both[0].reply(q)) for q in asked.questions), (row, both[1].reply(row))]
    findings = check(meant, Record((make_session("Ming", asked.contract_sha256, said),))).findings
    assert findings[0].rule == "REVIEW_DISAGREES" and "the reviewer says that r.books cannot change the answer, but in this contract it does" in findings[0].message
    for program, who in zip((meant, forgotten), both):
        assert not check(program, answered(program, who)).findings
    question = Decides("lend", [("b", "lent"), ("b", "loans"), ("r", "books"), ("r", "owes")])
    assert both[0].reply(question).decides == {("b", "lent"), ("r", "books")} and review.says(question, both[0].reply(question)) == "b.lent, r.books can change the answer, b.loans, r.owes cannot"


CASE = """
struct Case { open: bool, urgent: bool, points: i64, state: u32 }
fn decide(mut c: Case, age: i64, country: u32)
    requires { age >= 0; age <= 120; country <= 9; c.state <= 2; }
    ensures { RULES };
"""
KEPT = " c.points == old(c.points); c.state == old(c.state);"
NUMBER = " c.open == old(c.open); c.state == old(c.state);"
OLD = " c.open == old(c.open); c.points == old(c.points);"


@pytest.mark.parametrize("written, meant", [
    # The country matters for `urgent`, so nobody notices by `matters` that `open` forgot it. The same for every kind of item.
    ("c.open == (age >= 18); c.urgent == (country == 3);" + KEPT, "c.open == (age >= 18 && country != 7); c.urgent == (country == 3);" + KEPT),
    ("c.points == (if age >= 18 { 10 } else { 0 }); c.urgent == (country == 3);" + NUMBER, "c.points == (if age >= 18 && country != 7 { 10 } else { 0 }); c.urgent == (country == 3);" + NUMBER),
    ("c.state == (if age >= 18 { 1 } else { 2 }); c.urgent == (country == 3);" + OLD, "c.state == (if age >= 18 && country != 7 { 1 } else { 2 }); c.urgent == (country == 3);" + OLD),
    # The contract says that `open` never changes.
    ("c.open == old(c.open); c.urgent == (country == 3);" + KEPT, "c.open == (old(c.open) && country != 7); c.urgent == (country == 3);" + KEPT),
    # The country is written down as well. That is no reason, but "it matters" is no wrong answer either.
    ("c.open == (age >= 18); c.urgent == old(c.urgent); c.points == old(c.points); c.state == country;",
     "c.open == (age >= 18 && country != 7); c.urgent == old(c.urgent); c.points == old(c.points); c.state == country;"),
], ids=["flag", "number", "code", "kept", "copied"])
@pytest.mark.parametrize("returned", [False, True])
def test_a_rule_that_only_one_part_forgot(written, meant, returned):
    def program(rules):
        text = CASE.replace("RULES", rules)
        if returned:  # the same with a struct that is returned, and the old one as an ordinary input
            text = text.replace("mut c", "c").replace("u32)\n    req", "u32) -> Case\n    req").replace("old(c.", "old[c.").replace(" c.", " result.").replace("(c.", "(result.").replace("old[c.", "(c.")
            text = text.replace("country <= 9; result.state", "country <= 9; c.state")
        return load(text)

    findings = check(program(written), answered(program(written), explorer(program(meant)))).findings
    assert "REVIEW_DISAGREES" in {f.rule for f in findings}
    assert not check(program(written), answered(program(written), explorer(program(written)))).findings


@pytest.mark.parametrize("seed, kind", [(5, "a part of the result"), (11, "something that never changes, another one is a copy")])
def test_random_contracts_that_need_the_two_questions(seed, kind):
    found, _, written, meant = forgotten_rules.random_part(seed)
    assert found == kind and forgotten_rules.noticed(written, meant)[:2] == (False, True)


def asks(text: str) -> list[tuple[str, list[str]]]:
    e = explorer(load(text))
    return [(".".join(q.output), [".".join(p) for p in q.paths]) for name in e.models for q in e.decisions(name, [])]


def test_it_is_only_asked_where_it_says_something_new():
    fn = "struct Two {{ a: i64, b: bool }}\nfn f({}) {} requires {{ x >= 0; x <= 9; }} ensures {{ {} }};"
    assert asks(fn.format("mut x: i64, y: bool, z: i64", "-> bool", "result == y; x == z;")) == [("x", ["y", "z"]), ("result", ["y", "z"])]
    assert asks(fn.format("x: i64, y: bool, z: i64", "-> Two", "result.a == z; result.b == (y && x > 3);")) == [("result.a", ["x", "y", "z"]), ("result.b", ["x", "z"])]
    assert asks(fn.format("mut x: i64, y: bool, z: i64", "-> bool", "result == y; x == old(x);")) == []  # only the answer is ever different
    assert asks(fn.format("x: i64, y: bool", "-> bool", "result == (y && x > 3);")) == []  # `matters` is about the answer already
    assert asks(fn.format("mut x: i64, y: bool", "", "y ==> x == 1; !y ==> x == 2;")) == []  # there is only one thing to ask about
    assert asks(fn.format("mut x: i64", "-> bool", "result == (old(x) > 3); x == 0;")) == []  # one input: nothing to compare
    assert asks(fn.format("mut x: i64, y: bool, z: i64", "-> bool", "result ==> y; x == z;")) == [("x", ["y", "z"])]  # two answers can be right


def test_a_rule_about_its_own_old_value():
    """Whoever has many points gets no more. The old points matter for `urgent` anyway."""
    text = "c.points == (if country == 6 && age <= 35{} {{ 10 }} else {{ 0 }}); c.urgent == (old(c.points) >= 4104 || age < 60); c.open == old(c.open); c.state == old(c.state);"
    forgotten, meant = (load(CASE.replace("RULES", text.format(rule)).replace("requires {", "requires { c.points >= 0; c.points <= 9999;")) for rule in ("", " && old(c.points) < 6959"))
    findings = check(forgotten, answered(forgotten, explorer(meant))).findings
    assert any("the reviewer says that c.points can change c.points, but in this contract it can only change other things" in f.message for f in findings)
    assert not check(meant, answered(meant, explorer(meant))).findings


def test_the_question_does_not_give_the_answer_away():
    """All rows about blind spots would be answered with no. So others are mixed in, as many as there are."""
    e = explorer(load(CASE.replace("RULES", "c.open == (age >= 18); c.urgent == (country == 3);" + KEPT)))
    (first, second) = e.decisions("decide", [])
    assert (first.output, first.paths, e.reply(first).decides) == (("c", "open"), [("age",), ("country",)], {("age",)})
    assert (second.output, second.paths, e.reply(second).decides) == (("c", "urgent"), [("age",), ("country",)], {("country",)})
    assert not e.decisions("decide", [first, second]) and [q.output for q in e.decisions("decide", [first])] == [("c", "urgent")]


def test_what_can_change_at_all():
    program = load(CASE.replace("RULES", "c.open == (age >= 18); c.urgent == old(c.urgent); c.points == (if age > 200 { 1 } else { old(c.points) });"))
    e = explorer(program)
    question = Changes("decide", e.unasked("decide", [], Changes))
    assert question.paths == [("c", "open"), ("c", "urgent"), ("c", "points"), ("c", "state")]
    assert e.reply(question).changes == {("c", "open"), ("c", "state")}  # nobody is older than 120, and nothing is said about the state
    asked = deck(program)
    for changed, message in (({("c", "open")}, "the reviewer says that c.state never changes, but this contract permits it"),
                             ({("c", "open"), ("c", "state"), ("c", "urgent")}, "the reviewer says that c.urgent can be different afterwards, but in this contract it always stays as it is")):
        said = [(q, replace(e.reply(q), changes=frozenset(changed)) if isinstance(q, Changes) else e.reply(q)) for q in asked.questions]
        findings = check(program, Record((make_session("Ming", asked.contract_sha256, said),))).findings
        assert any(f.rule == "REVIEW_DISAGREES" and message in f.message for f in findings)


def test_what_locks_an_input_does_not_hide_that_it_decides():
    """`paid` has to be equal to `price`, so it can never be different on its own. Yes is right, and so is no."""
    e = explorer(load("""
        struct Order { price: i64, paid: i64, state: u32 }
        fn ship(mut o: Order, today: i64) -> bool
            requires { o.price >= 0; o.price <= 99; o.paid == o.price; o.state <= 3; today >= 0; }
            ensures { result == (old(o.state) == 1 && old(o.paid) > 0); o.state == 2; o.price == old(o.price); o.paid == today; };"""))
    says = e.influence.agrees_about_answer
    assert e.influence.decides("ship", ("o", "paid")) is False
    for path, yes, no in ((("o", "paid"), True, True), (("o", "price"), True, True), (("o", "state"), True, False), (("today",), False, True)):
        assert (says("ship", path, True), says("ship", path, False)) == (yes, no), path


def test_the_data_afterwards_is_not_the_answer():
    e = explorer(load("""
        fn step(mut x: i64, y: i64, z: i64) -> bool
            requires { x >= 0; x <= 9; y >= 0; y <= 9; z >= 0; z <= 9; }
            ensures { x == old(x) + y; result == (x > 5); z > 3 ==> x == old(x) + y; };"""))
    # Without the promise about `x` nobody could tell that `y` decides.
    assert [e.influence.decides("step", (p,)) for p in "xyz"] == [True, True, False]


def test_an_example_settles_what_the_solver_gives_up(monkeypatch):
    """On a busy computer, or after many other questions, Z3 sometimes gives up on "every index". It must not change the verdict."""
    e = explorer(load("""
        fn f(mut x: i64, ages: Array<i64>, open: bool) -> bool
            requires { len(ages) <= 3; x >= 0; x <= 9; }
            ensures { result == (forall |k: int| 0 <= k && k < len(ages) ==> ages[k] >= 18); x == (if open { 1 } else { 0 }); };"""))
    monkeypatch.setattr(Explorer, "_never", lambda *a: None)
    monkeypatch.setattr(Explorer, "_attempts", lambda *a: z3.unknown)
    monkeypatch.setattr(Influence, "_situations", lambda *a: [])
    assert e.influence.decides("f", ("ages", "[]")) is True and e.influence.decides("f", ("ages",)) is True
    assert e.influence.decides("f", ("open",)) is None  # nothing was found, and that proves nothing


def test_the_question_cannot_be_left_out(monkeypatch):
    program = contract()
    who, asked = explorer(program), deck(program)
    said = [(q, who.reply(q)) for q in asked.questions]
    assert {".".join(q.output): (q.paths, a.decides) for q, a in said if isinstance(q, Decides)} == {
        "b.lent": ([("b", "loans"), ("b", "lent"), ("r", "books")], set()),  # it is lent afterwards in any case
        "r.books": ([("b", "loans"), ("b", "lent")], {("b", "lent")}), "result": ([("b", "loans"), ("b", "lent")], {("b", "lent")})}
    assert [type(q) for q in asked.questions][:3] == [Matters, Changes, Decides]

    def findings(answers):
        return check(program, Record((make_session("Ming", asked.contract_sha256, answers),))).findings

    for kind, message in ((Decides, "whether these can change the answer: b.lent, b.loans"), (Changes, "whether these can be different afterwards: b.lent, b.loans, r.books, r.owes")):
        without = [(q, a) for q, a in said if not isinstance(q, kind)]
        assert any(f.rule == "REVIEW_INCOMPLETE" and message in f.message for f in findings(without))
        assert "REVIEW_UNSURE" in {f.rule for f in findings([(q, None if isinstance(q, kind) else a) for q, a in said])}
        for name in ("decides", "one_answer") if kind is Decides else ("changes_data",):  # Z3 cannot tell
            for answers in (without, said) if name != "one_answer" else (without,):  # if in doubt whether to ask, it is asked
                with monkeypatch.context() as m:
                    m.setattr(Influence, name, lambda *a: None)
                    assert "REVIEW_UNDECIDED" in {f.rule for f in findings(answers)}, name


def test_a_new_input_is_asked_about_alone():
    # `holiday` changes how long the loan is, and nothing else. So it is asked about for everything else.
    new = LEND.replace("RULE", "!old(b.lent) && old(r.books) < 20").replace("mut r: Reader)", "mut r: Reader, mut due: i64, holiday: bool)").replace("result ==", "due == (if holiday { 9 } else { 5 }); result ==")
    old, new = contract(), load(new)
    asked = deck(new, answered(old, explorer(old)), "Ming").questions
    assert {".".join(q.output) for q in asked if isinstance(q, Decides) and ("holiday",) in q.paths} == {"b.lent", "b.loans", "r.books", "result", "due"}
    assert [q.paths for q in asked if isinstance(q, Changes)] == [[("due",)]]


@pytest.mark.parametrize("kind", ["decides", "changes"])
@pytest.mark.parametrize("paths, answer", [
    ([], {"decides": []}), ([["x"], ["x"]], {"decides": []}), ([["x"]], {}), ([["x"]], {"decides": [["y"]]}), ([["x"]], {"decides": [["x"], ["x"]]}),
    ([["x"]], {"decides": "x"}), ([["x"]], {"decides": [["x"]], "matters": []}), ([["x"]], {"compared": [["x"]]}),
])
def test_odd_statements_are_refused(paths, answer, kind):
    def read(paths, answer, **more):
        answer = {kind if k == "decides" else k: v for k, v in answer.items()}
        payload = {"schema_version": "zeta-review-session-v0.3", "reviewer": "Ming", "date": "2026-12-31", "contract_sha256": "0" * 64, "words_sha256": None,
                   "follows": [], "answers": [{"question": {"function": "f", "kind": kind, "paths": paths, **more}, "answer": answer}]}
        given = review.read_session({"payload": json.dumps(payload)}, "test").given[0]
        assert review.answer_to_dict(given.question, given.answer) == answer and given.question.to_dict() == {"function": "f", "kind": kind, "paths": paths, **more}
        return getattr(given.answer, kind)

    with pytest.raises(ReviewError):
        read(paths, answer)
    assert read([["x"], ["b", "y"]], {"decides": [["b", "y"]]}) == {("b", "y")} and not read([["x"]], {"decides": []})
    for output in (["result"], [], "x", [1], None):  # the whole result is meant if nothing is said, so there is one way to write it
        with pytest.raises(ReviewError):
            read([["x"]], {"decides": []}, output=output)
    if kind == "decides":
        assert not read([["x"]], {"decides": []}, output=["c", "open"])


def test_what_the_contract_does_not_have_is_no_fact_about_it():
    """Answers about an older interface. They must neither count nor stand in the way."""
    program = load(CASE.replace("RULES", "c.open == (age >= 18); c.urgent == (country == 3);" + KEPT))
    e, asked = explorer(program), deck(program)
    said = [(q, e.reply(q)) for q in asked.questions]
    for question, answer in ((Decides("decide", [("age",)]), Answer(True)), (Decides("decide", [("age",)], ("c", "closed")), Answer(True)), (Decides("decide", [("size",)], ("c", "open")), Answer(True)),
                             (Decides("decide", [("age",)], ("c",)), Answer(True)), (Changes("decide", [("age",)]), Answer(True, changes=frozenset({("age",)}))), (Changes("decide", [("c", "closed")]), Answer(True))):
        assert not review.fits(e, question, answer), question
        given = check(program, Record((make_session("Ming", asked.contract_sha256, [*said, (question, answer)]),)))
        assert "REVIEW_DISAGREES" not in rules(given) and "REVIEW_INCOMPLETE" not in rules(given)


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_asks_for_the_answer_alone(tmp_path):
    program = contract()
    asked, who = deck(program), explorer(program)
    answers = {review.question_id(q): draft(who, q, who.reply(q)) for q in asked.questions}
    general, moves = (next(q for q in asked.questions if isinstance(q, kind)) for kind in (Decides, Changes))

    def export(answers, language):
        for name, text in (("page.html", review_page.render(program, asked, title="t")), ("answers.json", json.dumps(answers)), ("shim.js", SHIM)):
            (tmp_path / name).write_text(text, encoding="utf-8")
        return subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html"), str(tmp_path / "answers.json"), language], capture_output=True, encoding="utf-8", timeout=60)

    for language in ("zh", "en"):
        done = export(answers, language)
        assert done.returncode == 0, done.stderr
        given = {review.question_id(g.question): g.answer for g in review.read_session({"payload": done.stdout}, "page").given}
        assert given == {review.question_id(q): who.reply(q) for q in asked.questions}
    for question, half in ((general, {"answers": {".".join(general.paths[0]): "yes"}}), (moves, {"moves": {"b.lent": "yes", "b.loans": "no", "r.books": "yes"}})):
        assert "incomplete" in export({**answers, review.question_id(question): half}, "zh").stderr


def test_what_is_said_to_change_the_answer_really_does():
    rows = [fuzz_influence.judge_answers(seed) for seed in (9166, *range(9000, 9030))]  # 9166: the answer is one of the inputs
    assert not [r["wrong"] for r in rows if r["verdict"] == "WRONG"]
    claims = sum((r["claims"] for r in rows if r["verdict"] != "skipped"), Counter())
    assert min(claims[c] for c in ("decides", "decides nothing", "one value", "several values", "changes", "never changes")) >= 5 and not [c for c in claims if "?" in c]


@pytest.mark.parametrize("kind", fuzz_influence.DAMAGE[-2:])
def test_a_mistake_about_answers_is_noticed(kind, monkeypatch):
    for name in ("decides", "answers"):
        monkeypatch.setattr(Influence, name, Influence.__dict__[name])  # put back afterwards
    assert fuzz_influence.damaged(kind, range(9000, 9040)) is not None

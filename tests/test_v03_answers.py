"""v0.3: what can change the answer of a function that changes data as well."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

import pytest
import z3

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))

import fuzz_influence  # noqa: E402
from test_v03_review import SHIM, draft  # noqa: E402
from v03_shared import load, rules  # noqa: E402
from zeta import influence, review, review_page  # noqa: E402
from zeta.influence import Influence  # noqa: E402
from zeta.mutate import contract_items  # noqa: E402
from zeta.registry import ReviewError  # noqa: E402
from zeta.review import Record, check, deck, make_session  # noqa: E402
from zeta.scenes import Decides, Explorer, Matters  # noqa: E402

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
    assert any(f.rule == "REVIEW_DISAGREES" and "the reviewer says that r.books can change the answer, but in this contract it can only change the data" in f.message for f in findings)
    # The other way round: nobody wants this limit.
    findings = check(meant, answered(meant, both[1])).findings
    assert any("the reviewer says that r.books cannot change the answer, but in this contract it does" in f.message for f in findings)
    for program, who in zip((meant, forgotten), both):
        assert not check(program, answered(program, who)).findings
    question = next(q for q in deck(meant).questions if isinstance(q, Decides))
    assert both[0].reply(question).decides == {("b", "lent"), ("r", "books")} and "can change the answer, b.loans, r.owes cannot" in review.says(question, both[0].reply(question))


def asks(text: str) -> list[int]:
    e = explorer(load(text))
    return [len(e.unasked(name, [], Decides)) for name in e.models]


def test_it_is_only_asked_where_it_says_something_new():
    fn = "fn f({}) {} requires {{ x >= 0; x <= 9; }} ensures {{ {} }};"
    assert asks(fn.format("mut x: i64, y: bool", "-> bool", "result == y; x == 1;")) == [2]
    assert asks(fn.format("x: i64, y: bool", "-> bool", "result == (y && x > 3);")) == [0]  # `matters` is about the answer already
    assert asks(fn.format("mut x: i64, y: bool", "", "y ==> x == 1;")) == [0]  # there is no answer
    assert asks(fn.format("mut x: i64", "-> bool", "result == (old(x) > 3);")) == [0]  # one input: nothing to compare
    assert asks(fn.format("mut x: i64, y: bool", "-> bool", "result ==> y; x == 1;")) == [0]  # two answers can be right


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
    assert [sorted(q.paths) for q, _ in said if isinstance(q, Decides)] == [[("b", "lent"), ("b", "loans"), ("r", "books"), ("r", "owes")]]
    assert [type(q) for q in asked.questions][:2] == [Matters, Decides]

    def findings(answers):
        return check(program, Record((make_session("Ming", asked.contract_sha256, answers),))).findings

    without = [(q, a) for q, a in said if not isinstance(q, Decides)]
    assert any(f.rule == "REVIEW_INCOMPLETE" and "whether these can change the answer: b.lent, b.loans, r.books, r.owes" in f.message for f in findings(without))
    assert "REVIEW_UNSURE" in {f.rule for f in findings([(q, None if isinstance(q, Decides) else a) for q, a in said])}
    for name in ("decides", "one_answer"):  # Z3 cannot tell
        with monkeypatch.context() as m:
            m.setattr(Influence, name, lambda *a: None)
            assert "REVIEW_UNDECIDED" in {f.rule for f in findings(without)}, name
    with monkeypatch.context() as m:
        m.setattr(Influence, "agrees_about_answer", lambda *a: None)
        assert "REVIEW_UNDECIDED" in {f.rule for f in findings(said)}


def test_a_new_input_is_asked_about_alone():
    old, new = contract(), load(LEND.replace("RULE", "!old(b.lent) && old(r.books) < 20 && open").replace("mut r: Reader)", "mut r: Reader, open: bool)"))
    record = answered(old, explorer(old))
    assert [q.paths for q in deck(new, record, "Ming").questions if isinstance(q, Decides)] == [[("open",)]]


@pytest.mark.parametrize("paths, answer", [
    ([], {"decides": []}), ([["x"], ["x"]], {"decides": []}), ([["x"]], {}), ([["x"]], {"decides": [["y"]]}), ([["x"]], {"decides": [["x"], ["x"]]}),
    ([["x"]], {"decides": "x"}), ([["x"]], {"decides": [["x"]], "matters": []}), ([["x"]], {"compared": [["x"]]}),
])
def test_odd_statements_are_refused(paths, answer):
    def read(paths, answer):
        payload = {"schema_version": "zeta-review-session-v0.3", "reviewer": "Ming", "date": "2026-12-31", "contract_sha256": "0" * 64, "words_sha256": None,
                   "follows": [], "answers": [{"question": {"function": "f", "kind": "decides", "paths": paths}, "answer": answer}]}
        given = review.read_session({"payload": json.dumps(payload)}, "test").given[0]
        assert review.answer_to_dict(given.question, given.answer) == answer and given.question.to_dict()["paths"] == paths
        return given.answer

    with pytest.raises(ReviewError):
        read(paths, answer)
    assert read([["x"], ["b", "y"]], {"decides": [["b", "y"]]}).decides == {("b", "y")} and not read([["x"]], {"decides": []}).decides


def test_an_answer_about_a_function_without_an_answer_is_obsolete():
    program = load(LEND.replace("-> bool", "").replace("result == (RULE);", "").replace("if result ", "if !old(b.lent) "))
    question = Decides("lend", [("b", "lent")])
    session = make_session("Ming", "0" * 64, [(question, explorer(contract()).reply(question))])
    assert rules(check(program, Record((session,)))) >= {"REVIEW_INCOMPLETE", "REVIEW_TOO_FEW"} and "REVIEW_DISAGREES" not in rules(check(program, Record((session,))))


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_asks_for_the_answer_alone(tmp_path):
    program = contract()
    asked, who = deck(program), explorer(program)
    answers = {review.question_id(q): draft(who, q, who.reply(q)) for q in asked.questions}
    general = next(q for q in asked.questions if isinstance(q, Decides))

    def export(answers, language):
        for name, text in (("page.html", review_page.render(program, asked, title="t")), ("answers.json", json.dumps(answers)), ("shim.js", SHIM)):
            (tmp_path / name).write_text(text, encoding="utf-8")
        return subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html"), str(tmp_path / "answers.json"), language], capture_output=True, encoding="utf-8", timeout=60)

    for language in ("zh", "en"):
        done = export(answers, language)
        assert done.returncode == 0, done.stderr
        given = {review.question_id(g.question): g.answer for g in review.read_session({"payload": done.stdout}, "page").given}
        assert given == {review.question_id(q): who.reply(q) for q in asked.questions}
    half = {"answers": {"b.lent": "yes", "b.loans": "no", "r.books": "yes"}}
    assert "incomplete" in export({**answers, review.question_id(general): half}, "zh").stderr


def test_what_is_said_to_change_the_answer_really_does():
    rows = [fuzz_influence.judge_answers(seed) for seed in (9166, *range(9000, 9030))]  # 9166: the answer is one of the inputs
    assert not [r["wrong"] for r in rows if r["verdict"] == "WRONG"]
    claims = sum((r["claims"] for r in rows if r["verdict"] != "skipped"), Counter())
    assert claims["decides"] >= 10 and claims["decides nothing"] >= 10 and claims["several answers"] >= 1 and not [c for c in claims if "?" in c]


@pytest.mark.parametrize("kind", fuzz_influence.DAMAGE[-2:])
def test_a_mistake_about_answers_is_noticed(kind, monkeypatch):
    monkeypatch.setattr(influence, "_only_answer", influence._only_answer)
    for name in ("decides", "answers"):
        monkeypatch.setattr(Influence, name, Influence.__dict__[name])  # put back afterwards
    assert fuzz_influence.damaged(kind, range(9000, 9040)) is not None

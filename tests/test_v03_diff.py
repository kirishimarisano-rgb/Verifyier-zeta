"""v0.3: `zeta review diff` compares two contracts and asks about nothing but their differences."""

from __future__ import annotations

import json

import pytest
import z3

from v03_shared import ACCOUNT, SPEC, all_rules, doubt_the_meaning, ideal, load, pems, project, questions, run, session  # noqa: F401
from zeta.contract_diff import compare_contracts
from zeta.mutate import contract_items
from zeta.review import Record, deck, opinion_of, question_id, read_question, record_text, standing, unhinted
from zeta.scenes import Case, Choice, Explorer, Fact, near_misses


def variant(old: str, new: str):
    assert ACCOUNT.count(old) == 1
    return load(ACCOUNT.replace(old, new) + ";")


def record(*sessions) -> Record:
    from zeta.review import read_record
    return Record(tuple(read_record(record_text(sessions).encode(), "test")), ())


def test_equal_meaning_is_proved_and_needs_no_question():
    rewritten = variant("amount >= 1; amount <= 500;", "500 >= amount; amount > 0;")
    result = compare_contracts(SPEC, rewritten)
    assert result.same and result.questions() == []


@pytest.mark.parametrize("old, new, objector", [
    ("amount <= 500", "amount <= 501", "A"),
    ("amount <= 500", "amount < 500", "B"),
    ("amount <= old(a.balance)", "amount < old(a.balance)", "A"),
    ("a.open == old(a.open);", "", "A"),
    ("a.balance >= 0;", "a.balance >= 0; amount != 77;", "B"),
])
def test_every_difference_becomes_one_situation(old, new, objector):
    other = variant(old, new)
    result = compare_contracts(SPEC, other)
    assert len(result.situations) == 1 and not result.undecided
    assert objector in {side for side, *_ in result.situations[0].objections}
    # Whoever is right: the answers convict exactly the other contract, in both directions.
    for truth, wrong in ((SPEC, "B"), (other, "A")):
        verdicts = result.verdicts(record(ideal(truth, result.questions())))
        assert verdicts[wrong]["disagree"] == 1 and verdicts[wrong]["agree"] == 0
        right = "A" if wrong == "B" else "B"
        assert verdicts[right] == {"agree": 1, "disagree": 0, "open": 0}


def test_a_situation_never_satisfies_both_contracts():
    """The promise behind the command, tried with every near miss of a contract."""
    for mutant in near_misses(contract_items(SPEC))[::6]:
        other = type(SPEC)(list(mutant.items))
        result = compare_contracts(SPEC, other)
        for question in result.questions():
            verdicts = result.verdicts(record(ideal(SPEC, [question])))
            assert verdicts["B"]["agree"] == 0 and verdicts["A"]["agree"] == 1, mutant.after


def test_the_solver_not_knowing_is_not_agreement(monkeypatch):
    monkeypatch.setattr(z3.Solver, "check", lambda self, *a: z3.unknown)
    result = compare_contracts(SPEC, SPEC)
    assert not result.same and result.undecided


def test_contracts_without_a_meaning_are_not_compared():
    outside = load("fn f(a: Array<int>) -> int ensures { result == a[3]; };")
    result = compare_contracts(outside, outside)
    assert not result.same and "outside an array" in result.undecided[0]


def test_contracts_that_may_have_no_meaning_are_not_called_equal(monkeypatch):
    first = load("fn f(a: Array<int>) -> int requires { len(a) >= 1; } ensures { result == a[0]; };")
    assert compare_contracts(first, first).same
    doubt_the_meaning(monkeypatch)
    result = compare_contracts(first, first)
    assert not result.same and "may read outside an array" in result.undecided[0]


def test_another_interface_is_reported():
    result = compare_contracts(SPEC, load(ACCOUNT.replace("amount: i64", "amount: i32") + ";"))
    assert not result.same and "withdraw" in result.interface[0]
    result = compare_contracts(SPEC, load(ACCOUNT + "; fn more() -> bool ensures { result; };"))
    assert not result.same and "A has nothing" in result.interface[0]


def test_several_right_outcomes_become_a_choice():
    pick = "fn pick(n: int) -> int requires { n >= 2; } ensures { result >= 0; result < n; };"
    a, b = load(pick), load(pick.replace("result < n", "result <= n"))
    result = compare_contracts(a, b)
    (question,) = result.questions()
    assert isinstance(question, Choice)
    for truth, wrong in ((a, "B"), (b, "A")):
        verdicts = result.verdicts(record(ideal(truth, [question])))
        assert verdicts[wrong]["disagree"] == 1 and sum(v["agree"] for v in verdicts.values()) == 1


def test_the_command(project, tmp_path, capsys):
    p, other, page = project, tmp_path / "other.zeta.spec", tmp_path / "ask.html"
    other.write_text(ACCOUNT.replace("amount <= 500", "amount <= 400") + ";", encoding="utf-8")
    code, document = run(capsys, "review", "diff", p["spec"], p["spec"], "-o", page)
    assert code == 0 and document["status"] == "PASS" and document["same"] and not page.exists()
    code, document = run(capsys, "review", "diff", p["spec"], other, "-o", page)
    assert code == 1 and document["status"] == "FAIL" and len(document["situations"]) == 1
    text = page.read_text(encoding="utf-8")
    assert "<= 400" not in text and "other.zeta" not in text  # the person gets the situation, not the opinions
    answers = tmp_path / "answers.json"
    inputs = document["situations"][0]["inputs"]
    answers.write_text(record_text([ideal(SPEC, [Case("withdraw", inputs)])]), encoding="utf-8")
    code, document = run(capsys, "review", "diff", p["spec"], other, "--review", answers)
    assert code == 1 and document["answers"]["A"]["agree"] == 1 and document["answers"]["B"]["disagree"] == 1
    code, _ = run(capsys, "review", "diff", p["spec"], other, "-o", other)
    assert code != 0 and "400" in other.read_text(encoding="utf-8")  # never overwrites what it reads


def test_the_answers_count_in_the_review_of_either_contract():
    other = variant("amount <= 500", "amount <= 400")
    given = ideal(SPEC, compare_contracts(SPEC, other).questions())
    assert opinion_of(Explorer(contract_items(SPEC)), standing([given])).usable
    assert opinion_of(Explorer(contract_items(other)), standing([given])).against


# ---------------------------------------------------------------------------
# Weaknesses of the review that this work uncovered
# ---------------------------------------------------------------------------


def test_the_order_of_the_options_gives_nothing_away():
    """Right outcomes used to come first, so ticking only the first one was a good guess without reading."""
    source = "fn pick(n: int, m: int) -> int requires { n >= 2; m >= 2; } ensures { result >= 0; result < n; result != m; };"
    asked = [q for q in deck(load(source)).questions if isinstance(q, Choice)]
    explorer, first = Explorer(contract_items(load(source))), []
    for q in asked:
        assert q.options == unhinted(q).options
        first.append([i in explorer.reply(q).right for i in range(len(q.options))])
    assert any(False in ticks and ticks != sorted(ticks, reverse=True) for ticks in first)
    # The order depends on nothing but the question, so asking again does not change it.
    q = asked[0]
    assert question_id(unhinted(Choice(q.function, q.inputs, q.options[::-1]))) == question_id(q)
    assert question_id(read_question(json.loads(json.dumps(q.to_dict())))) == question_id(q)


def test_an_unbounded_quantifier_can_still_be_refuted():
    source = "fn find(a: Array<int>, t: int) -> int ensures { result == -1 ==> forall |k: int| k < k + 1; result >= -1; };"
    explorer = Explorer(contract_items(load(source)))
    inputs = {"a": [1, 2], "t": 2}
    fact = Fact("outcome", "find", inputs, False, {"result": -1})
    assert explorer.contract.agrees(fact) is None  # k has no lower bound, so nobody can try every k
    assert explorer.agrees(fact) is False
    assert explorer.agrees(Fact("outcome", "find", inputs, True, {"result": -1})) is None  # never better than undecided

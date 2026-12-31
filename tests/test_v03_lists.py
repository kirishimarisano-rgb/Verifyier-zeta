"""Contracts about lists: is their content looked at or only their length, how long can they be, and can people read them?"""

from __future__ import annotations

import json
import shutil
import subprocess

import pytest

from v03_shared import PAGE, load
from zeta import review_page, scenes
from zeta.interp import same
from zeta.mutate import contract_items
from zeta.review import Record, check, deck, make_session, read_answer
from zeta.scenes import Explorer, Matters, near_misses

SHIFT = """
fn first(needs: Array<i64>, staff: Array<i64>) -> bool
    requires { len(needs) <= 40; len(staff) <= 100; }
    ensures { result == RULE; };
"""
MEANT = "(len(needs) > 0 && len(staff) > 0 && needs[0] <= staff[0])"


def findings(program, person, change=lambda q, a: a):
    asked = deck(program)
    return check(program, Record((make_session("Ming", asked.contract_sha256, [(q, change(q, person.reply(q))) for q in asked.questions]),))).findings


@pytest.fixture(scope="module")
def shift():
    program = load(SHIFT.replace("RULE", MEANT))
    return program, deck(program)


def test_a_contract_that_only_counts():
    """Somebody is there, but can they do the work? In both contracts the two lists matter, as long as nobody asks what is in them."""
    wrong = load(SHIFT.replace("RULE", "(len(needs) > 0 && len(staff) > 0)"))
    person, itself = Explorer(contract_items(load(SHIFT.replace("RULE", MEANT)))), Explorer(contract_items(wrong))
    said = [f.message for f in findings(wrong, person) if f.rule == "REVIEW_DISAGREES"]
    assert any("says that the items in needs, the items in staff can change what comes out, but in this contract it never does" in m for m in said)
    assert not findings(wrong, itself)


@pytest.mark.parametrize("clauses, whole, items", [
    ("result == (len(a) > 2);", "result", "nothing"),
    ("len(a) > 0 ==> result == (a[0] > 5);", "result", "result"),
    ("result == (len(a) > 0 && (exists |i: int| 0 <= i && i < len(a) && a[i] == x));", "result", "result"),
    ("result == (x > 0);", "nothing", "nothing"),
    ("len(b) == len(a);", "result nothing", "nothing"),  # only copied
    ("b == a;", "result nothing", "result nothing"),
    ("len(a) == 1 ==> result == (a[0] - a[0] == 0);", "result", "nothing"),  # mentioned, but without any effect
])
def test_the_items_apart_from_their_number(clauses, whole, items):
    explorer = Explorer(contract_items(load(f"fn f(a: Array<i64>, mut b: Array<i64>, x: i64) -> bool ensures {{ {clauses} }};")))
    for path, accepted in ((("a",), whole), (("a", "[]"), items)):
        told = {says: explorer.agrees(scenes.Fact("matters", "f", {}, says, path=path)) for says in ("result", "valid", "nothing")}
        assert {says for says, v in told.items() if v} >= set(accepted.split()) and told[explorer.influence.expected("f", path)] is True, (path, told)
        assert ("result" in accepted) or told["result"] is False, (path, told)
        assert accepted != "result" or told["nothing"] is False, (path, told)


def test_a_rule_about_one_list_is_not_a_comparison():
    explorer = Explorer(contract_items(load("fn f(a: Array<i64>, x: i64) -> bool requires { len(a) > 0; a[0] > 5; } ensures { result == (x > 0); };")))
    assert explorer.influence.mentions("f").compared == set() and explorer.influence.compared("f", ("a",)) is False


def test_everybody_is_asked_about_the_items(shift):
    program, asked = shift
    (general,) = [q for q in asked.questions if isinstance(q, Matters)]
    assert set(general.paths) == {("needs",), ("needs", "[]"), ("staff",), ("staff", "[]")}
    itself = Explorer(contract_items(program))
    short = Matters("first", [("needs",), ("staff",)])
    said = [(short, itself.reply(short)) if q is general else (q, itself.reply(q)) for q in asked.questions]
    found = check(program, Record((make_session("Ming", asked.contract_sha256, said),))).findings
    assert any(f.rule == "REVIEW_INCOMPLETE" and "the items in needs, the items in staff" in f.message for f in found)


def test_lists_as_long_as_the_contract_allows(shift):
    """The solver finds no list of 101 items in the time it has. Without one, nobody could finish this review."""
    program, asked = shift
    assert not asked.undecided
    lengths = {name: {len(q.inputs[name]) for q in asked.questions if getattr(q, "inputs", None)} for name in ("needs", "staff")}
    assert {40, 41} <= lengths["needs"] and {100, 101} <= lengths["staff"]
    assert not findings(program, Explorer(contract_items(program)))


@pytest.mark.parametrize("limit", ["len(staff) <= 99", "len(staff) <= 101", "len(staff) < 100"])
def test_a_limit_that_is_wrong_by_one_item(limit):
    wrong = load(SHIFT.replace("RULE", MEANT).replace("len(staff) <= 100", limit))
    assert "REVIEW_DISAGREES" in {f.rule for f in findings(wrong, Explorer(contract_items(load(SHIFT.replace("RULE", MEANT)))))}


def test_the_typical_list_can_be_empty():
    explorer = Explorer(contract_items(load("fn f(a: Array<bool>, x: i64) -> bool requires { len(a) <= 90; } ensures { result == (x > 0); };")),
                        examples={"f": {"a": [], "x": 1}})
    assert [len(i["a"]) for i in explorer._resized("f")] == [89, 90, 91]
    assert all(same(i, {"a": i["a"], "x": 1}) for i in explorer._resized("f"))


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
@pytest.mark.parametrize("language, within, count", [("zh", "staff裡面的內容（項數不變）", "共 101 項"), ("en", "What is in staff (with the same number of items)", "101 item(s)")])
def test_people_can_read_long_lists(shift, tmp_path, language, within, count):
    program, asked = shift
    shim = PAGE + r"""eval(pick(/<script>(.*?)<\/script>/s) + `
  state.lang = process.argv[3];
  const seen = D.questions.map((q, i) => { go(STEPS.findIndex(rows => rows.includes(i))); return main.textContent; });
  const i = D.questions.findIndex(q => q.kind === "matters"); go(STEPS.findIndex(rows => rows.includes(i)));
  main.all("div").filter(d => d.attributes.class === "code").forEach((_, k) => main.all("div").filter(d => d.attributes.class === "code")[k].all("button")[k % 2 ? 2 : 0].on.click());
  process.stdout.write(JSON.stringify({ seen, matters: JSON.parse(answerText(D.questions[i], answerOf(i))), 
    runs: [[], [1], [1, 1, 1], [1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 3, 3]].map(runs) }));`);
"""
    (tmp_path / "page.html").write_text(review_page.render(program, asked, title="t"), encoding="utf-8")
    (tmp_path / "shim.js").write_text(shim, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html"), language], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    found = json.loads(done.stdout)
    assert found["runs"] == [[], [[0, 0]], [[0, 0], [1, 1], [2, 2]], [[0, 3]], [[0, 0], [1, 5], [6, 6], [7, 7]]]
    general = next(i for i, q in enumerate(asked.questions) if isinstance(q, Matters))
    assert within in found["seen"][general]
    (longest,) = {text for q, text in zip(asked.questions, found["seen"]) if len(getattr(q, "inputs", {}).get("staff", ())) == 101}
    assert count in longest and "– #100" in longest and len(longest) < 600
    answer = read_answer(asked.questions[general], found["matters"])
    assert answer.matters == {("needs",), ("staff",)} and not answer.limited


def test_the_same_facts_for_every_part_of_a_list():
    """A list of records counts as one list. What is inside the records is part of "what is in it"."""
    explorer = Explorer(contract_items(load("""struct Item { price: i64, sold: bool }
        fn f(items: Array<Item>, x: i64) -> bool requires { len(items) <= 3; } ensures { result == (len(items) > 0 && items[0].price > x); };""")))
    assert explorer.unasked("f", [], Matters) == [("items",), ("items", "[]"), ("x",)]
    assert explorer.influence.expected("f", ("items", "[]")) == "result"
    assert not explorer.explore(near_misses(explorer.items)).undecided

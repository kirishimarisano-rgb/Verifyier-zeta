"""Functions that answer with a code, 0 = no, 1 = a clerk decides, 2 = yes: "for which ages is it still 2?"."""

from __future__ import annotations

import html
import json
import re
import shutil
import subprocess
from dataclasses import replace
from unittest.mock import patch

import pytest

from v03_shared import PAGE, run
from zeta import review_page
from zeta.interp import Undecided
from zeta.mutate import answers_with_code, contract_items
from zeta.parser import parse_source
from zeta.repair import propose
from zeta.review import Record, ReviewError, answer_to_dict, check, deck, describe, make_session, read_answer, read_question, says
from zeta.scales import Scales
from zeta.scenes import Answer, Case, Explorer, Span, facts_of, put
from zeta.typecheck import typecheck_program

CHECK = """fn check(age: u32, amount: i64, vip: bool, country: u32) -> u32
    requires { age <= 120; amount >= 0; country <= 200; }
    ensures { result <= 2; (result == 0) == (age < 18 || amount > 900 NO); (result == 2) == (!(age < 18 || amount > 900 NO) && (amount <= 100 || vip) YES); };"""


def load(no: str = "", yes: str = "", text: str = CHECK):
    program = parse_source(text.replace("NO", no).replace("YES", yes))
    typecheck_program(program)
    return program


def rules(result):
    return {f.rule for f in result.findings}


def record(asked, person):
    return Record((make_session("Ming", asked.contract_sha256, [(q, person.reply(q)) for q in asked.questions]),))


PLAIN = load()
ASKED = deck(PLAIN)
ITSELF = Explorer(contract_items(PLAIN))
SPANS = [q for q in ASKED.questions if isinstance(q, Span)]


def test_every_result_but_one_is_asked_about():
    assert ITSELF.edges.results("check") == [0, 1, 2]
    aims = ITSELF.edges.aims("check")
    assert len(aims) == 2 and {q.aim for q in SPANS} == set(aims)
    assert all(ITSELF.right_outcome(ITSELF.models["check"], q.inputs) == {"result": q.aim} for q in SPANS if q.inputs)
    assert not rules(check(PLAIN, record(ASKED, ITSELF)))
    # Small, medium and large amounts are for functions that calculate something.
    assert len(ASKED.questions) <= 20 and not list(Scales(ITSELF).missing("check", []))


@pytest.mark.parametrize("no, yes", [
    ("|| country == 7", ""), ("|| age > 80", ""), ("|| vip && amount > 700", ""),
    ("", "&& age < 65"), ("", "&& country != 3"), ("", "&& (age < 65 || amount <= 50)"), ("", "|| age == 30 && amount <= 900"),
])
def test_a_rule_that_nobody_wrote_down(no, yes):
    person = Explorer(contract_items(load(no, yes)))
    assert "REVIEW_DISAGREES" in rules(check(PLAIN, record(ASKED, person)))


def test_the_ranges_are_right():
    contract, fn = ITSELF.contract.interp, ITSELF.contract.interp.fns["check"]
    for question in SPANS:
        answer = ITSELF.reply(question)
        if not question.inputs:
            continue
        for v in question.values or range(0, 1100, 1 if question.path == ("age",) else 7):
            inputs = put(question.inputs, question.path, bool(v) if question.path == ("vip",) else v)
            real = contract.accepts_input(fn, inputs) and contract.accepts_outcome(fn, inputs, {"result": question.aim})
            assert real == ITSELF.edges.claims(answer, v, question.values), (question, v)


def test_each_of_these_questions_is_needed():
    said = [(q, ITSELF.reply(q)) for q in ASKED.questions]
    for question in SPANS:
        rest = Record((make_session("Ming", ASKED.contract_sha256, [(q, a) for q, a in said if q is not question]),))
        assert "REVIEW_INCOMPLETE" in rules(check(PLAIN, rest)), describe(question)
    # Whoever asks about another result has not asked about this one.
    moved = [(replace(q, aim=1 if q.aim != 1 else 0), None) if q is SPANS[0] else (q, a) for q, a in said]
    moved = [(q, ITSELF.reply(q)) if q is not SPANS[0] else (q, a) for q, a in moved]
    assert "REVIEW_INCOMPLETE" in rules(check(PLAIN, Record((make_session("Ming", ASKED.contract_sha256, moved),))))


KINDS = load(text="fn f(kind: u32, vip: bool) -> u32 requires { kind <= 3; } ensures { result == (if kind == 3 { 0 } else { if vip { 2 } else { 1 } }); };")


@pytest.mark.parametrize("program, needed", [
    (KINDS, {("kind", False), ("kind", True), ("vip", False)}), (PLAIN, {("age", False), ("age", True), ("amount", False), ("amount", True)}),
], ids=["no limits", "limits"])
def test_answers_about_one_result_say_nothing_about_another(program, needed):
    explorer = Explorer(contract_items(program))
    (name,) = explorer.models
    asked = list(explorer.edges.missing(name, []))
    facts = [f for q, a in asked for f in facts_of(q, a)]
    assert not list(explorer.edges.missing(name, facts))
    for aim in explorer.edges.aims(name):
        assert needed <= {(q.path[0], bool(q.inputs)) for q, _ in asked if isinstance(q, Span) and q.aim == aim}

    def about(fact):
        return fact.aim if fact.kind == "span" else (fact.outcome or {}).get("result")

    for question, answer in asked:
        aim = question.aim if isinstance(question, Span) else answer.outcome["result"]
        others = [f for f in facts if about(f) != aim]
        assert question.to_dict() in [q.to_dict() for q, _ in explorer.edges.missing(name, others)], describe(question)


def test_a_borderline_case_of_another_result_does_not_count():
    """101 and 51 miss both limits by one. That is borderline for a 2 as well, but which amounts give a 1 there says nothing about 2."""
    explorer = Explorer(contract_items(load(text="""fn f(amount: i64, score: i64, closed: bool) -> u32 requires { amount >= 0; score >= 0; }
        ensures { result == (if closed { 0 } else { if amount <= 100 && score <= 50 { 2 } else { 1 } }); };""")))
    asked = list(explorer.edges.missing("f", []))
    (wanted,) = [q for q, _ in asked if isinstance(q, Span) and q.aim == 2 and q.path == ("amount",) and q.inputs]
    assert wanted.inputs == {"amount": 100, "score": 50, "closed": False}
    missed = {"amount": 101, "score": 51, "closed": False}
    assert explorer.edges.met("f", wanted.inputs, 2) <= explorer.edges.met("f", missed, 2)
    other = replace(wanted, inputs=missed, aim=1)
    facts = [f for q, a in asked if q is not wanted for f in facts_of(q, a)] + facts_of(other, explorer.reply(other))
    assert wanted.to_dict() in [q.to_dict() for q, _ in explorer.edges.missing("f", facts)]


def test_a_case_with_another_result_confirms_nothing():
    explorer = Explorer(contract_items(load(text="fn f(vip: bool) -> u32 ensures { result == (if vip { 2 } else { 1 }); };")))
    (aim,), yes = explorer.edges.aims("f"), {"vip": True}
    wanted, other = ((yes, {"vip": False}) if aim == 2 else ({"vip": False}, yes))

    def cases(inputs):
        known = facts_of(*explorer.ask("f", inputs))
        return [q.inputs for q, _ in explorer.edges.missing("f", known) if isinstance(q, Case)]

    assert cases(other) == [wanted] and cases(wanted) == []


def test_the_same_limits_with_another_result_confirm_nothing():
    """A member with an empty basket gets a 0. That does not show anybody what a member gets otherwise."""
    explorer = Explorer(contract_items(load(text="""fn f(vip: bool, basket: Array<i64>) -> u32
        ensures { result == (if len(basket) == 0 { 0 } else { if vip { 2 } else { 1 } }); };""")))
    aims, empty = [a for a in explorer.edges.aims("f") if a], []
    assert aims
    for aim in aims:
        vip = aim == 2
        question, answer = explorer.ask("f", {"vip": vip, "basket": empty})
        assert isinstance(question, Case) and answer.outcome == {"result": 0}
        asked = [(q.inputs["vip"], a.outcome["result"]) for q, a in explorer.edges.missing("f", facts_of(question, answer)) if isinstance(q, Case)]
        assert (vip, aim) in asked


def test_an_answer_that_is_wrong_by_one():
    question = next(q for q in SPANS if q.path == ("amount",) and q.inputs)
    answer = ITSELF.reply(question)
    ends = [(end, value) for end in ("low", "high") if (value := getattr(answer, end))]
    assert ends
    for end, value in ends:
        for wrong in (value - 1, value + 1):
            assert ITSELF.agrees(facts_of(question, replace(answer, **{end: wrong}))[0]) is False
    assert ITSELF.agrees(facts_of(question, answer)[0]) is True


def test_the_result_is_part_of_the_question():
    question = Span("check", {"age": 18, "amount": 5, "vip": False, "country": 0}, ("age",), None, 2)
    raw = json.loads(json.dumps(question.to_dict()))
    assert raw["result"] == 2 and read_question(raw) == question
    assert describe(question).endswith("gives 2") and describe(replace(question, inputs={})).endswith("check can give 2 at all")
    assert says(question, Answer(False)) == "never the result 2"
    assert read_answer(question, answer_to_dict(question, Answer(True, low=18))) == Answer(True, low=18)
    assert "result" not in Span("sell", {}, ("age",)).to_dict()  # files from before stay as they are
    for bad in (True, "2", None, 2.0):
        with pytest.raises(ReviewError, match="result must be an integer"):
            read_question({**raw, "result": bad})
    with pytest.raises(ReviewError):
        read_question({"kind": "case", "function": "check", "inputs": {}, "result": 2})


def test_yes_is_no_code_and_a_code_is_not_yes():
    """An answer about another kind of function says nothing about this one."""
    said = [(q, ITSELF.reply(q)) for q in ASKED.questions]
    without = [(replace(q, aim=None) if q is SPANS[0] else q, a) for q, a in said]
    found = rules(check(PLAIN, Record((make_session("Ming", ASKED.contract_sha256, without),))))
    assert {"REVIEW_OBSOLETE", "REVIEW_INCOMPLETE"} <= found
    yes_or_no = load(text="fn ok(age: u32) -> bool ensures { result == (age >= 18); };")
    explorer, asked = Explorer(contract_items(yes_or_no)), deck(yes_or_no)
    changed = [(replace(q, aim=1) if isinstance(q, Span) else q, explorer.reply(q)) for q in asked.questions]
    assert {"REVIEW_OBSOLETE", "REVIEW_INCOMPLETE"} <= rules(check(yes_or_no, Record((make_session("Ming", asked.contract_sha256, changed),))))


@pytest.mark.parametrize("signature, ensures, codes", [
    ("(x: i64) -> u32", "result == (if x > 3 { 1 } else { 0 });", [0, 1]),
    ("(x: i64) -> i64", "x > 3 ==> result == -1; x <= 3 ==> result == 5;", [-1, 5]),
    ("(x: i64) -> u32", "result == level(x);", [0, 1, 2]),  # a helper that only returns fixed numbers
    ("(mode: u32, x: i64) -> u32", "result == (if x > 3 { mode } else { 0 });", [0, 1, 2]),  # an input that is a code itself
    ("(x: i64) -> i64", "result == x;", []),
    ("(x: i64) -> i64", "result >= 0; result * 2 <= x || result == 0;", []),
    ("(x: i64) -> i64", "result == (if x > 3 { x } else { 0 });", []),
    ("(xs: Array<i64>, x: i64) -> i64", "result >= -1; result < len(xs); result >= 0 ==> xs[result] == x;", []),
])
def test_what_is_a_code(signature, ensures, codes):
    requires = "mode <= 2; mode != 9;" if "mode" in signature else ""
    program = load(text="spec fn level(x: int) -> int { if x > 10 { 2 } else { if x > 5 { 1 } else { 0 } } }\n"
                        f"fn f{signature} requires {{ {requires} }} ensures {{ {ensures} }};")
    explorer = Explorer(contract_items(program))
    assert answers_with_code(explorer.items, explorer.models["f"].fn) == bool(codes)
    assert explorer.edges.results("f") == codes and len(explorer.edges.aims("f")) == max(0, len(codes) - 1)


def test_many_results_are_an_amount():
    branches = "".join(f"x == {i} ==> result == {i * 3}; " for i in range(8))
    explorer = Explorer(contract_items(load(text=f"fn f(x: u32) -> u32 requires {{ x < 8; }} ensures {{ {branches} }};")))
    assert explorer.edges.results("f") == [] and explorer.edges.aims("f") == []


def test_a_doubt_about_the_results_never_passes():
    """Z3 cannot say which results there are. Then nobody knows what has to be asked."""
    explorer = Explorer(contract_items(PLAIN))
    with patch.object(Explorer, "_never", lambda *a: None), patch.object(Explorer, "_find", lambda *a: None):
        with pytest.raises(Undecided, match="which results check can have"):
            explorer.edges.results("check")
    answered = record(ASKED, ITSELF)
    with patch("zeta.edges.Edges.results", side_effect=Undecided("Z3 cannot tell")):
        assert "REVIEW_UNDECIDED" in rules(check(PLAIN, answered)) or "REVIEW_INCOMPLETE" in rules(check(PLAIN, answered))


def test_an_impossible_result_is_no_contradiction():
    """`result` is not negative, and a contract need not say so. The quick test once took -1 for another possible answer."""
    program = load(text="fn f(x: i64) -> u32 ensures { result <= 2; (result == 0) == (x > 9); (result == 2) == (x < 3); };")
    explorer = Explorer(contract_items(program))
    for v, low, high in ((5, 3, 9), (10, 10, None), (0, None, 2)):
        aim = {5: 1, 10: 0, 0: 2}[v]
        question = Span("f", {"x": v}, ("x",), None, aim)
        answer = explorer.reply(question)
        assert (answer.low, answer.high) == (low, high) and explorer.contract.agrees(facts_of(question, answer)[0]) is not False
        assert explorer.agrees(facts_of(question, answer)[0]) is True


@pytest.mark.parametrize("yes, change", [("&& age < 65", "age <= 64"), ("&& country != 3", "country != 3")])
def test_the_missing_rule_is_written_down(yes, change):
    person, given = Explorer(contract_items(load(yes=yes))), record(ASKED, Explorer(contract_items(load(yes=yes))))
    for _ in range(4):
        found = propose(PLAIN, given)
        if found.repairs or not (more := found.follow_ups()):
            break
        assert all(q.aim is not None for q in more if isinstance(q, Span))
        given = Record((*given.sessions, make_session("Ming", ASKED.contract_sha256, [(q, person.reply(q)) for q in more], follows=[given.sessions[-1].digest])))
    model = person.models["check"]
    assert any(change in c.after for r in found.repairs for c in r.changes)
    assert any(person._same_meaning(model, person._twin(model, r.items)) for r in found.repairs)


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_for_a_function_with_codes(tmp_path):
    """Questions without a situation share a page. A question with one stands alone: its neighbour would show the value that was asked for."""
    shim = PAGE + r"""eval(pick(/<script>(.*?)<\/script>/s) + `
  const seen = STEPS.map((rows, k) => { go(k); return { rows, text: main.textContent, situations: main.all("dl").length }; });
  STEPS.forEach((rows, k) => { if (!free(D.questions[rows[0]])) return; go(k);
    rows.forEach((_, n) => { const part = () => main.all("section")[n], press = (el, text) => el.all("button").find(b => b.textContent === text).on.click();
      if (D.questions[rows[n]].values) part().all("div").filter(d => d.attributes.class === "code" || d.className === "code").forEach((_, c) => press(part().all("div").filter(d => d.attributes.class === "code" || d.className === "code")[c], t(c % 2 ? "cannot" : "can")));
      else press(part(), t("span_no")); }); });
  process.stdout.write(JSON.stringify({ seen, answers: D.questions.map((q, i) => complete(i) ? answerText(q, answerOf(i)) : null) }));`);
"""
    (tmp_path / "page.html").write_text(review_page.render(PLAIN, ASKED, title="t"), encoding="utf-8")
    (tmp_path / "shim.js").write_text(shim, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html")], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    found = json.loads(done.stdout)
    assert sorted(i for step in found["seen"] for i in step["rows"]) == list(range(len(ASKED.questions)))
    for step in found["seen"]:
        asked = [ASKED.questions[i] for i in step["rows"]]
        spans = [q for q in asked if isinstance(q, Span)]
        if not spans:
            continue
        assert spans == asked and len({q.aim for q in spans}) == 1 and f"是 {spans[0].aim}" in step["text"]
        assert all(q.path[-1] in step["text"] for q in spans)
        if spans[0].inputs:
            assert len(spans) == 1 and step["situations"] == 1 and "可以變動" in step["text"]
            (name,) = spans[0].path  # its value is the very limit in the contract, and must not stand next to the question
            assert f"{name}（可以變動的是這一項）" in step["text"] and f"{name}{spans[0].inputs[name]}" not in step["text"]
        else:
            assert step["situations"] == 0 and len(spans) > 1
    for question, text in zip(ASKED.questions, found["answers"]):
        loose = isinstance(question, Span) and not question.inputs
        assert (text is not None) == loose and (not loose or text == ('{"values":[0]}' if question.values else '{"allowed":false}')), describe(question)


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_never_shows_the_value_that_it_asks_for(tmp_path):
    """The situations are exactly at the limits of the contract. 4321 next to "how much may it be?" is an invitation to copy it."""
    program = load(text="struct Card { limit: i64, age: u32 } fn pay(card: Card, amount: i64) -> bool requires { card.limit >= 0; card.limit <= 8765; "
                        "amount > 0; } ensures { result == (amount <= 4321 && card.age >= 47 && amount <= card.limit); };")
    asked = deck(program)
    assert {(type(q).__name__, q.path) for q in asked.questions if hasattr(q, "path")} >= {
        ("Span", ("amount",)), ("Span", ("card", "age")), ("Limit", ("card", "limit"))}
    shim = PAGE + r"""eval(pick(/<script>(.*?)<\/script>/s) + `
  process.stdout.write(JSON.stringify(D.questions.map((q, i) => { go(STEPS.findIndex(rows => rows.includes(i)));
    return Object.fromEntries(main.all("dt").map((dt, k) => [dt.textContent, main.all("dd")[k].textContent])); })));`);
"""
    (tmp_path / "page.html").write_text(review_page.render(program, asked, title="t"), encoding="utf-8")
    (tmp_path / "shim.js").write_text(shim, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html")], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    checked = 0
    for question, shown in zip(asked.questions, json.loads(done.stdout)):
        if hasattr(question, "path") and question.inputs:
            assert shown.pop(question.path[-1]) == "（可以變動的是這一項）", describe(question)
            assert all("變動" not in text for name, text in shown.items() if name != "card") and len(shown) == 3
            checked += 1
    assert checked >= 4


# ---------------------------------------------------------------------------
# Names for people
# ---------------------------------------------------------------------------


def _texts(tmp_path, page: str) -> list[str]:
    shim = PAGE + r"""eval(pick(/<script>(.*?)<\/script>/s) + `
  process.stdout.write(JSON.stringify(STEPS.map((_, k) => { go(k); return main.textContent; })));`);
"""
    (tmp_path / "page.html").write_text(page, encoding="utf-8")
    (tmp_path / "shim.js").write_text(shim, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html")], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    return json.loads(done.stdout)


def test_a_list_of_names_to_fill_in(tmp_path, capsys):
    spec, words = tmp_path / "check.zeta.spec", tmp_path / "check.zeta.words.json"
    spec.write_text(CHECK.replace("NO", "").replace("YES", "").replace("fn check(age: u32, amount: i64,", "struct Who { age: u32 }\nfn check(who: Who, amount: i64,").replace("age ", "who.age "), encoding="utf-8")
    code, said = run(capsys, "review", "words", spec)
    assert code == 0 and said["out_file"] == str(words)
    blank = json.loads(words.read_text(encoding="utf-8"))
    assert blank["functions"]["check"]["result"] == {"name": "", "values": {"0": "", "1": "", "2": ""}}  # codes, all of them
    assert blank["functions"]["check"]["inputs"].keys() == {"who", "amount", "vip", "country"} and blank["structs"] == {"Who": {"fields": {"age": {"name": "", "unit": ""}}}}

    program = parse_source(spec.read_text(encoding="utf-8"))
    typecheck_program(program)
    empty = review_page.load_words(words, program)
    assert review_page.unnamed(program, empty) == [
        "check", "check.who", "check.amount", "check.vip", "check.country", "result of check", "result of check = 0", "result of check = 1", "result of check = 2", "Who.age"]
    assert review_page.unnamed(program, review_page.NO_WORDS) == review_page.unnamed(program, empty)
    if shutil.which("node"):  # whatever is still empty looks as if the file were not there
        asked = deck(program)
        assert _texts(tmp_path, review_page.render(program, asked, title="t", words=empty)) == _texts(tmp_path, review_page.render(program, asked, title="t"))

    blank["functions"]["check"]["result"].update(name="Decision", values={"0": "no", "1": "", "2": "yes"})
    words.write_text(json.dumps(blank), encoding="utf-8")
    code, said = run(capsys, "review", "words", spec)
    assert code != 0 and "exists already" in str(said) and json.loads(words.read_text(encoding="utf-8")) == blank  # nobody's work is lost
    code, said = run(capsys, "review", "ask", spec, "--words", words, "-o", tmp_path / "page.html")
    raw = re.search(r'id="data">(.*?)</script>', (tmp_path / "page.html").read_text(encoding="utf-8"), re.S).group(1)
    assert json.loads(html.unescape(raw))["words"] == {"functions": {"check": {"result": {"name": "Decision", "values": {"0": "no", "1": "", "2": "yes"}}}}, "structs": {}}
    assert code == 0 and said["unnamed"] == ["check", "check.who", "check.amount", "check.vip", "check.country", "result of check = 1", "Who.age"]

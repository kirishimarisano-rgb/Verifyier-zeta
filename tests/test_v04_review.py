"""Reviews of contracts with enums, maps and arrays of any length: the questions, the page, and what a receipt says later."""

from __future__ import annotations

import json
import shutil
import subprocess
from dataclasses import replace
from functools import lru_cache
from pathlib import Path

import pytest

from zeta import review, review_page
from zeta.ast_nodes import MapType
from zeta.chain import signature_path, signature_text, verify_receipt
from zeta.cli import main as cli_main
from zeta.codegen import build_verified
from zeta.interp import Undecided
from zeta.keys import SIGNERS_VERSION, Signer, load_signers, new_key
from zeta.mutate import contract_items
from zeta.parser import parse_source
from zeta.plugins import PluginConfig
from zeta.registry import ReviewError
from zeta.review import Record, check, deck, make_session, read_answer, read_question, record_text, sign
from zeta.scenes import Answer, Case, Choice, Explorer, Limit, Reach, Span, flat, get
from zeta.typecheck import typecheck_program

from test_v03_review import draft

ROOT = Path(__file__).resolve().parent.parent

LAMP = """
enum Lamp { Off, On, Broken }
enum Press { Short, Long }
spec fn after(s: Lamp, p: Press) -> Lamp {
    match s { Lamp::Broken => Lamp::Broken, Lamp::Off => Lamp::On, Lamp::On => if p == Press::Long { Lamp::On } else { Lamp::Off }, }
}
fn press(s: Lamp, p: Press) -> Lamp ensures { result == after(s, p); };
"""
ROLES = """
enum Role { Guest, Clerk, Boss }
fn may_pay(roles: Map<u32, Role>, who: u32, amount: int) -> bool
    requires { amount >= 0; }
    ensures { result == (has_key(roles, who) && (roles[who] == Role::Boss || (roles[who] == Role::Clerk && amount <= 500))); };
"""
STOCK = """
fn take(mut stock: Map<u32, int>, item: u32, n: int) -> int
    requires { has_key(stock, item); 1 <= n; n <= stock[item]; }
    ensures { has_key(stock, item); stock[item] == old(stock)[item] - n; result == stock[item];
              forall |k: u32| k != item ==> has_key(stock, k) == has_key(old(stock), k);
              forall |k: u32| (k != item && has_key(old(stock), k)) ==> stock[k] == old(stock)[k]; };
"""
QUEUE = "fn admits(queue: Array<int>, vip: bool) -> bool ensures { result == (len(queue) < 7 || vip && len(queue) < 90); };"
LONG = "fn store(packet: Array<u32>) -> int requires { len(packet) >= 2; len(packet) <= 65536; } ensures { result == len(packet); };"
SHORT = {"lamp": LAMP, "roles": ROLES, "stock": STOCK, "queue": QUEUE, "long": LONG}


@lru_cache(maxsize=None)
def load(name: str):
    program = parse_source(SHORT[name] if name in SHORT else (ROOT / "examples" / f"{name}.zeta.spec").read_text(encoding="utf-8"))
    typecheck_program(program)
    return program


@lru_cache(maxsize=None)
def asked(name: str):
    """The questions about a contract, and what somebody says who wants exactly this contract."""
    program = load(name)
    found, explorer = deck(program), Explorer(contract_items(program))
    return found, explorer, [(q, explorer.reply(q)) for q in found.questions]


def rules(result) -> set[str]:
    return {f.rule for f in result.findings}


def judged(said, contract: str):
    program = parse_source(SHORT.get(contract, contract))
    typecheck_program(program)
    return check(program, Record((make_session("Ming", review.contract_sha256(program), said),)))


# ---------------------------------------------------------------------------
# A review can be finished
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", [*SHORT, "protocol_frame", "recursive_math", "verified_ledger"])
def test_a_review_of_the_new_types_can_be_finished(name: str, tmp_path: Path) -> None:
    found, _, said = asked(name)
    assert found.undecided == [] and None not in [a for _, a in said]
    session = make_session("Ming", found.contract_sha256, said)
    assert check(load(name), Record((session,))).findings == []
    # In a file the keys of a map are text. The same answers have to mean the same afterwards.
    again = review.read_session({"payload": session.payload}, "file")
    assert [review.question_id(g.question) for g in again.given] == [review.question_id(q) for q in found.questions]
    assert check(load(name), Record((again,))).findings == []
    for language in ("zh", "en") if shutil.which("node") else ():
        page = open_page(tmp_path, name, language)
        assert page["left"] == 0
        session = review.read_session({"payload": page["payload"]}, "page")
        assert [review.question_id(g.question) for g in session.given] == [review.question_id(q) for q in found.questions]
        assert [g.answer for g in session.given] == [g.answer for g in again.given]
        assert not any("::" in text or "[object" in text or "undefined" in text for text in page["shown"]), page["shown"]


WRONG = {
    "lamp": ("Lamp::Off => Lamp::On", "Lamp::Off => Lamp::Off"),
    "a broken lamp": ("Lamp::Broken => Lamp::Broken", "Lamp::Broken => Lamp::On"),
    "roles": ("amount <= 500", "amount <= 501"),
    "somebody who is not there": ("has_key(roles, who) && (roles[who] == Role::Boss ||", "(has_key(roles, who) ==> roles[who] == Role::Boss) || has_key(roles, who) && (false ||"),
    "stock": ("n <= stock[item]", "n < stock[item]"),
    "the others": ("forall |k: u32| (k != item && has_key(old(stock), k)) ==> stock[k] == old(stock)[k];", ""),
    "queue": ("len(queue) < 7", "len(queue) <= 7"),
    "vip": ("len(queue) < 90", "len(queue) < 89"),
    "long": ("len(packet) <= 65536", "len(packet) <= 65535"),
    "no limit": ("len(packet) <= 65536;", ""),
}


@pytest.mark.parametrize("what", WRONG)
def test_a_contract_that_is_slightly_wrong_contradicts_the_answers(what: str) -> None:
    before, after = WRONG[what]
    (name,) = [n for n, text in SHORT.items() if before in text]
    result = judged(asked(name)[2], SHORT[name].replace(before, after))
    assert "REVIEW_DISAGREES" in rules(result), result.findings


# ---------------------------------------------------------------------------
# The page
# ---------------------------------------------------------------------------

DOM = """
const fs = require("fs"), page = fs.readFileSync(process.argv[2], "utf8"), pick = r => r.exec(page)[1];
class Node_ {
  constructor(tag) { this.tag = tag; this.kids = []; this.attributes = {}; this.style = {}; this.on = {}; }
  append(...kids) { this.kids.push(...kids); } replaceChildren(...kids) { this.kids = kids; }
  setAttribute(k, v) { this.attributes[k] = v; } addEventListener(k, f) { this.on[k] = f; } querySelector() { return null; } focus() {}
  get textContent() { return this.kids.map(k => typeof k === "object" ? k.textContent : String(k)).join(" "); } set textContent(v) { this.kids = [v]; }
  all(tag) { return this.kids.flatMap(k => typeof k === "object" ? [...(k.tag === tag ? [k] : []), ...k.all(tag)] : []); }
}
const parts = {};
globalThis.document = { getElementById: id => parts[id] || (parts[id] = new Node_("div")), createElement: tag => new Node_(tag), documentElement: {}, querySelector: () => new Node_("x"), body: new Node_("body") };
globalThis.scrollTo = () => {}; globalThis.scrollY = 0;
globalThis.localStorage = { getItem: () => JSON.stringify({ name: "Ming", lang: process.argv[4], answers: JSON.parse(fs.readFileSync(process.argv[3], "utf8")) }), setItem() {} };
document.getElementById("data").textContent = pick(/id="data">(.*?)<\\/script>/s);
eval(pick(/<script>(.*?)<\\/script>/s) + `
  const shown = D.questions.map((q, i) => [].concat(body(q, answerOf(i), () => {})).flat(9).filter(Boolean).map(e => e.textContent).join(" | "));
  for (let i = -1; i <= D.questions.length; i++) { state.at = i; draw(); }
  ${process.argv[5] || ""}
  process.stdout.write(JSON.stringify({ shown, left: progress(), payload: progress() === 0 ? payload() : null }));`);
"""


def typed_in(value, t, structs):
    """A value the way the page keeps it while it is being edited: a map is a list of pairs."""
    if isinstance(t, MapType):
        return [[k if isinstance(k, (bool, str)) else str(k), review_page._exact(v)] for k, v in value.items()]
    return review_page._exact(value)


def open_page(folder: Path, name: str, language: str = "zh", *, words=review_page.NO_WORDS, answers=None, questions=None, act: str = "") -> dict:
    found, explorer, said = asked(name)
    if questions is not None:
        found, said = replace(found, questions=questions), [(q, explorer.reply(q)) for q in questions]
    if answers is None:
        answers = {}
        for q, a in said:
            answers[review.question_id(q)] = kept = draft(explorer, q, a)
            for path, t in explorer._output_leaves(explorer.models[q.function]) if "parts" in kept else ():
                kept["parts"][".".join(path)]["value"] = typed_in(get(flat(a.outcome), path), t, explorer.structs)
    for file, text in (("page.html", review_page.render(load(name), found, title="t", words=words)), ("answers.json", json.dumps(answers)), ("dom.js", DOM)):
        (folder / file).write_text(text, encoding="utf-8")
    done = subprocess.run(["node", *(str(folder / f) for f in ("dom.js", "page.html", "answers.json")), language, act], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    return json.loads(done.stdout)


node = pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")


@node
def test_variants_have_names_that_people_know(tmp_path: Path) -> None:
    program = load("roles")
    blank = review_page.blank_words(program)
    assert blank["enums"] == {"Role": {"variants": {"Guest": "", "Clerk": "", "Boss": ""}}}
    blank["enums"]["Role"]["variants"] = {"Guest": "訪客", "Clerk": "店員"}
    path = tmp_path / "roles.zeta.words.json"
    path.write_text(json.dumps(blank), encoding="utf-8")
    words = review_page.load_words(path, program)
    assert "Role::Boss" in review_page.unnamed(program, words) and "Role::Clerk" not in review_page.unnamed(program, words)
    text = " ".join(open_page(tmp_path, "roles", words=words)["shown"])
    assert "店員" in text and "Clerk" not in text and "Boss" in text
    for bad in ({"Role": {"variants": {"Owner": "x"}}}, {"Role": {"variants": {"Boss": 3}}}, {"Roles": {}}, {"Role": {"names": {}}}):
        path.write_text(json.dumps({**blank, "enums": bad}), encoding="utf-8")
        with pytest.raises(ReviewError):
            review_page.load_words(path, program)


@node
@pytest.mark.parametrize("name", ["queue", "long", "protocol_frame"])
def test_the_page_never_says_how_many_items_there_are_when_it_asks_for_that(name: str, tmp_path: Path) -> None:
    found, explorer, _ = asked(name)
    sizes = [q for q in found.questions if isinstance(q, (Limit, Span)) and q.path[-1] == "#" and q.inputs]
    assert sizes
    # The same items, and one, two or three more that are like the first: it is the same question, so it has to look the same.
    looks = []
    for more in range(4):
        longer = [replace(q, inputs=review_put(q, more)) for q in sizes]
        looks.append(open_page(tmp_path, name, questions=longer, answers={})["shown"])
    assert looks[0] == looks[1] == looks[2] == looks[3]
    assert "之後每一項" in looks[0][0] and "共" not in looks[0][0]


def review_put(question, more: int):
    from zeta.scenes import put
    return put(question.inputs, question.path, len(get(question.inputs, question.path[:-1])) + more)


@node
def test_an_empty_list_is_not_called_empty_when_its_length_is_the_question(tmp_path: Path) -> None:
    shown = open_page(tmp_path, "queue", questions=[Span("admits", {"queue": [], "vip": True}, ("queue", "#"))], answers={})["shown"][0]
    assert "空的" not in shown and "自由想像" in shown and "0" not in shown


@node
def test_a_map_is_filled_in_entry_by_entry(tmp_path: Path) -> None:
    question = Case("take", {"stock": {3: 9, 20: 1}, "item": 3, "n": 4})
    key = review.question_id(question)

    def session(pairs):
        page = open_page(tmp_path, "stock", questions=[question], answers={
            key: {"allowed": True, "parts": {"result": {"value": "5", "open": False}, "stock": {"value": pairs, "open": False}}}})
        return page["payload"] and review.read_session({"payload": page["payload"]}, "page").given[0].answer

    right = asked("stock")[1].reply(question)
    assert right == Answer(True, {"result": 5, "mut": {"stock": {3: 5, 20: 1}}})
    for pairs in ([["3", "5"], ["20", "1"]], [["20", "1"], ["3", "5"]]):
        given = session(pairs)
        assert given == Answer(True, {"result": 5, "mut": {"stock": {"3": 5, "20": 1}}})
        assert "REVIEW_DISAGREES" not in rules(judged([(question, given)], "stock"))
    for pairs in ([["3", "5"], ["3", "1"]], [["3", "5"], [None, "1"]], [["3", "5"], ["20", None]], [["3", "5"], ["-1", "1"]], None):
        assert session(pairs) is None, "not finished"
    # "the same as before" and "all the same" fill in the same kind of draft that typing does
    act = "const b = s => s.all('button').find(e => e.textContent === t('same')); b({ all: tag => [].concat(body(D.questions[0], answerOf(0), () => {})).flat(9).filter(Boolean).flatMap(e => e.all(tag)) }).on.click();"
    page = open_page(tmp_path, "stock", questions=[question], answers={key: {"allowed": True, "parts": {"result": {"value": "5", "open": False}}}}, act=act)
    same = review.read_session({"payload": page["payload"]}, "page").given[0].answer
    assert same == Answer(True, {"result": 5, "mut": {"stock": {"3": 9, "20": 1}}})
    assert "REVIEW_DISAGREES" in rules(judged([(question, same)], "stock"))


# ---------------------------------------------------------------------------
# Records
# ---------------------------------------------------------------------------


def test_a_value_of_an_enum_in_a_record_is_one_of_its_variants() -> None:
    _, explorer, _ = asked("lamp")
    fine = Span("press", {"s": "Lamp::On", "p": "Press::Long"}, ("s",), ["Lamp::Off", "Lamp::On", "Lamp::Broken"], "Lamp::On")
    assert review.fits(explorer, fine, None) and read_question(json.loads(json.dumps(fine.to_dict()))) == fine
    for changed in (replace(fine, values=["Lamp::Off", "Lamp::Melted"]), replace(fine, aim="Lamp::Melted"), replace(fine, aim="Press::Long"), replace(fine, aim=1),
                    replace(fine, values=[0, 1]), replace(fine, inputs={"s": "Lamp::Melted", "p": "Press::Long"}), Limit("press", fine.inputs, ("s",)),
                    Reach("press", ("s",), [0, 1, 2]), Reach("press", ("s",), ["Press::Long"])):
        assert not review.fits(explorer, changed, None), changed
    for raw in ({"result": "On"}, {"result": "a::b::c"}, {"values": ["Lamp::On", 1]}, {"values": ["On"]}, {"values": []}):
        with pytest.raises(ReviewError):
            read_question({**fine.to_dict(), **raw})
    with pytest.raises(ReviewError):
        read_answer(fine, {"allowed": True, "values": ["Lamp::Melted"]})


def test_a_variant_that_is_gone_makes_answers_obsolete() -> None:
    _, _, said = asked("lamp")
    smaller = LAMP.replace("enum Press { Short, Long }", "enum Press { Short, Hold }").replace("Press::Long", "Press::Hold")
    assert {"REVIEW_OBSOLETE", "REVIEW_INCOMPLETE"} <= rules(judged(said, smaller))


def test_a_key_that_the_type_does_not_have_is_no_answer() -> None:
    _, explorer, _ = asked("stock")
    for stock in ({"x": 1, 3: 9}, {-1: 1, 3: 9}, {2**32: 1, 3: 9}, {True: 1, 3: 9}, {3: "9"}, [[3, 9]]):
        assert not review.fits(explorer, Case("take", {"stock": stock, "item": 3, "n": 4}), None), stock
    for path in (("stock",), ("stock", "#")):
        assert not review.fits(explorer, Limit("take", {"stock": {3: 9}, "item": 3, "n": 4}, path), None)


# ---------------------------------------------------------------------------
# The length of an array that is empty in the question
# ---------------------------------------------------------------------------


def test_an_empty_array_says_nothing_about_the_items_of_a_longer_one() -> None:
    """Items that are 0 are refused here, so a fact about [] was taken for a contradiction."""
    program = parse_source("""
        fn full(a: Array<int>) -> bool requires { forall |i: int| 0 <= i && i < len(a) ==> a[i] >= 1; } ensures { result == (len(a) >= 3); };""")
    typecheck_program(program)
    explorer = Explorer(contract_items(program))
    question = Span("full", {"a": []}, ("a", "#"))
    assert explorer.reply(question) == Answer(True, low=3)

    def found(answer: Answer) -> set[str]:
        return rules(check(program, Record((make_session("Ming", review.contract_sha256(program), [(question, answer)]),))))

    assert "REVIEW_DISAGREES" not in found(Answer(True, low=3))
    for wrong in (Answer(True, low=2), Answer(True, low=4), Answer(True, low=3, high=9), Answer(False), Answer(True, low=3, gaps=frozenset({5}))):
        assert "REVIEW_DISAGREES" in found(wrong), wrong


def test_a_limit_that_no_page_can_show_is_asked_for_as_a_number() -> None:
    found, _, said = asked("long")
    (limit,) = [(q, a) for q, a in said if isinstance(q, Limit)]
    assert limit[0].path == ("packet", "#") and limit[1] == Answer(True, low=2, high=65536)
    assert len(set(limit[0].inputs["packet"])) == 1, "equal items say nothing about where the list ends"
    assert all(len(q.inputs["packet"]) <= 400 for q in found.questions if isinstance(q, (Case, Choice)))


VAST = {
    "for some people": ("fn admits(queue: Array<int>, vip: bool) -> bool ensures { result == (len(queue) < 7 || vip && len(queue) < 90000); };", "90000", "90001"),
    "a code": ("fn size(a: Array<u32>) -> int ensures { result == if len(a) < 10 { 0 } else { if len(a) < 1000 { 1 } else { 2 } }; };", "1000", "999"),
    "the last code": ("fn size(a: Array<u32>) -> int ensures { result == if len(a) < 10 { 0 } else { if len(a) < 1000 { 1 } else { 2 } }; };", "{ 2 }", "{ 3 }"),
}


@pytest.mark.parametrize("what", VAST)
def test_more_items_than_anybody_can_be_shown(what: str, monkeypatch: pytest.MonkeyPatch) -> None:
    source, before, after = VAST[what]
    monkeypatch.setitem(SHORT, what, source)
    found, _, said = asked(what)
    assert found.undecided == [] and judged(said, source).findings == []
    assert "REVIEW_DISAGREES" in rules(judged(said, source.replace(before, after)))
    assert all(len(v) <= 400 for q in found.questions for v in getattr(q, "inputs", {}).values() if isinstance(v, list))


def test_an_answer_may_name_any_number_of_items() -> None:
    """Somebody types a number with too many digits, or wants the check to run out of memory."""
    _, _, said = asked("queue")
    told = [(q, replace(a, high=10**12) if isinstance(q, Span) and q.path[-1] == "#" else a) for q, a in said]
    assert told != said and "REVIEW_DISAGREES" in rules(judged(told, "queue"))
    with pytest.raises(Undecided):
        review_put(Span("admits", {"queue": [1], "vip": True}, ("queue", "#")), 10**12)


# ---------------------------------------------------------------------------
# Keys of reviewers
# ---------------------------------------------------------------------------


def test_every_key_of_a_reviewer_counts_when_one_is_revoked(tmp_path: Path) -> None:
    """The receipt named one key of each reviewer. A later session signed with another key was not looked at."""
    spec, body = "fn inc(x: int) -> int ensures { result == x + 1; }", " { return x + 1; }"
    (tmp_path / "m.zeta.spec").write_text(spec + ";", encoding="utf-8")
    (tmp_path / "m.zeta").write_text(spec + body, encoding="utf-8")
    first, second, builder = (new_key(tmp_path / f"{n}.pem") for n in ("first", "second", "builder"))
    program = parse_source(spec + ";")
    typecheck_program(program)
    asked_, explorer = deck(program), Explorer(contract_items(program))
    said = [(q, explorer.reply(q)) for q in asked_.questions]
    one = sign(make_session("Ming", asked_.contract_sha256, said[:1]), Signer(tmp_path / "first.pem"))
    two = sign(make_session("Ming", asked_.contract_sha256, said[1:], follows=[one.digest]), Signer(tmp_path / "second.pem"))
    record = Record((one, two))
    (tmp_path / "m.zeta.review.json").write_text(record_text([one, two]), encoding="utf-8")

    def signers(**more):
        path = tmp_path / "signers.json"
        path.write_text(json.dumps({"schema_version": SIGNERS_VERSION, "min_reviewers": 1, "auditors": {"Ming": [first, second]}, "builders": {"ci": [builder]}, **more}), encoding="utf-8")
        return load_signers(path)

    signers()
    assert cli_main(["lock", str(tmp_path / "m.zeta.spec"), "--review", str(tmp_path / "m.zeta.review.json"), "--signers", str(tmp_path / "signers.json")]) == 0
    receipt = tmp_path / "m.py.receipt.json"
    report = build_verified(tmp_path / "m.zeta.spec", tmp_path / "m.zeta.lock.json", tmp_path / "m.zeta", "python", tmp_path / "m.py", plugins=PluginConfig(
        plugins=("human-review", "receipt"), review_paths=(tmp_path / "m.zeta.review.json",), signers_path=tmp_path / "signers.json", receipt_path=receipt, sign_key_path=tmp_path / "builder.pem"))
    assert report.passed, report.to_dict()
    text = json.loads(receipt.read_text(encoding="utf-8"))

    def found(signers_, record_=None) -> set[str]:
        return {f.rule for f in verify_receipt(receipt, signature_path(receipt), signers_, {"artifact": tmp_path / "m.py"}, record=record_)[0]}

    assert found(signers()) == set()
    for key in (first, second):
        assert "RECEIPT_KEY_REVOKED" in found(signers(revoked=[key]))
        assert {"RECEIPT_KEY_REVOKED", "REVIEW_KEY_REVOKED"} <= found(signers(revoked=[key]), record)

    def rewrite(change) -> None:
        """A receipt with other contents that the builder really signed."""
        new = json.loads(json.dumps(text))
        (reviewer,) = next(p for p in new["plugins"] if p["name"] == "human-review")["details"]["reviewers"]
        change(reviewer)
        receipt.write_text(json.dumps(new, indent=2), encoding="utf-8")
        signature_path(receipt).write_text(signature_text(receipt.read_text(encoding="utf-8"), Signer(tmp_path / "builder.pem")), encoding="utf-8")

    def as_before_v04(reviewer) -> None:
        del reviewer["keys"]
        reviewer["key"] = first

    rewrite(as_before_v04)
    assert "RECEIPT_KEY_REVOKED" in found(signers(revoked=[first]))
    assert "RECEIPT_KEYS_UNKNOWN" in found(signers(revoked=[second])), "it does not say with which keys the second session was signed"
    assert "REVIEW_KEY_REVOKED" in found(signers(revoked=[second]), record)
    for bad in ("x", [3], ["ab"], {"a": 1}):
        rewrite(lambda reviewer: reviewer.update(keys=bad))
        with pytest.raises(ReviewError, match="Invalid receipt reviewer keys"):
            found(signers())

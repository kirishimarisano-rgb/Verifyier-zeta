"""v0.3: rows with small, medium and large numbers, for rules such as "never more than 500" that a contract does not mention."""

from __future__ import annotations

import itertools
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from zeta import review_page
from zeta.ast_nodes import Program
from zeta.contract_checks import ContractModel
from zeta.interp import Undecided
from zeta.mutate import contract_items
from zeta.parser import parse_source
from zeta.review import Record, check, deck, make_session
from zeta.scales import Scales, _root, _round
from zeta.scenes import Answer, Case, Choice, Explorer, Fact, facts_of, get
from zeta.typecheck import typecheck_program

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "benchmarks"))

import forgotten_rules as forgotten  # noqa: E402


def load(source: str) -> Program:
    program = parse_source(source)
    typecheck_program(program)
    return program


def engine(source: str) -> Explorer:
    return Explorer(contract_items(load(source)))


def fee(requires: str, ensures: str, inputs: str = "amount: i64, member: bool", out: str = "i64") -> str:
    return f"fn fee({inputs}) -> {out} requires {{ {requires} }} ensures {{ {ensures} }};"


SMALL = fee("amount >= 0; amount <= 1000000;", "member ==> result == amount * 2 / 100; !member ==> result == amount * 3 / 100;")


def review(program: Program, answers) -> list[str]:
    record = Record((make_session("Ming", "0" * 64, answers),))
    return [f.rule for f in check(program, record).findings if f.severity == "ERROR"]


# ---------------------------------------------------------------------------
# Rules that nobody wrote down
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("written, name", [
    (f"result == {forgotten.PERCENT}", "never more than 500"), (f"result == {forgotten.PERCENT}", "2% above 10000"), (f"result == {forgotten.PERCENT}", "free below 50"),
    (forgotten.MEMBERS, "members never pay more than 900"), (forgotten.BULK, "5% off above 50000"),
])
def test_a_rule_for_some_sizes_is_missed_without_the_table_only(written, name):
    when, value = next((when, value) for n, when, value in forgotten.NUMBERS[written] if n == name)
    before, now, _, count = forgotten.noticed(written, forgotten.instead(written, when, value))
    assert not before and now and count <= 16


def test_the_right_contract_passes_and_every_row_is_needed():
    program = load(SMALL)
    asked, person = deck(program), engine(SMALL)
    said = [(q, person.reply(q)) for q in asked.questions]
    assert not review(program, said)
    rows = [q for q, _ in person.scales.missing("fee", [])]
    assert len(rows) == 6 and {json.dumps(q.to_dict()) for q in rows} <= {json.dumps(q.to_dict()) for q in asked.questions}
    for row in rows:
        level = [i for i, (low, high, _) in enumerate(person.scales.factors("fee")["amount",]) if low <= row.inputs["amount"] <= high]
        # Everything about amounts of this size by members (or by others) is left out.
        rest = [(q, a) for q, a in said if not (isinstance(q, Case) and a.allowed and q.inputs["member"] == row.inputs["member"] and level == [
            i for i, (low, high, _) in enumerate(person.scales.factors("fee")["amount",]) if low <= q.inputs["amount"] <= high])]
        assert "REVIEW_INCOMPLETE" in review(program, rest)


def test_what_was_said_before_still_counts():
    """Somebody else's numbers of about the same size are as good, and numbers of another size are not."""
    scales = engine(SMALL).scales
    facts = [f for amount in (11, 5000, 900000) for member in (False, True)
             for f in facts_of(Case("fee", {"amount": amount, "member": member}), Answer(True, {"result": amount * (2 if member else 3) // 100}))]
    first = scales.factors("fee")["amount",][0]
    facts = [f for f in facts if f.inputs["amount"] != 11] + [f for member in (False, True) for f in facts_of(
        Case("fee", {"amount": first[1], "member": member}), Answer(True, {"result": first[1] * (2 if member else 3) // 100}))]
    assert not list(scales.missing("fee", facts))
    for i in range(0, len(facts), 2):
        assert len(list(scales.missing("fee", [f for f in facts if f.inputs != facts[i].inputs]))) == 1
    # Nobody said what comes out, or people judged a list in which the right outcome may not have been included.
    for useless in ([f for f in facts if f.kind != "case"], [Fact("outcome", "fee", f.inputs, False, {"result": 7}) for f in facts]):
        assert len(list(scales.missing("fee", useless))) == 6


# ---------------------------------------------------------------------------
# Small, medium and large
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("requires, ensures, inputs, wishes", [
    ("amount >= 0; amount <= 1000000;", "result == amount * 3 / 100;", "amount: i64", [40, 500, 6000, 80000, 1000000]),
    ("amount >= 0; amount <= 1000000;", "result == amount * 3 / 100;", "amount: i64, member: bool", [40, 500, 6000, 80000, 1000000]),  # `member` is not used
    ("amount >= 0;", "result == amount / 2;", "amount: i64", [10, 200, 3000, 60000, 1000000]),  # nothing limits it
    ("true;", "result == amount / 2;", "amount: i64", [10, 200, 3000, 60000, 1000000, -1000000]),
    ("amount >= -500; amount <= 500;", "result == amount * 2;", "amount: i64", [1, 7, 60, 500, -500]),
    ("amount >= 300; amount <= 303;", "result == amount * 2;", "amount: i64", [301, 303]),
    ("amount >= 1; amount <= 90;", "result == amount * 2;", "amount: i64", [2, 10, 90]),
])
def test_sizes(requires, ensures, inputs, wishes):
    factors = engine(fee(requires, ensures, inputs)).scales.factors("fee")
    ((path, levels),) = factors.items()
    assert path == ("amount",) and [wish for _, _, wish in levels] == wishes
    assert all(low <= wish <= high for low, high, wish in levels)


@pytest.mark.parametrize("source", [
    fee("amount >= 0; amount <= 100;", "result == (amount < 50);", out="bool"),  # see edges.py for these
    fee("len(a) > 0; amount >= 0;", "result == amount * 2;", "a: Array<i64>, amount: i64"),
    fee("amount >= 0;", "result == 7;"),
])
def test_other_functions_have_no_table(source):
    explorer = engine(source)
    assert not explorer.scales.factors("fee") and not list(explorer.scales.missing("fee", []))


def test_every_pair_that_is_possible_occurs_in_some_row():
    explorer = engine(fee("a >= 0; b >= 0; a + b <= 1000; kind <= 2;", "result == a * 3 + b * 2 + (kind as i64);", "a: i64, b: i64, kind: u32"))
    scales, rows = explorer.scales, [q.inputs for q, _ in explorer.scales.missing("fee", [])]
    factors = scales.factors("fee")
    assert set(factors) == {("a",), ("b",), ("kind",)} and len(factors["kind",]) == 3
    pairs = 0
    for p, q in itertools.combinations(factors, 2):
        for (low, high, _), (left, right, _) in itertools.product(factors[p], factors[q]):
            possible = any(a + b <= 1000 for a in (low if p != ("kind",) else 0,) for b in (left if q != ("kind",) else 0,))
            pairs += possible
            assert any(low <= get(r, p) <= high and left <= get(r, q) <= right for r in rows) == possible
    assert len(rows) < pairs / 2


def test_a_function_that_changes_things_is_asked_about_small_and_large_numbers_only():
    explorer = engine("""struct Account { id: i64, balance: i64, }
        fn deposit(mut a: Account, value: i64) -> bool requires { a.balance >= 0; a.balance <= 1000000; value > 0; value <= 1000000; }
        ensures { result; a.id == old(a.id); a.balance == old(a.balance) + value; };""")
    assert not explorer.scales.simple("deposit") and {len(levels) for levels in explorer.scales.factors("deposit").values()} == {2}
    rows = list(explorer.scales.missing("deposit", []))
    assert len(rows) == 2 and all(a.outcome["mut"]["a"]["balance"] == q.inputs["a"]["balance"] + q.inputs["value"] for q, a in rows)


def test_a_contract_that_leaves_a_choice():
    explorer = engine(fee("amount >= 0; amount <= 1000;", "result >= amount; result <= amount + 1;", "amount: i64"))
    rows = list(explorer.scales.missing("fee", []))
    assert rows and all(isinstance(q, Choice) for q, _ in rows)
    assert not list(explorer.scales.missing("fee", [f for q, a in rows for f in facts_of(q, a)]))


def test_a_doubt_about_sizes_never_passes(monkeypatch):
    program, person = load(SMALL), engine(SMALL)
    said = [(q, person.reply(q)) for q in deck(program).questions]
    never, right, raised = Explorer._never, person.scales.factors("fee"), 0
    for unknown in range(1, 100, 9):  # one single question to the solver remains without an answer
        scales, count = engine(SMALL).scales, itertools.count(1)
        monkeypatch.setattr(Explorer, "_never", lambda self, *a: None if next(count) == unknown else never(self, *a))
        try:
            assert scales.factors("fee") == right
        except Undecided:
            raised += 1
        monkeypatch.setattr(Explorer, "_never", never)
    assert raised >= 9
    scales = engine(SMALL).scales
    scales.factors("fee")
    monkeypatch.setattr(Explorer, "_never", lambda *a: None)
    with pytest.raises(Undecided):
        list(scales.missing("fee", []))
    monkeypatch.setattr(Explorer, "_never", never)

    def unknown_sizes(self, function):
        raise Undecided("no answer")

    monkeypatch.setattr(Scales, "factors", unknown_sizes)
    assert "REVIEW_UNDECIDED" in review(program, said)


def test_whole_number_roots():
    for value, degree in itertools.product((1, 2, 7, 8, 9, 63, 64, 65, 10**12 - 1, 10**12, 10**30 + 1), (1, 2, 3, 4)):
        root = _root(value, degree)
        assert root**degree <= value < (root + 1) ** degree
    assert [_round(v) for v in (1, 9, 14, 15, 96, 12345, 86000)] == [1, 9, 10, 20, 100, 10000, 90000]


# ---------------------------------------------------------------------------
# The page
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_shows_one_table_with_every_value(tmp_path):
    """Nothing about a situation may be hidden: what is the same in all rows is listed above them."""
    source = fee("amount >= 0; amount <= 1000000; days >= 0;", "member ==> result == amount * 2 / 100; !member ==> result == amount * 3 / 100;", "amount: i64, member: bool, days: i64")
    program = load(source)
    asked = deck(program)
    rows = [q for q in asked.questions if isinstance(q, Case)]
    shim = """
const fs = require("fs"), page = fs.readFileSync(process.argv[2], "utf8"), pick = r => r.exec(page)[1], ids = {};
class Node { constructor(tag) { this.tag = tag; this.kids = []; this.style = {}; this.attributes = {}; this.on = {}; }
  append(...k) { this.kids.push(...k); } setAttribute(k, v) { this.attributes[k] = v; } addEventListener(k, f) { this.on[k] = f; }
  replaceChildren(...k) { this.kids = k; } focus() {} querySelector() { return null; } set textContent(v) { this.kids = [v]; }
  get textContent() { return this.kids.map(k => k instanceof Node ? k.textContent : String(k)).join(""); }
  all(tag) { return this.kids.flatMap(k => k instanceof Node ? [...(k.tag === tag ? [k] : []), ...k.all(tag)] : []); } }
globalThis.document = { getElementById: id => ids[id] || (ids[id] = new Node(id)), createElement: tag => new Node(tag), documentElement: {}, querySelector: () => new Node("x"), body: new Node("body") };
globalThis.scrollTo = () => {}; globalThis.scrollY = 0; globalThis.localStorage = { getItem: () => null, setItem() {} };
document.getElementById("data").textContent = pick(/id="data">(.*?)<\\/script>/s);
eval(pick(/<script>(.*?)<\\/script>/s) + `
  const at_ = STEPS.findIndex(rows => rows.length > 1), press = (row, text) => row.all("button").find(b => b.textContent === text).on.click();
  go(at_);
  const lines = () => main.all("tr").slice(1), text = () => lines().map(r => r.all("td").map(c => c.textContent));
  const seen = { steps: STEPS.map(r => r.length), head: main.all("th").map(c => c.textContent), fixed: main.all("dl").map(d => d.textContent), rows: text() };
  const type = (row, value) => row.all("input")[0].on.input({ target: { value } });
  lines().forEach((r, i) => type(r, String(i)));
  seen.typed = complete(STEPS[at_][0]) && STEPS[at_].every(complete);
  press(lines()[0], t("invalid")); press(lines()[1], t("doubt"));
  seen.after = STEPS[at_].map(i => [answerOf(i).allowed, !!answerOf(i).unsure, answerText(D.questions[i], answerOf(i))]);
  press(lines()[0], t("invalid")); press(lines()[1], t("doubt"));
  seen.undone = STEPS[at_].every(complete);
  const before = progress(); type(lines()[2], ""); seen.cleared = STEPS[at_].every(complete); seen.reopened = progress() - before; type(lines()[2], "2");
  press(lines()[3], t("alone")); seen.alone = main.all("table").length; seen.back = main.all("button").some(b => b.textContent === t("back_table"));
  process.stdout.write(JSON.stringify(seen));`);
"""
    (tmp_path / "page.html").write_text(review_page.render(program, asked, title="t"), encoding="utf-8")
    (tmp_path / "shim.js").write_text(shim, encoding="utf-8")
    done = subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html")], capture_output=True, encoding="utf-8", timeout=60)
    assert done.returncode == 0, done.stderr
    seen = json.loads(done.stdout)
    assert sorted(seen["steps"]) == [1] * (len(asked.questions) - len(rows)) + [len(rows)] and len(rows) >= 8
    shown = {(r[0].replace(",", ""), *r[1 : len(seen["head"]) - 2]) for r in seen["rows"]}
    varied = [name for name in ("amount", "member", "days") if len({str(q.inputs[name]) for q in rows}) > 1]
    assert seen["head"][: len(varied)] == varied
    assert shown == {tuple({"True": "是", "False": "否"}.get(str(q.inputs[n]), str(q.inputs[n])) for n in varied) for q in rows}
    assert [n in "".join(seen["fixed"]) for n in ("amount", "member", "days")] == [n not in varied for n in ("amount", "member", "days")]
    amounts = [int(r[0].replace(",", "")) for r in seen["rows"]]
    assert amounts == sorted(amounts) and seen["typed"] and seen["undone"] and not seen["cleared"] and seen["reopened"] == 1 and seen["alone"] == 0 and seen["back"]
    texts = [text for *_, text in seen["after"]]
    assert texts.count('{"allowed":false}') == 1 and texts.count('{"unsure":true}') == 1 and sum('"outcome":{"result":' in x for x in texts) == len(rows) - 2

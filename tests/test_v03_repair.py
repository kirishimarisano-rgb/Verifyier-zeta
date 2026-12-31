"""v0.3: `zeta review repair` works out which contract the answers describe. It proposes and never decides."""

from __future__ import annotations

import pytest
import z3

from v03_shared import ACCOUNT, BODY, SPEC, all_rules, ideal, load, pems, project, questions, run, session  # noqa: F401
from zeta.ast_nodes import Program
from zeta.contract_diff import compare_contracts
from zeta.mutate import contract_items
from zeta.registry import ReviewError
from zeta.repair import propose, rewrite
from zeta.review import Record, check, contract_sha256, deck, make_session, question_id, read_record, record_text
from zeta.scenes import Answer, Case, Explorer


def broken(old: str, new: str) -> Program:
    assert ACCOUNT.count(old) == 1
    return load(ACCOUNT.replace(old, new) + ";")


def answered(wrong: Program, truth: Program = SPEC, name: str = "Ming") -> Record:
    """Somebody who wants `truth` answers the questions that were made for the wrong contract."""
    return Record((ideal(truth, deck(wrong).questions, name),))


def same_meaning(a: Program, b: Program) -> bool:
    return compare_contracts(a, b).same


@pytest.mark.parametrize("old, new", [
    ("amount <= 500", "amount < 500"),
    ("amount <= 500", "amount <= 5000"),  # far away: the number comes from the answers
    ("amount >= 1;", ""),
    ("amount >= 1;", "amount >= 1; a.open;"),
    ("result == (old(a.open) && amount <= old(a.balance));", "result == (amount <= old(a.balance));"),
    ("a.balance == old(a.balance) - amount", "a.balance == old(a.balance)"),
    ("a.open == old(a.open);", ""),
])
def test_a_wrong_contract_is_traced_back_to_the_right_one(old, new):
    wrong = broken(old, new)
    record = answered(wrong)
    result = propose(wrong, record)
    assert result.disagreeing and result.finished and result.repairs
    for _ in range(4):  # a few more questions, if the answers leave something open
        if result.settled:
            break
        more = result.questions()
        assert more
        record = Record((*record.sessions, ideal(SPEC, more, follows=[record.sessions[-1].digest])))
        result = propose(wrong, record)
    assert result.settled and same_meaning(Program(result.repairs[0].items), SPEC)


def test_two_mistakes_at_once():
    wrong = load(ACCOUNT.replace("amount <= 500", "amount <= 499").replace("!result ==> a.balance == old(a.balance);", "") + ";")
    result = propose(wrong, answered(wrong))
    assert result.repairs and len(result.repairs[0].changes) == 2
    assert any(same_meaning(Program(r.items), SPEC) for r in result.repairs)


def test_nothing_to_do_and_nothing_possible():
    assert propose(SPEC, answered(SPEC)).repairs == [] and not propose(SPEC, answered(SPEC)).disagreeing
    inputs = {"a": {"balance": 10, "open": True}, "amount": 5}
    says_yes, says_no = (make_session(n, contract_sha256(SPEC), [(Case("withdraw", inputs), Answer(a))]) for n, a in (("Ming", True), ("Lan", False)))
    result = propose(SPEC, Record((says_yes, says_no)), limit_s=8)
    assert result.disagreeing and not result.repairs and not result.settled


def test_the_solver_has_to_confirm_every_answer(monkeypatch):
    wrong = broken("amount <= 500", "amount < 500")
    record = answered(wrong)
    monkeypatch.setattr(z3.Solver, "check", lambda self, *a: z3.unknown)
    assert not propose(wrong, record).settled


def test_no_time_is_not_an_answer():
    wrong = broken("amount <= 500", "amount < 500")
    result = propose(wrong, answered(wrong), limit_s=0)
    assert not result.finished and not result.settled


@pytest.mark.parametrize("text", [
    ACCOUNT.replace("amount <= 500;", "amount < 500; // the daily limit\n") + ";",
    ACCOUNT.replace("requires { a.balance >= 0; amount >= 1; amount <= 500; }", "requires { a.balance >= 0, /* at least one; */ amount >= 1 }\n    requires { amount < 500 }") + ";",
    ACCOUNT.replace("amount >= 1;", "").replace("struct Account", "// Büro\nstruct Account") + ";",
    ACCOUNT.replace("a.open == old(a.open);\n", "") + ";",
])
def test_the_file_keeps_everything_else(text):
    wrong = load(text)
    result = propose(wrong, answered(wrong))
    assert result.settled
    changed = rewrite(text, result.repairs[0])
    assert same_meaning(load(changed), SPEC)
    for comment in ("// the daily limit", "/* at least one; */", "// Büro"):
        assert (comment in changed) == (comment in text)


def test_changes_inside_spec_fns_and_new_blocks():
    right = """struct P { x: int, y: int }
spec fn inside(p: P) -> bool { p.x >= 0 && p.y >= 0 && p.x <= 9 && p.y <= 9 }
fn move_to(mut p: P, x: int) -> bool
    requires { inside(p); x >= 0; x <= 9; }
    ensures { result; p.x == x; p.y == old(p.y); };"""
    for old, new in (("p.x <= 9", "p.x < 9"), ("    requires { inside(p); x >= 0; x <= 9; }\n", "    requires { inside(p); x >= 0; x <= 8; }\n")):
        text = right.replace(old, new)
        assert text != right
        result = propose(load(text), answered(load(text), load(right)))
        assert result.settled and same_meaning(load(rewrite(text, result.repairs[0])), load(right))
    bare = "fn half(n: int) -> int ensures { result == n / 2; };"
    result = propose(load(bare), answered(load(bare), load(bare.replace("ensures", "requires { n >= 0; } ensures"))))
    changed = rewrite(bare, result.repairs[0])
    assert changed.index("requires") < changed.index("ensures") and contract_sha256(load(changed)) == contract_sha256(Program(result.repairs[0].items))


def test_a_proposal_that_does_not_fit_the_file_is_refused():
    wrong = broken("amount <= 500", "amount < 500")
    repair = propose(wrong, answered(wrong)).repairs[0]
    with pytest.raises(ReviewError):
        rewrite(ACCOUNT.replace("amount <= 500", "amount < 400") + "; fn more() -> bool ensures { result; };", repair)


def test_the_command(project, tmp_path, capsys):
    p, answers, new, page = project, tmp_path / "answers.json", tmp_path / "new.zeta.spec", tmp_path / "ask.html"
    assert run(capsys, "lock", p["spec"])[0] == 0
    p["spec"].write_text(ACCOUNT.replace("amount <= 500", "amount < 500") + ";", encoding="utf-8")
    wrong = load(p["spec"].read_text(encoding="utf-8"))
    answers.write_text(record_text(answered(wrong).sessions), encoding="utf-8")
    before = p["spec"].read_text(encoding="utf-8")
    code, document = run(capsys, "review", "repair", p["spec"], "--review", answers, "-o", new)
    assert code == 0 and document["settled"] and len(document["proposals"]) == 1 and p["spec"].read_text(encoding="utf-8") == before
    assert same_meaning(load(new.read_text(encoding="utf-8")), SPEC)
    # It is only a proposal: the lockfile of the old contract does not accept it.
    changed = new.read_text(encoding="utf-8")
    impl = tmp_path / "new.zeta"
    impl.write_text(changed.rstrip().removesuffix(";") + BODY, encoding="utf-8")
    p["spec"].write_text(before, encoding="utf-8")
    assert run(capsys, "lock", p["spec"])[0] == 0
    code, document = run(capsys, "monitor", "--spec", new, "--lock", p["lock"], "--impl", impl)
    assert code == 1
    code, _ = run(capsys, "review", "repair", p["spec"], "--review", answers, "-o", p["spec"])
    assert code != 0 and p["spec"].read_text(encoding="utf-8") == before


def test_open_questions_go_to_the_same_person(tmp_path, capsys):
    text = ACCOUNT.replace("amount <= 500;", "amount <= 20;") + ";"
    spec, answers, page, new = tmp_path / "a.zeta.spec", tmp_path / "answers.json", tmp_path / "ask.html", tmp_path / "new.zeta.spec"
    spec.write_text(text, encoding="utf-8")
    inputs = {"a": {"balance": 1000, "open": True}, "amount": 21}
    explorer = Explorer(contract_items(SPEC))
    first = make_session("Ming", contract_sha256(load(text)), [(Case("withdraw", inputs), explorer.reply(Case("withdraw", inputs)))])
    answers.write_text(record_text([first]), encoding="utf-8")
    code, document = run(capsys, "review", "repair", spec, "--review", answers, "-o", new, "--ask", page, "--reviewer", "Ming")
    assert code == 1 and len(document["proposals"]) > 1 and page.exists() and not new.exists()
    assert first.digest in page.read_text(encoding="utf-8")
    code, document = run(capsys, "review", "repair", spec, "--review", answers, "--ask", page, "--reviewer", "Lan")
    assert code != 0


def test_the_proposal_passes_the_complete_review():
    wrong = broken("amount <= 500", "amount <= 499")
    record = answered(wrong)
    better = Program(propose(wrong, record).repairs[0].items)
    left = deck(better, record, "Ming").questions
    record = Record((*record.sessions, *([ideal(SPEC, left, follows=[record.sessions[-1].digest])] if left else [])))
    assert check(better, Record(tuple(read_record(record_text(record.sessions).encode(), "test")))).findings == []


def test_a_rule_that_only_a_person_knows_is_not_made_up(tmp_path, capsys):
    """The contract never looks at the age. No small change of what it says can be the missing rule, so say what is missing."""
    source = """fn sell(age: u32, country: u32, amount: i64) -> bool requires { amount >= 0; } ensures { result == (amount <= 500RULE); };"""
    wrong, right = load(source.replace("RULE", "")), load(source.replace("RULE", " && (country != 7 || age >= 21)"))
    spec, answers = tmp_path / "sell.zeta.spec", tmp_path / "answers.json"
    spec.write_text(source.replace("RULE", ""), encoding="utf-8")
    answers.write_text(record_text(answered(wrong, right).sessions), encoding="utf-8")
    code, document = run(capsys, "review", "repair", spec, "--review", answers)
    assert code == 1 and not document["proposals"] and document["unused"] == ["sell: age", "sell: country"] and document["follow_ups"] >= 4


SHOP = """
struct Buyer { age: u32, country: u32, blocked: bool, }
fn sell(mut b: Buyer, amount: i64) -> bool
    requires { amount >= 0; }
    ensures { result == (RULES); b == old(b); };
"""


@pytest.mark.parametrize("written, meant", [
    ("amount <= 500", "amount <= 500 && old(b.age) >= 18"),  # the contract never looks at the age
    ("amount <= 500", "amount <= 500 && !old(b.blocked)"),
    ("amount <= 500", "amount <= 500 && (old(b.country) != 7 || old(b.age) >= 21)"),
    ("amount <= 500 && old(b.age) >= 18", "amount <= 500 && old(b.age) >= 18 && (amount <= 300 || old(b.age) >= 21)"),
    ("amount <= 500 && old(b.country) != 7", "amount <= 500 && (old(b.country) != 7 || amount <= 50)"),  # too strict
    ("amount <= 500 && !old(b.blocked)", "amount <= 500 && (!old(b.blocked) || amount <= 20)"),
])
def test_a_missing_rule_is_written_down_from_the_answers(written, meant):
    """The reviewer never sees the contract. After at most two rounds of further questions the contract says what they said."""
    wrong, right = (load(SHOP.replace("RULES", rules_)) for rules_ in (written, meant))
    person = Explorer(contract_items(right))
    record = answered(wrong, right)
    for _ in range(4):
        result = propose(wrong, record)
        if result.settled:
            break
        more = result.questions() if result.repairs else result.follow_ups()
        assert more and len(more) <= 8 and not {question_id(q) for q in more} & {g.id for s in record.sessions for g in s.given}
        record = Record((*record.sessions, make_session("Ming", contract_sha256(wrong), [(q, person.reply(q)) for q in more], follows=[record.sessions[-1].digest])))
    assert result.settled and same_meaning(Program(result.repairs[0].items), right)


@pytest.mark.parametrize("formula, limit, op", [("amount * 3 / 100", 500, ">"), ("amount * 3 / 100", 5, "<"), ("amount * days", 40000, ">")])
def test_a_cap_or_a_minimum_is_written_down_from_the_answers(formula, limit, op):
    source = "fn fee(amount: i64, days: i64) -> i64 requires { amount >= 0; amount <= 1000000; days >= 0; days <= 365; } ensures { result == RULE; };"
    wrong, right = load(source.replace("RULE", formula)), load(source.replace("RULE", f"(if {formula} {op} {limit} {{ {limit} }} else {{ {formula} }})"))
    result = propose(wrong, answered(wrong, right))
    assert result.settled and same_meaning(Program(result.repairs[0].items), right)


@pytest.mark.parametrize("rule", ["country != 3 || amount <= 700", "member || amount <= 200", "country != 5 || days <= 60 || member"])
def test_a_condition_on_several_inputs_is_written_down_from_the_answers(rule):
    """All the reviewer said was that some of the data has to be compared. The next questions make them say how."""
    source = """fn fee(amount: i64, country: u32, days: i64, member: bool) -> i64
        requires { amount >= 0; amount <= 1000; country <= 9; days >= 0; days <= 90; RULE; } ensures { result == amount * 3 / 100 + days; };"""
    wrong, right = load(source.replace("RULE", "true")), load(source.replace("RULE", rule))
    person, record = Explorer(contract_items(right)), answered(wrong, right)
    for _ in range(4):
        result = propose(wrong, record)
        if result.settled:
            break
        more = result.questions() if result.repairs else result.follow_ups()
        assert more and len(more) <= 8
        record = Record((*record.sessions, make_session("Ming", contract_sha256(wrong), [(q, person.reply(q)) for q in more], follows=[record.sessions[-1].digest])))
    assert result.settled and same_meaning(Program(result.repairs[0].items), right)


def test_the_further_questions_go_to_the_reviewer(tmp_path, capsys):
    wrong, right = (load(SHOP.replace("RULES", rules_)) for rules_ in ("amount <= 500", "amount <= 500 && old(b.age) >= 18"))
    spec, answers, page = tmp_path / "shop.zeta.spec", tmp_path / "answers.json", tmp_path / "ask.html"
    spec.write_text(SHOP.replace("RULES", "amount <= 500"), encoding="utf-8")
    first = answered(wrong, right).sessions[0]
    answers.write_text(record_text([first]), encoding="utf-8")
    code, document = run(capsys, "review", "repair", spec, "--review", answers, "--ask", page, "--reviewer", "Ming")
    assert code == 1 and document["ask_file"] == str(page) and document["follow_ups"] >= 1
    text = page.read_text(encoding="utf-8")
    assert first.digest in text and '"kind": "span"' in text and "ensures" not in text

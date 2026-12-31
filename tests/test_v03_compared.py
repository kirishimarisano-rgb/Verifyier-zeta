"""v0.3: data that is only wrong together, limits with exceptions, and proofs that do not depend on luck or on a fast computer."""

from __future__ import annotations

import itertools
import json
import random
import shutil
import subprocess
import time
from dataclasses import replace

import pytest
import z3

from test_v03_review import SHIM, draft
from v03_shared import load, rules
from zeta import instances, review, review_page
from zeta.influence import Influence
from zeta.instances import ground
from zeta.mutate import contract_items, exception_mutants
from zeta.registry import ReviewError
from zeta.review import Record, check, deck, make_session
from zeta.scenes import Answer, Compared, Explorer, Limit, near_misses

ORDER = """
struct Box { size: i64, open: bool }
spec fn small(b: Box, n: i64) -> bool { n <= b.size }
fn fee(amount: i64, country: u32, days: i64, b: Box) -> i64
    requires { amount >= 0; amount <= 1000; country <= 9 && days >= 0; days <= 90; b.size >= 0; b.size <= 50; MORE; }
    ensures { result == amount * 3 / 100 + days; };
"""


def contract(more: str = "true"):
    return load(ORDER.replace("MORE", more))


def by(program, who, change=lambda q, a: a):
    asked = deck(program)
    return check(program, Record((make_session("Ming", asked.contract_sha256, [(q, change(q, who.reply(q))) for q in asked.questions]),))).findings


# ---------------------------------------------------------------------------
# What has to be compared
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("more, together", [
    ("true", set()),  # `country <= 9 && days >= 0` looks at two inputs, but each can be judged alone
    ("country != 3", set()),
    ("country != 3 || amount <= 700", {"country", "amount"}),
    ("country != 3 || amount <= 700 || b.open", {"country", "amount", "b.open"}),
    ("small(b, days)", {"b.size", "days"}),
    ("amount + days <= 1090", set()),  # says nothing new
    ("amount + days <= 1089", {"amount", "days"}),
    ("days == amount", {"amount", "days"}),
    ("(days == 1) == b.open", {"days", "b.open"}),
    ("exists |k: int| 0 <= k && k < 3 && days == amount + k", {"amount", "days"}),
])
def test_what_has_to_be_compared(more, together):
    explorer = Explorer(contract_items(contract(more)))
    assert {".".join(p) for p, _ in explorer._leaves(explorer.models["fee"]) if explorer.influence.compared("fee", p)} == together
    if together == set():
        assert all(explorer.influence.compared("fee", p) is False for p, _ in explorer._leaves(explorer.models["fee"]))


@pytest.mark.parametrize("rule", ["country != 3 || amount <= 700", "country != 5 || days <= 60 || b.open", "days <= b.size + 30"])
def test_a_forgotten_condition_about_two_inputs(rule):
    """Every country is fine and every amount is fine, only not together. No other question shows it."""
    meant, wrong = contract(rule), contract()
    person, itself = Explorer(contract_items(meant)), Explorer(contract_items(wrong))
    findings = by(wrong, person)
    assert any(f.rule == "REVIEW_DISAGREES" and "are only valid together with certain other data, but this contract has no such rule" in f.message for f in findings)
    assert not by(wrong, itself)
    backwards = by(meant, itself)
    assert any("can be judged without looking at anything else, but this contract refuses some values only because of other data" in f.message for f in backwards)
    assert not by(meant, person)


SHOP = """
spec fn open(hour: u32) -> bool { hour >= 5 && hour < 22 }
fn sell(kind: u32, age: u32, hour: u32, bar: bool) -> bool
    requires { kind <= 2; age <= 120; hour <= 23; }
    ensures {
        kind == 0 ==> result;
        kind == 1 ==> result == (age >= 16 && (bar || hour >= 5 && hour < 22));
        kind == 2 ==> result == (age >= 18 && SPIRITS);
    };
"""


@pytest.mark.parametrize("meant, written", [
    ("(bar || hour >= 5 && hour < 22)", "hour >= 5 && hour < 22"),
    ("(bar || open(hour))", "open(hour)"),
])
def test_a_forgotten_exception(meant, written):
    """In a bar it is never too late, but only one of the two clauses says so. Both look complete."""
    meant, wrong = load(SHOP.replace("SPIRITS", meant)), load(SHOP.replace("SPIRITS", written))
    assert "REVIEW_DISAGREES" in {f.rule for f in by(wrong, Explorer(contract_items(meant)))}
    assert not by(wrong, Explorer(contract_items(wrong))) and not by(meant, Explorer(contract_items(meant)))


def test_where_an_exception_can_be_missing():
    program = load(SHOP.replace("SPIRITS", "open(hour)"))
    found = list(exception_mutants(contract_items(program)))
    after = {m.after for m in found}
    assert {"kind == 2 ==> result == (age >= 18 && (open(hour) || bar))", "kind == 2 ==> result == ((age >= 18 || !bar) && open(hour))",
            "kind == 1 ==> result == (age >= 16 && (bar || (hour >= 5 || kind != 2) && hour < 22))"} <= after
    assert len(after) == len(found) and all(m.operator == "missing-exception" for m in found)


def test_an_exception_can_be_missing_in_a_helper():
    program = load("""
        spec fn late(hour: u32, bar: bool) -> bool { hour >= 22 }
        spec fn known(kind: u32, bar: bool) -> bool { kind <= 1 }
        fn sell(kind: u32, hour: u32, bar: bool) -> bool requires { known(kind, bar); hour <= 23; } ensures { result == !late(hour, bar); };""")
    found = list(exception_mutants(contract_items(program)))
    assert {m.after for m in found if m.owner == "late"} == {"hour >= 22 || bar", "hour >= 22 || !bar"}
    assert {m.owner for m in found} == {"sell", "late"}  # which data is acceptable is asked about in other ways, so not `known`


def test_the_question_cannot_be_left_out(monkeypatch):
    program = contract()
    asked, explorer = deck(program), Explorer(contract_items(program))
    said = [(q, explorer.reply(q)) for q in asked.questions]
    assert [len(q.paths) for q, _ in said if isinstance(q, Compared)] == [5]
    assert not check(program, Record((make_session("Ming", asked.contract_sha256, said),))).findings
    without = check(program, Record((make_session("Ming", asked.contract_sha256, [(q, a) for q, a in said if not isinstance(q, Compared)]),))).findings
    assert "REVIEW_INCOMPLETE" in {f.rule for f in without} and any("whether these have to be compared with each other: amount, b.open, b.size, country, days" in f.message for f in without)
    unsure = check(program, Record((make_session("Ming", asked.contract_sha256, [(q, None if isinstance(q, Compared) else a) for q, a in said]),))).findings
    assert "REVIEW_UNSURE" in {f.rule for f in unsure}
    for left in (said, [(q, a) for q, a in said if not isinstance(q, Compared)]):
        with monkeypatch.context() as m:
            m.setattr(Influence, "compared", lambda *a: None)
            assert "REVIEW_UNDECIDED" in {f.rule for f in check(program, Record((make_session("Ming", asked.contract_sha256, left),))).findings}


def test_a_new_input_is_compared_with_the_others():
    old, new = contract(), load(ORDER.replace("MORE", "vip || days <= 60").replace("b: Box) -> i64", "b: Box, vip: bool) -> i64"))
    asked, explorer = deck(old), Explorer(contract_items(old))
    record = Record((make_session("Ming", asked.contract_sha256, [(q, explorer.reply(q)) for q in asked.questions]),))
    # The old question comes again, because `days` depends on something now. The new one is about the new input only.
    again = [q.paths for q in deck(new, record, "Ming").questions if isinstance(q, Compared)]
    assert sorted(map(len, again)) == [1, 5] and [("vip",)] in again


# ---------------------------------------------------------------------------
# Limits with exceptions
# ---------------------------------------------------------------------------


def test_an_exception_within_the_limits():
    with_hole, without = contract("country != 7"), contract()
    person, itself = Explorer(contract_items(with_hole)), Explorer(contract_items(without))
    limit = Limit("fee", {"amount": 100, "country": 1, "days": 3, "b": {"size": 5, "open": True}}, ("country",))
    assert itself.reply(limit) == Answer(True, low=0, high=9) or itself.reply(limit) == Answer(True, low=None, high=9)
    said = person.reply(limit)
    assert said.gaps == {7} and said.high == 9 and "except 7" in review.says(limit, said)

    def verdict(program, answer):
        return rules(check(program, Record((make_session("Ming", "0" * 64, [(limit, answer)]),)))) & {"REVIEW_DISAGREES", "REVIEW_UNDECIDED"}

    assert not verdict(with_hole, said) and not verdict(without, itself.reply(limit))
    for program, answer in ((without, said), (with_hole, itself.reply(limit)), (with_hole, replace(said, gaps=frozenset({6}))), (with_hole, replace(said, gaps=frozenset({6, 7}))),
                            (with_hole, Answer(True, other=True)), (without, Answer(True, other=True)), (with_hole, Answer(False))):
        assert verdict(program, answer) == {"REVIEW_DISAGREES"}, answer
    odd = contract("country % 2 == 1")
    assert Explorer(contract_items(odd)).reply(limit).gaps == {2, 4, 6, 8}
    complicated = contract("amount % 10 == 0")
    amount = replace(limit, path=("amount",))
    assert Explorer(contract_items(complicated)).reply(amount).other and not verdict(complicated, Answer(True)) - {"REVIEW_DISAGREES"}
    assert not rules(check(complicated, Record((make_session("Ming", "0" * 64, [(amount, Answer(True, other=True))]),)))) & {"REVIEW_DISAGREES", "REVIEW_UNDECIDED"}


@pytest.mark.parametrize("question, answer", [
    ({"kind": "limit", "inputs": {"x": 1}, "path": ["x"]}, {"allowed": True, "low": 1, "high": 5}),  # nobody asked about exceptions
    ({"kind": "limit", "inputs": {"x": 1}, "path": ["x"]}, {"allowed": True, "low": 1, "high": 5, "gaps": [5]}),
    ({"kind": "limit", "inputs": {"x": 1}, "path": ["x"]}, {"other": 1}),
    ({"kind": "limit", "inputs": {"x": 1}, "path": ["x"]}, {"other": True, "gaps": []}),
    ({"kind": "compared", "paths": []}, {"compared": []}),
    ({"kind": "compared", "paths": [["x"], ["x"]]}, {"compared": []}),
    ({"kind": "compared", "paths": [["x"]], "inputs": {}}, {"compared": []}),
    ({"kind": "compared", "paths": [["x"]]}, {}),
    ({"kind": "compared", "paths": [["x"]]}, {"compared": [["y"]]}),
    ({"kind": "compared", "paths": [["x"], ["y"]]}, {"compared": [["x"], ["x"]]}),
    ({"kind": "compared", "paths": [["x"], ["y"]]}, {"compared": "x"}),
    ({"kind": "compared", "paths": [["x"], ["y"]]}, {"compared": [], "matters": []}),
])
def test_odd_statements_are_refused(question, answer):
    def read(q, a):
        payload = {"schema_version": "zeta-review-session-v0.3", "reviewer": "Ming", "date": "2026-12-31", "contract_sha256": "0" * 64, "words_sha256": None,
                   "follows": [], "answers": [{"question": {"function": "f", **q}, "answer": a}]}
        given = review.read_session({"payload": json.dumps(payload)}, "test").given[0]
        assert review.answer_to_dict(given.question, given.answer) == a and given.question.to_dict() == {"function": "f", **q}
        return given.answer

    with pytest.raises(ReviewError):
        read(question, answer)
    limit, compared = {"kind": "limit", "inputs": {"x": 1}, "path": ["x"]}, {"kind": "compared", "paths": [["x"], ["b", "y"]]}
    assert read(limit, {"allowed": True, "low": None, "high": 5, "gaps": [3]}).gaps == {3} and read(limit, {"other": True}).other
    assert read(compared, {"compared": [["b", "y"], ["x"]]}).compared == {("x",), ("b", "y")} and read(compared, {"compared": []}).compared == frozenset()


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_the_page_asks_for_exceptions_and_for_comparisons(tmp_path):
    program = contract("(country != 3 || amount <= 700) && country != 7")
    asked, explorer = deck(program), Explorer(contract_items(program))
    limit = Limit("fee", {"amount": 100, "country": 1, "days": 3, "b": {"size": 5, "open": True}}, ("country",))
    asked.questions += [limit, replace(limit, path=("amount",))]
    replies = [*(explorer.reply(q) for q in asked.questions[:-1]), Answer(True, other=True)]
    answers = {review.question_id(q): draft(explorer, q, a) for q, a in zip(asked.questions, replies)}
    general = next(q for q in asked.questions if isinstance(q, Compared))

    def export(answers):
        for name, text in (("page.html", review_page.render(program, asked, title="t")), ("answers.json", json.dumps(answers)), ("shim.js", SHIM)):
            (tmp_path / name).write_text(text, encoding="utf-8")
        return subprocess.run(["node", str(tmp_path / "shim.js"), str(tmp_path / "page.html"), str(tmp_path / "answers.json"), "zh"], capture_output=True, encoding="utf-8", timeout=60)

    done = export(answers)
    assert done.returncode == 0, done.stderr
    given = {review.question_id(g.question): g.answer for g in review.read_session({"payload": done.stdout}, "page").given}
    assert given == {review.question_id(q): a for q, a in zip(asked.questions, replies)}
    assert given[review.question_id(limit)].gaps == {7} and given[review.question_id(general)].compared == {("country",), ("amount",)}
    alone = {".".join(p): "others" if p == ("country",) else "alone" for p in general.paths}  # with what?
    assert "incomplete" in export({**answers, review.question_id(general): {"links": alone}}).stderr
    assert export({**answers, review.question_id(general): {"links": {k: "alone" for k in alone}}}).returncode == 0


# ---------------------------------------------------------------------------
# Proofs
# ---------------------------------------------------------------------------


def _random_claim(rng: random.Random, names: list, depth: int = 0):
    """(formula, how to compute it) about small numbers and a table of 4 places."""
    kind = rng.choice(("<", "==", "table", "and", "or", "not", "all", "some") if depth < 3 else ("<", "==", "table"))
    if kind in ("<", "=="):
        (a, x), (b, y), d = rng.choice(names), rng.choice(names), rng.randint(-1, 1)
        return (a < b + d, lambda env: x(env) < y(env) + d) if kind == "<" else (a == b + d, lambda env: x(env) == y(env) + d)
    if kind == "table":
        (a, x), (b, y) = rng.choice(names), rng.choice(names)
        return TABLE[a % 4] == b, lambda env: env["t"][x(env) % 4] == y(env)
    if kind in ("and", "or"):
        (a, x), (b, y) = (_random_claim(rng, names, depth + 1) for _ in range(2))
        return (z3.And(a, b), lambda env: x(env) and y(env)) if kind == "and" else (z3.Or(a, b), lambda env: x(env) or y(env))
    if kind == "not":
        a, x = _random_claim(rng, names, depth + 1)
        return z3.Not(a), lambda env: not x(env)
    k = z3.Int(f"k{depth}_{rng.randrange(10**9)}")
    name = k.decl().name()
    a, x = _random_claim(rng, [*names, (k, lambda env: env[name])], depth + 1)
    inside = z3.And(0 <= k, k < 4)
    if kind == "all":
        return z3.ForAll([k], z3.Implies(inside, a)), lambda env: all(x({**env, name: v}) for v in range(4))
    return z3.Exists([k], z3.And(inside, a)), lambda env: any(x({**env, name: v}) for v in range(4))


TABLE = z3.Array("t", z3.IntSort(), z3.IntSort())


def test_instances_never_prove_something_wrong():
    """What can hold is found by trying all small values. Then the simplified claims must be possible as well."""
    rng, proved, possible = random.Random(5), 0, 0
    x, y = z3.Int("x"), z3.Int("y")
    for _ in range(400):
        claims = [_random_claim(rng, [(x, lambda env: env["x"]), (y, lambda env: env["y"])]) for _ in range(rng.randint(1, 3))]
        simpler = ground([f for f, _ in claims])
        if simpler is None:
            assert not any(z3.is_quantifier(e) for f, _ in claims for e in scenes_parts(f))
            continue
        assert not any(z3.is_quantifier(e) for f in simpler for e in scenes_parts(f))
        solver = z3.Solver()
        solver.add(*simpler)
        impossible = solver.check() == z3.unsat
        holds = any(all(value({"x": a, "y": b, "t": t}) for _, value in claims)
                    for a, b in itertools.product(range(-1, 4), repeat=2) for t in ((0, 0, 0, 0), (0, 1, 2, 3), (3, 1, 0, 1), (1, 1, 2, -1)))
        assert not (impossible and holds), claims
        proved, possible = proved + impossible, possible + holds
    assert proved > 20 and possible > 100


def test_what_cannot_be_simplified_says_nothing():
    """A "for all" inside something else than "and" and "or" is left out. As anything but "true" it could prove whatever one likes."""
    x, k = z3.Ints("x k")
    each = z3.ForAll([k], z3.Select(TABLE, k) >= 0)
    for odd in (z3.Not(each), z3.If(each, x, z3.IntVal(0)) == 1, z3.Xor(each, x > 0), z3.Implies(each, x > 0)):
        solver = z3.Solver()
        solver.add(*instances.instances([odd, x > 0]))
        assert solver.check() == z3.sat, odd


def test_an_instance_is_never_taken_from_another_formula():
    """Z3 reuses the number of an expression that is gone. A memory that only keeps numbers then answers with something else,
    and two contracts that differ were "proved" to mean the same."""

    def fresh(e, depth=0):  # the same without any memory
        if z3.is_quantifier(e):
            if not e.is_forall() or depth == instances.MAX_DEPTH:
                return z3.BoolVal(True)
            values = itertools.islice(itertools.product(terms, repeat=e.num_vars()), instances.MAX_INSTANCES)
            return z3.And(*[fresh(z3.substitute_vars(e.body(), *v), depth + 1) for v in values])
        if z3.is_and(e) or z3.is_or(e):
            parts = [fresh(c, depth) for c in e.children()]
            return z3.And(*parts) if z3.is_and(e) else z3.Or(*parts)
        return e if not any(z3.is_quantifier(p) for p in scenes_parts(e)) else z3.BoolVal(True)

    x, y, t = z3.Int("x"), z3.Int("y"), TABLE
    terms, rng, nested = [x, y, z3.IntVal(0)], random.Random(3), 0

    def claim(names, depth):
        kind = rng.choice(("all", "all", "any", "both", "either") if depth < 3 else ("plain",))
        if kind == "plain":
            a, b = (rng.choice((v, z3.Select(t, v))) for v in rng.choices(names, k=2))
            return rng.choice((a <= b, a == b, a != b, a < rng.randint(0, 3)))
        if kind in ("both", "either"):
            return (z3.And if kind == "both" else z3.Or)(claim(names, depth + 1), claim(names, 3), claim(names, depth + 1))
        k = z3.Int(f"k{depth}")
        return (z3.ForAll if kind == "all" else z3.Exists)([k], claim([*names, k], depth + 1))

    for _ in range(300):
        formulas = [z3.And(x <= y, claim([x, y], 0)), claim([x, y], 1)]
        got, wanted = instances.instances(formulas), [fresh(f) for f in formulas]
        assert all(a.eq(b) for a, b in zip(got, wanted)), formulas
        nested += "k2" in str(formulas)
    assert nested > 100


def scenes_parts(e):
    yield e
    for child in e.children():
        yield from scenes_parts(child)


def test_the_same_clause_said_twice_is_seen_without_luck():
    """One clause of the ring buffer follows from another one. Z3 alone sometimes needs four seconds, sometimes more than a minute."""
    ring = load("""
    struct Ring { buf: Array<i64>, head: int, count: int }
    fn find(r: Ring, marker: i64) -> int
        requires { len(r.buf) > 0; 0 <= r.head; r.head < len(r.buf); 0 <= r.count; r.count <= len(r.buf); }
        ensures {
            result >= -1;
            (exists |k: int| 0 <= k && k < r.count && r.buf[(r.head + k) % len(r.buf)] == marker) ==> result >= 0;
            result == -1 ==> forall |k: int| 0 <= k && k < r.count ==> r.buf[(r.head + k) % len(r.buf)] != marker;
        };
    """)
    items = contract_items(ring)
    explorer, solved = Explorer(items), []
    model = explorer.models["find"]
    explorer._attempts = lambda variables, claims, rounds, inner=explorer._attempts: solved.append(any(z3.is_quantifier(e) for c in claims for e in scenes_parts(c))) or inner(variables, claims, rounds)
    twins = [explorer._twin(model, m.items) for m in near_misses(items) if m.part == "ensures" and m.position == 2 and "0 == k" in m.after]
    assert twins
    for twin in twins:
        solved.clear()
        assert all(explorer._never(variables, *claims) for variables, claims in explorer._differences(model, twin)) and not any(solved)


def test_the_limit_is_work_and_not_time(monkeypatch):
    """The same review has to end the same way on a slow computer. So something else than the clock has to stop Z3."""
    explorer = Explorer(contract_items(contract()))
    a, b, c = z3.Ints("a b c")
    hard = [a > 2, b > 2, c > 2, a * a * a + b * b * b == c * c * c]
    monkeypatch.setattr(instances, "_PATIENCE", 200)  # 40 seconds, far more than the work takes
    started = time.monotonic()
    assert explorer._attempts([], hard, [(0, 200)]) == z3.unknown
    assert time.monotonic() - started < 20

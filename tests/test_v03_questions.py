"""v0.3: the reference interpreter, the near misses of a contract, and the questions that tell them apart."""

from __future__ import annotations

import random
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
import z3

from zeta import mutate, review, scenes
from zeta.ast_nodes import Program, SpecFnDecl
from zeta.cases import MISSING, load_cases
from zeta.contract_checks import ContractModel, to_z3
from zeta.interp import Fault, Interpreter, Undecided, Undefined, same, trunc_div, trunc_rem
from zeta.mutate import contract_items, edit_mutants
from zeta.parser import parse_source
from zeta.pretty import format_expr
from zeta.scenes import Answer, Case, Contract, Explorer, Limit, near_misses
from zeta.typecheck import typecheck_program
from zeta.verifier import Z3TypeRegistry

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ("bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement")


def load(source: str) -> Program:
    program = parse_source(source)
    typecheck_program(program)
    return program


def example(name: str, suffix: str = ".zeta.spec") -> Program:
    return load((ROOT / "examples" / f"{name}{suffix}").read_text(encoding="utf-8"))


def explored(source: str) -> tuple[Explorer, list, scenes.Coverage]:
    items = contract_items(load(source))
    explorer = Explorer(items)
    explorer.start()
    mutants = near_misses(items)
    return explorer, mutants, explorer.explore(mutants)


# ---------------------------------------------------------------------------
# Interpreter
# ---------------------------------------------------------------------------


def test_division_rounds_toward_zero():
    for a in range(-7, 8):
        for b in (-3, -2, -1, 1, 2, 3):
            assert trunc_div(a, b) == int(a / b)
            assert trunc_div(a, b) * b + trunc_rem(a, b) == a


def test_same_keeps_bool_and_int_apart():
    assert not same(True, 1) and not same([0], [False]) and same({"a": [1]}, {"a": [1]})


def test_interpreter_agrees_with_the_golden_cases():
    interp = Interpreter(example("order_settlement", ".zeta").items)
    for case in load_cases(ROOT / "examples/order_settlement.zeta.cases.json").cases:
        if not interp.accepts_input(interp.fns[case.function], case.inputs):
            assert case.expect == "reject"
            continue
        outcome = interp.call(case.function, case.inputs)
        if case.expected_result is not MISSING:
            assert same(outcome.result, case.expected_result), case.name
        if case.expected_mut is not MISSING:
            assert same(outcome.mut, case.expected_mut), case.name


@pytest.mark.parametrize("name", EXAMPLES)
def test_interpreter_and_z3_give_contract_clauses_the_same_value(name):
    program = example(name)
    checker = typecheck_program(program)
    interp, reg, rng = Interpreter(program.items), Z3TypeRegistry(checker.structs), random.Random(name)
    explorer = Explorer(contract_items(program))
    compared = 0
    for fn in checker.fns.values():
        model = ContractModel(fn, checker, reg)
        for _ in range(25):
            inputs = {n: explorer._random(t, rng) for n, t in model.param_types.items()}
            outcome = {n: explorer._random(t, rng) for n, t in model.output_types.items()}
            old = {n: to_z3(reg, v, model.param_types[n], n) for n, v in inputs.items()}
            env = {**old, **{n: to_z3(reg, v, model.output_types[n], n) for n, v in outcome.items()}}
            for clauses, plain in ((fn.requires, inputs), (fn.ensures, {**inputs, **outcome})):
                for clause in clauses:
                    checks: list = []
                    value = model.clause(clause, old if plain is inputs else env, old, checks)
                    solver = z3.Solver()
                    solver.set("timeout", 2000)
                    defined = z3.simplify(z3.And(*checks))
                    solver.add(z3.Not(z3.And(defined, value)))
                    try:
                        expected = interp.value(clause, plain, inputs)
                    except Undefined:
                        solver = z3.Solver()
                        solver.set("timeout", 2000)
                        solver.add(defined)
                        assert solver.check() != z3.sat, format_expr(clause)
                        continue
                    assert solver.check() != (z3.sat if expected else z3.unsat), (format_expr(clause), plain)
                    compared += 1
    assert compared > 50


@pytest.mark.parametrize("body, rule", [
    ("return x + 1;", "int_overflow"),
    ("return -x;", None),
    ("return 10 / (x - x);", "div_by_zero"),
    ("let a: Array<i64> = [1, 2]; return a[2];", "array_bounds"),
    ("assert(x < 0); return x;", "assert"),
    ("return 5;", "postcondition"),
    ("let mut i: i64 = 0; while i < 3 invariant { i <= 2; } decreases { 3 - i } { i = i + 1; } return x;", "loop_invariant_preserve"),
    ("let mut i: i64 = 0; while i < 3 invariant { i > 0; } decreases { 3 - i } { i = i + 1; } return x;", "loop_invariant_entry"),
    ("let mut i: i64 = 0; while i < 3 invariant { i <= 3; } decreases { i } { i = i + 1; } return x;", "loop_decreases_strict"),
    ("return g(x);", "call_precondition"),
])
def test_interpreter_reports_every_rule_the_verifier_proves(body, rule):
    interp = Interpreter(load(
        "fn g(x: i64) -> i64 requires { x < 0; } ensures { result == x; } { return x; }"
        f"fn f(x: i64) -> i64 requires {{ x > 0; }} ensures {{ result != 5; }} {{ {body} }}").items)
    if rule is None:
        assert interp.call("f", {"x": 7}).result == -7
        return
    with pytest.raises(Fault) as caught:
        interp.call("f", {"x": 2**63 - 1})
    assert caught.value.rule == rule


def test_interpreter_copies_on_assignment_and_writes_back_mut_arguments():
    interp = Interpreter(load("""
        fn bump(mut a: Array<i64>) -> i64 requires { len(a) > 0; a[0] < 9; } ensures { a[0] == old(a[0]) + 1; } {
            a[0] = a[0] + 1; return a[0];
        }
        fn f(mut a: Array<i64>) -> i64 requires { len(a) == 1; a[0] == 1; } ensures { a[0] == 2; result == 1; } {
            let before: Array<i64> = a; let r: i64 = bump(a); return before[0];
        }""").items)
    outcome = interp.call("f", {"a": [1]})
    assert (outcome.result, outcome.mut) == (1, {"a": [2]})


def test_undefined_and_undecided_contracts_raise():
    def accepts(requires: str, inputs: dict) -> bool:
        program = load(f"fn f(a: Array<i64>, x: i64) -> bool requires {{ {requires}; }} ensures {{ result == true; }};")
        interp = Interpreter(program.items)
        return interp.accepts_input(interp.fns["f"], inputs)

    inputs = {"a": [1, 2], "x": 5}
    with pytest.raises(Undefined):
        accepts("a[x] == 1", inputs)
    with pytest.raises(Undefined):
        accepts("1 / (x - 5) == 1", inputs)
    with pytest.raises(Undecided):
        accepts("forall |k: int| k * k >= 0", inputs)
    assert accepts("x > 9 ==> a[x] == 1", inputs) and accepts("exists |k: int| k == 0", inputs)
    assert not accepts("forall |k: int| k > 0", inputs)


# ---------------------------------------------------------------------------
# Near misses
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", EXAMPLES)
def test_near_misses_change_one_place_and_keep_the_original_intact(name):
    items = contract_items(example(name))
    before = [repr(it) for it in items]
    mutants = near_misses(items)
    assert [repr(it) for it in items] == before
    assert len({m.id for m in mutants}) == len(mutants) > 70
    assert [m.id for m in mutants] == [m.id for m in near_misses(contract_items(example(name)))]
    for m in mutants:
        assert sum(a is not b for a, b in zip(m.items, items)) == 1


def test_the_eleven_known_blind_spots_are_near_misses():
    """The input limits of order_settlement that no v0.2 check notices, from the experiment that started v0.3."""
    items = contract_items(example("order_settlement"))
    seen = {(m.owner, m.before, m.after) for m in edit_mutants(items)}

    def has(owner: str, old: str, new: str) -> bool:
        return any(o == owner and a.replace(old, new, 1) == b for o, a, b in seen)

    for owner, old, new in (
            ("valid_order", "o.amount <= 1000000000000", "o.amount < 1000000000000"), ("valid_order", "0 < o.amount", "1 < o.amount"),
            ("valid_order", "o.state <= 4", "o.state <= 5"), ("valid_rates", "0 <= referral_bps", "0 < referral_bps"),
            ("valid_rates", "0 <= referral_bps", "1 <= referral_bps"), ("valid_rates", "referral_bps <= fee_bps", "referral_bps < fee_bps"),
            ("valid_rates", "fee_bps <= 10000", "fee_bps < 10000"), ("refund", "value > 0", "value > 1"),
            ("split_net", "0 <= net", "0 < net"), ("split_net", "0 <= net", "1 <= net"),
            ("split_net", "net <= 1000000000000", "net <= 1000000000001")):
        assert has(owner, old, new), (owner, old, new)


# ---------------------------------------------------------------------------
# Questions
# ---------------------------------------------------------------------------

CLAMP = """
fn clamp(x: i64, top: i64) -> i64
    requires { top >= 1; top <= 100; }
    ensures { result <= top; result <= x; result == x || result == top; };
"""


@pytest.mark.parametrize("right, wrong", [
    # Found by the benchmark in contracts whose review had no objection although they were wrong.
    ("", "requires { door.locked; }"),  # every question was about locked doors, so nobody noticed the restriction
    ("ensures { result == (role >= 2 && action == 0); }", "ensures { result == (role >= 2); }"),  # no question changed the action
    ("ensures { result == may(role, action); }", "ensures { result == (role >= 1 || may(role, action)); }"),
    ("ensures { result == door.locked; }", "ensures { result == true; }"),
    ("ensures { result == (role >= 2 || door.locked); }", "ensures { result == (role >= 2 || door.locked || action == 1); }"),
])
def test_a_contract_that_ignores_something_is_noticed(right, wrong):
    head = """struct Door { locked: bool, id: i64 }
        spec fn may(role: u32, action: u32) -> bool { action == 0 && role >= 1 || action == 1 && role >= 2 }
        fn enter(door: Door, role: u32, action: u32) -> bool requires { role <= 3; action <= 1; } """
    explorer = Explorer(contract_items(load(head + wrong + ";")))
    coverage = explorer.explore(near_misses(explorer.items))
    assert not coverage.undecided
    chosen = explorer.smallest_set(near_misses(explorer.items), coverage)
    person = Explorer(contract_items(load(head + right + ";")))
    assert any(person.agrees(f) is False for i in chosen for f in explorer.facts[i])


def test_a_contract_that_permits_no_outcome_is_shown_to_people():
    """Nothing the person says can agree with it. Without such a question the review would only be incomplete, and nobody would know why."""
    source = "fn buy(mut n: i64, price: i64) -> bool requires { n >= 0; n <= 9; price >= 1; price <= 9; } ensures { n == old(n); result ==> n == old(n) - price; result == (old(n) >= price); };"
    explorer, _, coverage = explored(source)
    impossible = [q for q, facts in zip(explorer.questions, explorer.facts) if isinstance(q, Case) and len(facts) == 1 and facts[0].says]
    assert impossible and all(q.inputs["n"] >= q.inputs["price"] for q in impossible)


def test_quantifiers_whose_body_does_not_depend_on_the_bound_variable():
    clauses = {"forall |i: int| true": True, "forall |i: int| false": False, "exists |i: int| true": True, "exists |i: int| i > 0 && false": False,
               "forall |i: int| false ==> a[i] == 0": True, "forall |i: int| false && a[i] == 0": False, "forall |i: int| i < 0 && x < 0 ==> a[i] == 0": True,
               "forall |i: int| a[i] == 0 || x > 0": True, "exists |i: int| !(x > 0) && a[i] == 0": False}
    for clause, value in clauses.items():
        items = load(f"fn f(a: Array<int>, x: int) -> bool requires {{ {clause}; }};").items
        assert Interpreter(items).accepts_input(items[0], {"a": [1, 2], "x": 5}) is value, clause
    undecided = load("fn f(a: Array<int>, x: int) -> bool requires { forall |i: int| i < i + x; };").items
    with pytest.raises(Undecided):
        Interpreter(undecided).accepts_input(undecided[0], {"a": [], "x": 5})


def test_every_near_miss_is_told_apart_or_proved_harmless():
    explorer, mutants, coverage = explored(CLAMP)
    assert not coverage.undecided and coverage.separated and coverage.equivalent
    for facts in explorer.facts:
        assert all(explorer.agrees(f) is not False for f in facts)
    by_id = {m.id: m for m in mutants}
    for mutant_id, i in coverage.separated.items():
        mutant = by_id[mutant_id]
        other = Contract(mutant.items)
        twin = explorer._twin(explorer.models["clamp"], mutant.items)
        assert explorer.tells_apart(i, mutant, other) or explorer._looser(i, twin), mutant.after
    # Harmless really means harmless: no small input or outcome shows a difference.
    ours = Contract(explorer.items)
    for mutant_id in coverage.equivalent:
        other = Contract(by_id[mutant_id].items)
        for x in range(-3, 4):
            for top in (-1, 0, 1, 2, 99, 100, 101):
                inputs = {"x": x, "top": top}
                fn, twin_fn = ours.interp.fns["clamp"], other.interp.fns["clamp"]
                accepted = ours.interp.accepts_input(fn, inputs)
                assert accepted == other.interp.accepts_input(twin_fn, inputs), by_id[mutant_id].after
                for result in range(-4, 5) if accepted else ():
                    assert (ours.interp.accepts_outcome(fn, inputs, {"result": result})
                            == other.interp.accepts_outcome(twin_fn, inputs, {"result": result})), by_id[mutant_id].after


def test_the_smallest_set_loses_nothing():
    explorer, mutants, coverage = explored(CLAMP)
    chosen = explorer.smallest_set(mutants, coverage)
    assert len(chosen) < len(explorer.questions)
    small = Explorer(explorer.items)
    small.questions, small.facts = [explorer.questions[i] for i in chosen], [explorer.facts[i] for i in chosen]
    for mutant in mutants:
        verdict = small.separate(mutant, extend=False)
        assert isinstance(verdict, int) == (mutant.id in coverage.separated), mutant.after


def test_limits_are_exact_and_proved():
    explorer, _, _ = explored(CLAMP)
    limits = {q.path: f[0].says for q, f in zip(explorer.questions, explorer.facts) if isinstance(q, Limit)}
    assert limits == {("x",): Answer(True), ("top",): Answer(True, low=1, high=100)}
    assert explorer.interval("clamp", {"x": 0, "top": 5}, ("top",)) == (1, 100)
    holes = Explorer(contract_items(load("fn f(x: i64) -> bool requires { x != 7; x > 0; } ensures { result == (x > 9); };")))
    assert holes.interval("f", {"x": 3}, ("x",)) is None  # 7 is missing, so there is no "from 1 on"


def test_an_open_part_is_reported_as_open():
    explorer = Explorer(contract_items(load("""
        struct S { a: i64, b: i64 }
        fn f(mut s: S) -> bool ensures { s.a == old(s.a); result == true; };""")))
    question, answer = explorer.ask("f", {"s": {"a": 1, "b": 2}})
    assert isinstance(question, Case) and answer.open == {("s", "b")}


def test_a_near_miss_without_meaning_is_not_asked_about():
    items = contract_items(load("fn f(a: Array<i64>, i: int) -> i64 requires { 0 <= i; i < len(a); } ensures { result == a[i]; };"))
    explorer = Explorer(items)
    meaningless = {m.after for m in edit_mutants(items)
                   if explorer._undefined({"f": explorer._twin(explorer.models["f"], m.items)})}
    assert {"i <= len(a)", "true"} <= meaningless and "i > len(a)" not in meaningless
    assert not any(after.startswith("result") for after in meaningless)


def test_solver_unknown_is_never_coverage(monkeypatch):
    items = contract_items(load(CLAMP))
    explorer = Explorer(items)
    monkeypatch.setattr(scenes, "find", lambda *a: z3.unknown)
    monkeypatch.setattr(Explorer, "_impossible", lambda *a: False)
    monkeypatch.setattr(Explorer, "_small", lambda *a: None)
    monkeypatch.setattr(Explorer, "_nearby", lambda *a: None)
    coverage = explorer.explore(near_misses(items))
    assert not coverage.separated and not coverage.equivalent and not coverage.undefined and coverage.undecided


@pytest.mark.parametrize("name, most", [("bank_transfer", 20), ("binary_search", 12)])  # 13 of the 20 are rows of one table, see scales.py; 2 are about each account alone
def test_small_examples_need_few_questions(name, most):
    items = contract_items(example(name))
    explorer = Explorer(items)
    explorer.start()
    mutants = near_misses(items)
    coverage = explorer.explore(mutants)
    assert not coverage.undecided and len(explorer.smallest_set(mutants, coverage)) <= most


def test_benchmark_runs():
    done = subprocess.run([sys.executable, str(ROOT / "benchmarks/contract_errors.py"), "--sample", "2", "--jobs", "2", "--examples", "bank_transfer"],
                          capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    assert "| business | all | 4 |" in done.stdout and "NO RESULT" not in done.stdout and "MISSED (wrong)" not in done.stdout


def test_a_number_without_any_limit():
    """`int` has no largest value. Saying so must agree with a contract that has no upper limit."""
    explorer = Explorer(contract_items(load("fn half(n: int) -> int requires { n >= 0; } ensures { result == n / 2; };")))
    limit = Limit("half", {"n": 100}, ("n",))
    answer = explorer.reply(limit)
    assert (answer.low, answer.high) == (0, None)
    assert [explorer.agrees(f) for f in scenes.facts_of(limit, answer)] == [True]
    for wrong in (scenes.Answer(True, low=0, high=10**30), scenes.Answer(True, low=None, high=None), scenes.Answer(True, low=1, high=None)):
        assert [explorer.agrees(f) for f in scenes.facts_of(limit, wrong)] == [False]


# ---------------------------------------------------------------------------
# "No limit" means "as far as the system can store the result"
# ---------------------------------------------------------------------------

PAY = """
struct Purse { gold: i64, silver: u64 }
fn pay(mut p: Purse, amount: i64) -> i64
    requires { p.gold >= 0; amount >= 0; p.gold + amount <= 9223372036854775807; }
    ensures { p.gold == old(p.gold) + amount; p.silver == old(p.silver); result == p.gold; };"""
LAST = 2**63 - 1 - 100


def pay(*changes: tuple[str, str]) -> Explorer:
    text = PAY
    for old, new in changes:
        assert old in text
        text = text.replace(old, new)
    return Explorer(contract_items(load(text)))


def unlimited(explorer: Explorer, low=0, gold: int = 100) -> tuple:
    limit = Limit("pay", {"p": {"gold": gold, "silver": 5}, "amount": 3}, ("amount",))
    answer = explorer.settled(limit, scenes.Answer(True, low=low, high=None))
    return answer.high, [explorer.agrees(f) for f in scenes.facts_of(limit, answer)]


def test_no_limit_ends_where_the_result_cannot_be_stored():
    explorer = pay()
    assert unlimited(explorer) == (LAST, [True])
    limit = Limit("pay", {"p": {"gold": 100, "silver": 5}, "amount": 3}, ("amount",))
    assert explorer.reply(limit).high == LAST  # whoever works it out says the same
    # A limit that is off by one is still noticed, whichever way.
    assert unlimited(pay(("<= 9223372036854775807", "< 9223372036854775807"))) == (LAST, [False])
    assert unlimited(pay(("p.gold + amount <= 9223372036854775807; ", ""))) == (LAST, [False])


@pytest.mark.parametrize("changes", [
    [("amount >= 0;", "amount >= 0; amount <= 1000;")],  # a limit of the contract
    [("amount >= 0;", "amount >= 0; amount <= 2000000000000000;")],
    # a limit that is repeated in the result: it would be there for numbers of any size
    [("<= 9223372036854775807", "<= 1000"), ("result == p.gold;", "result == p.gold; p.gold <= 1000;")],
    [("<= 9223372036854775807", "<= 2000000000000000"), ("result == p.gold;", "result == p.gold; p.gold <= 2000000000000000;")],
])
def test_a_limit_with_a_reason_of_its_own_contradicts_no_limit(changes):
    high, verdict = unlimited(pay(*changes))
    assert verdict == [False]


def test_paying_from_an_empty_purse_is_not_a_matter_of_storage():
    """`u64` cannot be negative. That is no storage limit: nobody can spend more than there is."""
    text = """fn spend(silver: u64, amount: u64) -> u64 requires { amount <= silver; } ensures { result == silver - amount; };"""
    explorer, huge = Explorer(contract_items(load(text))), 3 * 10**15
    limit = Limit("spend", {"silver": huge, "amount": 3}, ("amount",))
    answer = explorer.settled(limit, scenes.Answer(True, low=0))
    assert answer.high is None and [explorer.agrees(f) for f in scenes.facts_of(limit, answer)] == [False]


def test_small_types_have_limits_that_people_should_know():
    text = """fn add(a: u32, b: u32) -> u32 requires { a + b <= 4294967295; } ensures { result == a + b; };"""
    explorer, limit = Explorer(contract_items(load(text))), Limit("add", {"a": 5, "b": 7}, ("a",))
    answer = explorer.settled(limit, scenes.Answer(True, low=0))
    assert answer.high is None and [explorer.agrees(f) for f in scenes.facts_of(limit, answer)] == [False]


def test_downwards_too():
    text = """fn owe(debt: i64, more: i64) -> i64 requires { debt <= 0; more <= 0; debt + more >= -9223372036854775808; } ensures { result == debt + more; };"""
    explorer, limit = Explorer(contract_items(load(text))), Limit("owe", {"debt": -100, "more": -3}, ("more",))
    answer = explorer.settled(limit, scenes.Answer(True, high=0))
    assert answer.low == -(2**63) + 100 and [explorer.agrees(f) for f in scenes.facts_of(limit, answer)] == [True]


@pytest.mark.parametrize("text", [
    # The product overflows, but at an amount that people do pay. They should hear about that limit.
    """fn micros(n: i64) -> i64 requires { n >= 0; n <= 9223372036854; } ensures { result == n * 1000000; };""",
    # One value far out has a result again. The contract refuses it without a reason.
    """fn odd(n: i64) -> i64 requires { n >= 0; n <= 9223372036854775707; }
       ensures { n != 9223372036854775800 ==> result == n + 100; n == 9223372036854775800 ==> result == 0; };""",
])
def test_storage_is_an_excuse_only_where_it_is_the_whole_reason(text):
    program = load(text)
    explorer, limit = Explorer(contract_items(program)), Limit(program.items[0].name, {"n": 5}, ("n",))
    answer = explorer.settled(limit, scenes.Answer(True, low=0))
    assert answer.high is None and [explorer.agrees(f) for f in scenes.facts_of(limit, answer)] == [False]
    honest = explorer.reply(limit)
    assert [explorer.agrees(f) for f in scenes.facts_of(limit, honest)] == [True]


# ---------------------------------------------------------------------------
# What can make a difference
# ---------------------------------------------------------------------------


BOX = """
struct Box { limit: i64, spare: i64, seen: bool, }
spec fn fits(b: Box, x: int) -> bool { x <= b.limit }
fn f(mut a: Box, b: Box, list: Array<i64>, x: i64) -> bool
    requires { b.spare >= 0; b.spare <= 10; }
    ensures { CLAUSES };
"""


@pytest.mark.parametrize("clauses, answers", [
    # Which answers are true of this contract? "result": something else can come out, "valid": it only has to be valid.
    ("result == (x <= 5);", {"x": "result", "a.limit": "nothing", "b.limit": "nothing", "b.spare": "valid nothing", "list": "nothing"}),
    ("result == (x <= a.limit); a.limit == old(a.limit);", {"a.limit": "result", "a.spare": "nothing"}),  # seen only through the value after the call
    ("result == (x <= a.limit); a.limit == old(a.spare);", {"a.limit": "nothing", "a.spare": "result"}),
    ("result == (b.spare > 5);", {"b.spare": "result"}),  # has to be valid, but that is not all
    ("result == fits(b, x);", {"b.limit": "result", "b.seen": "nothing", "x": "result"}),
    ("result == fits(old(a), x); a == old(a);", {"a.limit": "result", "a.spare": "nothing"}),
    ("a.limit == old(a.limit); a.seen == false; a.spare == x;", {"a.limit": "nothing", "a.seen": "nothing", "a.spare": "nothing", "x": "result nothing"}),  # kept, reset, copied
    ("a.limit == old(a.limit) + 1;", {"a.limit": "result"}),
    ("x > 0 ==> a.limit == b.limit; x <= 0 ==> a.limit == old(a.limit);", {"a.limit": "nothing", "b.limit": "result nothing", "x": "result"}),  # overwritten or kept
    ("a.limit == old(a.limit); a.limit == b.limit;", {"a.limit": "result"}),  # possible only if both are equal
    ("a == old(a); a.limit == x;", {"a.limit": "result", "a.spare": "nothing"}),
    ("a.limit == (if x > 3 { old(a.limit) } else { 0 });", {"a.limit": "nothing", "x": "result"}),  # kept or reset
    ("a.limit == (if old(a.limit) > 3 { old(a.limit) } else { 0 });", {"a.limit": "result"}),
    ("result == (x - x == b.limit - b.limit);", {"x": "nothing", "b.limit": "nothing"}),  # mentioned, but without any effect
    ("len(list) > 0 ==> result == (list[0] > 0);", {"list": "result"}),
    ("a.spare == (if len(list) > 0 { list[0] } else { 0 });", {"list": "result"}),
    ("forall |i: int| 0 <= i && i < len(list) ==> list[i] <= a.limit;", {"list": "result"}),
])
def test_what_makes_a_difference(clauses, answers):
    explorer = Explorer(contract_items(load(BOX.replace("CLAUSES", clauses))))
    for name, accepted in answers.items():
        path = tuple(name.split("."))
        told = {says: explorer.agrees(scenes.Fact("matters", "f", {}, says, path=path)) for says in ("result", "valid", "nothing")}
        assert told == {says: says in accepted.split() for says in told}, name
        assert told[explorer.influence.expected("f", path)] is True, name


def test_a_clause_that_looks_at_an_input_is_reason_enough():
    """Another state always comes with another amount here. Still everybody would say that the state decides."""
    source = """fn pay(state: u32, paid: i64) -> bool requires { state <= 2; (state == 0) == (paid == 0); paid >= 0; } ensures { result == (state == 0); };"""
    influence = Explorer(contract_items(load(source))).influence
    assert influence.exists("both", "pay", ("state",)) is True and influence.exists("outcome", "pay", ("state",)) is False
    assert [influence.agrees("pay", ("state",), says) for says in ("result", "valid", "nothing")] == [True, True, True]
    assert influence.expected("pay", ("state",)) == "result" and influence.agrees("pay", ("paid",), "result") is False


def test_an_input_that_cannot_vary_alone():
    """With `total` fixed by the rest there is nothing to compare, so nobody can be wrong about it."""
    source = "fn f(part: i64, total: i64, kind: u32) -> i64 requires { part >= 0; part <= 9; total == part * 2; kind <= 3; } ensures { result == 1; };"
    explorer = Explorer(contract_items(load(source)))
    told = {name: [explorer.influence.agrees("f", (name,), says) for says in ("result", "valid", "nothing")] for name in ("total", "kind")}
    assert told == {"total": [True, True, True], "kind": [False, True, True]}


def test_a_doubt_about_differences_stays_a_doubt(monkeypatch):
    program = contract_items(load(BOX.replace("CLAUSES", "result == (x <= b.limit);")))
    monkeypatch.setattr(Explorer, "_attempts", lambda *a: z3.unknown)
    # An example that was checked is no doubt, wherever it comes from.
    assert [Explorer(program).influence.agrees("f", ("x",), says) for says in ("result", "nothing")] == [True, False]
    monkeypatch.setattr(Explorer, "_find", lambda *a: z3.unknown)
    explorer = Explorer(program)
    assert {explorer.influence.agrees("f", path, says) for path in (("x",), ("b", "limit")) for says in ("result", "valid", "nothing")} == {None}


DOOR = """
struct Guest { age: u32, vip: bool, }
fn open(g: Guest, day: i64, kind: u32) -> bool
    requires { kind <= 3; day >= 1; }
    ensures { RULE };
"""


def door(rule: str) -> Explorer:
    return Explorer(contract_items(load(DOOR.replace("RULE", rule if "result" in rule else f"result == ({rule});"))))


@pytest.mark.parametrize("rule, path, here, anywhere", [
    # For which values is the answer yes, with age 20, no vip, day 5, kind 1? And for which can it be yes at all?
    ("g.age >= 18 && g.age < 65", "g.age", (18, 64, []), (18, 64, [])),
    ("g.age >= 18 && g.age != 40 && g.age != 41", "g.age", (18, None, [40, 41]), (18, None, [40, 41])),
    ("g.age >= 18 && (g.age != 40 || g.vip)", "g.age", (18, None, [40]), (18, None, [])),
    ("g.age >= 18 || day <= 2 && g.age >= 3", "g.age", (18, None, []), (3, None, [])),
    ("g.age >= 18 || g.vip && g.age <= 5", "g.age", (18, None, []), "too many"),  # two ranges
    ("g.age + day <= 30", "g.age", (None, 25, []), (None, 29, [])),
    ("day <= 9", "day", (1, 9, []), (1, 9, [])),  # nobody accepts day 0
    ("g.age % 7 == 6", "g.age", "too many", None),
    ("day < 5", "g.age", "never", (None, None, [])),
    ("g.age >= 18 && !g.age >= 18".replace("!g.age >= 18", "g.age < 18"), "g.age", "never", "never"),
    ("result ==> g.age >= 18;", "g.age", None, None),  # both answers are permitted, so there is nothing to compare with
])
def test_for_which_values_the_answer_is_yes(rule, path, here, anywhere):
    edges, inputs = door(rule).edges, {"g": {"age": 20, "vip": False}, "day": 5, "kind": 1}
    for given, expected in ((inputs, here), ({}, anywhere)):
        answer = edges.line("open", given, tuple(path.split(".")))
        told = None if answer is None else "never" if not answer.allowed else "too many" if answer.other else (answer.low, answer.high, sorted(answer.gaps))
        if expected == "too many":  # no range with a few exceptions, or no simple way to tell
            assert told in ("too many", None)
        else:
            assert told == expected


@pytest.mark.parametrize("given", [{"g": {"age": 20, "vip": False}, "day": 5, "kind": 1}, {}], ids=["here", "anywhere"])
def test_only_the_right_range_is_true(given):
    explorer = door("g.age >= 18 && g.age < 65 && g.age != 40")

    def told(**answer):
        return explorer.agrees(scenes.Fact("span", "open", given, Answer(True, **answer), path=("g", "age")))

    right = {"low": 18, "high": 64, "gaps": frozenset({40})}
    assert told(**right) is True and told(**{**right, "gaps": frozenset({40, 90}), "high": 64}) is True
    for wrong in ({"low": 17}, {"low": 19}, {"high": 65}, {"high": 63}, {"high": None}, {"gaps": frozenset()}, {"gaps": frozenset({40, 41})}):
        assert told(**{**right, **wrong}) is False, wrong
    assert told(other=True) is False
    assert explorer.agrees(scenes.Fact("span", "open", given, Answer(False), path=("g", "age"))) is False
    for values, good in (({18, 39}, True), ({18, 39, 40}, False), ({18}, False), ({17, 18, 39}, False)):
        assert explorer.agrees(scenes.Fact("span", "open", given, Answer(True, values=frozenset(values)), path=("g", "age"), of=(17, 18, 39, 40))) is good


def test_flags_and_codes_are_judged_one_by_one():
    explorer = door("(g.age >= 18 || g.vip) && (kind == 1 || kind == 3)")
    codes = explorer.edges.line("open", {}, ("kind",), [0, 1, 2, 3, 4, 5])
    assert codes.values == {1, 3}
    minor = {"g": {"age": 9, "vip": True}, "day": 5, "kind": 1}
    for given, expected in ((minor, {1}), ({}, {0, 1})):
        answer = explorer.edges.line("open", given, ("g", "vip"), [0, 1])
        assert answer.values == expected
        for said in ({0}, {1}, {0, 1}, set()):
            fact = scenes.Fact("span", "open", given, Answer(True, values=frozenset(said)), path=("g", "vip"), of=(0, 1))
            assert explorer.agrees(fact) is (said == expected)


def test_every_limit_is_shown_where_it_only_just_holds():
    """Two groups with limits of their own: no single situation shows all of them."""
    explorer = door("g.vip && g.age >= 16 && day <= 300 || !g.vip && g.age >= 21 && day <= 100")
    corners = explorer.edges.corners("open")
    assert {(c["g"]["vip"], c["g"]["age"], c["day"]) for c in corners} == {(True, 16, 300), (False, 21, 100)}
    asked = list(explorer.edges.missing("open", []))
    assert not list(explorer.edges.missing("open", [f for q, a in asked for f in scenes.facts_of(q, a)]))
    # Nothing varies in one of the two, so it is asked about on its own.
    assert [(q.inputs["g"]["vip"], a.outcome["result"]) for q, a in asked if isinstance(q, Case)] in ([(True, True)], [(False, True)])
    for i, (question, _) in enumerate(asked):
        rest = [f for j, (q, a) in enumerate(asked) for f in scenes.facts_of(q, a) if j != i]
        assert question.to_dict() in [q.to_dict() for q, _ in explorer.edges.missing("open", rest)]


@pytest.mark.parametrize("rule, forgotten", [
    ("g.age >= 18 && (g.age <= 60 || !g.vip && g.age <= 68) && (g.vip || day >= 56)", "g.age >= 18 && g.age <= 68 && (g.vip || day >= 56)"),
    ("g.age >= 18 && (g.age <= 60 || kind != 2 && g.age <= 68) && (kind == 2 || day >= 56)", "g.age >= 18 && g.age <= 68 && (kind == 2 || day >= 56)"),
])
def test_each_kind_of_person_is_shown_at_every_limit(rule, forgotten):
    """A real miss: 60 is the limit for some, but the only person of 68 on the page was somebody for whom 68 is right."""
    person, wrong = door(rule), door(forgotten)
    asked = list(wrong.edges.missing("open", []))
    facts = [f for q, _ in asked for f in scenes.facts_of(q, person.reply(q))]
    assert any(wrong.agrees(f) is False for f in facts)
    assert not list(wrong.edges.missing("open", [f for q, a in asked for f in scenes.facts_of(q, a)]))


def test_ranges_are_compared_with_near_misses_without_a_mistake():
    """Outcomes that an unchanged clause refuses are not looked at. That must never change the answer, only save time."""
    explorer = Explorer(contract_items(load("""
        struct Purse { coins: i64, gold: bool }
        spec fn enough(p: Purse, price: i64) -> bool { p.coins >= price || p.gold && p.coins >= price / 2 }
        spec fn known(kind: u32) -> bool { kind <= 2 }
        fn pay(mut p: Purse, price: i64, kind: u32) -> u32
            requires { known(kind); price >= 1; price <= 900; p.coins >= 0; }
            ensures {
                result <= 2;
                (result == 0) == (kind == 2 || !enough(old(p), price));
                (result == 2) == (kind != 2 && enough(old(p), price) && price > 500);
                p.gold == old(p.gold);
                p.coins == old(p.coins) - (if result == 1 { price } else { 0 });
            };""")))
    explorer.start()
    near, seen = near_misses(explorer.items), {True: 0, False: 0}
    spans = [i for i, facts in enumerate(explorer.facts) if facts[-1].kind == "span"]
    for mutant in near:
        other = scenes.Contract(mutant.items)
        for i in spans:
            answer = explorer.tells_apart(i, mutant, other)
            assert answer == other.contradicts(scenes.affected(mutant, explorer.facts[i])), (mutant.after, i)
            seen[answer] += explorer._same_inputs(mutant, "pay")
    assert min(seen.values()) > 50
    owners = {(m.owner, m.part): explorer._same_inputs(m, "pay") for m in near}
    assert owners == {("enough", "body"): True, ("known", "body"): False, ("pay", "requires"): False, ("pay", "ensures"): True}


def test_what_is_never_refused_is_not_asked_about():
    explorer = door("(g.age >= 18 || g.vip) && day <= 100")
    asked = [q.path for q, _ in explorer.edges.missing("open", []) if isinstance(q, scenes.Span) and not q.inputs]
    assert asked == [("day",)]  # every age is fine for a vip, and nobody has to be one


def test_a_doubt_about_ranges_stays_a_doubt(monkeypatch):
    explorer, inputs = door("g.age >= 18 && day <= 100"), {"g": {"age": 20, "vip": False}, "day": 5, "kind": 1}
    facts = [scenes.Fact("span", "open", given, Answer(True, low=18), path=("g", "age")) for given in (inputs, {})]
    assert [explorer.agrees(f) for f in facts] == [True, True]
    never = Explorer._never
    for unknown in range(1, 9):  # one single question to the solver remains without an answer
        for fact in facts:
            fresh, count = door("g.age >= 18 && day <= 100"), iter(range(1, 1000))
            monkeypatch.setattr(Explorer, "_never", lambda self, *a: None if next(count) == unknown else never(self, *a))
            assert fresh.agrees(fact) in ((None,) if unknown <= 2 else (None, True))
            monkeypatch.setattr(Explorer, "_never", never)
    monkeypatch.setattr(Explorer, "_never", lambda *a: None)
    for call in (lambda e: e.corners("open"), lambda e: e.line("open", inputs, ("day",)), lambda e: e.line("open", {}, ("day",))):
        with pytest.raises(Undecided):
            call(door("g.age >= 18 && day <= 100").edges)


def test_one_doubt_about_borderline_cases_stays_a_doubt(monkeypatch):
    """If the solver gives up at one limit, the situations found so far must not be taken for all of them."""
    rule, never, asked, doubts = "g.vip && g.age >= 16 || !g.vip && g.age >= 21 && day <= 100", Explorer._never, [], []
    monkeypatch.setattr(Explorer, "_never", lambda self, *a: asked.append(1) or never(self, *a))
    complete = door(rule).edges.corners("open")
    assert len(complete) == 2
    for unknown in range(1, len(asked) + 1):
        count = iter(range(1, 1000))
        monkeypatch.setattr(Explorer, "_never", lambda self, *a, count=count: None if next(count) == unknown else never(self, *a))
        try:
            assert door(rule).edges.corners("open") == complete, unknown
        except Undecided as exc:
            doubts.append(str(exc))
    assert sum("can only just" in doubt for doubt in doubts) >= 2


def test_a_doubt_about_exceptions_stays_a_doubt(monkeypatch):
    """40 is always refused. If the solver gave up here, the range would seem to have no exception."""
    rule, attempts = "g.age >= 18 && g.age != 40", Explorer._attempts
    fact = scenes.Fact("span", "open", {}, Answer(True, low=18, gaps=frozenset({40})), path=("g", "age"))
    assert door(rule).agrees(fact) is True
    monkeypatch.setattr(Explorer, "_attempts", lambda self, variables, *a: z3.unknown if variables == [] else attempts(self, variables, *a))
    with pytest.raises(Undecided):
        door(rule).edges.line("open", {}, ("g", "age"))
    assert door(rule).agrees(fact) is None


def test_an_outcome_that_takes_too_long_to_judge_is_not_wrong():
    """`free` can be anything. For 8000000000 the interpreter gives up, and that once counted as "not permitted"."""
    big = {"x": 8 * 10**9}
    explorer = Explorer(contract_items(load("""struct Pair { kept: i64, free: i64 }
        fn f(x: i64) -> Pair requires { x >= 0; } ensures { result.kept == x; forall |k: int| 0 <= k && k < result.free ==> k >= 0; };""")), examples={"f": big})
    question, answer = explorer.ask("f", big)
    assert answer.open == {("result", "free")}
    judged = [(values["result"], broken) for values, broken in explorer._near_outcomes(scenes.facts_of(question, answer)[-1])]
    assert {bool(broken) for v, broken in judged if v["kept"] == big["x"]} == {False} and {bool(broken) for v, broken in judged if v["kept"] != big["x"]} == {True}


HEATING = """fn next_mode(mode: u32, now: i32) -> u32
    requires { mode <= 3; now >= 0; now <= 1000; }
    ensures { result <= 3; mode == 3 ==> result == 3; mode != 3 && now <= 195 ==> result == 1; mode != 3 && now >= 205 ==> result == 0;
        mode != 3 && now > 195 && now < 205 ==> result == BETWEEN; };"""


def test_a_code_that_the_contract_never_mentions_is_asked_about():
    """Between the two limits the heating stays as it is. Whoever writes "it is off" there never mentions that mode 1 is
    different. But `mode <= 3` says that there is such a mode."""
    wrong, right = load(HEATING.replace("BETWEEN", "0")), Explorer(contract_items(load(HEATING.replace("BETWEEN", "(if mode == 1 { 1 } else { 0 })"))))
    asked = review.deck(wrong)
    assert {q.inputs["mode"] for q in asked.questions if isinstance(q, Case) and 195 < q.inputs["now"] < 205} == {0, 1, 2, 3}
    answers = review.Record((review.make_session("Ming", asked.contract_sha256, [(q, right.reply(q)) for q in asked.questions]),))
    assert "REVIEW_DISAGREES" in {f.rule for f in review.check(wrong, answers).findings}


# The answers of these are stored and not returned, and one of them is about an array. Tables and borderline cases do not help here.
PICK = """fn pick(stock: Array<i64>, count: i64, fragile: bool) -> i64
    requires { len(stock) == 2; stock[0] >= 0; stock[1] >= 0; count >= 1; count <= 100; }
    ensures { !fragile && stock[0] >= count ==> result == count; !fragile && stock[0] < count ==> result == REST; fragile ==> result == 0; };"""
LOAN = """struct R { ok: bool, sure: bool }
    fn loan(mut r: R, debt: i64, amount: i64, income: i64)
    requires { debt >= 0; debt <= 100000; amount >= 100; amount <= 100000; income >= 0; income <= 100000; }
    ensures { r.ok == (TOTAL <= income * 10); r.sure == (debt + amount <= income * 4); };"""
LEAVE = """struct R { ok: bool }
    fn leave(mut r: R, months: i64, days: i64)
    requires { months >= 0; months <= 600; days >= 1; days <= 60; }
    ensures { r.ok == (days <= 10 + MONTHS / 24); };"""
SEATS = """struct R { ok: bool }
    fn book(mut r: R, capacity: i64, sold: i64, count: i64, guest: bool)
    requires { capacity >= 0; capacity <= 5000; sold >= 0; sold <= capacity; count >= 1; count <= 6; }
    ensures { r.ok == (count <= (if guest { FREE } else { capacity - sold - 10 })); };"""


@pytest.mark.parametrize("text, place, written, meant", [
    (PICK, "REST", "0", "stock[0]"),  # nobody was asked about a shelf with too few, but some, pieces
    (LOAN, "TOTAL", "amount", "debt + amount"),  # the old debt counts for one limit, and was forgotten for the other
    (LOAN, "TOTAL", "debt + amount", "debt * 97 / 100 + amount"),  # at the edge there was no debt in the example
    (LEAVE, "MONTHS", "months", "(months - 1)"),  # one more day after 24 months, or only later?
    (LEAVE, "MONTHS", "months", "(months + 1)"),
    (SEATS, "FREE", "capacity - sold", "capacity - sold + 1"),  # guests have a limit of their own
])
def test_what_was_meant_instead_is_noticed(text, place, written, meant):
    """Found with contracts that this review was not developed with, see benchmarks/unseen and benchmarks/other_meanings.py."""
    contract, person = load(text.replace(place, written)), Explorer(contract_items(load(text.replace(place, meant))))
    asked = review.deck(contract)
    said = [(q, person.reply(q)) for q in asked.questions]
    record = review.Record((review.make_session("Ming", asked.contract_sha256, said),))
    assert "REVIEW_DISAGREES" in {f.rule for f in review.check(contract, record).findings}
    agrees = [(q, Explorer(contract_items(contract)).reply(q)) for q in asked.questions]
    assert review.check(contract, review.Record((review.make_session("Ming", asked.contract_sha256, agrees),))).findings == []


def test_near_misses_with_amounts():
    """In a small contract another question often happens to show the mistake. In a large one nothing else may do so."""
    def texts(text: str, place: str, written: str) -> list[str]:
        return [m.after for m in scenes.near_misses(contract_items(load(text.replace(place, written))))]

    assert "!fragile && stock[0] < count ==> result == stock[0]" in texts(PICK, "REST", "0")
    assert "!fragile && stock[0] < count ==> result == count" in texts(PICK, "REST", "0")
    assert "r.ok == (amount + debt <= income * 10)" in texts(LOAN, "TOTAL", "amount")
    limits = "r.ok == (count <= (if (guest) { %s } else { %s }))"
    seats = texts(SEATS, "FREE", "capacity - sold")
    for sign in "+-":
        assert limits % (f"capacity - sold {sign} 1", "capacity - sold - 10") in seats
        assert limits % ("capacity - sold", f"capacity - sold - 10 {sign} 1") in seats
        assert f"r.ok == (days <= 10 + (months {sign} 1) / 24)" in texts(LEAVE, "MONTHS", "months")


def test_at_the_edge_every_amount_counts():
    asked = review.deck(load(LOAN.replace("TOTAL", "debt + amount")))
    edge = [q.inputs for q in asked.questions if isinstance(q, Case) and q.inputs["debt"] + q.inputs["amount"] - q.inputs["income"] * 10 in (0, 1)]
    assert {i["debt"] + i["amount"] - i["income"] * 10 for i in edge if min(i["debt"], i["amount"], i["income"]) > 1} == {0, 1}


def test_amounts_are_not_mistaken_for_codes():
    text = """struct S { state: u32, tries: u32 }
        fn f(mut s: S, count: u32, kind: u32, top: u32) -> bool
        requires { s.state < 4; s.tries <= 5; count <= 6; 3 >= kind; top <= 4; kind != 9; }
        ensures { s.tries == old(s.tries) + count; result == (old(s.state) >= 2); kind < top; };"""
    codes = {name: sorted(values) for name, values in mutate._codes(contract_items(load(text)))[0].items()}
    assert codes == {"state": [0, 1, 2, 3, 4], "tries": [5], "count": [6], "kind": [3, 9], "top": [4]}


def test_a_changed_helper_is_never_mixed_up_with_the_original():
    """Clauses are translated once and shared between near misses. That must not hide a change in a spec fn that a clause
    only reaches through another one."""
    program = load("""spec fn fee(x: int) -> int { x / 10 + 3 }
        spec fn total(x: int) -> int { x + fee(x) }
        fn pay(x: i64, mut paid: i64) -> bool
            requires { x >= 0; total(x) <= 900; }
            ensures { result == (total(x) <= 500); paid == old(paid) + fee(x); };""")
    items = contract_items(program)
    explorer = Explorer(items)
    model, changed = explorer.models["pay"], 0
    for mutant in scenes.near_misses(items):
        twin = explorer._twin(model, mutant.items)
        checker = SimpleNamespace(spec_fns={it.name: it for it in mutant.items if isinstance(it, SpecFnDecl)})
        alone = ContractModel(twin.fn, checker, explorer.reg)
        alone.inputs = model.inputs
        for shared, own in ((twin.requires, z3.And(*[alone.clause(r, model.inputs, model.inputs) for r in twin.fn.requires])),
                            (twin.ensures(model.after), alone.ensures(model.after))):
            assert shared.eq(own), mutant
        changed += mutant.owner in ("fee", "total") and not (twin.requires.eq(model.requires) and twin.ensures(model.after).eq(model.ensures(model.after)))
    assert changed >= 10


def test_functions_with_one_input_are_not_asked_about():
    one = Explorer(contract_items(load("fn f(x: i64) -> i64 ensures { result == x; };")))
    two = Explorer(contract_items(load("fn f(x: i64, y: i64) -> i64 ensures { result == x; };")))
    asked = scenes.Matters("f", [("x",)])
    assert one.unasked("f", [], scenes.Matters) == [] and two.unasked("f", [asked], scenes.Matters) == [("y",)]
    assert one.unasked("f", [], scenes.Compared) == [] and two.unasked("f", [asked], scenes.Compared) == [("x",), ("y",)]

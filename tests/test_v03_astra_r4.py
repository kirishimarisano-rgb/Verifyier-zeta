"""Round 4 semantic regressions. All review data here is synthetic."""
import hashlib
import subprocess
import sys
from types import SimpleNamespace

import pytest
import z3

from test_v03_translation import generate, problems
from v03_shared import load
from zeta import auditor, chain, review, smt2
from zeta.boundary import boundary_guard
from zeta.contract_diff import compare_contracts
from zeta.cross_check import cross_check
from zeta.instances import instances
from zeta.interp import Undecided
from zeta.keys import Signers, person
from zeta.mutate import Mutant, contract_items
from zeta.plugins import Budget
from zeta.proved_rust import proved_rust
from zeta.registry import ReviewError
from zeta.repair import Repair, rewrite
from zeta.review_page import render
from zeta.scenes import Answer, Case, Changes, Decides, Explorer, Matters, Span, facts_of
from zeta.suggest import LoopHints, SuggestionError, Suggestions, insert
from zeta.translation_check import prepare
from zeta.verifier import verify_program


def compile_run(tmp_path, code):
    source, exe = tmp_path / "main.rs", tmp_path / "run.exe"
    source.write_text(code, encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", "-O", "-C", "debug-assertions=on",
                    "-C", "overflow-checks=on", source, "-o", exe], check=True, timeout=60)
    subprocess.run([exe], check=True, timeout=10)


@pytest.mark.parametrize("condition,finite", [
    ("exists |k: int| x <= k && k <= x + 1 && k == x + 1", True),
    ("(forall |k: int| k <= 9223372036854775807) ==> x < 10", False),
    ("(forall |k: int| x <= k && k <= x + 1 ==> k <= 9223372036854775807) ==> x < 10", True),
])
def test_mathematical_binder(tmp_path, condition, finite):
    p = load(f"fn inc(x: int) -> int requires {{ x >= 0; {condition}; }} {{ return x + 1; }}")
    assert verify_program(p).passed
    namespace = {}
    exec(generate(p, "python"), namespace)
    assert namespace["inc"](2**63 - 1) == 2**63
    ctx = SimpleNamespace(program=p, budget=Budget(30000), data={"target": "rust", "proved": True, "locked_functions": ["inc"]})
    fast, guard = proved_rust(ctx), boundary_guard(ctx)
    assert not fast.findings and ".checked_add(" in fast.code and ".unchecked_add(" not in fast.code
    if finite:
        assert not guard.findings
        call = "checked_inc(i64::MAX).unwrap()"
    else:
        assert [f.rule for f in guard.findings] == ["GUARD_NOT_EXECUTABLE"]
        call = "unsafe { proved_inc(i64::MAX) }"
    compile_run(tmp_path, generate(p, "rust") + fast.code + (guard.code or "") +
                "fn main() { let e = std::panic::catch_unwind(|| " + call + """).unwrap_err();
                assert!(e.downcast_ref::<String>().unwrap().contains("Zeta int overflow")); }""")


def test_concrete_span_coverage_keeps_the_result_code():
    p = load("fn f(x: int) -> u32 ensures { result == (if x < 10 { 1 } else { 2 }); };")
    edges = Explorer(contract_items(p)).edges
    question, answer = next((q, a) for q, a in edges.missing("f", []) if isinstance(q, Span) and q.inputs)
    other = Span("f", question.inputs, question.path, aim=3 - question.aim)
    missing = [q for q, _ in edges.missing("f", facts_of(other, answer))]
    assert question in missing
    # A refusal at the very same corner cannot confirm the requested outcome.
    refused = facts_of(question, Answer(False))
    assert question in [q for q, _ in edges.missing("f", refused)]
    fact = facts_of(Case("f", {"x": 5}), Answer(True, outcome={"result": 1}))
    assert list(edges._confirmed("f", fact, 1)) == [{"x": 5}]
    assert not list(edges._confirmed("f", fact, 2))


def test_grounding_cannot_strengthen_a_negated_quantifier():
    k = z3.Int("k")
    claim = z3.Not(z3.ForAll([k], k == 0))
    solver = z3.Solver()
    solver.add(claim, *instances([claim]))
    assert solver.check() == z3.sat


def test_unknown_at_a_span_corner(monkeypatch):
    ex = Explorer(contract_items(load("fn f(x: int) -> bool ensures { result == (x <= 2); };")))
    assert ex.edges.limits("f")
    monkeypatch.setattr(ex, "_never", lambda *args: None)
    with pytest.raises(Undecided):
        ex.edges.corners("f")


def test_no_limit_is_a_disagreement():
    p = load("""fn approve(amount: int, ok: bool) -> bool requires { amount >= 0; }
                ensures { result == (ok && amount <= 2000000000000000); };""")
    q = Span("approve", {"amount": 0, "ok": True}, ("amount",))
    session = review.make_session("Alice", review.contract_sha256(p), [(q, Answer(True, low=0))])
    assert "REVIEW_DISAGREES" in {f.rule for f in review.check(p, review.Record((session,))).findings}


def test_negation_count(tmp_path):
    p = load("fn neg(x: int) -> int requires { x >= 0; } { return -x; }")
    assert verify_program(p).passed
    namespace = {}
    exec(generate(p, "python"), namespace)
    assert namespace["neg"](7) == -7
    fast = proved_rust(SimpleNamespace(program=p, budget=Budget(30000), data={"target": "rust"}))
    assert fast.details["without_check"]["int operations"] == 1 and ".unchecked_sub(" in fast.code
    compile_run(tmp_path, generate(p, "rust") + fast.code + "fn main(){ assert_eq!(unsafe { proved_neg(7) }, -7); }")


def test_void_diff():
    source = "fn noop(x: int) requires { x >= 0; } ensures { false; };"
    diff = compare_contracts(load(source), load(source.replace("false", "true")))
    assert not diff.same and diff.situations[0].inputs["x"] >= 0
    assert diff.situations[0].objections[0][-1] == {} and diff.questions()


@pytest.mark.parametrize("kind", ["int", "i64"])
@pytest.mark.parametrize("op", ["<=", ">="])
def test_explicit_cap(kind, op):
    p = load(f"fn approve(amount: {kind}, ok: bool) -> bool ensures {{ result == (ok && amount {op} 2000000000000000); }};")
    ex = Explorer(contract_items(p))
    q = Span("approve", {"amount": 2000000000000000, "ok": True}, ("amount",))
    assert ex.settled(q, Answer(True)) == Answer(True)
    assert opinion(ex, q, Answer(True), "Alice").against


@pytest.mark.parametrize("hidden", ["\u034f", "\ufe00", "\ufe0f", "\u115f", "\u1160", "\u3164",
                                    "\u2800", "\U000e0100", "\x01", "\u180b", "\uffa0"])
def test_identity(hidden):
    assert person("Ali" + hidden + "ce") == person("Alice")
    assert person("\u5c0f\u660e") != person("\u5c0f\u7f8e") and person("Zo\u00eb") == person("Zoe\u0308")


def opinion(ex, q, a, name):
    given = review.Given(review.question_id(q), q, a, "")
    return review.opinion_of(ex, review.Standing(name, [], [given]))


PAIR = """struct Pair { x: int, y: int }
fn f(a: int, mut c: int) -> Pair requires { c >= 0; }
ensures { old(c) >= 0 ==> result.x == a; result.y == old(c) + 1; c == old(c) + 1; };"""


def test_valid_twins():
    p = load("""struct Pair { x: int, y: int }
    fn f(a: int, c: int) -> Pair requires { c >= 0; }
    ensures { c >= 0 ==> result.x == a; result.y == c + 1; };""")
    ex = Explorer(contract_items(p))
    assert ex.influence.agrees_about_answer("f", ("c",), True, ("result", "x")) is False
    q = Decides("f", [("c",)], ("result", "x"))
    sessions = tuple(review.make_session(n, review.contract_sha256(p), [(q, a)]) for n, a in
                     [("Alice", Answer(True, decides=frozenset({("c",)}))), ("Bob", Answer(True))])
    findings = review.check(p, review.Record(sessions), reviewers=2).findings
    assert {"REVIEW_DISAGREES", "REVIEWERS_DISAGREE"} <= {f.rule for f in findings}


@pytest.mark.parametrize("kind", [Decides, Matters, Changes])
def test_opposite_answers(kind):
    ex = Explorer(contract_items(load(PAIR)))
    q = kind("f", [("c",)])
    if kind is Decides:
        q.output = ("result", "x")
    yes = Answer(True, **{kind.__name__.lower(): frozenset({("c",)})})
    opinions = [opinion(ex, q, a, n) for n, a in [("Alice", yes), ("Bob", Answer(True))]]
    assert [f.rule for f in review._disagreements(ex, opinions)] == ["REVIEWERS_DISAGREE"]


@pytest.mark.parametrize("names", [["Alice", "Alice"], ["Alice", "\uff21lice"], ["Alice", "Mallory"],
                                   None, [None], [{"complete": True, "name": [], "sessions": []}],
                                   [{"complete": "yes", "name": "Alice", "sessions": ["a" * 64]}]])
def test_receipt(tmp_path, monkeypatch, names):
    path = tmp_path / "out"
    path.write_bytes(b"")
    signers = Signers(path, b"", "s", 2, {"alice": frozenset(), "bob": frozenset()}, {})
    reviewers = [dict(name=n, complete=True, sessions=[str(i)*64]) for i, n in enumerate(names)] if names and isinstance(names[0], str) else names
    details = dict(reviewers=reviewers, signers_sha256="s", contract_sha256="c")
    receipt = dict(status="VERIFIED", artifact_sha256=hashlib.sha256(b"").hexdigest(), contract_sha256="c",
                   plugins=[dict(name="human-review", status="PASS", details=details)])
    monkeypatch.setattr(chain, "_authentic", lambda *args: ([], receipt, "builder"))
    if names and isinstance(names[0], str):
        findings, _ = chain.verify_receipt(path, path, signers, {"artifact": path})
        assert "RECEIPT_NOT_REVIEWED" in {f.rule for f in findings}
    else:
        with pytest.raises(ReviewError):
            chain.verify_receipt(path, path, signers, {"artifact": path})


def test_rust_sample_widths(tmp_path):
    p = load("""struct Data { numbers: Array<int>, tag: u64 }
    fn pick(d: Data) -> u64 { return d.tag; }""")
    assert verify_program(p).passed
    wide, maximum = 2**63, 2**64 - 1
    cases = SimpleNamespace(cases=[SimpleNamespace(function="pick", inputs={"d": {"numbers": [x], "tag": maximum}})
                                   for x in (wide, wide - 1)])
    for target in ("python", "rust"):
        trial = prepare(p, target, {}, cases, Budget(30000))
        values = [e["d"]["numbers"] for e in trial.calls[0].cases if e["d"]["tag"] == maximum]
        assert [wide - 1] in values and ([wide] in values) == (target == "python")
        assert not problems(trial, generate(p, target), tmp_path)


def test_zero_proofs():
    p = load("fn noop(x: int) -> int { return x; }")
    assert verify_program(p).passed and smt2.queries(p) == []
    result = cross_check(SimpleNamespace(program=p, budget=Budget(30000)))
    assert not result.findings and result.details["confirmed"] == 0


def test_huge_integer():
    previous = sys.get_int_max_str_digits()
    try:
        sys.set_int_max_str_digits(4300)
        with pytest.raises(smt2.NotPrintable):
            smt2.script([z3.Int("x") == z3.IntVal("9" * 4500)])
    finally:
        sys.set_int_max_str_digits(previous)


LOOP = "fn f(n: int) { let mut i: int = 0;\n while if i < n { true } else { false } { i = i + 1; } }"


def test_loop_condition():
    text = insert(LOOP, Suggestions(load(LOOP), [LoopHints("f", 2, ["i >= 0"], "n - i")]))
    assert verify_program(load(text)).passed


@pytest.mark.parametrize("bad", ["i <", "missing == 1"])
def test_hint_error(bad):
    with pytest.raises(SuggestionError):
        insert(LOOP, Suggestions(load(LOOP), [LoopHints("f", 2, [bad], "n - i")]))


@pytest.mark.parametrize("clause", ["x >= 0", "x >=", "missing == 1"])
def test_repair_comment(clause):
    text = "fn f(x: int) -> int ensures { // ensures something\n result == x; };"
    wanted = load(text.replace("int ensures", "int requires { x >= 0; } ensures"))
    repair = Repair((Mutant("", "edit", "", "f", "requires", -1, 1, "", clause, tuple(wanted.items)),))
    if clause == "x >= 0":
        assert "// ensures something" in rewrite(text, repair)
    else:
        with pytest.raises(ReviewError):
            rewrite(text, repair)


def test_template():
    title = "@@DATA@@ @@SCRIPT@@"
    page = render(load("fn f();"), review.Deck([], "", [], 0, 0, 0, 0, []), title=title)
    assert f"<title>{title}</title>" in page and 'id="data">{' in page


def test_benchmark_without_named_pipes(monkeypatch):
    from benchmarks import contract_errors

    def denied(*args, **kwargs):
        raise PermissionError("named pipes unavailable")

    monkeypatch.setattr(contract_errors.multiprocessing, "Pipe", denied)
    original = contract_items(contract_errors.read("bank_transfer", ".zeta.spec"))
    job = ("bank_transfer", "near", "unchanged", original, frozenset())
    assert contract_errors.isolated(job, 30)["relation"] == "same"
    late = contract_errors.isolated(job, 0)
    assert late["relation"] == "unknown" and late["failed"] == "timeout"


def test_timeout(monkeypatch):
    calls = []
    monkeypatch.setattr(z3.Solver, "set", lambda self, *args, **kwargs: calls.append((args, kwargs)))
    solver = auditor._Solver()
    solver.set("timeout", 37)
    positional = calls.copy()
    calls.clear()
    solver.set(timeout=37)
    assert calls == positional == [(("timeout", 37), {})]

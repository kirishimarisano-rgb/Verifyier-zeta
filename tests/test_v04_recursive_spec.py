"""Spec fns that call themselves: a contract can say "the sum of these", and no definition can make it mean nonsense."""

from __future__ import annotations

import re
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from zeta.anticheat import build_lock_data, check_forbidden
from zeta.cli import main
from zeta.cross_check import cross_check
from zeta.interp import Interpreter, Undecided, Undefined
from zeta.mutate import contract_items
from zeta.parser import ParseError, parse_source
from zeta.plugins import Budget, PluginContext
from zeta.review import deck
from zeta.scenes import Explorer
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import verify_program
from zeta.wp import wp_cross_check

ROOT = Path(__file__).resolve().parent.parent
SUM = """
spec fn sum_of(a: Array<u32>, n: int) -> int
    requires { 0 <= n; n <= len(a); }
    decreases { n }
{ if n == 0 { 0 } else { sum_of(a, n - 1) + a[n - 1] } }
"""
TOTAL = SUM + """
fn total(a: Array<u32>, n: i64) -> i64
    requires { n == len(a); n <= 65536; }
    ensures { result == sum_of(a, n); }
{
    let mut i: i64 = 0;
    let mut acc: i64 = 0;
    while i < n
        invariant { 0 <= i && i <= n; 0 <= acc && acc <= i * 4294967295; acc == sum_of(a, i); }
        decreases { n - i }
    { acc = acc + (a[i] as i64); i = i + 1; }
    return acc;
}
"""
FIB = "spec fn fib(n: int) -> int decreases { n } { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }"


def proved(source: str) -> tuple[bool, bool]:
    """What the two frontends say."""
    program = parse_source(source)
    second = wp_cross_check(PluginContext("verify", parse_source(source), Budget(15_000)))
    return verify_program(program).passed, not any(f.severity == "ERROR" for f in second.findings)


@pytest.mark.parametrize("source", [
    TOTAL,
    TOTAL.replace("acc + (a[i] as i64)", "(a[i] as i64) + acc"),
    FIB + "fn five() -> i64 ensures { result == fib(5); } { return 5; }",
    SUM + "fn same(a: Array<u32>, b: Array<u32>) -> bool requires { a == b; } ensures { result == (sum_of(a, len(a)) == sum_of(b, len(b))); } { return true; }",
    SUM + "fn keep(mut a: Array<u32>) ensures { sum_of(a, len(a)) == sum_of(old(a), len(old(a))); } { }",
    """enum Move { Up, Down }
       spec fn height(m: Array<Move>, n: int) -> int requires { n <= len(m); } decreases { n }
       { if n <= 0 { 0 } else { height(m, n - 1) + match m[n - 1] { Move::Up => 1, Move::Down => -1 } } }
       fn step(m: Array<Move>, n: i64, h: i64) -> i64
         requires { 0 <= n; n < len(m); h == height(m, n); 0 <= h; h <= 100; m[n] == Move::Down; }
         ensures { result == height(m, n + 1); }
       { return h - 1; }""",
    """spec fn above(a: Array<i32>, limit: i32, n: int) -> bool requires { n <= len(a); } decreases { n }
       { n > 0 && (a[n - 1] > limit || above(a, limit, n - 1)) }
       fn none(a: Array<i32>, limit: i32) -> bool ensures { result == above(a, limit, 0); } { return false; }""",
    """spec fn owed(m: Map<u32, i64>, n: int) -> int requires { 0 <= n; n <= 100; } decreases { n }
       { if n == 0 { 0 } else { owed(m, n - 1) + get_or(m, n, 0) } }
       fn first(m: Map<u32, i64>) -> i64 requires { has_key(m, 1); m[1] == 7; } ensures { result == owed(m, 1); } { return 7; }""",
])
def test_both_frontends_prove_it(source: str) -> None:
    assert proved(source) == (True, True)
    assert [f.message for f in cross_check(SimpleNamespace(program=parse_source(source), budget=Budget(30_000))).findings if f.severity == "ERROR"] == []


@pytest.mark.parametrize("source", [
    TOTAL.replace("acc = acc + (a[i] as i64);", "if i > 0 { acc = acc + (a[i] as i64); }"),
    TOTAL.replace("result == sum_of(a, n);", "result == sum_of(a, n) + 1;"),
    FIB + "fn five() -> i64 ensures { result == fib(5); } { return 8; }",
])
def test_neither_frontend_proves_it(source: str) -> None:
    assert not verify_program(parse_source(source)).passed
    found = wp_cross_check(PluginContext("verify", parse_source(source), Budget(4_000))).findings
    assert any(f.severity == "ERROR" for f in found)


ENDLESS = [
    "spec fn f(n: int) -> int decreases { n } { f(n) + 1 }",
    "spec fn f(n: int) -> int decreases { n } { f(n + 1) + 1 }",
    "spec fn f(n: int) -> int decreases { n } { if n == 0 { 0 } else { f(n - 1) + 1 } }",  # -1, -2, ...
    "spec fn f(n: int) -> int decreases { 0 - n } { if n == 0 { 0 } else { f(n - 1) + 1 } }",
    "spec fn f(n: int) -> bool decreases { 5 } { !f(n) }",
    "spec fn f(n: int) -> int requires { 0 <= n; } decreases { n } { if n > 5 { f(n - 7) } else { 0 } }",  # inside requires only by luck
]


@pytest.mark.parametrize("source", ENDLESS)
def test_a_definition_without_an_end_is_refused_and_proves_nothing(source: str) -> None:
    """`f(n) == f(n) + 1` would prove everything. Both frontends refuse it, and it does not even help them elsewhere."""
    assert proved(source) == (False, False)
    both = "f(n); !f(n);" if "bool" in source else "f(n) == 12345; f(n) == 54321;"
    nonsense = source + f" fn wrong(n: i64) -> i64 requires {{ 0 <= n; n < 9; }} ensures {{ {both} }} {{ return 0; }}"
    report = verify_program(parse_source(nonsense))
    assert {r.name: r.passed for r in report.functions} == {"f": False, "wrong": False}
    second = wp_cross_check(PluginContext("verify", parse_source(nonsense), Budget(4_000)))
    assert {f.function for f in second.findings if f.severity == "ERROR"} == {"f", "wrong"}


@pytest.mark.parametrize("source, passed", [
    # Who calls it proves that the number fits its type, because the proof of the body relies on it.
    ("spec fn f(n: u32) -> int decreases { n } { if n == 0 { 0 } else { f(n - 1) } } fn g(x: i64) -> i64 ensures { f(x) == f(x); } { return 0; }", False),
    ("spec fn f(n: u32) -> int decreases { n } { if n == 0 { 0 } else { f(n - 1) } } fn g(x: u32) -> i64 ensures { f(x) == f(x); } { return 0; }", True),
    ("spec fn f(n: u32) -> int decreases { n } { if n == 0 { 0 } else { f(n - 1) } } fn g() -> i64 ensures { f(0) == 0; } { return 0; }", True),
    # Nobody proves it for what is inside an array, so the proof of the body must not rely on it: [-1] can stand for an Array<u32>.
    ("spec fn f(a: Array<u32>, n: int) -> int requires { 0 <= n; n < len(a); } decreases { n } { if n == 0 { 1 / (a[0] + 1) } else { f(a, n - 1) } }", False),
    ("spec fn f(a: Array<u32>, n: int) -> int requires { 0 <= n; n < len(a); a[0] >= 0; } decreases { n } { if n == 0 { 1 / (a[0] + 1) } else { f(a, n - 1) } }", True),
    # The requires clause is checked where it is called, in the body too.
    (SUM + "fn g(a: Array<u32>) -> i64 ensures { sum_of(a, 1) == sum_of(a, 1); } { return 0; }", False),
    ("spec fn f(a: Array<u32>, n: int) -> int requires { n < len(a); } decreases { n } { if n <= 0 { 0 } else { f(a, n - 1) + a[n + 1] } }", False),
])
def test_where_it_may_be_called(source: str, passed: bool) -> None:
    assert proved(source) == (passed, passed)


@pytest.mark.parametrize("source, reason", [
    ("spec fn f(n: int) -> int { if n <= 0 { 0 } else { f(n - 1) } }", "has no `decreases`"),
    ("spec fn f() -> int decreases { 1 } { f() }", "has no parameters"),
    ("spec fn f(n: int) -> int ensures { result >= 0; } decreases { n } { if n <= 0 { 0 } else { f(n - 1) } }", "cannot have `ensures`"),
    ("spec fn f(n: int) -> int requires { f(n - 1) == 0; } decreases { n } { if n <= 0 { 0 } else { f(n - 1) } }", "only the body"),
    ("spec fn f(n: int) -> int decreases { f(n) } { if n <= 0 { 0 } else { f(n - 1) } }", "only the body"),
    ("spec fn f(n: int) -> Array<int> decreases { n } { if n <= 0 { [0] } else { f(n - 1) } }", "must return a number"),
    ("spec fn f(a: Array<int>, n: int) -> int decreases { n } { if n <= 0 { 0 } else { f([1], n - 1) } }", "must hand on 'a'"),
    ("struct S { a: Array<int> } spec fn f(s: S, n: int) -> int decreases { n } { if n <= 0 { 0 } else { f(S { a: s.a }, n - 1) } }", "must hand on 's'"),
    ("spec fn f(n: int) -> int decreases { n > 0 } { if n <= 0 { 0 } else { f(n - 1) } }", "must be an integer type"),
    ("spec fn f(n: int) -> int decreases { n } { g(n - 1) } spec fn g(n: int) -> int decreases { n } { f(n - 1) }", "cycle"),
])
def test_what_is_not_allowed(source: str, reason: str) -> None:
    with pytest.raises(TypeCheckError, match=re.escape(reason)):
        typecheck_program(parse_source(source))


def test_one_measure() -> None:
    for clauses in ("decreases { n } decreases { n }", "decreases { n; n }", "decreases { }"):
        with pytest.raises(ParseError):
            parse_source(f"spec fn f(n: int) -> int {clauses} {{ 0 }}")


def test_the_lock_covers_the_measure() -> None:
    def locked(source: str) -> str:
        return build_lock_data(parse_source(source), "f.zeta.spec")["contract_sha256"]

    assert locked(FIB) != locked(FIB.replace("decreases { n }", "decreases { n + 1 }"))


def test_nothing_is_hidden_in_the_measure() -> None:
    assert check_forbidden(parse_source("spec fn f(n: int) -> int decreases { assume(n) } { 0 }"))


def test_values() -> None:
    program = parse_source(SUM + FIB + "fn f(a: Array<u32>, n: i64) -> i64 ensures { result == sum_of(a, n) + fib(n); };")
    typecheck_program(program)
    interp, [clause] = Interpreter(program.items), program.items[-1].ensures
    say = lambda a, n, result: interp.value(clause, {"a": a, "n": n, "result": result})  # noqa: E731
    assert say([4, 5, 6], 3, 17) is True and say([4, 5, 6], 3, 16) is False
    with pytest.raises(Undefined):
        say([4, 5, 6], 4, 0)
    with pytest.raises(Undecided, match="calls inside each other"):
        say([1] * 2000, 2000, 0)
    assert not interp._open["sum_of"]  # nothing is left behind, so whoever goes on after an error is not misled


@pytest.mark.parametrize("source", ENDLESS[:5])
def test_the_interpreter_does_not_run_forever(source: str) -> None:
    program = parse_source(source + " fn g(n: i64) -> i64 ensures { f(n) == f(n); };")
    typecheck_program(program)
    with pytest.raises(Undefined, match="its measure goes from"):
        Interpreter(program.items).value(program.items[-1].ensures[0], {"n": -3, "result": 0})


GUARDED = SUM + """
spec fn last_up(m: Array<Move>, n: int) -> Move
    requires { 1 <= n; n <= len(m); }
    decreases { n }
{ if m[n - 1] == Move::Up || n == 1 { m[n - 1] } else { last_up(m, n - 1) } }
enum Move { Up, Down }

fn share(a: Array<u32>, n: i64, whole: i64) -> i64
    requires { n == len(a); 0 < whole; sum_of(a, n) == whole; }
    ensures { result == whole; result == sum_of(a, n); }
@@{ return whole; }@@
fn went_up(m: Array<Move>, n: i64) -> bool
    requires { n == len(m); 1 <= n; last_up(m, n) == Move::Up; }
    ensures { result == (last_up(m, n) == Move::Up); }
@@{ return true; }@@
"""


def build(tmp_path: Path, target: str, out: str, *plugins: str) -> str:
    (tmp_path / "g.zeta").write_text(GUARDED.replace("@@", ""), encoding="utf-8")
    (tmp_path / "g.zeta.spec").write_text(re.sub("@@.*?@@", ";", GUARDED), encoding="utf-8")
    assert main(["lock", str(tmp_path / "g.zeta.spec")]) == 0
    assert main(["build", "--spec", str(tmp_path / "g.zeta.spec"), "--lock", str(tmp_path / "g.zeta.lock.json"), "--impl", str(tmp_path / "g.zeta"),
                 "--target", target, "--out", str(tmp_path / out), *(x for p in ("boundary-guard", "translation-check", *plugins) for x in ("--plugin", p))]) == 0
    return (tmp_path / out).read_text(encoding="utf-8")


def test_python_guard(tmp_path: Path) -> None:
    made: dict = {}
    exec(build(tmp_path, "python", "g.py"), made)
    up, down = made["Move"].Up, made["Move"].Down
    assert made["checked_share"]([1, 2, 3], 3, 6) == 6 and made["checked_went_up"]([up, down, down], 3) is True
    assert made["checked_share"]([1] * 200, 200, 200) == 200
    for call, args in ((made["checked_share"], ([1, 2, 3], 3, 7)), (made["checked_went_up"], ([down, down], 2)), (made["checked_share"], ([1] * 5000, 5000, 5000))):
        with pytest.raises(ValueError, match="Precondition violated"):
            call(*args)


def test_rust_guard(tmp_path: Path) -> None:
    """Without optimization, in a thread with the usual 2 MiB of stack: too deep is an error and not a crash."""
    code = build(tmp_path, "rust", "g.rs", "proved-rust") + """
fn main() {
    std::thread::spawn(|| {
        assert_eq!(checked_share(vec![1, 2, 3], 3, 6), Ok(6));
        assert_eq!(checked_share(vec![1; 200], 200, 200), Ok(200));
        assert!(checked_share(vec![1, 2, 3], 3, 7).is_err());
        assert!(checked_share(vec![1; 5000], 5000, 5000).is_err());
        assert_eq!(checked_went_up(vec![Move::Up, Move::Down], 2), Ok(true));
        assert!(checked_went_up(vec![Move::Down, Move::Down], 2).is_err());
    }).join().unwrap();
    println!("DONE");
}
"""
    (tmp_path / "main.rs").write_text(code, encoding="utf-8")
    subprocess.run(["rustc", "--edition", "2021", "-A", "warnings", "-o", str(tmp_path / "main"), str(tmp_path / "main.rs")], check=True, capture_output=True, timeout=120)
    assert subprocess.run([str(tmp_path / "main")], capture_output=True, text=True, timeout=60).stdout.strip() == "DONE"


REVIEWED = SUM + """
fn total(a: Array<u32>, n: i64) -> i64
    requires { n == len(a); n <= 50; }
    ensures { result == sum_of(a, n); };
"""


def test_a_review_of_a_sum_is_complete() -> None:
    found = deck(parse_source(REVIEWED))
    assert found.questions and not found.undecided


def test_induction_recognizes_the_same_sum() -> None:
    """`a[n - 1] + sum` is `sum + a[n - 1]`, which Z3 alone does not find out. The sum without its first number is another one."""
    program = parse_source(REVIEWED)
    typecheck_program(program)
    explorer = Explorer(contract_items(program))

    def same(body: str) -> bool:
        other = parse_source(re.sub(r"\{ if n == 0.*\n", lambda _: body + "\n", REVIEWED))
        typecheck_program(other)
        ours, theirs = (next(it for it in p if getattr(it, "name", "") == "sum_of") for p in (explorer.items, contract_items(other)))
        theirs.requires, theirs.decreases = ours.requires, ours.decreases
        explorer._recognize({"sum_of": theirs})
        return explorer.reg.recursion(theirs, {"sum_of": theirs}) is explorer.reg.recursion(ours, {"sum_of": ours})

    assert same("{ if 0 < n { a[n - 1] + sum_of(a, n - 1) } else { 0 } }")
    assert same("{ if n == 0 { n } else { sum_of(a, n - 1) + a[n - 1] } }")
    assert not same("{ if n == 1 { 0 } else { if n == 0 { 0 } else { sum_of(a, n - 1) + a[n - 1] } } }")
    assert not same("{ if n == 0 { 0 } else { sum_of(a, n) + a[n - 1] } }")  # no end
    assert not same("{ sum_of(a, n) }")  # the same body for every function that is the same, but not a definition


def test_the_example_says_what_it_always_said() -> None:
    """protocol_frame had four clauses about the checksum and now has one. The same program is still proved with all five."""
    source = (ROOT / "examples/protocol_frame.zeta").read_text(encoding="utf-8")
    clause = "        result == sum_of(buf, 4, payload_len);\n"
    assert source.count(clause) == 1
    before = """        0 <= result;
        result <= payload_len * 255;
        payload_len == 0 ==> result == 0;
        payload_len > 0 ==> result >= (buf[4] as int);
"""
    invariant = "        invariant { acc == sum_of(buf, 4, i); }\n"
    assert source.count(invariant) == 1
    both = source.replace(clause, before + clause).replace(invariant, invariant + "        invariant { i == 0 ==> acc == 0; }\n        invariant { i > 0 ==> acc >= (buf[4] as int); }\n")
    assert proved(both) == (True, True)

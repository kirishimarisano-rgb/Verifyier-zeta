"""Both frontends say the same about every program: the forward verifier with Z3, and the backward one with cvc5.

Each case here was wrong in one of them, or in both, before v0.4 was audited.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from zeta.cross_check import cross_check
from zeta.parser import parse_source
from zeta.plugins import Budget
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import verify_program
from zeta.wp import wp_cross_check

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ("bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement",
            "protocol_frame", "verified_ledger", "recursive_math")

SAME_CONTENT = """requires {
    forall |k: int| has_key(a, k) == has_key(b, k);
    forall |k: int| has_key(a, k) ==> a[k] == b[k]; %s }"""


def forward(source: str) -> set[str]:
    report = verify_program(parse_source(source), timeout_ms=3_000)
    rules = {f.rule for fn in report.functions for f in fn.failures} | {str(e.get("rule", e)) for e in report.errors}
    assert report.passed == (not rules)
    return rules


def backward(source: str) -> set[str]:
    out = wp_cross_check(SimpleNamespace(program=parse_source(source), budget=Budget(20_000)))
    return {f.rule for f in out.findings if f.severity == "ERROR"}


# ---------------------------------------------------------------------------
# Programs that are wrong
# ---------------------------------------------------------------------------

WRONG = {
    "the index is read after the value was worked out": ("array_bounds", """
        fn bump(mut i: int) -> i64 ensures { i == old(i) + 1; } { i = i + 1; return 0; }
        fn f(mut a: Array<i64>) -> int requires { len(a) == 3; } ensures { true; } { let mut i: int = 2; a[i] = bump(i); return i; }"""),
    "the value shrinks the array that it is written to": ("array_bounds", """
        fn shrink(mut a: Array<i64>) -> i64 requires { len(a) >= 1; } ensures { len(a) == 1; } { a = [1]; return 0; }
        fn f(mut a: Array<i64>) -> int requires { len(a) == 3; } ensures { true; } { a[2] = shrink(a); return 0; }"""),
    "nothing satisfies the requires clauses": ("contradictory_precondition",
        "fn f(n: int) -> int requires { n > 0; n < 0; } ensures { result == n; } { return n; }"),
    "nothing of this type satisfies the requires clauses": ("contradictory_precondition",
        "fn f(a: Array<u64>) -> int requires { len(a) == 1; (a[0] as int) < 0; } ensures { result == 7; } { return 0; }"),
    "the measure of a recursive call divides by zero": ("spec_domain", """
        fn f(n: int, d: int) -> int requires { n >= 0; d != 0; } ensures { true; } decreases { n + n / d * 0 }
        { if (n == 0) { return 0; } return f(n - 1, 0); }"""),
    "the measure reads an array that may be empty": ("spec_domain", """
        fn g(a: Array<int>, n: int) -> int requires { n >= 0; } ensures { true; } decreases { n + a[0] * 0 }
        { if (n == 0) { return 0; } return g(a, n - 1); }"""),
    "two maps with the same content are never different": ("contradictory_precondition",
        "fn f(a: Map<int, int>, b: Map<int, int>) -> int " + SAME_CONTENT % "a != b;" + " ensures { false; } { return 0; }"),
    "two arrays with the same content are never different": ("contradictory_precondition", """
        fn f(a: Array<int>, b: Array<int>) -> bool requires { len(a) == 1; len(b) == 1; a[0] == b[0]; a != b; }
        ensures { false; } { return true; }"""),
    "a key that is not in the map": ("map_key_present",
        "fn f(m: Map<int, int>, k: int) -> int ensures { true; } { return m[k]; }"),
    "writing one key does not change another": ("postcondition", """
        fn f(mut m: Map<int, int>, k: int, j: int) -> bool requires { has_key(m, k); has_key(m, j); }
        ensures { m[j] == old(m)[j]; } { m[k] = 0; return true; }"""),
}


@pytest.mark.parametrize("name", WRONG)
def test_both_frontends_refuse(name: str) -> None:
    rule, source = WRONG[name]
    found = forward(source)
    assert any(r in (rule, rule + "_unknown") for r in found), found
    found = backward(source)
    assert ("WP_VACUOUS" if rule == "contradictory_precondition" else "WP_FRONTENDS_DISAGREE") in found, found


# ---------------------------------------------------------------------------
# Programs that are right
# ---------------------------------------------------------------------------

RIGHT = {
    "what the condition of a loop says is known after it": """
        fn keep_going(i: int, n: int) -> bool ensures { result == (i < n); } { return i < n; }
        fn f(n: int) -> int requires { n >= 0; } ensures { result == n; }
        { let mut i: int = 0; while keep_going(i, n) invariant { 0 <= i; i <= n; } decreases { n - i } { i = i + 1; } return i; }""",
    "maps with the same content are equal":
        "fn f(a: Map<int, int>, b: Map<int, int>) -> bool " + SAME_CONTENT % "" + " ensures { a == b; } { return true; }",
    "writing the old value back changes nothing":
        "fn f(mut m: Map<u64, i64>, k: u64) -> bool requires { has_key(m, k); } ensures { m == old(m); } { m[k] = m[k]; return true; }",
    "arrays with the same content are equal": """
        fn f(a: Array<int>, b: Array<int>) -> bool requires { len(a) == len(b); forall |i: int| 0 <= i && i < len(a) ==> a[i] == b[i]; }
        ensures { a == b; } { return true; }""",
    "== in a program sees the content and nothing else": """
        fn f(a: Array<int>, b: Array<int>) -> int requires { len(a) == 1; len(b) == 1; a[0] == b[0]; } ensures { result == 1; }
        { if (a == b) { return 1; } return 0; }""",
    "a loop that changes another variable of the same name": """
        fn f(n: int) -> int requires { n >= 0; } ensures { result == n; }
        { let x: int = n; let mut i: int = 0;
          while i < n invariant { 0 <= i; i <= n; } decreases { n - i } { let mut x: bool = true; x = false; i = i + 1; }
          return x; }""",
    "elements of arrays in maps stay in their range": """
        fn f(m: Map<u32, Array<u32>>, k: u32) -> int requires { has_key(m, k); len(m[k]) == 1; } ensures { 0 <= result; result <= 4294967295; }
        { return m[k][0] as int; }""",
    "a map from a value with a default": """
        struct Seat { taken: bool, row: int }
        fn f(m: Map<int, Seat>, k: int) -> int requires { !has_key(m, k); } ensures { result == 7; }
        { return get_or(m, k, Seat { taken: false, row: 7 }).row; }""",
}


@pytest.mark.parametrize("name", RIGHT)
def test_both_frontends_accept(name: str) -> None:
    assert forward(RIGHT[name]) == set()
    assert backward(RIGHT[name]) == set()


# ---------------------------------------------------------------------------
# Two frontends are only worth something if they have nothing in common
# ---------------------------------------------------------------------------


def test_the_second_frontend_works_without_z3_and_without_the_first() -> None:
    code = f"""
import sys
sys.modules["z3"] = None  # whoever imports it from here on fails
from zeta.parser import parse_source
from zeta.wp import wp_queries
for name in {EXAMPLES!r}:
    queries = wp_queries(parse_source(open(name + ".zeta", encoding="utf-8").read()))
    assert queries and all(q.scripts for q in queries)
foreign = {{"zeta.verifier", "zeta.smt2", "zeta.contract_checks", "zeta.interp"}} & set(sys.modules)
assert not foreign, foreign
print("INDEPENDENT")
"""
    done = subprocess.run([sys.executable, "-c", code], cwd=ROOT / "examples", capture_output=True, text=True, timeout=60)
    assert done.stdout.strip() == "INDEPENDENT", done.stderr


@pytest.mark.parametrize("key", ["Array<int>", "Point", "Map<int, int>"])
def test_only_plain_values_can_be_keys(key: str) -> None:
    """The generated code has to compare keys the way the proof does, in Python and in Rust."""
    source = f"struct Point {{ x: int }} fn f(m: Map<{key}, int>) -> int ensures {{ true; }} {{ return 0; }}"
    with pytest.raises(TypeCheckError, match="Map key type"):
        typecheck_program(parse_source(source))


@pytest.mark.parametrize("key", ["int", "u32", "bool", "Kind"])
def test_plain_values_can_be_keys(key: str) -> None:
    typecheck_program(parse_source(f"enum Kind {{ A, B }} fn f(m: Map<{key}, int>) -> int ensures {{ true; }} {{ return 0; }}"))


def test_cvc5_reads_arrays_of_things_that_hold_arrays() -> None:
    """The array behind `[x]` starts out with the same value everywhere. cvc5 wants that value written out, not a name for it."""
    source = """
        struct Item { tag: u32, notes: Array<u32> }
        fn pair(n: u32) -> Array<Item> ensures { len(result) == 2; result[0] == result[1]; }
        { let x: Item = Item { tag: n, notes: [n] }; return [x, x]; }"""
    assert [f for f in cross_check(SimpleNamespace(program=parse_source(source), budget=Budget(20_000))).findings if f.severity == "ERROR"] == []

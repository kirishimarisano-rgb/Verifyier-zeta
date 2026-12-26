"""Deliberate bug injection tests for Z3 verifier (overflow, OOB, div0, bad loops, calls)."""

from __future__ import annotations

from zeta.parser import parse_source
from zeta.verifier import verify_program


def _verify_src(src: str):
    prog = parse_source(src)
    return verify_program(prog)


def test_bug_i64_addition_overflow() -> None:
    src = """
    fn add_unsafe(a: i64, b: i64) -> i64
        requires { a >= 0; b >= 0; }
        ensures { result == a + b; }
    {
        return a + b;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = report.functions[0].failures
    overflow_fails = [f for f in fails if f.rule == "int_overflow"]
    assert overflow_fails, f"Expected int_overflow, got {fails}"
    ce = overflow_fails[0].counterexample
    assert "a" in ce and "b" in ce
    assert ce["a"] + ce["b"] > (2**63 - 1)


def test_bug_u32_subtraction_underflow() -> None:
    src = """
    fn sub_u32(a: u32, b: u32) -> u32
        ensures { result == a - b; }
    {
        return a - b;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "int_overflow"]
    assert fails
    ce = fails[0].counterexample
    assert ce["a"] < ce["b"]


def test_bug_i32_unary_negation_min_overflow() -> None:
    src = """
    fn neg_i32(x: i32) -> i32
        ensures { result == -x; }
    {
        return -x;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "int_overflow"]
    assert fails
    ce = fails[0].counterexample
    assert ce["x"] == -(2**31)


def test_bug_i32_multiplication_overflow() -> None:
    src = """
    fn mul_i32(a: i32, b: i32) -> i32
        requires { a >= 0; b >= 0; }
        ensures { result == a * b; }
    {
        return a * b;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "int_overflow"]
    assert fails
    ce = fails[0].counterexample
    assert ce["a"] * ce["b"] > (2**31 - 1)


def test_bug_u64_unary_negation_overflow() -> None:
    src = """
    fn neg_u64(x: u64) -> u64
        ensures { result == 0; }
    {
        return -x;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "int_overflow"]
    assert fails
    assert fails[0].counterexample["x"] > 0


def test_bug_division_and_modulo_by_zero() -> None:
    src = """
    fn divide_unsafe(a: i64, b: i64) -> i64
        requires { a >= 0; a <= 1000; }
        ensures { result >= 0; }
    {
        return a / b;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "div_by_zero"]
    assert fails
    assert fails[0].counterexample["b"] == 0

    src_mod = """
    fn mod_unsafe(a: i64, b: i64) -> i64
        requires { a >= 0; }
        ensures { result >= 0; }
    {
        return a % b;
    }
    """
    report_mod = _verify_src(src_mod)
    assert not report_mod.passed
    mod_fails = [f for f in report_mod.functions[0].failures if f.rule == "div_by_zero"]
    assert mod_fails
    assert mod_fails[0].counterexample["b"] == 0


def test_bug_signed_div_min_by_minus_one() -> None:
    src = """
    fn div_nonzero(a: i32, b: i32) -> i32
        requires { b != 0; }
        ensures { true; }
    {
        return a / b;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "int_overflow"]
    assert fails
    ce = fails[0].counterexample
    assert ce["a"] == -(2**31) and ce["b"] == -1


def test_bug_array_read_out_of_bounds() -> None:
    src = """
    fn read_oob(a: Array<i64>, idx: int) -> i64
        requires { idx >= 0; idx <= len(a); }
        ensures { true; }
    {
        return a[idx];
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "array_bounds"]
    assert fails
    ce = fails[0].counterexample
    assert ce["idx"] == ce["a"]["len"]


def test_bug_array_write_out_of_bounds() -> None:
    src = """
    fn write_oob(mut a: Array<i64>, idx: int, v: i64) -> Array<i64>
        requires { idx >= -1; idx < len(a); }
        ensures { len(result) == len(old(a)); }
    {
        a[idx] = v;
        return a;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "array_bounds"]
    assert fails
    assert fails[0].counterexample["idx"] == -1


def test_bug_loop_non_terminating_decreases() -> None:
    src = """
    fn bad_loop(n: int) -> int
        requires { n >= 0; }
        ensures { result == n; }
    {
        let mut i: int = 0;
        while i < n
            invariant { 0 <= i; i <= n; }
            decreases { n - i }
        {
            // Bug: forgot to increment i!
            i = i;
        }
        return i;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "loop_decreases_strict"]
    assert fails
    assert "i" in fails[0].counterexample and "n" in fails[0].counterexample


def test_bug_loop_missing_decreases_rejected() -> None:
    src = """
    fn no_decreases(n: int) -> int
        requires { n >= 0; }
        ensures { result >= 0; }
    {
        let mut i: int = 0;
        while i < n
            invariant { 0 <= i; }
        {
            i = i + 1;
        }
        return i;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    assert any(f.rule == "loop_decreases_missing" for f in report.functions[0].failures)


def test_bug_loop_invariant_not_preserved() -> None:
    src = """
    fn broken_inv(n: int) -> int
        requires { n >= 0; }
        ensures { result == 0; }
    {
        let mut i: int = 0;
        while i < n
            invariant { i == 0; }
            decreases { n - i }
        {
            i = i + 1;
        }
        return i;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "loop_invariant_preserve"]
    assert fails
    assert fails[0].counterexample["n"] >= 1


def test_bug_callee_precondition_violated() -> None:
    src = """
    fn positive_only(x: i64) -> i64
        requires { x > 0; }
        ensures { result == x; }
    {
        return x;
    }

    fn caller(y: i64) -> i64
        requires { y >= 0; }
        ensures { result == y; }
    {
        return positive_only(y);
    }
    """
    report = _verify_src(src)
    assert not report.passed
    caller_res = [f for f in report.functions if f.name == "caller"][0]
    fails = [f for f in caller_res.failures if f.rule == "call_precondition"]
    assert fails
    assert fails[0].counterexample["y"] == 0


def test_bug_postcondition_failure_with_counterexample() -> None:
    src = """
    fn abs_buggy(x: int) -> int
        ensures { result >= 0; }
    {
        if x > 0 {
            return x;
        } else {
            return x;
        }
    }
    """
    report = _verify_src(src)
    assert not report.passed
    fails = [f for f in report.functions[0].failures if f.rule == "postcondition"]
    assert fails
    assert fails[0].counterexample["x"] < 0


def test_soundness_blocks_unmeasured_recursion() -> None:
    src = """
    fn boom() -> int
        ensures { false; }
    {
        return boom();
    }
    """
    report = _verify_src(src)
    assert not report.passed
    assert any(e["rule"] == "UNSUPPORTED_RECURSION" for e in report.errors)


def test_soundness_blocks_bodyless_axiom_fn_injection() -> None:
    src = """
    fn fake_axiom() -> int
        ensures { false; };

    fn cheat(x: int) -> int
        ensures { false; }
    {
        return fake_axiom();
    }
    """
    report = _verify_src(src)
    assert not report.passed
    assert any(e["rule"] == "UNIMPLEMENTED_FUNCTION" for e in report.errors)


def test_soundness_blocks_param_shadowing() -> None:
    src = """
    fn spoof(x: int) -> int
        ensures { result == x; }
    {
        let x: int = 0;
        return 0;
    }
    """
    report = _verify_src(src)
    assert not report.passed
    assert any(e["rule"] == "TYPE_ERROR" for e in report.errors)


def test_block_scoping_inner_let_does_not_leak() -> None:
    src = """
    fn scoped(flag: bool) -> int
        ensures { result == 10; }
    {
        let v: int = 10;
        if flag {
            let v: int = 99;
            assert { v == 99; };
        }
        return v;
    }
    """
    report = _verify_src(src)
    assert report.passed, f"Unexpected failure: {report.to_dict()}"


def test_valid_mut_array_update_and_callee_contract() -> None:
    src = """
    fn inc_positive(x: i64) -> i64
        requires { x >= 0; x < 1000; }
        ensures { result == x + 1; }
    {
        return x + 1;
    }

    fn set_first_inc(mut a: Array<i64>, v: i64) -> Array<i64>
        requires { len(a) > 0; v >= 0; v < 1000; }
        ensures { len(result) == len(old(a)); result[0] == v + 1; }
    {
        let nv: i64 = inc_positive(v);
        a[0] = nv;
        return a;
    }
    """
    report = _verify_src(src)
    assert report.passed, f"Unexpected failure: {report.to_dict()}"

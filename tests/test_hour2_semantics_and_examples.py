"""Hour 2 tests: nested if/while, struct updates, modular calls, forall/exists, RBAC & RingBuffer."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from zeta.cli import main as cli_main
from zeta.parser import parse_source
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import verify_program

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


def _run_cli(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, dict]:
    code = cli_main(argv)
    return code, json.loads(capsys.readouterr().out)


@pytest.mark.parametrize("example_name", ["rbac_state_machine", "ring_buffer"])
def test_hour2_examples_full_pipeline(example_name: str, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_path = EXAMPLES_DIR / f"{example_name}.zeta.spec"
    impl_path = EXAMPLES_DIR / f"{example_name}.zeta"
    lock_path = tmp_path / f"{example_name}.zeta.lock.json"

    # 1. audit
    code, data = _run_cli(["audit", str(spec_path), "--json"], capsys)
    assert code == 0, f"audit failed for {example_name}: {data}"
    assert data["status"] == "PASS"
    for fn in data["functions"]:
        assert fn["requires_satisfiable"] is True
        assert len(fn["valid_samples"]) == 2
        assert len(fn["invalid_samples"]) == 2
        assert fn["smuggled_candidates"] == []

    # 2. lock
    code, data = _run_cli(["lock", str(spec_path), "-o", str(lock_path), "--json"], capsys)
    assert code == 0, f"lock failed for {example_name}: {data}"
    lock_sha = data["contract_sha256"]

    # 3. monitor
    code, data = _run_cli(
        ["monitor", "--spec", str(spec_path), "--lock", str(lock_path), "--impl", str(impl_path), "--json"],
        capsys,
    )
    assert code == 0, f"monitor failed for {example_name}: {data}"
    assert data["spec_sha256"] == lock_sha
    assert data["impl_contract_sha256"] == lock_sha

    # 4. verify
    code, data = _run_cli(["verify", str(impl_path), "--json"], capsys)
    assert code == 0, f"verify failed for {example_name}: {data}"
    assert data["status"] == "PASS"
    assert all(fn["status"] == "PASS" for fn in data["functions"])


def test_nested_while_inside_if_and_while() -> None:
    src = """
    fn grid_count(rows: int, cols: int) -> int
        requires {
            rows >= 0;
            cols >= 0;
        }
        ensures {
            result == rows * cols;
        }
    {
        let mut total: int = 0;
        let mut r: int = 0;
        while r < rows
            invariant {
                0 <= r;
                r <= rows;
                total == r * cols;
            }
            decreases { rows - r }
        {
            if cols > 0 {
                let mut c: int = 0;
                while c < cols
                    invariant {
                        0 <= c;
                        c <= cols;
                        total == r * cols + c;
                    }
                    decreases { cols - c }
                {
                    total = total + 1;
                    c = c + 1;
                }
            }
            r = r + 1;
        }
        return total;
    }
    """
    rep = verify_program(parse_source(src))
    assert rep.passed, f"Nested while failed: {rep.to_dict()}"


def test_nested_struct_field_mutation() -> None:
    src = """
    struct Inner {
        x: i64,
    }
    struct Outer {
        inner: Inner,
        tag: i64,
    }

    fn bump_inner(mut o: Outer) -> Outer
        requires { o.inner.x >= 0; o.inner.x < 1000; }
        ensures { result.inner.x == old(o.inner.x) + 1; result.tag == old(o.tag); }
    {
        o.inner.x = o.inner.x + 1;
        return o;
    }
    """
    rep = verify_program(parse_source(src))
    assert rep.passed, f"Nested struct mutation failed: {rep.to_dict()}"


def test_modular_void_mut_callee_updates_caller_state() -> None:
    src = """
    struct Counter {
        val: i64,
    }

    fn add_one(mut c: Counter)
        requires { c.val >= 0; c.val < 100; }
        ensures { c.val == old(c.val) + 1; }
    {
        c.val = c.val + 1;
    }

    fn add_two(mut c: Counter) -> i64
        requires { c.val >= 0; c.val < 99; }
        ensures { result == old(c.val) + 2; }
    {
        add_one(c);
        add_one(c);
        return c.val;
    }
    """
    rep = verify_program(parse_source(src))
    assert rep.passed, f"Modular mut callee failed: {rep.to_dict()}"


def test_mut_aliasing_in_single_call_rejected() -> None:
    src = """
    fn pair_bump(mut a: i64, mut b: i64)
        requires { a < 10; b < 10; }
        ensures { a == old(a) + 1; b == old(b) + 1; }
    {
        a = a + 1;
        b = b + 1;
    }

    fn bad_caller(mut x: i64) -> i64
        requires { x == 0; }
        ensures { result >= 0; }
    {
        pair_bump(x, x);
        return x;
    }
    """
    with pytest.raises(TypeCheckError) as exc_info:
        typecheck_program(parse_source(src))
    assert any("aliasing" in e.message for e in exc_info.value.errors)


def test_exists_and_forall_quantifiers_in_contract() -> None:
    src = """
    fn contains_zero(a: Array<i64>) -> bool
        ensures {
            result == (exists |i: int| 0 <= i && i < len(a) && a[i] == 0);
            !result ==> (forall |i: int| 0 <= i && i < len(a) ==> a[i] != 0);
        }
    {
        let mut idx: int = 0;
        while idx < len(a)
            invariant {
                0 <= idx;
                idx <= len(a);
                forall |k: int| 0 <= k && k < idx ==> a[k] != 0;
            }
            decreases { len(a) - idx }
        {
            if a[idx] == 0 {
                return true;
            }
            idx = idx + 1;
        }
        return false;
    }
    """
    rep = verify_program(parse_source(src))
    assert rep.passed, f"Quantifier test failed: {rep.to_dict()}"


def test_rbac_bug_escalation_without_lock_check_caught() -> None:
    # Bug: attacker removes !actor.locked check so a locked Admin could escalate roles!
    src = (EXAMPLES_DIR / "rbac_state_machine.zeta").read_text(encoding="utf-8")
    buggy = src.replace(
        "if s.locked {\n        return false;\n    }",
        "// BUG: forgot lock check",
    )
    rep = verify_program(parse_source(buggy))
    assert not rep.passed
    check_res = [f for f in rep.functions if f.name == "check_permission"][0]
    assert not check_res.passed
    assert any(f.counterexample["s"]["locked"] is True for f in check_res.failures)

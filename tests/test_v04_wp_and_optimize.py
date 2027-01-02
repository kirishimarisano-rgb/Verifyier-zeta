"""v0.4 Milestone 1 tests: Dual-Frontend Backward WP + cvc5 Alethe Proof Checking,
Minimal Counterexample Optimization, and 20-branch Path-Explosion Resilience.
"""

from __future__ import annotations

import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from zeta.cli import main as cli_main
from zeta.parser import parse_source
from zeta.plugins import Budget
from zeta.verifier import verify_program
from zeta.wp import wp_cross_check, wp_queries

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


@pytest.mark.parametrize(
    "example_name",
    ["bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement"],
)
def test_wp_cross_check_all_official_examples_with_alethe_proofs(
    example_name: str, capsys: pytest.CaptureFixture[str]
) -> None:
    impl = EXAMPLES_DIR / f"{example_name}.zeta"
    code = cli_main(["verify", str(impl), "--plugin", "wp-cross-check", "--json"])
    data = json.loads(capsys.readouterr().out)
    assert code == 0, f"wp-cross-check failed for {example_name}: {data}"
    assert data["status"] == "PASS"
    wp_plug = next(p for p in data["plugins"] if p["name"] == "wp-cross-check")
    assert wp_plug["status"] == "PASS"
    details = wp_plug["details"]
    assert details["frontend"] == "backward-wp"
    assert details["proofs"] > 0
    assert details["confirmed"] == details["proofs"]
    assert details["alethe_proof_checked"] == details["proofs"]
    assert details["alethe_proof_sha256"] and len(details["alethe_proof_sha256"]) == 64


@pytest.mark.parametrize(
    "buggy_src",
    [
        "fn ovf(a: i64, b: i64) -> i64 requires { a >= 0; b >= 0; } ensures { result == a + b; } { return a + b; }",
        "fn oob(a: Array<i64>, i: int) -> i64 requires { i >= 0; i <= len(a); } ensures { true; } { return a[i]; }",
        "fn bad_post(x: int) -> int requires { x >= 0; } ensures { result > x; } { return x; }",
        """fn bad_loop(n: int) -> int requires { n >= 0; } ensures { result == n; } {
            let mut i: int = 0;
            while i < n invariant { 0 <= i; } decreases { n - i } { i = i; }
            return i;
        }""",
    ],
)
def test_wp_cross_check_rejects_buggy_programs(buggy_src: str) -> None:
    prog = parse_source(buggy_src)
    ctx = SimpleNamespace(program=prog, budget=Budget(20_000), data={})
    out = wp_cross_check(ctx)
    assert out.findings, f"Expected WP + cvc5 to reject buggy program, got PASS: {out.details}"
    assert any(f.rule == "WP_FRONTENDS_DISAGREE" for f in out.findings)


def test_minimal_counterexample_refinement() -> None:
    src = """
    fn check_threshold(x: i64, y: i64) -> i64
        requires { x >= 0; y >= 0; x <= 1000000; y <= 1000000; }
        ensures { result < 10; }
    {
        return x + y;
    }
    """
    rep = verify_program(parse_source(src))
    assert not rep.passed
    fails = [f for f in rep.functions[0].failures if f.rule == "postcondition"]
    assert fails
    ce = fails[0].counterexample
    # Minimized counterexample: x + y == 10 (exact boundary!), never 1,000,000
    assert ce["x"] + ce["y"] == 10


def test_twenty_sequential_ifs_verified_by_both_frontends() -> None:
    # 2^20 = 1,048,576 paths without merging; verifies cleanly in both Forward (with _join) & Backward WP
    branches = "\n".join(
        f"    if (x >= {i}) {{ acc = acc + 1; }} else {{ acc = acc + 0; }}"
        for i in range(20)
    )
    src = f"""
    fn count_thresholds(x: int) -> int
        ensures {{ result >= 0; result <= 20; }}
    {{
        let mut acc: int = 0;
{branches}
        return acc;
    }}
    """
    prog = parse_source(src)
    rep = verify_program(prog)
    assert rep.passed, rep.to_dict()
    ctx = SimpleNamespace(program=prog, budget=Budget(30_000), data={})
    wp_out = wp_cross_check(ctx)
    assert not wp_out.findings, wp_out.findings
    assert wp_out.details["alethe_proof_checked"] == wp_out.details["proofs"]

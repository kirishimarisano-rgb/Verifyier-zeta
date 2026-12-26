"""Hour 4 Red-Team Security Test Suite: adversarial attempts to bypass Z3 soundness,
AST anticheat, lock integrity, contract auditing, and circuit breakers.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from zeta.anticheat import lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.cli import main as cli_main
from zeta.lexer import LexError
from zeta.parser import parse_source
from zeta.verifier import verify_program

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


# ---------------------------------------------------------------------------
# 1. Red-Team Lexer & AST Anticheat Bypass Attempts
# ---------------------------------------------------------------------------


def test_redteam_unicode_homoglyph_spoofing_rejected_by_lexer() -> None:
    # Cyrillic 'а' (\u0430) in place of ASCII 'a' to disguise `assume` or `transfer`
    src = "fn tr\u0430nsfer(x: i64) -> i64 ensures { result == x; } { return x; }"
    with pytest.raises(LexError):
        parse_source(src)


def test_redteam_zero_width_space_obfuscation_rejected() -> None:
    src = "fn f(x: int) -> int ensures { result > 0; } { a\u200bssume { x > 0; } return x; }"
    with pytest.raises(LexError):
        parse_source(src)


def test_redteam_param_type_widening_i64_to_int_caught(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    # Attacker tries to dodge i64 overflow checks by widening `to: i64` -> `to: int`
    widened = impl_src.replace("to: i64,", "to: int,").replace("let new_to: i64 = to + amount;", "let new_to: i64 = (to + amount) as i64;")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(widened, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    rep = monitor_files(spec_file, lock_file, impl_file)
    assert not rep.passed
    assert any(v.rule == "CONTRACT_MISMATCH" and v.item == "fn transfer" for v in rep.violations)


def test_redteam_struct_field_reordering_or_widening_caught(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    reordered = impl_src.replace(
        "struct Accounts {\n    from: i64,\n    to: i64,\n}",
        "struct Accounts {\n    to: i64,\n    from: i64,\n}",
    )
    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(reordered, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    rep = monitor_files(spec_file, lock_file, impl_file)
    assert not rep.passed
    assert any(v.rule == "CONTRACT_MISMATCH" and v.item == "struct Accounts" for v in rep.violations)


def test_redteam_simultaneous_spec_and_impl_swap_caught_by_lock(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Attacker weakens BOTH spec AND impl together after lock was generated
    weak_spec = spec_src.replace("result.from >= 0;", "result.from >= -100;")
    weak_impl = impl_src.replace("result.from >= 0;", "result.from >= -100;")
    spec_file.write_text(weak_spec, encoding="utf-8")
    impl_file.write_text(weak_impl, encoding="utf-8")

    rep = monitor_files(spec_file, lock_file, impl_file)
    assert not rep.passed
    assert any(v.rule == "SPEC_LOCK_MISMATCH" for v in rep.violations)


def test_redteam_partial_lockfile_item_tamper_caught(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(impl_src, encoding="utf-8")
    lock_file, lock_data = lock_spec_file(spec_file)

    # Attacker modifies canonical AST inside lockfile without matching hash
    lock_data["items"]["fns"]["transfer"]["canonical"]["ensures"] = []
    lock_file.write_text(json.dumps(lock_data, indent=2), encoding="utf-8")

    rep = monitor_files(spec_file, lock_file, impl_file)
    assert not rep.passed
    assert any(v.rule == "LOCK_TAMPERED" for v in rep.violations)


def test_redteam_extra_clause_or_reordered_clauses_in_impl_caught(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    # Attacker adds an extra requires clause (`amount == 0;`) to make impl trivially pass
    tampered = impl_src.replace("from >= 0;", "from >= 0;\n        amount == 0;")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(tampered, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    rep = monitor_files(spec_file, lock_file, impl_file)
    assert not rep.passed
    assert any(v.rule == "CONTRACT_MISMATCH" for v in rep.violations)


# ---------------------------------------------------------------------------
# 2. Red-Team Z3 Soundness & Integer Boundary Attacks
# ---------------------------------------------------------------------------


def test_redteam_i64_min_minus_one_and_div_minus_one_and_narrowing_cast() -> None:
    # (a) i64 MIN - 1 underflow
    src_min = """
    fn dec(x: i64) -> i64
        ensures { result == x - 1; }
    {
        return x - 1;
    }
    """
    rep = verify_program(parse_source(src_min))
    assert not rep.passed
    fails = [f for f in rep.functions[0].failures if f.rule == "int_overflow"]
    assert fails and fails[0].counterexample["x"] == -(2**63)

    # (b) i64 MIN % -1 overflow
    src_rem = """
    fn rem_signed(a: i64, b: i64) -> i64
        requires { b != 0; }
        ensures { true; }
    {
        return a % b;
    }
    """
    rep_rem = verify_program(parse_source(src_rem))
    assert not rep_rem.passed
    fails_rem = [f for f in rep_rem.functions[0].failures if f.rule == "int_overflow"]
    assert fails_rem and fails_rem[0].counterexample["a"] == -(2**63) and fails_rem[0].counterexample["b"] == -1

    # (c) Narrowing cast i64 -> u32 when negative or > u32::MAX
    src_cast = """
    fn narrow(x: i64) -> u32
        requires { x >= -1; x <= 10; }
        ensures { true; }
    {
        return x as u32;
    }
    """
    rep_cast = verify_program(parse_source(src_cast))
    assert not rep_cast.passed
    fails_cast = [f for f in rep_cast.functions[0].failures if f.rule == "int_overflow"]
    assert fails_cast and fails_cast[0].counterexample["x"] == -1


def test_redteam_while_loop_negative_decreases_rejected() -> None:
    src = """
    fn neg_measure(n: int) -> int
        ensures { result == 0; }
    {
        let mut i: int = 0;
        while i < 10
            invariant { i >= 0; i <= 10; }
            decreases { n - i }
        {
            i = i + 1;
        }
        return 0;
    }
    """
    rep = verify_program(parse_source(src))
    assert not rep.passed
    fails = [f for f in rep.functions[0].failures if f.rule == "loop_decreases_nonneg"]
    assert fails and fails[0].counterexample["n"] < fails[0].counterexample["i"]


def test_redteam_while_loop_mutates_struct_field_without_invariant_must_havoc() -> None:
    src = """
    struct Vault {
        balance: i64,
    }
    fn sneaky(mut v: Vault, n: int) -> i64
        requires { n >= 0; v.balance == 100; }
        ensures { result == 100; }
    {
        let mut i: int = 0;
        while i < n
            invariant { 0 <= i; i <= n; }
            decreases { n - i }
        {
            v.balance = 0;
            i = i + 1;
        }
        return v.balance;
    }
    """
    rep = verify_program(parse_source(src))
    assert not rep.passed
    assert any(f.rule == "postcondition" for f in rep.functions[0].failures)


def test_redteam_mutual_recursion_axiom_bypass_blocked() -> None:
    src = """
    fn ping(x: int) -> int
        ensures { false; }
    {
        return pong(x);
    }
    fn pong(x: int) -> int
        ensures { false; }
    {
        return ping(x);
    }
    """
    rep = verify_program(parse_source(src))
    assert not rep.passed
    assert any(e["rule"] == "UNSUPPORTED_RECURSION" for e in rep.errors)


def test_redteam_spec_fn_ensures_cannot_inject_false() -> None:
    # Even if someone attaches `ensures { false; }` to a `spec fn`, verifier inlines only its body!
    src = """
    spec fn sneaky_spec(x: int) -> bool
        ensures { false; }
    {
        x >= 0
    }
    fn victim(x: int) -> int
        requires { sneaky_spec(x); }
        ensures { result == -999; }
    {
        return x;
    }
    """
    rep = verify_program(parse_source(src))
    assert not rep.passed
    assert any(f.rule == "postcondition" for f in rep.functions[0].failures)


# ---------------------------------------------------------------------------
# 3. Red-Team Contract Auditor: Multi-Clause Contradiction & No-Op Transfer
# ---------------------------------------------------------------------------


def test_redteam_audit_3_way_cyclic_contradiction_caught() -> None:
    src = """
    fn cycle_req(a: int, b: int, c: int) -> int
        requires {
            a < b;
            b < c;
            c < a;
        }
        ensures { result == 0; };
    """
    rep = audit_program(parse_source(src))
    assert not rep.passed
    assert any(f.rule == "CONTRADICTORY_PRECONDITION" for f in rep.functions[0].findings)


def test_redteam_audit_bank_transfer_noop_smuggling_caught() -> None:
    # Weak bank transfer contract: checks conservation & non-negativity, FORGETS to require amount transfer!
    src = """
    struct Accounts {
        from: i64,
        to: i64,
    }
    fn weak_transfer(from: i64, to: i64, amount: i64) -> Accounts
        requires {
            from >= 0;
            to >= 0;
            amount >= 0;
            from >= amount;
            to + amount <= 9223372036854775807;
        }
        ensures {
            result.from >= 0;
            result.to >= 0;
            result.from + result.to == old(from) + old(to);
        };
    """
    rep = audit_program(parse_source(src))
    assert not rep.passed
    fn = rep.functions[0]
    assert any("no-op" in c for c in fn.smuggled_candidates), fn.smuggled_candidates
    assert any(f.rule == "WEAK_CONTRACT" for f in fn.findings)


def test_redteam_audit_unsatisfiable_postcondition_caught() -> None:
    src = """
    fn impossible_post(x: i64) -> i64
        requires { x >= 0; }
        ensures { result > 10; result < 5; };
    """
    rep = audit_program(parse_source(src))
    assert not rep.passed
    assert any(f.rule == "UNSATISFIABLE_POSTCONDITION" for f in rep.functions[0].findings)


# ---------------------------------------------------------------------------
# 4. Red-Team Agent Circuit Breaker: Oscillation Attack
# ---------------------------------------------------------------------------


def test_redteam_agent_oscillation_breaker_trips(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    good_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    bug_a = good_src.replace("let new_to: i64 = to + amount;", "let new_to: i64 = to;")
    bug_b = good_src.replace("let new_from: i64 = from - amount;", "let new_from: i64 = from;")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(bug_a, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Agent oscillates: bug_a -> bug_b -> bug_a
    osc_agent = tmp_path / "osc_agent.py"
    osc_agent.write_text(
        f"""
import pathlib, sys
p = pathlib.Path(sys.argv[1])
it = int(sys.argv[2])
bug_a = {bug_a!r}
bug_b = {bug_b!r}
p.write_text(bug_b if it % 2 == 1 else bug_a, encoding="utf-8")
""",
        encoding="utf-8",
    )

    code = cli_main(
        [
            "run-agent",
            "--spec", str(spec_file),
            "--lock", str(lock_file),
            "--impl", str(impl_file),
            "--agent-cmd", f'"{sys.executable}" "{osc_agent}" "{{impl_file}}" "{{iteration}}"',
            "--max-iters", "6",
            "--max-same-error", "5",
            "--work-dir", str(tmp_path / "work_osc"),
            "--json",
        ]
    )
    data = json.loads(capsys.readouterr().out)
    assert code != 0
    assert data["breaker_tripped"] is True
    assert data["breaker_reason"] == "OSCILLATION_DETECTED"

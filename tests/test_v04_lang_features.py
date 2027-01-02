"""Milestone 2 tests: enum + exhaustive match, Map<K, V>, and terminating recursion with fn decreases."""

from __future__ import annotations

import importlib.util
import shutil
import subprocess
import tempfile
from pathlib import Path

import pytest

from zeta.anticheat import build_lock_data, monitor_files
from zeta.auditor import audit_program
from zeta.codegen import build_verified
from zeta.interp import Interpreter
from zeta.parser import parse_source
from zeta.plugins import PluginConfig
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import verify_program
from zeta.wp import wp_cross_check, wp_queries

EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


def _write_lock(tmp_path: Path, name: str, spec_src: str, impl_src: str) -> tuple[Path, Path, Path]:
    spec_p = tmp_path / f"{name}.zeta.spec"
    lock_p = tmp_path / f"{name}.zeta.lock.json"
    impl_p = tmp_path / f"{name}.zeta"
    spec_p.write_text(spec_src, encoding="utf-8")
    impl_p.write_text(impl_src, encoding="utf-8")
    import json

    spec_prog = parse_source(spec_src)
    lock_data = build_lock_data(spec_prog, spec_p.name)
    lock_p.write_text(json.dumps(lock_data, indent=2), encoding="utf-8")
    return spec_p, lock_p, impl_p


def _load_py(path: Path):
    spec = importlib.util.spec_from_file_location("zeta_v04_mod", path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _run_rust_harness(rs_path: Path, main_body: str) -> str:
    rustc = shutil.which("rustc")
    assert rustc is not None, "rustc must be installed"
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        harness = td_p / "main.rs"
        harness.write_text(
            f"mod gen {{\n{rs_path.read_text(encoding='utf-8')}\n}}\n"
            f"fn main() {{\n{main_body}\n}}\n",
            encoding="utf-8",
        )
        exe = td_p / "runner.exe"
        comp = subprocess.run([rustc, "--edition", "2021", str(harness), "-o", str(exe)], capture_output=True, text=True)
        assert comp.returncode == 0, f"rustc failed:\n{comp.stderr}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 0, f"rust binary failed:\n{run.stderr}"
        return run.stdout.strip()


# ---------------------------------------------------------------------------
# 1. Enum + Exhaustive Match
# ---------------------------------------------------------------------------

ENUM_SPEC = """
enum Role {
    Guest,
    User,
    Admin,
}

spec fn role_level(r: Role) -> int {
    match r {
        Role::Guest => 0,
        Role::User => 1,
        Role::Admin => 2,
    }
}

fn can_write(r: Role) -> bool
    requires { true; }
    ensures { result == (role_level(r) >= 1); }
;

fn escalate(r: Role) -> Role
    requires { true; }
    ensures {
        r == Role::Guest ==> result == Role::User;
        r == Role::User ==> result == Role::Admin;
        r == Role::Admin ==> result == Role::Admin;
    }
;
"""

ENUM_IMPL = """
enum Role {
    Guest,
    User,
    Admin,
}

spec fn role_level(r: Role) -> int {
    match r {
        Role::Guest => 0,
        Role::User => 1,
        Role::Admin => 2,
    }
}

fn can_write(r: Role) -> bool
    requires { true; }
    ensures { result == (role_level(r) >= 1); }
{
    return match r {
        Role::Guest => false,
        _ => true,
    };
}

fn escalate(r: Role) -> Role
    requires { true; }
    ensures {
        r == Role::Guest ==> result == Role::User;
        r == Role::User ==> result == Role::Admin;
        r == Role::Admin ==> result == Role::Admin;
    }
{
    return match r {
        Role::Guest => Role::User,
        Role::User => Role::Admin,
        Role::Admin => Role::Admin,
    };
}
"""


def test_enum_match_verify_audit_wp_and_codegen(tmp_path: Path) -> None:
    spec_prog = parse_source(ENUM_SPEC)
    audit = audit_program(spec_prog)
    assert audit.passed, audit.to_dict()

    impl_prog = parse_source(ENUM_IMPL)
    ver = verify_program(impl_prog)
    assert ver.passed, ver.to_dict()

    # Independent Backward WP + cvc5 Alethe check
    from zeta.plugins import Budget, PluginContext

    wp_out = wp_cross_check(PluginContext(program=impl_prog, command="verify", budget=Budget(30_000)))
    assert not wp_out.findings, wp_out.findings
    assert wp_out.details["alethe_proof_checked"] == wp_out.details["proofs"]
    assert wp_out.details["proofs"] > 0

    # Reference interpreter matches
    typecheck_program(impl_prog)
    interp = Interpreter(impl_prog.items)
    assert interp.call("can_write", {"r": "Role::Guest"}).result is False
    assert interp.call("can_write", {"r": "Role::Admin"}).result is True
    assert interp.call("escalate", {"r": "Role::Guest"}).result == "Role::User"

    # Build Python + Rust with boundary-guard & wp-cross-check
    spec_p, lock_p, impl_p = _write_lock(tmp_path, "rbac_enum", ENUM_SPEC, ENUM_IMPL)
    py_out = tmp_path / "rbac_enum.py"
    rs_out = tmp_path / "rbac_enum.rs"
    py_rep = build_verified(
        spec_p, lock_p, impl_p, "python", py_out,
        plugins=PluginConfig(plugins=("boundary-guard",)),
    )
    assert py_rep.passed, py_rep.to_dict()
    mod = _load_py(py_out)
    assert mod.checked_can_write(mod.Role.Guest) is False
    assert mod.checked_can_write(mod.Role.User) is True
    assert mod.checked_escalate(mod.Role.Guest) == mod.Role.User
    assert mod.checked_escalate(mod.Role.Admin) == mod.Role.Admin

    rs_rep = build_verified(
        spec_p, lock_p, impl_p, "rust", rs_out, compile_check=True,
        plugins=PluginConfig(plugins=("boundary-guard", "wp-cross-check")),
    )
    assert rs_rep.passed, rs_rep.to_dict()
    stdout = _run_rust_harness(
        rs_out,
        """
        assert_eq!(gen::checked_can_write(gen::Role::Guest), Ok(false));
        assert_eq!(gen::checked_can_write(gen::Role::Admin), Ok(true));
        assert_eq!(gen::checked_escalate(gen::Role::Guest), Ok(gen::Role::User));
        assert_eq!(gen::checked_escalate(gen::Role::Admin), Ok(gen::Role::Admin));
        println!("ENUM_OK");
        """,
    )
    assert stdout == "ENUM_OK"


def test_enum_non_exhaustive_and_duplicate_arm_rejected() -> None:
    non_ex = """
    enum Color { Red, Green, Blue }
    fn code(c: Color) -> int
        ensures { result >= 0; }
    {
        return match c {
            Color::Red => 1,
            Color::Green => 2,
        };
    }
    """
    with pytest.raises(TypeCheckError) as exc:
        typecheck_program(parse_source(non_ex))
    assert any("Non-exhaustive" in e.message and "Blue" in e.message for e in exc.value.errors)

    dup = """
    enum Color { Red, Green }
    fn code(c: Color) -> int
        ensures { result >= 0; }
    {
        return match c {
            Color::Red => 1,
            Color::Red => 2,
            Color::Green => 3,
        };
    }
    """
    with pytest.raises(TypeCheckError) as exc2:
        typecheck_program(parse_source(dup))
    assert any("Duplicate" in e.message for e in exc2.value.errors)


def test_enum_weak_contract_and_tampering_caught(tmp_path: Path) -> None:
    weak_spec = """
    enum Status { Ok, Denied }
    fn check(x: int) -> Status
        requires { x >= 0; }
        ensures { result == Status::Ok || result == Status::Denied; }
    ;
    """
    audit = audit_program(parse_source(weak_spec))
    assert not audit.passed
    assert any(f.rule == "WEAK_CONTRACT" for fn in audit.functions for f in fn.findings)

    # Tampered enum variant list in impl must be caught by monitor
    tampered_impl = ENUM_IMPL.replace("Admin,", "Admin,\n    SuperAdmin,")
    spec_p, lock_p, impl_p = _write_lock(tmp_path, "enum_tamper", ENUM_SPEC, tampered_impl)
    mon = monitor_files(spec_p, lock_p, impl_p)
    assert not mon.passed


# ---------------------------------------------------------------------------
# 2. Map<K, V>
# ---------------------------------------------------------------------------

MAP_SPEC = """
fn credit(mut ledger: Map<u64, i64>, acct: u64, delta: i64) -> i64
    requires {
        delta > 0;
        has_key(ledger, acct) ==> ledger[acct] >= 0;
        get_or(ledger, acct, 0) <= 1000000000;
        delta <= 1000000000;
    }
    ensures {
        has_key(ledger, acct);
        ledger[acct] == result;
        result == get_or(old(ledger), acct, 0) + delta;
        forall |other: u64| other != acct ==> (has_key(ledger, other) == has_key(old(ledger), other));
        forall |other: u64| (other != acct && has_key(old(ledger), other)) ==> (ledger[other] == old(ledger)[other]);
    }
;

fn empty_lookup(acct: u64) -> i64
    requires { true; }
    ensures { result == 42; }
;
"""

MAP_IMPL = """
fn credit(mut ledger: Map<u64, i64>, acct: u64, delta: i64) -> i64
    requires {
        delta > 0;
        has_key(ledger, acct) ==> ledger[acct] >= 0;
        get_or(ledger, acct, 0) <= 1000000000;
        delta <= 1000000000;
    }
    ensures {
        has_key(ledger, acct);
        ledger[acct] == result;
        result == get_or(old(ledger), acct, 0) + delta;
        forall |other: u64| other != acct ==> (has_key(ledger, other) == has_key(old(ledger), other));
        forall |other: u64| (other != acct && has_key(old(ledger), other)) ==> (ledger[other] == old(ledger)[other]);
    }
{
    let cur: i64 = get_or(ledger, acct, 0);
    let next: i64 = cur + delta;
    ledger[acct] = next;
    return ledger[acct];
}

fn empty_lookup(acct: u64) -> i64
    requires { true; }
    ensures { result == 42; }
{
    let m: Map<u64, i64> = Map {};
    return get_or(m, acct, 42);
}
"""


def test_map_verify_audit_wp_and_codegen(tmp_path: Path) -> None:
    spec_prog = parse_source(MAP_SPEC)
    audit = audit_program(spec_prog)
    # empty_lookup is a constant function (0-dep), check credit specifically passed!
    credit_audit = next(f for f in audit.functions if f.name == "credit")
    assert credit_audit.passed, credit_audit.to_dict()

    impl_prog = parse_source(MAP_IMPL)
    ver = verify_program(impl_prog)
    assert ver.passed, ver.to_dict()

    from zeta.plugins import Budget, PluginContext

    wp_out = wp_cross_check(PluginContext(program=impl_prog, command="verify", budget=Budget(30_000)))
    assert not wp_out.findings, wp_out.findings
    assert wp_out.details["proofs"] > 0

    # Interpreter test (unbounded forall over u64 in ensures is proved by Z3/cvc5, run exec semantics here)
    typecheck_program(impl_prog)
    interp = Interpreter(impl_prog.items)
    out = interp.call("credit", {"ledger": {10: 500}, "acct": 10, "delta": 25}, check=False)
    assert out.result == 525
    assert out.mut["ledger"] == {10: 525}
    out2 = interp.call("credit", {"ledger": {10: 500}, "acct": 99, "delta": 7}, check=False)
    assert out2.result == 7
    assert out2.mut["ledger"] == {10: 500, 99: 7}

    # Build Python + Rust with boundary-guard & compile_check
    spec_p, lock_p, impl_p = _write_lock(tmp_path, "ledger_map", MAP_SPEC, MAP_IMPL)
    py_out = tmp_path / "ledger_map.py"
    rs_out = tmp_path / "ledger_map.rs"

    py_rep = build_verified(
        spec_p, lock_p, impl_p, "python", py_out,
        plugins=PluginConfig(plugins=("boundary-guard",)),
    )
    assert py_rep.passed, py_rep.to_dict()
    mod = _load_py(py_out)
    led = {10: 500}
    assert mod.checked_credit(led, 10, 25) == 525
    assert led == {10: 525}
    assert mod.checked_credit(led, 99, 7) == 7
    assert led == {10: 525, 99: 7}

    rs_rep = build_verified(
        spec_p, lock_p, impl_p, "rust", rs_out, compile_check=True,
        plugins=PluginConfig(plugins=("boundary-guard", "wp-cross-check")),
    )
    assert rs_rep.passed, rs_rep.to_dict()
    stdout = _run_rust_harness(
        rs_out,
        """
        let mut led = ::std::collections::BTreeMap::new();
        led.insert(10u64, 500i64);
        assert_eq!(gen::checked_credit(&mut led, 10u64, 25i64), Ok(525i64));
        assert_eq!(led.get(&10u64), Some(&525i64));
        assert_eq!(gen::checked_credit(&mut led, 99u64, 7i64), Ok(7i64));
        assert_eq!(led.get(&99u64), Some(&7i64));
        assert_eq!(gen::checked_empty_lookup(1u64), Ok(42i64));
        println!("MAP_OK");
        """,
    )
    assert stdout == "MAP_OK"


def test_map_missing_key_fails_with_counterexample() -> None:
    buggy = """
    fn bad_read(m: Map<u64, i64>, k: u64) -> i64
        requires { true; }
        ensures { result == result; }
    {
        return m[k];
    }
    """
    ver = verify_program(parse_source(buggy))
    assert not ver.passed
    fails = [f for fn in ver.functions for f in fn.failures]
    assert any(f.rule == "map_key_present" for f in fails)
    assert fails[0].counterexample


# ---------------------------------------------------------------------------
# 3. Terminating Direct & Mutual Recursion (fn ... decreases { ... })
# ---------------------------------------------------------------------------

REC_SPEC = """
fn sum_to(n: i64) -> i64
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n * (n + 1)) / 2; }
    decreases { n }
;

fn is_even(n: i64) -> bool
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n % 2 == 0); }
    decreases { n }
;

fn is_odd(n: i64) -> bool
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n % 2 == 1); }
    decreases { n }
;
"""

REC_IMPL = """
fn sum_to(n: i64) -> i64
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n * (n + 1)) / 2; }
    decreases { n }
{
    if n == 0 {
        return 0;
    }
    let prev: i64 = sum_to(n - 1);
    return prev + n;
}

fn is_even(n: i64) -> bool
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n % 2 == 0); }
    decreases { n }
{
    if n == 0 {
        return true;
    }
    return is_odd(n - 1);
}

fn is_odd(n: i64) -> bool
    requires { 0 <= n && n <= 10000; }
    ensures { result == (n % 2 == 1); }
    decreases { n }
{
    if n == 0 {
        return false;
    }
    return is_even(n - 1);
}
"""


def test_terminating_direct_and_mutual_recursion(tmp_path: Path) -> None:
    impl_prog = parse_source(REC_IMPL)
    ver = verify_program(impl_prog)
    assert ver.passed, ver.to_dict()

    from zeta.plugins import Budget, PluginContext

    wp_out = wp_cross_check(PluginContext(program=impl_prog, command="verify", budget=Budget(30_000)))
    assert not wp_out.findings, wp_out.findings
    assert wp_out.details["proofs"] > 0

    spec_p, lock_p, impl_p = _write_lock(tmp_path, "rec_math", REC_SPEC, REC_IMPL)
    py_out = tmp_path / "rec_math.py"
    rs_out = tmp_path / "rec_math.rs"

    assert build_verified(spec_p, lock_p, impl_p, "python", py_out).passed
    mod = _load_py(py_out)
    assert mod.sum_to(10) == 55
    assert mod.is_even(10) is True
    assert mod.is_odd(10) is False
    assert mod.is_odd(7) is True

    rs_rep = build_verified(
        spec_p, lock_p, impl_p, "rust", rs_out, compile_check=True,
        plugins=PluginConfig(plugins=("wp-cross-check",)),
    )
    assert rs_rep.passed, rs_rep.to_dict()
    stdout = _run_rust_harness(
        rs_out,
        """
        assert_eq!(gen::sum_to(100), 5050);
        assert!(gen::is_even(42));
        assert!(gen::is_odd(43));
        println!("REC_OK");
        """,
    )
    assert stdout == "REC_OK"


def test_non_terminating_and_unmeasured_recursion_rejected(tmp_path: Path) -> None:
    non_dec = """
    fn spin(n: int) -> int
        requires { n >= 0; }
        ensures { result == 0; }
        decreases { n }
    {
        if n == 0 {
            return 0;
        }
        return spin(n);
    }
    """
    ver = verify_program(parse_source(non_dec))
    assert not ver.passed
    fails = [f for fn in ver.functions for f in fn.failures]
    assert any(f.rule == "fn_decreases_strict" for f in fails)

    neg_dec = """
    fn neg(n: int) -> int
        requires { true; }
        ensures { result == 0; }
        decreases { n }
    {
        if n == 0 {
            return 0;
        }
        return neg(n - 1);
    }
    """
    ver2 = verify_program(parse_source(neg_dec))
    assert not ver2.passed
    fails2 = [f for fn in ver2.functions for f in fn.failures]
    assert any(f.rule == "fn_decreases_nonneg" for f in fails2)

    unmeasured = """
    fn no_measure(n: int) -> int
        requires { n >= 0; }
        ensures { result == 0; }
    {
        if n == 0 { return 0; }
        return no_measure(n - 1);
    }
    """
    ver3 = verify_program(parse_source(unmeasured))
    assert not ver3.passed
    assert any(e.get("rule") == "UNSUPPORTED_RECURSION" for e in ver3.errors)

    # Tampering decreases clause between spec and impl must fail monitor
    tampered_impl = REC_IMPL.replace("decreases { n }", "decreases { n + 1 }", 1)
    spec_p, lock_p, impl_p = _write_lock(tmp_path, "rec_tamper", REC_SPEC, tampered_impl)
    mon = monitor_files(spec_p, lock_p, impl_p)
    assert not mon.passed


# ---------------------------------------------------------------------------
# 4. Existing Locked Examples Keep Identical SHA-256 Lock Hashes
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("name", [
    "bank_transfer",
    "binary_search",
    "rbac_state_machine",
    "ring_buffer",
    "order_settlement",
])
def test_existing_examples_lock_hashes_unchanged(name: str) -> None:
    mon = monitor_files(
        EXAMPLES_DIR / f"{name}.zeta.spec",
        EXAMPLES_DIR / f"{name}.zeta.lock.json",
        EXAMPLES_DIR / f"{name}.zeta",
    )
    assert mon.passed, mon.to_dict()

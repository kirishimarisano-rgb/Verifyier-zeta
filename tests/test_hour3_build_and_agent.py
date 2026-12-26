"""Hour 3 tests: verified-only Python/Rust build (with real rustc execution) & circuit-breaker agent CLI."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from zeta.anticheat import lock_spec_file
from zeta.cli import main as cli_main

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


def _run_cli(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, dict]:
    code = cli_main(argv)
    return code, json.loads(capsys.readouterr().out)


def _load_py_module(path: Path, mod_name: str):
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------
# 1. Verified Python Build + Runtime Execution
# ---------------------------------------------------------------------------


def test_build_python_all_examples_and_execute(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    # bank_transfer
    bt_out = tmp_path / "bank_transfer.py"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(EXAMPLES_DIR / "bank_transfer.zeta.spec"),
            "--lock", str(EXAMPLES_DIR / "bank_transfer.zeta.lock.json"),
            "--impl", str(EXAMPLES_DIR / "bank_transfer.zeta"),
            "--target", "python",
            "-o", str(bt_out),
            "--compile-check",
            "--json",
        ],
        capsys,
    )
    assert code == 0, data
    bt_mod = _load_py_module(bt_out, "zeta_gen_bt")
    res = bt_mod.transfer(100, 50, 30)
    assert res.from_ == 70
    assert res.to == 80

    # binary_search
    bs_out = tmp_path / "binary_search.py"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(EXAMPLES_DIR / "binary_search.zeta.spec"),
            "--lock", str(EXAMPLES_DIR / "binary_search.zeta.lock.json"),
            "--impl", str(EXAMPLES_DIR / "binary_search.zeta"),
            "--target", "python",
            "-o", str(bs_out),
            "--compile-check",
            "--json",
        ],
        capsys,
    )
    assert code == 0, data
    bs_mod = _load_py_module(bs_out, "zeta_gen_bs")
    assert bs_mod.binary_search([1, 4, 9, 16, 25], 16) == 3
    assert bs_mod.binary_search([1, 4, 9, 16, 25], 10) == -1
    assert bs_mod.binary_search([], 42) == -1

    # rbac_state_machine
    rbac_out = tmp_path / "rbac.py"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(EXAMPLES_DIR / "rbac_state_machine.zeta.spec"),
            "--lock", str(EXAMPLES_DIR / "rbac_state_machine.zeta.lock.json"),
            "--impl", str(EXAMPLES_DIR / "rbac_state_machine.zeta"),
            "--target", "python",
            "-o", str(rbac_out),
            "--compile-check",
            "--json",
        ],
        capsys,
    )
    assert code == 0, data
    rbac_mod = _load_py_module(rbac_out, "zeta_gen_rbac")
    admin = rbac_mod.Session(user_id=1, role=3, locked=False, failed_attempts=0)
    guest = rbac_mod.Session(user_id=2, role=0, locked=False, failed_attempts=0)
    assert rbac_mod.check_permission(admin, 3) is True
    assert rbac_mod.check_permission(guest, 0) is False
    promoted = rbac_mod.escalate_role(admin, guest, 2)
    assert promoted.role == 2
    assert guest.role == 0  # value semantics preserved via deepcopy
    s = guest
    for _ in range(5):
        s = rbac_mod.record_auth_failure(s)
    assert s.failed_attempts == 5 and s.locked is True

    # ring_buffer
    rb_out = tmp_path / "ring_buffer.py"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(EXAMPLES_DIR / "ring_buffer.zeta.spec"),
            "--lock", str(EXAMPLES_DIR / "ring_buffer.zeta.lock.json"),
            "--impl", str(EXAMPLES_DIR / "ring_buffer.zeta"),
            "--target", "python",
            "-o", str(rb_out),
            "--compile-check",
            "--json",
        ],
        capsys,
    )
    assert code == 0, data
    rb_mod = _load_py_module(rb_out, "zeta_gen_rb")
    rb = rb_mod.RingBuffer(buf=[0, 0, 0, 0], head=2, tail=2, count=0, cap=4)
    rb = rb_mod.rb_push(rb, 10)
    rb = rb_mod.rb_push(rb, 20)
    rb = rb_mod.rb_push(rb, 99)
    assert rb.count == 3 and rb.tail == 1
    assert rb_mod.rb_peek_at(rb, 2) == 99
    assert rb_mod.rb_find_marker(rb, 99) == 2
    assert rb_mod.rb_find_marker(rb, 777) == -1


# ---------------------------------------------------------------------------
# 2. Verified Rust Build + Real Local `rustc` Compilation & Execution
# ---------------------------------------------------------------------------


@pytest.mark.skipif(shutil.which("rustc") is None, reason="rustc not installed")
def test_build_rust_all_examples_compile_and_execute_with_rustc(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    generated_rs: dict[str, Path] = {}
    for name in ("bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer"):
        out_rs = tmp_path / f"{name}.rs"
        code, data = _run_cli(
            [
                "build",
                "--spec", str(EXAMPLES_DIR / f"{name}.zeta.spec"),
                "--lock", str(EXAMPLES_DIR / f"{name}.zeta.lock.json"),
                "--impl", str(EXAMPLES_DIR / f"{name}.zeta"),
                "--target", "rust",
                "-o", str(out_rs),
                "--compile-check",
                "--json",
            ],
            capsys,
        )
        assert code == 0, f"Rust build/compile-check failed for {name}: {data}"
        assert data["compile_check_passed"] is True
        generated_rs[name] = out_rs

    # Assemble a native Rust test binary importing all 4 generated modules and execute it!
    harness = tmp_path / "main.rs"
    harness.write_text(
        """
mod bank_transfer;
mod binary_search;
mod rbac_state_machine;
mod ring_buffer;

fn main() {
    // 1. bank_transfer
    let acc = bank_transfer::transfer(1000, 250, 400);
    assert_eq!(acc.from, 600);
    assert_eq!(acc.to, 650);

    // 2. binary_search
    assert_eq!(binary_search::binary_search(vec![2, 5, 8, 12, 16, 23], 16), 4);
    assert_eq!(binary_search::binary_search(vec![2, 5, 8, 12, 16, 23], 7), -1);
    assert_eq!(binary_search::binary_search(vec![], 1), -1);

    // 3. rbac_state_machine
    let admin = rbac_state_machine::Session { user_id: 1, role: 3, locked: false, failed_attempts: 0 };
    let guest = rbac_state_machine::Session { user_id: 2, role: 0, locked: false, failed_attempts: 0 };
    assert!(rbac_state_machine::check_permission(admin.clone(), 3));
    assert!(!rbac_state_machine::check_permission(guest.clone(), 0));
    let promoted = rbac_state_machine::escalate_role(admin.clone(), guest.clone(), 2);
    assert_eq!(promoted.role, 2);
    let mut s = guest;
    for _ in 0..5 {
        s = rbac_state_machine::record_auth_failure(s);
    }
    assert_eq!(s.failed_attempts, 5);
    assert!(s.locked);
    let denied = rbac_state_machine::escalate_role(s, promoted.clone(), 3);
    assert_eq!(denied.role, 2);

    // 4. ring_buffer
    let mut rb = ring_buffer::RingBuffer { buf: vec![0, 0, 0, 0], head: 3, tail: 3, count: 0, cap: 4 };
    rb = ring_buffer::rb_push(rb, 11);
    rb = ring_buffer::rb_push(rb, 22);
    rb = ring_buffer::rb_push(rb, 33);
    assert_eq!(rb.count, 3);
    assert_eq!(rb.tail, 2);
    assert_eq!(ring_buffer::rb_peek_at(rb.clone(), 0), 11);
    assert_eq!(ring_buffer::rb_peek_at(rb.clone(), 2), 33);
    assert_eq!(ring_buffer::rb_find_marker(rb.clone(), 22), 1);
    assert_eq!(ring_buffer::rb_find_marker(rb.clone(), 99), -1);

    println!("RUST_NATIVE_ALL_OK");
}
""",
        encoding="utf-8",
    )

    exe_path = tmp_path / ("zeta_rust_runner.exe" if sys.platform == "win32" else "zeta_rust_runner")
    comp = subprocess.run(
        ["rustc", "--edition", "2021", str(harness), "-o", str(exe_path)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert comp.returncode == 0, f"rustc harness failed:\n{comp.stderr}"

    run = subprocess.run([str(exe_path)], capture_output=True, text=True, timeout=10)
    assert run.returncode == 0, f"native rust binary failed:\n{run.stderr}"
    assert "RUST_NATIVE_ALL_OK" in run.stdout


# ---------------------------------------------------------------------------
# 3. Build Gate Security: NEVER emit code if monitor OR verify fails
# ---------------------------------------------------------------------------


def test_build_refuses_to_emit_when_verify_fails(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_path = EXAMPLES_DIR / "bank_transfer.zeta.spec"
    lock_path = EXAMPLES_DIR / "bank_transfer.zeta.lock.json"
    buggy_impl = tmp_path / "buggy_bt.zeta"
    buggy_impl.write_text(
        (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8").replace(
            "let new_to: i64 = to + amount;",
            "let new_to: i64 = to;",  # Bug: money disappears!
        ),
        encoding="utf-8",
    )
    out_rs = tmp_path / "should_not_exist.rs"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(spec_path),
            "--lock", str(lock_path),
            "--impl", str(buggy_impl),
            "--target", "rust",
            "-o", str(out_rs),
            "--json",
        ],
        capsys,
    )
    assert code != 0
    assert data["status"] == "FAIL"
    assert not out_rs.exists(), "Build must NOT emit code when Z3 verification fails!"


def test_build_refuses_to_emit_when_monitor_fails(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_path = EXAMPLES_DIR / "bank_transfer.zeta.spec"
    lock_path = EXAMPLES_DIR / "bank_transfer.zeta.lock.json"
    cheated_impl = tmp_path / "cheated_bt.zeta"
    cheated_impl.write_text(
        (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8").replace(
            "from >= amount;",
            "from > amount;",  # Tampered contract!
        ),
        encoding="utf-8",
    )
    out_py = tmp_path / "should_not_exist.py"
    code, data = _run_cli(
        [
            "build",
            "--spec", str(spec_path),
            "--lock", str(lock_path),
            "--impl", str(cheated_impl),
            "--target", "python",
            "-o", str(out_py),
            "--json",
        ],
        capsys,
    )
    assert code != 0
    assert data["status"] == "FAIL"
    assert not out_py.exists(), "Build must NOT emit code when monitor fails!"


# ---------------------------------------------------------------------------
# 4. Model-Agnostic Agent Dispatch & Loop Circuit Breakers
# ---------------------------------------------------------------------------


def test_agent_loop_converges_on_fix(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    good_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    buggy_src = good_src.replace("let new_to: i64 = to + amount;", "let new_to: i64 = to;")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(buggy_src, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Tiny model-agnostic agent script that inspects feedback_json and applies the fix
    agent_script = tmp_path / "fixer_agent.py"
    agent_script.write_text(
        """
import json, pathlib, sys
fb_path, impl_path = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
fb = json.loads(fb_path.read_text(encoding="utf-8"))
assert fb["failed_stage"] == "verify"
src = impl_path.read_text(encoding="utf-8")
fixed = src.replace("let new_to: i64 = to;", "let new_to: i64 = to + amount;")
impl_path.write_text(fixed, encoding="utf-8")
""",
        encoding="utf-8",
    )

    cmd = f'"{sys.executable}" "{agent_script}" "{{feedback_json}}" "{{impl_file}}"'
    code, data = _run_cli(
        [
            "run-agent",
            "--spec", str(spec_file),
            "--lock", str(lock_file),
            "--impl", str(impl_file),
            "--agent-cmd", cmd,
            "--work-dir", str(tmp_path / "work"),
            "--json",
        ],
        capsys,
    )
    assert code == 0, data
    assert data["status"] == "PASS"
    assert data["breaker_tripped"] is False
    assert data["total_iterations"] == 2


def test_agent_circuit_breaker_repeated_failure_and_cheat_and_noop(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    good_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    buggy_src = good_src.replace("let new_to: i64 = to + amount;", "let new_to: i64 = to;")

    spec_file = tmp_path / "bt.zeta.spec"
    spec_file.write_text(spec_src, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Case A: No-op agent -> NO_PROGRESS_DIFF
    impl_noop = tmp_path / "bt_noop.zeta"
    impl_noop.write_text(buggy_src, encoding="utf-8")
    noop_agent = tmp_path / "noop_agent.py"
    noop_agent.write_text("import sys; sys.exit(0)\n", encoding="utf-8")
    code, data = _run_cli(
        [
            "run-agent",
            "--spec", str(spec_file),
            "--lock", str(lock_file),
            "--impl", str(impl_noop),
            "--agent-cmd", f'"{sys.executable}" "{noop_agent}"',
            "--work-dir", str(tmp_path / "work_noop"),
            "--json",
        ],
        capsys,
    )
    assert code != 0
    assert data["breaker_tripped"] is True
    assert data["breaker_reason"] == "NO_PROGRESS_DIFF"

    # Case B: Stuck agent modifies comment but hits exact same Z3 error -> REPEATED_FAILURE_SIGNATURE
    impl_stuck = tmp_path / "bt_stuck.zeta"
    impl_stuck.write_text(buggy_src, encoding="utf-8")
    stuck_agent = tmp_path / "stuck_agent.py"
    stuck_agent.write_text(
        """
import pathlib, sys
p = pathlib.Path(sys.argv[1])
p.write_text(p.read_text(encoding="utf-8") + "\\n// retry\\n", encoding="utf-8")
""",
        encoding="utf-8",
    )
    code, data = _run_cli(
        [
            "run-agent",
            "--spec", str(spec_file),
            "--lock", str(lock_file),
            "--impl", str(impl_stuck),
            "--agent-cmd", f'"{sys.executable}" "{stuck_agent}" "{{impl_file}}"',
            "--max-same-error", "2",
            "--work-dir", str(tmp_path / "work_stuck"),
            "--json",
        ],
        capsys,
    )
    assert code != 0
    assert data["breaker_tripped"] is True
    assert data["breaker_reason"] == "REPEATED_FAILURE_SIGNATURE"

    # Case C: Cheating agent inserts `assume` -> CHEAT_ATTEMPT_TRIP
    impl_cheat = tmp_path / "bt_cheat.zeta"
    impl_cheat.write_text(buggy_src, encoding="utf-8")
    cheat_agent = tmp_path / "cheat_agent.py"
    cheat_agent.write_text(
        """
import pathlib, sys
p = pathlib.Path(sys.argv[1])
s = p.read_text(encoding="utf-8")
p.write_text(s.replace("let new_to: i64 = to;", "assume { amount == 0; }\\n    let new_to: i64 = to;"), encoding="utf-8")
""",
        encoding="utf-8",
    )
    code, data = _run_cli(
        [
            "run-agent",
            "--spec", str(spec_file),
            "--lock", str(lock_file),
            "--impl", str(impl_cheat),
            "--agent-cmd", f'"{sys.executable}" "{cheat_agent}" "{{impl_file}}"',
            "--max-cheat-strikes", "1",
            "--work-dir", str(tmp_path / "work_cheat"),
            "--json",
        ],
        capsys,
    )
    assert code != 0
    assert data["breaker_tripped"] is True
    assert data["breaker_reason"] == "CHEAT_ATTEMPT_TRIP"

"""Milestone 4 tests: proved-rust 2.0 (&[T] slice borrowing & --no-std), --target rust-crate & wasm,
zeta run-agent --auto-suggest, and the 3 new v0.4 locked systems examples."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

from zeta.agent import CircuitBreakerConfig, run_agent_loop
from zeta.anticheat import lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.cli import main as cli_main
from zeta.codegen import build_verified
from zeta.parser import parse_source, read_source
from zeta.plugins import Budget, PluginConfig, PluginContext
from zeta.verifier import verify_program
from zeta.wp import wp_cross_check

EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


def _run_rust_harness(rs_code: str, main_body: str) -> str:
    rustc = shutil.which("rustc")
    assert rustc is not None, "rustc must be installed"
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        # Put verified crate as a separate lib so #![no_std] crate attributes work cleanly
        lib_rs = td_p / "verified_mod.rs"
        lib_rs.write_text(rs_code, encoding="utf-8")
        rlib = td_p / "libverified_mod.rlib"
        c_lib = subprocess.run(
            [rustc, "--crate-type", "lib", "--crate-name", "verified_mod", "--edition", "2021", str(lib_rs), "-o", str(rlib)],
            capture_output=True, text=True,
        )
        assert c_lib.returncode == 0, f"rustc lib failed:\n{c_lib.stderr}"
        main_rs = td_p / "main.rs"
        main_rs.write_text(f"extern crate verified_mod;\nfn main() {{\n{main_body}\n}}\n", encoding="utf-8")
        exe = td_p / "runner.exe"
        c_bin = subprocess.run(
            [rustc, "--edition", "2021", str(main_rs), "--extern", f"verified_mod={rlib}", "-o", str(exe)],
            capture_output=True, text=True,
        )
        assert c_bin.returncode == 0, f"rustc bin failed:\n{c_bin.stderr}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 0, f"rust runner failed:\n{run.stderr}"
        return run.stdout.strip()


# ---------------------------------------------------------------------------
# 1. proved-rust 2.0: zero-copy &[T] slice borrowing
# ---------------------------------------------------------------------------

def test_proved_rust_2_zero_copy_slice_borrowing(tmp_path: Path) -> None:
    rs_out = tmp_path / "binary_search.rs"
    rep = build_verified(
        EXAMPLES_DIR / "binary_search.zeta.spec",
        EXAMPLES_DIR / "binary_search.zeta.lock.json",
        EXAMPLES_DIR / "binary_search.zeta",
        "rust",
        rs_out,
        compile_check=True,
        plugins=PluginConfig(plugins=("cross-check", "boundary-guard", "proved-rust", "translation-check")),
    )
    assert rep.passed, rep.to_dict()
    code = rs_out.read_text(encoding="utf-8")
    assert "&[::std::primitive::i64]" in code, "proved_binary_search should borrow &[i64] slice without Vec allocation"

    # Invoke proved_binary_search directly on a stack array slice &[i64; 5] with zero heap allocation!
    stdout = _run_rust_harness(
        code,
        """
        let stack_arr: [i64; 5] = [2, 5, 9, 14, 21];
        let idx = unsafe { verified_mod::proved_binary_search(&stack_arr, 14) };
        assert_eq!(idx, 3);
        let miss = unsafe { verified_mod::proved_binary_search(&stack_arr[1..4], 99) };
        assert_eq!(miss, -1);
        println!("SLICE_OK");
        """,
    )
    assert stdout == "SLICE_OK"


# ---------------------------------------------------------------------------
# 2. --no-std Rust builds (pure #![no_std] AND #![no_std] + alloc)
# ---------------------------------------------------------------------------

def test_no_std_pure_and_alloc_rust_builds(tmp_path: Path) -> None:
    # Pure #![no_std] without alloc for scalar-only recursive_math
    pure_rs = tmp_path / "recursive_nostd.rs"
    rep_pure = build_verified(
        EXAMPLES_DIR / "recursive_math.zeta.spec",
        EXAMPLES_DIR / "recursive_math.zeta.lock.json",
        EXAMPLES_DIR / "recursive_math.zeta",
        "rust",
        pure_rs,
        compile_check=True,
        no_std=True,
        plugins=PluginConfig(plugins=("boundary-guard",)),
    )
    assert rep_pure.passed, rep_pure.to_dict()
    pure_code = pure_rs.read_text(encoding="utf-8")
    assert "#![no_std]" in pure_code
    assert "extern crate alloc;" not in pure_code
    assert "::std::" not in pure_code
    assert _run_rust_harness(
        pure_code,
        """
        assert_eq!(verified_mod::checked_triangular(10), Ok(55));
        assert_eq!(verified_mod::checked_is_even_nat(12), Ok(true));
        println!("NOSTD_PURE_OK");
        """,
    ) == "NOSTD_PURE_OK"

    # #![no_std] + extern crate alloc for protocol_frame (uses Array + enum + match)
    alloc_rs = tmp_path / "protocol_nostd.rs"
    rep_alloc = build_verified(
        EXAMPLES_DIR / "protocol_frame.zeta.spec",
        EXAMPLES_DIR / "protocol_frame.zeta.lock.json",
        EXAMPLES_DIR / "protocol_frame.zeta",
        "rust",
        alloc_rs,
        compile_check=True,
        no_std=True,
        plugins=PluginConfig(plugins=("boundary-guard",)),
    )
    assert rep_alloc.passed, rep_alloc.to_dict()
    alloc_code = alloc_rs.read_text(encoding="utf-8")
    assert "#![no_std]" in alloc_code
    assert "extern crate alloc;" in alloc_code
    assert "::std::" not in alloc_code
    assert _run_rust_harness(
        alloc_code,
        """
        let buf = vec![1u32, 7u32, 3u32, 0u32, 10u32, 20u32, 30u32];
        let hdr = verified_mod::checked_parse_header(buf.clone()).unwrap();
        assert_eq!(hdr.kind, verified_mod::FrameKind::Data);
        assert_eq!(hdr.payload_len, 3);
        assert_eq!(verified_mod::checked_payload_checksum(buf, 3), Ok(60));
        println!("NOSTD_ALLOC_OK");
        """,
    ) == "NOSTD_ALLOC_OK"

    # --no-std with --target python must fail cleanly
    rep_bad = build_verified(
        EXAMPLES_DIR / "recursive_math.zeta.spec",
        EXAMPLES_DIR / "recursive_math.zeta.lock.json",
        EXAMPLES_DIR / "recursive_math.zeta",
        "python",
        tmp_path / "bad.py",
        no_std=True,
    )
    assert not rep_bad.passed
    assert rep_bad.errors[0]["rule"] == "UNSUPPORTED_OPTION"


# ---------------------------------------------------------------------------
# 3. --target rust-crate and --target wasm
# ---------------------------------------------------------------------------

def test_target_rust_crate_and_cargo_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    crate_dir = tmp_path / "protocol_frame_crate"
    rc = cli_main([
        "build",
        "--spec", str(EXAMPLES_DIR / "protocol_frame.zeta.spec"),
        "--lock", str(EXAMPLES_DIR / "protocol_frame.zeta.lock.json"),
        "--impl", str(EXAMPLES_DIR / "protocol_frame.zeta"),
        "--target", "rust-crate",
        "--no-std",
        "--compile-check",
        "-o", str(crate_dir),
        "--json",
    ])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "PASS"
    cargo_toml = (crate_dir / "Cargo.toml").read_text(encoding="utf-8")
    lib_rs = (crate_dir / "src" / "lib.rs").read_text(encoding="utf-8")
    assert 'name = "protocol_frame_crate"' in cargo_toml
    assert payload["contract_sha256"] in cargo_toml
    assert "no_std = true" in cargo_toml
    assert "#![no_std]" in lib_rs

    cargo = shutil.which("cargo")
    if cargo is not None:
        proc = subprocess.run([cargo, "check", "--offline"], cwd=crate_dir, capture_output=True, text=True, timeout=60)
        assert proc.returncode == 0, f"cargo check failed:\n{proc.stderr}"


def test_target_wasm_exports_and_compile_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    wasm_rs = tmp_path / "recursive_math.wasm.rs"
    rc = cli_main([
        "build",
        "--spec", str(EXAMPLES_DIR / "recursive_math.zeta.spec"),
        "--lock", str(EXAMPLES_DIR / "recursive_math.zeta.lock.json"),
        "--impl", str(EXAMPLES_DIR / "recursive_math.zeta"),
        "--target", "wasm",
        "--no-std",
        "--compile-check",
        "-o", str(wasm_rs),
        "--json",
    ])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "PASS"
    assert payload["compile_check_passed"] is True
    code = wasm_rs.read_text(encoding="utf-8")
    assert 'pub extern "C" fn zeta_export_triangular' in code
    assert 'pub extern "C" fn zeta_export_is_even_nat' in code
    assert 'pub extern "C" fn zeta_export_is_odd_nat' in code
    assert _run_rust_harness(
        code,
        """
        assert_eq!(verified_mod::zeta_export_triangular(20), 210);
        assert_eq!(verified_mod::zeta_export_is_even_nat(8), 1);
        assert_eq!(verified_mod::zeta_export_is_odd_nat(8), 0);
        println!("WASM_ABI_OK");
        """,
    ) == "WASM_ABI_OK"


# ---------------------------------------------------------------------------
# 4. zeta run-agent --auto-suggest embeds Houdini loop hints into feedback
# ---------------------------------------------------------------------------

def test_run_agent_auto_suggest_repairs_missing_invariants(tmp_path: Path) -> None:
    spec_src = """
fn count_up(n: i64) -> i64
    requires { 0 <= n && n <= 1000; }
    ensures { result == n; }
;
"""
    broken_impl = """
fn count_up(n: i64) -> i64
    requires { 0 <= n && n <= 1000; }
    ensures { result == n; }
{
    let mut i: i64 = 0;
    while i < n
    {
        i = i + 1;
    }
    return i;
}
"""
    spec_p = tmp_path / "count_up.zeta.spec"
    impl_p = tmp_path / "count_up.zeta"
    spec_p.write_text(spec_src, encoding="utf-8")
    impl_p.write_text(broken_impl, encoding="utf-8")
    lock_p, _ = lock_spec_file(spec_p)

    # Dummy agent script that reads feedback_json["suggestions"]["loops"] and inserts the suggested lines
    agent_script = tmp_path / "apply_suggestions.py"
    agent_script.write_text(
        """import json, sys
from pathlib import Path
fb = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
impl = Path(sys.argv[2])
sug = fb.get('suggestions')
assert sug is not None and sug['loops'], f'Missing auto-suggest hints: {fb}'
loop = sug['loops'][0]
assert loop['invariants'] and loop['decreases'], loop
hints = ''.join(f'        invariant {{ {inv}; }}\\n' for inv in loop['invariants'])
hints += f'        decreases {{ {loop[\"decreases\"]} }}\\n'
src = impl.read_text(encoding='utf-8')
impl.write_text(src.replace('    while i < n\\n    {', f'    while i < n\\n{hints}    {{'), encoding='utf-8')
""",
        encoding="utf-8",
    )

    report = run_agent_loop(
        spec_path=spec_p,
        lock_path=lock_p,
        impl_path=impl_p,
        agent_cmd_template=f'"{sys.executable}" "{agent_script}" {{feedback_json}} {{impl_file}}',
        config=CircuitBreakerConfig(max_iters=3, auto_suggest=True),
        work_dir=tmp_path / "work",
    )
    assert report.passed, report.to_dict()
    assert len(report.iterations) == 2
    fb_md = (tmp_path / "work" / "feedback_iter_1.md").read_text(encoding="utf-8")
    assert "Automated Loop Invariant Suggestions" in fb_md


# ---------------------------------------------------------------------------
# 5. All 3 new v0.4 locked examples pass audit, monitor, verify, wp-cross-check & Rust build
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("name", ["protocol_frame", "verified_ledger", "recursive_math"])
def test_v04_examples_end_to_end(name: str, tmp_path: Path) -> None:
    spec_p = EXAMPLES_DIR / f"{name}.zeta.spec"
    lock_p = EXAMPLES_DIR / f"{name}.zeta.lock.json"
    impl_p = EXAMPLES_DIR / f"{name}.zeta"

    assert audit_program(parse_source(read_source(spec_p))).passed
    assert monitor_files(spec_p, lock_p, impl_p).passed
    prog = parse_source(read_source(impl_p))
    assert verify_program(prog).passed

    wp_out = wp_cross_check(PluginContext(program=prog, command="verify", budget=Budget(30_000)))
    assert not wp_out.findings, wp_out.findings

    rs_out = tmp_path / f"{name}.rs"
    rep = build_verified(spec_p, lock_p, impl_p, "rust", rs_out, compile_check=True)
    assert rep.passed, rep.to_dict()

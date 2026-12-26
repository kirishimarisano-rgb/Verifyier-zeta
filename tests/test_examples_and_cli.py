"""End-to-end tests for official examples and all 4 zeta CLI subcommands."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from zeta.cli import main as cli_main

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


def _run_cli(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, dict]:
    code = cli_main(argv)
    out = capsys.readouterr().out
    return code, json.loads(out)


@pytest.mark.parametrize("example_name", ["bank_transfer", "binary_search"])
def test_example_full_pipeline_cli(example_name: str, tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_path = EXAMPLES_DIR / f"{example_name}.zeta.spec"
    impl_path = EXAMPLES_DIR / f"{example_name}.zeta"
    lock_path = tmp_path / f"{example_name}.zeta.lock.json"

    # 1. zeta audit
    code, data = _run_cli(["audit", str(spec_path), "--json"], capsys)
    assert code == 0, f"audit failed: {data}"
    assert data["status"] == "PASS"
    assert len(data["functions"]) == 1
    fn_audit = data["functions"][0]
    assert fn_audit["requires_satisfiable"] is True
    assert len(fn_audit["valid_samples"]) == 2
    assert len(fn_audit["invalid_samples"]) == 2
    assert fn_audit["smuggled_candidates"] == []

    # 2. zeta lock
    code, data = _run_cli(["lock", str(spec_path), "-o", str(lock_path), "--json"], capsys)
    assert code == 0, f"lock failed: {data}"
    assert data["status"] == "PASS"
    assert lock_path.exists()
    lock_sha = data["contract_sha256"]
    assert len(lock_sha) == 64

    # 3. zeta monitor
    code, data = _run_cli(
        ["monitor", "--spec", str(spec_path), "--lock", str(lock_path), "--impl", str(impl_path), "--json"],
        capsys,
    )
    assert code == 0, f"monitor failed: {data}"
    assert data["status"] == "PASS"
    assert data["spec_sha256"] == lock_sha
    assert data["impl_contract_sha256"] == lock_sha
    assert data["violations"] == []

    # 4. zeta verify
    code, data = _run_cli(["verify", str(impl_path), "--json"], capsys)
    assert code == 0, f"verify failed: {data}"
    assert data["status"] == "PASS"
    assert len(data["functions"]) == 1
    assert data["functions"][0]["status"] == "PASS"
    assert data["functions"][0]["obligations_checked"] > 0


def test_cli_global_json_flag_position(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_path = EXAMPLES_DIR / "bank_transfer.zeta.spec"
    code, data = _run_cli(["--json", "audit", str(spec_path)], capsys)
    assert code == 0
    assert data["status"] == "PASS"


def test_lock_default_output_filename(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec_copy = tmp_path / "demo.zeta.spec"
    spec_copy.write_text((EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8"), encoding="utf-8")
    code, data = _run_cli(["lock", str(spec_copy), "--json"], capsys)
    assert code == 0
    expected_lock = tmp_path / "demo.zeta.lock.json"
    assert expected_lock.exists()
    assert Path(data["lock_file"]) == expected_lock

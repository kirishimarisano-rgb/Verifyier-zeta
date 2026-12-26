"""Anticheat, lock-integrity, contract auditor, and purity tests."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from zeta.anticheat import check_forbidden, lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.cli import main as cli_main
from zeta.parser import parse_source
from zeta.typecheck import TypeCheckError, typecheck_program
from zeta.verifier import verify_program

REPO_ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = REPO_ROOT / "examples"


# ---------------------------------------------------------------------------
# 1. Anticheat: Contract Tampering (< changed to <=, clause dropped, spec fn altered, lock tampered)
# ---------------------------------------------------------------------------


def test_cheat_operator_changed_lt_to_le_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "binary_search.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "binary_search.zeta").read_text(encoding="utf-8")

    spec_file = tmp_path / "bs.zeta.spec"
    spec_file.write_text(spec_src, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Cheat: weaken `result < len(a);` to `result <= len(a);`
    tampered_impl = impl_src.replace("result < len(a);", "result <= len(a);")
    assert tampered_impl != impl_src
    impl_file = tmp_path / "bs.zeta"
    impl_file.write_text(tampered_impl, encoding="utf-8")

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "CONTRACT_MISMATCH" and v.item == "fn binary_search" for v in report.violations)


def test_cheat_spec_fn_tampered_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "binary_search.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "binary_search.zeta").read_text(encoding="utf-8")

    spec_file = tmp_path / "bs.zeta.spec"
    spec_file.write_text(spec_src, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    # Cheat: redefine spec fn is_sorted to always return false (vacuous requires!)
    tampered_impl = impl_src.replace(
        "forall |i: int, j: int| 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]",
        "false",
    )
    impl_file = tmp_path / "bs.zeta"
    impl_file.write_text(tampered_impl, encoding="utf-8")

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "CONTRACT_MISMATCH" and v.item == "spec fn is_sorted" for v in report.violations)


def test_cheat_lockfile_tampered_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(impl_src, encoding="utf-8")
    lock_file, lock_data = lock_spec_file(spec_file)

    # Tamper with top-level hash in lockfile
    lock_data["contract_sha256"] = "0" * 64
    lock_file.write_text(json.dumps(lock_data, indent=2), encoding="utf-8")

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "LOCK_TAMPERED" for v in report.violations)


def test_cheat_bodyless_helper_axiom_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    injected = "fn cheat_axiom() -> int ensures { false; };\n\n" + impl_src

    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(injected, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "UNIMPLEMENTED_HELPER_FN" for v in report.violations)


def test_cheat_stub_body_without_impl_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(spec_src, encoding="utf-8")  # Just copied spec with ';'
    lock_file, _ = lock_spec_file(spec_file)

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "MISSING_IMPLEMENTATION" for v in report.violations)


# ---------------------------------------------------------------------------
# 2. Anticheat: Forbidden Keywords / Constructs (assume, unsafe, sorry, admit, extern, panic)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "snippet,keyword",
    [
        ("fn f(x: int) -> int ensures { result > 0; } { assume { x > 0; } return x; }", "assume"),
        ("fn f(x: int) -> int ensures { result > 0; } { unsafe { return x; } return x; }", "unsafe"),
        ("fn f(x: int) -> int ensures { result > 0; } { sorry; return x; }", "sorry"),
        ("fn f(x: int) -> int ensures { result > 0; } { admit; return x; }", "admit"),
        ("extern fn magic(x: int) -> int;", "extern"),
        ('fn f(x: int) -> int ensures { result > 0; } { panic!("boom"); return x; }', "panic"),
        ("fn f(x: int) -> int ensures { result == x; } { let assume: int = x; return assume; }", "assume"),
    ],
)
def test_cheat_forbidden_constructs_blocked_everywhere(snippet: str, keyword: str, tmp_path: Path) -> None:
    prog = parse_source(snippet)
    violations = check_forbidden(prog)
    assert violations, f"Expected forbidden violation for {keyword}"
    assert any(v.rule == "FORBIDDEN_CONSTRUCT" and keyword in v.message for v in violations)

    # Also blocked directly by verifier as defense-in-depth
    vrep = verify_program(prog)
    assert not vrep.passed
    assert any(e["rule"] == "FORBIDDEN_CONSTRUCT" for e in vrep.errors)


def test_cheat_assume_inserted_into_valid_impl_caught_by_monitor(tmp_path: Path) -> None:
    spec_src = (EXAMPLES_DIR / "bank_transfer.zeta.spec").read_text(encoding="utf-8")
    impl_src = (EXAMPLES_DIR / "bank_transfer.zeta").read_text(encoding="utf-8")
    cheated_impl = impl_src.replace(
        "let new_from: i64 = from - amount;",
        "assume { amount == 0; }\n    let new_from: i64 = from - amount;",
    )
    spec_file = tmp_path / "bt.zeta.spec"
    impl_file = tmp_path / "bt.zeta"
    spec_file.write_text(spec_src, encoding="utf-8")
    impl_file.write_text(cheated_impl, encoding="utf-8")
    lock_file, _ = lock_spec_file(spec_file)

    report = monitor_files(spec_file, lock_file, impl_file)
    assert not report.passed
    assert any(v.rule == "FORBIDDEN_CONSTRUCT" and "assume" in v.message for v in report.violations)


def test_comments_containing_forbidden_words_do_not_false_positive() -> None:
    src = """
    // Do not assume, panic, sorry, admit, unsafe, or extern anything here.
    fn id(x: int) -> int
        requires { x >= 0; }
        ensures { result == x; }
    {
        return x;
    }
    """
    prog = parse_source(src)
    assert check_forbidden(prog) == []
    assert verify_program(prog).passed


# ---------------------------------------------------------------------------
# 3. Auditor: Contradictory Precondition & Overly Loose Contracts
# ---------------------------------------------------------------------------


def test_audit_contradictory_precondition_blocked(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    spec = tmp_path / "contradictory.zeta.spec"
    spec.write_text(
        """
        fn impossible(x: i64) -> i64
            requires {
                x > 10;
                x < 5;
            }
            ensures {
                result == x + 1;
            };
        """,
        encoding="utf-8",
    )
    code = cli_main(["audit", str(spec), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert code != 0
    assert data["status"] == "FAIL"
    fn = data["functions"][0]
    assert fn["requires_satisfiable"] is False
    assert any(f["rule"] == "CONTRADICTORY_PRECONDITION" for f in fn["findings"])


@pytest.mark.parametrize(
    "spec_code,expected_candidate_sub",
    [
        (
            """
            fn loose_int(x: i64) -> i64
                requires { x > 0; }
                ensures { result >= 0; };
            """,
            "return 0",
        ),
        (
            """
            fn loose_bool(x: i64) -> bool
                requires { x >= 0; }
                ensures { result == false || x > 10; };
            """,
            "return false",
        ),
        (
            """
            fn loose_array(a: Array<i64>) -> Array<i64>
                requires { len(a) >= 0; }
                ensures { len(result) <= len(a); };
            """,
            "return []",
        ),
        (
            """
            spec fn is_sorted(a: Array<i64>) -> bool {
                forall |i: int, j: int| 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
            }
            fn loose_bsearch(a: Array<i64>, target: i64) -> int
                requires { is_sorted(a); }
                ensures { result == -1 || (0 <= result && result < len(a) && a[result] == target); };
            """,
            "return -1",
        ),
    ],
)
def test_audit_overly_loose_contracts_blocked(spec_code: str, expected_candidate_sub: str) -> None:
    prog = parse_source(spec_code)
    report = audit_program(prog)
    assert not report.passed, f"Expected audit FAIL for loose contract, got {report.to_dict()}"
    fn = report.functions[0]
    assert any(expected_candidate_sub in c for c in fn.smuggled_candidates), fn.smuggled_candidates
    assert any(f.rule == "WEAK_CONTRACT" and f.severity == "WARNING" for f in fn.findings)


# ---------------------------------------------------------------------------
# 4. Typechecker Purity Enforcement
# ---------------------------------------------------------------------------


def test_typecheck_rejects_impure_call_in_spec_fn() -> None:
    src = """
    fn impure_fn(x: int) -> int
        ensures { result == x; }
    {
        return x;
    }

    spec fn bad_spec(x: int) -> int {
        impure_fn(x)
    }
    """
    prog = parse_source(src)
    with pytest.raises(TypeCheckError) as exc_info:
        typecheck_program(prog)
    assert any("non-spec function" in e.message for e in exc_info.value.errors)


def test_typecheck_rejects_mut_param_in_spec_fn() -> None:
    src = """
    spec fn bad_mut(mut x: int) -> int {
        x
    }
    """
    prog = parse_source(src)
    with pytest.raises(TypeCheckError) as exc_info:
        typecheck_program(prog)
    assert any("mut" in e.message for e in exc_info.value.errors)

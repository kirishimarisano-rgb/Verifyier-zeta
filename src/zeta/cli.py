"""CLI entry point for Verifyier-zeta (`zeta audit|lock|verify|monitor`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Sequence

from zeta.anticheat import lock_spec_file, monitor_files
from zeta.auditor import audit_program
from zeta.lexer import LexError
from zeta.parser import ParseError, parse_source
from zeta.typecheck import TypeCheckError
from zeta.verifier import verify_program


def _emit(payload: dict[str, Any], as_json: bool, human_lines: list[str]) -> None:
    if as_json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        for line in human_lines:
            print(line)


def _cmd_audit(args: argparse.Namespace) -> int:
    path = Path(args.file)
    if not path.exists():
        payload = {"command": "audit", "status": "FAIL", "file": str(path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {path}"}]}
        _emit(payload, args.json, [f"[FAIL] audit: file not found: {path}"])
        return 1

    try:
        prog = parse_source(path.read_text(encoding="utf-8"), source_path=str(path))
    except (LexError, ParseError) as exc:
        payload = {
            "command": "audit",
            "status": "FAIL",
            "file": str(path),
            "errors": [{"rule": "PARSE_ERROR", "message": str(exc), "line": exc.line, "col": exc.col}],
        }
        _emit(payload, args.json, [f"[FAIL] audit: {exc}"])
        return 1

    report = audit_program(prog, timeout_ms=args.timeout_ms)
    payload = {"command": "audit", "file": str(path), **report.to_dict()}

    lines: list[str] = [f"[{'PASS' if report.passed else 'FAIL'}] zeta audit {path}"]
    for err in report.errors:
        lines.append(f"  ERROR [{err.get('rule', 'ERROR')}]: {err.get('message')}")
    for fn in report.functions:
        lines.append(f"  fn {fn.name}: {'PASS' if fn.passed else 'FAIL'} (requires_satisfiable={fn.requires_satisfiable})")
        lines.append(f"    valid_samples ({len(fn.valid_samples)}): {json.dumps(fn.valid_samples)}")
        lines.append(f"    invalid_samples ({len(fn.invalid_samples)}): {json.dumps(fn.invalid_samples)}")
        for finding in fn.findings:
            lines.append(f"    {finding.severity} [{finding.rule}]: {finding.message}")

    _emit(payload, args.json, lines)
    return 0 if report.passed else 1


def _cmd_lock(args: argparse.Namespace) -> int:
    spec_path = Path(args.file)
    if not spec_path.exists():
        payload = {"command": "lock", "status": "FAIL", "spec_file": str(spec_path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {spec_path}"}]}
        _emit(payload, args.json, [f"[FAIL] lock: file not found: {spec_path}"])
        return 1

    out_path = Path(args.out) if args.out else None
    try:
        written_path, lock_data = lock_spec_file(spec_path, out_path=out_path)
    except (LexError, ParseError) as exc:
        payload = {
            "command": "lock",
            "status": "FAIL",
            "spec_file": str(spec_path),
            "errors": [{"rule": "PARSE_ERROR", "message": str(exc), "line": exc.line, "col": exc.col}],
        }
        _emit(payload, args.json, [f"[FAIL] lock: {exc}"])
        return 1
    except TypeCheckError as exc:
        payload = {
            "command": "lock",
            "status": "FAIL",
            "spec_file": str(spec_path),
            "errors": [{"rule": "TYPE_ERROR", **e.to_dict()} for e in exc.errors],
        }
        _emit(payload, args.json, [f"[FAIL] lock: {exc}"])
        return 1
    except ValueError as exc:
        payload = {
            "command": "lock",
            "status": "FAIL",
            "spec_file": str(spec_path),
            "errors": [{"rule": "LOCK_REJECTED", "message": str(exc)}],
        }
        _emit(payload, args.json, [f"[FAIL] lock: {exc}"])
        return 1

    payload = {
        "command": "lock",
        "status": "PASS",
        "spec_file": str(spec_path),
        "lock_file": str(written_path),
        "contract_sha256": lock_data["contract_sha256"],
        "item_counts": {k: len(v) for k, v in lock_data["items"].items()},
    }
    lines = [
        f"[PASS] zeta lock {spec_path} -> {written_path}",
        f"  contract_sha256: {lock_data['contract_sha256']}",
    ]
    _emit(payload, args.json, lines)
    return 0


def _cmd_verify(args: argparse.Namespace) -> int:
    path = Path(args.file)
    if not path.exists():
        payload = {"command": "verify", "status": "FAIL", "file": str(path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {path}"}]}
        _emit(payload, args.json, [f"[FAIL] verify: file not found: {path}"])
        return 1

    try:
        prog = parse_source(path.read_text(encoding="utf-8"), source_path=str(path))
    except (LexError, ParseError) as exc:
        payload = {
            "command": "verify",
            "status": "FAIL",
            "file": str(path),
            "errors": [{"rule": "PARSE_ERROR", "message": str(exc), "line": exc.line, "col": exc.col}],
        }
        _emit(payload, args.json, [f"[FAIL] verify: {exc}"])
        return 1

    report = verify_program(prog, timeout_ms=args.timeout_ms)
    payload = {"command": "verify", "file": str(path), **report.to_dict()}

    lines = [f"[{'PASS' if report.passed else 'FAIL'}] zeta verify {path}"]
    for err in report.errors:
        lines.append(f"  ERROR [{err.get('rule', 'ERROR')}]: {err.get('message')}")
    for fn in report.functions:
        lines.append(f"  fn {fn.name}: {'PASS' if fn.passed else 'FAIL'} ({fn.obligations_checked} obligation(s) checked)")
        for fail in fn.failures:
            lines.append(f"    FAIL [{fail.rule}] at line {fail.line}:{fail.col}: {fail.message}")
            lines.append(f"      counterexample: {json.dumps(fail.counterexample)}")

    _emit(payload, args.json, lines)
    return 0 if report.passed else 1


def _cmd_monitor(args: argparse.Namespace) -> int:
    spec_path = Path(args.spec)
    lock_path = Path(args.lock)
    impl_path = Path(args.impl)

    report = monitor_files(spec_path=spec_path, lock_path=lock_path, impl_path=impl_path)
    payload = {
        "command": "monitor",
        "spec_file": str(spec_path),
        "lock_file": str(lock_path),
        "impl_file": str(impl_path),
        **report.to_dict(),
    }

    lines = [f"[{'PASS' if report.passed else 'FAIL'}] zeta monitor"]
    lines.append(f"  spec_sha256: {report.spec_sha256}")
    lines.append(f"  lock_sha256: {report.lock_sha256}")
    lines.append(f"  impl_sha256: {report.impl_contract_sha256}")
    for v in report.violations:
        loc = f" at line {v.line}:{v.col}" if v.line is not None else ""
        lines.append(f"  VIOLATION [{v.rule}]{loc}: {v.message}")

    _emit(payload, args.json, lines)
    return 0 if report.passed else 1


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="zeta",
        description="Verifyier-zeta v0.1: formal verification CLI for Zeta (.zeta / .zeta.spec)",
    )
    parser.add_argument("--json", action="store_true", default=False, help="Emit structured JSON output")

    sub = parser.add_subparsers(dest="subcommand", required=True)

    # audit
    p_audit = sub.add_parser("audit", help="Audit a .zeta.spec contract for contradictions and weakness")
    p_audit.add_argument("file", help="Path to .zeta.spec file")
    p_audit.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_audit.add_argument("--timeout-ms", type=int, default=5000, help="Per-query Z3 timeout in ms")
    p_audit.set_defaults(func=_cmd_audit)

    # lock
    p_lock = sub.add_parser("lock", help="Generate canonical AST SHA-256 lockfile for a .zeta.spec")
    p_lock.add_argument("file", help="Path to .zeta.spec file")
    p_lock.add_argument("-o", "--out", default=None, help="Output lockfile path (default: <file>.zeta.lock.json)")
    p_lock.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_lock.set_defaults(func=_cmd_lock)

    # verify
    p_verify = sub.add_parser("verify", help="Formally verify a .zeta implementation with Z3")
    p_verify.add_argument("file", help="Path to .zeta file")
    p_verify.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_verify.add_argument("--timeout-ms", type=int, default=5000, help="Per-obligation Z3 timeout in ms")
    p_verify.set_defaults(func=_cmd_verify)

    # monitor
    p_mon = sub.add_parser("monitor", help="Verify AST anticheat and exact contract lock integrity")
    p_mon.add_argument("--spec", required=True, help="Path to .zeta.spec file")
    p_mon.add_argument("--lock", required=True, help="Path to .zeta.lock.json file")
    p_mon.add_argument("--impl", required=True, help="Path to .zeta implementation file")
    p_mon.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_mon.set_defaults(func=_cmd_monitor)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if not hasattr(args, "json"):
        args.json = False
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())

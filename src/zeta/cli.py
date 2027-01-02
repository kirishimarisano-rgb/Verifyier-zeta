"""CLI entry point for Verifyier-zeta (`zeta audit|lock|verify|monitor|build|run-agent`)."""

from __future__ import annotations

import argparse
import json
import sys
import traceback
from pathlib import Path
from typing import TYPE_CHECKING, Any, Sequence

from zeta.agent import CircuitBreakerConfig, run_agent_loop
from zeta.anticheat import default_lock_path, lock_spec_file, monitor_files
from zeta.ast_nodes import Program
from zeta.auditor import audit_program
from zeta.codegen import build_verified
from zeta.lexer import LexError
from zeta.parser import ParseError, parse_source, read_source
from zeta.registry import PROFILES, CasesError, PluginConfigError, ReviewError, plugins_for
from zeta.typecheck import TypeCheckError
from zeta.verifier import verify_program

if TYPE_CHECKING:
    from zeta.plugins import PluginConfig, PluginSession


def _emit(payload: dict[str, Any], as_json: bool, human_lines: list[str]) -> None:
    if as_json:
        # ASCII-only JSON decodes the same everywhere; Windows pipes default to a legacy code page.
        print(json.dumps(payload, indent=2, ensure_ascii=True))
    else:
        encoding = sys.stdout.encoding or "utf-8"
        for line in human_lines:
            print(line.encode(encoding, "backslashreplace").decode(encoding))


def _printable(text: object, limit: int = 2000) -> str:
    """One line of visible characters, so that text from a plugin cannot forge a `[PASS]` line of its own."""
    plain = "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in str(text)[: limit + 1])
    return plain if len(plain) <= limit else plain[:limit] + "..."


def _plugin_config(args: argparse.Namespace) -> PluginConfig | None:
    """The requested plugins, or None for a plain run. Raises PluginConfigError if a request cannot be met."""
    paths = {name: Path(value) if (value := getattr(args, option, None)) is not None else None
             for name, option in (("cases_path", "cases"), ("receipt_path", "receipt"), ("receipt_md_path", "receipt_md"), ("sign_key_path", "sign_key"))}
    reviews = tuple(map(Path, getattr(args, "review", [])))
    review = {"review_paths": reviews, "reviewers": getattr(args, "reviewers", None), "signers_sha256": getattr(args, "signers_sha256", None),
              "signers_path": Path(args.signers) if getattr(args, "signers", None) else None}
    proof_checker = getattr(args, "proof_checker", None)
    if (not args.plugin and not args.external_plugin and args.profile == "fast" and not any(paths.values()) and not any(review.values())
            and proof_checker is None):
        return None
    from zeta.plugins import PluginConfig

    config = PluginConfig(plugins=tuple(args.plugin), profile=args.profile, external=tuple(args.external_plugin),
                          timeout_ms=args.plugin_timeout_ms or args.timeout_ms, **paths, **review,
                          sign_key_passphrase_env=getattr(args, "sign_key_passphrase_env", None), proof_checker=proof_checker,
                          **({"slow_timeout_ms": args.plugin_timeout_ms} if args.plugin_timeout_ms else {}))
    config.names(args.subcommand)
    return config


def _open_session(config: PluginConfig | None, *args: Any) -> PluginSession | None:
    if config is None:
        return None
    from zeta.plugins import PluginSession

    return PluginSession(config, *args)


def _plugin_lines(results: list[dict[str, Any]]) -> list[str]:
    lines = []
    for result in results:
        lines.append(f"  plugin {result['name']}: {result['status']} ({result['duration_ms']}ms)")
        for finding in result["findings"]:
            place = " ".join([*([_printable(finding["function"])] if "function" in finding else []),
                              *([f"(line {finding['line']})"] if "line" in finding else [])])
            place += ": " if place else ""
            lines.append(f"    {finding['severity']} [{_printable(finding['rule'])}]: {place}{_printable(finding['message'])}")
            if "evidence" in finding:
                lines.append(f"      evidence: {_printable(json.dumps(finding['evidence']))}")
    return lines


def _finish_with_plugins(
    args: argparse.Namespace, payload: dict[str, Any], lines: list[str], core_passed: bool, session: PluginSession | None
) -> int:
    """Print the verdict. The command passes only if the core AND every plugin passed."""
    passed = core_passed
    if session is not None:
        session.check_inputs()
        passed = core_passed and session.passed
        payload.update(status="PASS" if passed else "FAIL", core_status="PASS" if core_passed else "FAIL", plugins=session.to_list())
        lines[0] = f"[{'PASS' if passed else 'FAIL'}] zeta {args.subcommand} {args.file}"
        lines += _plugin_lines(payload["plugins"])
    _emit(payload, args.json, lines)
    return 0 if passed else 1


def _cmd_audit(args: argparse.Namespace) -> int:
    path = Path(args.file)
    config = _plugin_config(args)
    if not path.exists():
        payload = {"command": "audit", "status": "FAIL", "file": str(path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {path}"}]}
        _emit(payload, args.json, [f"[FAIL] audit: file not found: {path}"])
        return 1

    try:
        text = read_source(path)
        prog = parse_source(text, source_path=str(path))
    except (LexError, ParseError) as exc:
        payload = {
            "command": "audit",
            "status": "FAIL",
            "file": str(path),
            "errors": [{"rule": "PARSE_ERROR", "message": str(exc), "line": exc.line, "col": exc.col}],
        }
        _emit(payload, args.json, [f"[FAIL] audit: {exc}"])
        return 1

    session = _open_session(config, "audit", {"spec": (path, text)})
    report = audit_program(prog, timeout_ms=args.timeout_ms)
    payload = {"command": "audit", "file": str(path), **report.to_dict()}
    if session is not None:
        _run_audit_plugins(session, prog, report.to_dict(), bool(report.errors))

    lines: list[str] = [f"[{'PASS' if report.passed else 'FAIL'}] zeta audit {path}"]
    for err in report.errors:
        lines.append(f"  ERROR [{err.get('rule', 'ERROR')}]: {err.get('message')}")
    for fn in report.functions:
        lines.append(f"  fn {fn.name}: {'PASS' if fn.passed else 'FAIL'} (requires_satisfiable={fn.requires_satisfiable})")
        lines.append(f"    valid_samples ({len(fn.valid_samples)}): {json.dumps(fn.valid_samples)}")
        lines.append(f"    invalid_samples ({len(fn.invalid_samples)}): {json.dumps(fn.invalid_samples)}")
        for finding in fn.findings:
            lines.append(f"    {finding.severity} [{finding.rule}]: {finding.message}")

    return _finish_with_plugins(args, payload, lines, report.passed, session)


def _run_audit_plugins(session: PluginSession, program: Program, report: dict[str, Any], malformed: bool) -> None:
    if malformed:
        session.skip("Not run: the contract is not well-formed")
        return
    # A weak contract is still worth examining: the caller ANDs both verdicts, so nothing here can rescue it.
    session.run_contract_plugins(program)
    session.run_external_plugins(program, {"audit": report, "plugins": session.to_list()})


def _cmd_lock(args: argparse.Namespace) -> int:
    spec_path = Path(args.file)
    config = _plugin_config(args)
    if not spec_path.exists():
        payload = {"command": "lock", "status": "FAIL", "spec_file": str(spec_path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {spec_path}"}]}
        _emit(payload, args.json, [f"[FAIL] lock: file not found: {spec_path}"])
        return 1

    out_path = Path(args.out) if args.out else None
    session: PluginSession | None = None

    def before_write(program: Program, text: str) -> dict[str, Any]:
        """Everything a contract must survive before its lockfile exists."""
        nonlocal session
        target = out_path if out_path is not None else default_lock_path(spec_path)
        assert config is not None
        session = _open_session(config, "lock", {"spec": (spec_path, text)}, [target])
        cases = session.cases
        if cases is not None and target.resolve() == cases.path.resolve():
            raise ValueError("Refusing to overwrite the golden cases with the lockfile")
        if session.review is not None and any(target.resolve() == path.resolve() for path, _ in session.review.files().values()):
            raise ValueError("Refusing to overwrite the review or the signers file with the lockfile")
        if set(session.names) - {"golden-cases"} or config.external:
            audit = audit_program(program, timeout_ms=args.timeout_ms)
            if not audit.passed:
                session.skip("Not run: zeta audit rejects this contract")
                raise ValueError("The requested plugins need a contract that passes zeta audit; run zeta audit for details")
            _run_audit_plugins(session, program, audit.to_dict(), False)
        else:
            session.run_contract_plugins(program)
        session.check_inputs()
        if not session.passed:
            raise ValueError(f"No lockfile was written because of: {session.failed_names()}")
        return {**({"golden_cases": cases.lock_entry()} if cases is not None else {}),
                **({"review": session.review.lock_entry()} if session.review is not None else {})}

    try:
        written_path, lock_data = lock_spec_file(
            spec_path, out_path=out_path, before_write=before_write if config is not None else None)
    except (CasesError, ReviewError):
        raise  # reported by main() under its own rule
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
            **({"plugins": session.to_list()} if session is not None else {}),
        }
        _emit(payload, args.json, [f"[FAIL] lock: {exc}", *_plugin_lines(payload.get("plugins", []))])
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
    if session is not None:
        payload["plugins"] = session.to_list()
        lines += _plugin_lines(payload["plugins"])
    if "golden_cases" in lock_data:
        payload["golden_cases"] = lock_data["golden_cases"]
        lines.append(f"  golden_cases: {lock_data['golden_cases']['count']} case(s), sha256 {lock_data['golden_cases']['sha256']}")
    if "review" in lock_data:
        entry = payload["review"] = lock_data["review"]
        lines.append(f"  review: {', '.join(map(_printable, entry['reviewers']))} ({entry['required']} required), sha256 {entry['sha256']}")
    _emit(payload, args.json, lines)
    return 0


def _cmd_verify(args: argparse.Namespace) -> int:
    path = Path(args.file)
    config = _plugin_config(args)
    if not path.exists():
        payload = {"command": "verify", "status": "FAIL", "file": str(path), "errors": [{"rule": "FILE_NOT_FOUND", "message": f"File not found: {path}"}]}
        _emit(payload, args.json, [f"[FAIL] verify: file not found: {path}"])
        return 1

    try:
        text = read_source(path)
        prog = parse_source(text, source_path=str(path))
    except (LexError, ParseError) as exc:
        payload = {
            "command": "verify",
            "status": "FAIL",
            "file": str(path),
            "errors": [{"rule": "PARSE_ERROR", "message": str(exc), "line": exc.line, "col": exc.col}],
        }
        _emit(payload, args.json, [f"[FAIL] verify: {exc}"])
        return 1

    session = _open_session(config, "verify", {"impl": (path, text)})
    report = verify_program(prog, timeout_ms=args.timeout_ms)
    payload = {"command": "verify", "file": str(path), **report.to_dict()}
    if session is not None and report.passed:
        session.run_contract_plugins(prog)
        session.run_implementation_plugins(prog)
        session.run_external_plugins(prog, {"verify": report.to_dict(), "plugins": session.to_list()})
    elif session is not None:
        session.skip("Not run: zeta verify already failed")

    lines = [f"[{'PASS' if report.passed else 'FAIL'}] zeta verify {path}"]
    for err in report.errors:
        lines.append(f"  ERROR [{err.get('rule', 'ERROR')}]: {err.get('message')}")
    for fn in report.functions:
        lines.append(f"  fn {fn.name}: {'PASS' if fn.passed else 'FAIL'} ({fn.obligations_checked} obligation(s) checked)")
        for fail in fn.failures:
            lines.append(f"    FAIL [{fail.rule}] at line {fail.line}:{fail.col}: {fail.message}")
            lines.append(f"      counterexample: {json.dumps(fail.counterexample)}")

    return _finish_with_plugins(args, payload, lines, report.passed, session)


def _cmd_monitor(args: argparse.Namespace) -> int:
    spec_path = Path(args.spec)
    lock_path = Path(args.lock)
    impl_path = Path(args.impl)

    cases = None
    if args.cases is not None:
        from zeta.cases import load_cases

        cases = load_cases(Path(args.cases))
    review = None
    if args.review or args.signers or args.reviewers or args.signers_sha256:
        from zeta.review import ReviewRequest

        if not args.review or (args.signers_sha256 and not args.signers):
            raise PluginConfigError("--reviewers and --signers need --review, and --signers-sha256 needs --signers")
        review = ReviewRequest.load(map(Path, args.review), args.reviewers, Path(args.signers) if args.signers else None, args.signers_sha256)
    report = monitor_files(spec_path=spec_path, lock_path=lock_path, impl_path=impl_path, cases=cases, review=review)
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


def _cmd_people(args: argparse.Namespace) -> int:
    """`zeta review ...`, `zeta receipt ...`, `zeta smt2 ...`, `zeta key ...` and `zeta suggest`"""
    from zeta import review_cli

    command = " ".join((args.subcommand, *([args.action] if "action" in args else [])))
    try:
        payload, lines, passed = getattr(review_cli, args.reply)(args)
    except (LexError, ParseError, TypeCheckError) as exc:
        rule = "TYPE_ERROR" if isinstance(exc, TypeCheckError) else "PARSE_ERROR"
        payload, lines, passed = {"errors": [{"rule": rule, "message": str(exc)}]}, [f"  ERROR [{rule}]: {exc}"], False
    status = "PASS" if passed else "FAIL"
    _emit({"command": command, "status": status, **payload}, args.json, [f"[{status}] zeta {command}", *map(_printable, lines)])
    return 0 if passed else 1


def _cmd_build(args: argparse.Namespace) -> int:
    spec_path = Path(args.spec)
    lock_path = Path(args.lock)
    impl_path = Path(args.impl)
    out_path = Path(args.out) if args.out else None

    report = build_verified(
        spec_path=spec_path,
        lock_path=lock_path,
        impl_path=impl_path,
        target=args.target,
        out_path=out_path,
        timeout_ms=args.timeout_ms,
        compile_check=args.compile_check,
        plugins=_plugin_config(args),
        no_std=args.no_std,
    )
    payload = {
        "command": "build",
        "spec_file": str(spec_path),
        "lock_file": str(lock_path),
        "impl_file": str(impl_path),
        **report.to_dict(),
    }

    lines = [f"[{'PASS' if report.passed else 'FAIL'}] zeta build --target {args.target}"]
    if report.out_file:
        lines.append(f"  output: {report.out_file}")
    if report.contract_sha256:
        lines.append(f"  contract_sha256: {report.contract_sha256}")
    if report.compile_checked:
        lines.append(f"  compile_check: {'PASS' if report.compile_check_passed else 'FAIL'}")
    for err in report.errors:
        lines.append(f"  ERROR [{err.get('rule')}]: {err.get('message')}")
    lines += _plugin_lines(report.plugins or [])
    lines += [f"  receipt: {path}" for path in report.receipt_files]

    _emit(payload, args.json, lines)
    return 0 if report.passed else 1


def _cmd_run_agent(args: argparse.Namespace) -> int:
    cfg = CircuitBreakerConfig(
        max_iters=args.max_iters,
        max_same_error=args.max_same_error,
        max_cheat_strikes=args.max_cheat_strikes,
        agent_timeout_s=args.agent_timeout_s,
        auto_suggest=args.auto_suggest,
    )
    report = run_agent_loop(
        spec_path=Path(args.spec),
        lock_path=Path(args.lock),
        impl_path=Path(args.impl),
        agent_cmd_template=args.agent_cmd,
        config=cfg,
        work_dir=Path(args.work_dir) if args.work_dir else None,
        timeout_ms=args.timeout_ms,
    )
    payload = {
        "command": "run-agent",
        "spec_file": args.spec,
        "lock_file": args.lock,
        "impl_file": args.impl,
        **report.to_dict(),
    }
    lines = [f"[{'PASS' if report.passed else 'FAIL'}] zeta run-agent (iterations={len(report.iterations)})"]
    if report.breaker_tripped:
        lines.append(f"  CIRCUIT_BREAKER [{report.breaker_reason}]: {report.breaker_detail}")
    for it in report.iterations:
        lines.append(f"  iter {it.iteration}: [{it.status}] stage={it.stage} ({it.duration_ms}ms) {it.summary}")

    _emit(payload, args.json, lines)
    return 0 if report.passed else 1


def _positive_int(text: str) -> int:
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return value


def _add_plugin_options(parser: argparse.ArgumentParser, command: str) -> None:
    group = parser.add_argument_group("plugins", "Extra checks. They can fail the command, never rescue it.")
    group.add_argument("--plugin", action="append", default=[], choices=plugins_for(command), help="Enable a built-in plugin (repeatable)")
    group.add_argument("--profile", choices=PROFILES, default="fast", help="deep adds frame-check and ambiguity-check (default: fast, no plugins)")
    group.add_argument("--external-plugin", action="append", default=[], metavar="CMD",
                       help="Run CMD without a shell: JSON snapshot on stdin, JSON verdict on stdout (repeatable)")
    group.add_argument("--plugin-timeout-ms", type=_positive_int, default=None, help="Time limit for each plugin in ms (default: --timeout-ms)")
    if "wp-cross-check" in plugins_for(command):
        group.add_argument("--proof-checker", default=None, metavar="PROGRAM",
                           help="Every proof of wp-cross-check must also be accepted by this independent checker, e.g. carcara (adds that plugin)")
    if command != "verify":
        group.add_argument("--cases", default=None, metavar="FILE", help="Golden cases (.zeta.cases.json) the contract must agree with")
        _add_review_options(group)


def _add_review_options(group: Any, required: bool = False) -> None:
    group.add_argument("--review", action="append", default=[], required=required, metavar="FILE", help="Answers of reviewers (.zeta.review.json, repeatable)")
    group.add_argument("--reviewers", type=_positive_int, default=None, metavar="N", help="How many people must each have a complete review (default: 1)")
    group.add_argument("--signers", default=None, metavar="FILE", help="Only accept answers signed by the auditors in this signers file")
    group.add_argument("--signers-sha256", default=None, metavar="HEX", help="Expected fingerprint of the signers file; keep it outside the repository")


def _add_people_parsers(sub: Any) -> None:
    review = sub.add_parser("review", help="Let people check a contract without reading it").add_subparsers(dest="action", required=True)
    receipt = sub.add_parser("receipt", help="Check a signed receipt and the files it is about").add_subparsers(dest="action", required=True)
    smt2 = sub.add_parser("smt2", help="Proofs in a form that any SMT solver can check").add_subparsers(dest="action", required=True)
    key = sub.add_parser("key", help="Ed25519 keys for reviewers and build systems").add_subparsers(dest="action", required=True)

    def command(group: Any, name: str, function: str, text: str) -> argparse.ArgumentParser:
        parser = group.add_parser(name, help=text)
        parser.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
        parser.set_defaults(func=_cmd_people, reply=function)
        return parser

    p = command(sub, "suggest", "suggest", "Guess loop invariants and measures, and keep those that Z3 can prove")
    p.add_argument("file", help="Path to .zeta file")
    p.add_argument("-o", "--out", default=None, help="Write the program with the suggestions to this new file, if it verifies")
    p.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-obligation Z3 timeout in ms")
    p.add_argument("--limit-ms", type=_positive_int, default=120_000, help="Time limit for the whole search in ms (default: 2 minutes)")

    p = command(review, "ask", "ask", "Write a page with the questions one reviewer has to answer")
    p.add_argument("file", help="Path to .zeta.spec file")
    p.add_argument("-o", "--out", default=None, help="Output page (default: <file>.review.html)")
    p.add_argument("--reviewer", default=None, metavar="NAME", help="Who will answer; needed together with --review")
    p.add_argument("--review", action="append", default=[], metavar="FILE", help="Earlier answers: only ask what they leave open (repeatable)")
    p.add_argument("--words", default=None, metavar="FILE", help="Readable names, units and codes (.zeta.words.json)")
    p.add_argument("--cases", default=None, metavar="FILE", help="Golden cases, used as realistic starting points")

    p = command(review, "words", "words", "Write an empty list of names, units and codes, to be filled in in everyday language")
    p.add_argument("file", help="Path to .zeta.spec file")
    p.add_argument("-o", "--out", default=None, help="Output file (default: <file>.zeta.words.json); never overwrites a file")

    p = command(review, "check", "check", "Hold the answers against the contract, near miss by near miss")
    p.add_argument("file", help="Path to .zeta.spec file")
    _add_review_options(p, required=True)
    p.add_argument("--plugin-timeout-ms", type=_positive_int, default=None, help="Time limit in ms (default: 10 minutes)")

    p = command(review, "diff", "diff", "Find the situations in which two contracts for the same functions disagree")
    p.add_argument("file", help="Path to the first .zeta.spec file (A)")
    p.add_argument("other", help="Path to the second .zeta.spec file (B)")
    p.add_argument("-o", "--out", default=None, help="Also write a page that asks what is right in these situations")
    p.add_argument("--review", action="append", default=[], metavar="FILE", help="Answers: count how many speak for each contract (repeatable)")
    p.add_argument("--words", default=None, metavar="FILE", help="Readable names, units and codes (.zeta.words.json)")
    p.add_argument("--cases", default=None, metavar="FILE", help="Golden cases, used as realistic starting points")

    p = command(review, "repair", "repair", "Search for a version of the contract that agrees with every answer")
    p.add_argument("file", help="Path to .zeta.spec file")
    p.add_argument("--review", action="append", default=[], required=True, metavar="FILE", help="The answers (repeatable)")
    p.add_argument("-o", "--out", default=None, help="Write the proposal to this new file, if there is exactly one")
    p.add_argument("--ask", default=None, metavar="FILE", help="If several versions remain, or none because a whole rule is missing, write a page with the questions that settle it")
    p.add_argument("--reviewer", default=None, metavar="NAME", help="Who will answer the questions of --ask")
    p.add_argument("--words", default=None, metavar="FILE", help="Readable names, units and codes (.zeta.words.json)")
    p.add_argument("--timeout-ms", type=_positive_int, default=None, help="Time limit for the search in ms (default: 2 minutes)")

    p = command(review, "sign", "sign_record", "Sign one reviewer's answers")
    p.add_argument("file", help="Path to .zeta.review.json file")
    p.add_argument("--key", required=True, metavar="FILE", help="The reviewer's private key")
    p.add_argument("--passphrase-env", default=None, metavar="ENV", help="Environment variable holding the private key passphrase")
    p.add_argument("--reviewer", required=True, metavar="NAME", help="Sign only this person's answers")
    p.add_argument("-o", "--out", default=None, help="Output file (default: sign in place)")

    p = command(review, "show", "show", "Print review records in plain text")
    p.add_argument("files", nargs="+", help="Path to .zeta.review.json files")

    p = command(receipt, "verify", "receipt_verify", "Follow the chain from an artifact back to the people who reviewed its contract")
    p.add_argument("file", help="Path to the JSON receipt")
    p.add_argument("--signers", required=True, metavar="FILE", help="Who may review and who may build; get it from somewhere safe")
    p.add_argument("--signers-sha256", default=None, metavar="HEX", help="Expected fingerprint of the signers file")
    p.add_argument("--artifact", required=True, metavar="FILE", help="The generated code that is about to be used")
    for label in ("spec", "lock", "impl"):
        p.add_argument(f"--{label}", default=None, metavar="FILE", help=f"Also compare the {label} file")
    p.add_argument("--review", action="append", default=[], metavar="FILE", help="Also check the signatures of these answers (repeatable)")
    p.add_argument("--sig", default=None, metavar="FILE", help="The signature (default: <receipt>.sig.json)")
    p.add_argument("--after", default=None, metavar="RECEIPT", help="The last receipt you accepted (with its .sig.json): fail if signed answers have disappeared since")

    p = command(smt2, "export", "smt2_export", "Write every proof obligation as an SMT-LIB2 file; a solver has to answer `unsat` to each")
    p.add_argument("file", help="Path to .zeta implementation file")
    p.add_argument("-o", "--out", required=True, metavar="DIR", help="A directory that does not exist yet or is empty")

    p = command(key, "new", "key_new", "Create a private key")
    p.add_argument("file", help="Where to write the private key; never overwrites a file")
    p.add_argument("--passphrase-env", default=None, metavar="ENV", help="Encrypt the private key using the passphrase in this environment variable")
    p = command(key, "show", "key_show", "Print the public key of a private key")
    p.add_argument("file", help="Path to the private key")
    p.add_argument("--passphrase-env", default=None, metavar="ENV", help="Environment variable holding the private key passphrase")


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="zeta",
        description="Verifyier-zeta v0.4: formal verification CLI for Zeta (.zeta / .zeta.spec)",
    )
    parser.add_argument("--json", action="store_true", default=False, help="Emit structured JSON output")

    sub = parser.add_subparsers(dest="subcommand", required=True)

    # audit
    p_audit = sub.add_parser("audit", help="Audit a .zeta.spec contract for contradictions and weakness")
    p_audit.add_argument("file", help="Path to .zeta.spec file")
    p_audit.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_audit.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-query Z3 timeout in ms")
    _add_plugin_options(p_audit, "audit")
    p_audit.set_defaults(func=_cmd_audit)

    # lock
    p_lock = sub.add_parser("lock", help="Generate canonical AST SHA-256 lockfile for a .zeta.spec")
    p_lock.add_argument("file", help="Path to .zeta.spec file")
    p_lock.add_argument("-o", "--out", default=None, help="Output lockfile path (default: <file>.zeta.lock.json)")
    p_lock.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_lock.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-query Z3 timeout in ms for the audit that plugins require")
    _add_plugin_options(p_lock, "lock")
    p_lock.set_defaults(func=_cmd_lock)

    # verify
    p_verify = sub.add_parser("verify", help="Formally verify a .zeta implementation with Z3")
    p_verify.add_argument("file", help="Path to .zeta file")
    p_verify.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_verify.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-obligation Z3 timeout in ms")
    _add_plugin_options(p_verify, "verify")
    p_verify.set_defaults(func=_cmd_verify)

    # monitor
    p_mon = sub.add_parser("monitor", help="Verify AST anticheat and exact contract lock integrity")
    p_mon.add_argument("--spec", required=True, help="Path to .zeta.spec file")
    p_mon.add_argument("--lock", required=True, help="Path to .zeta.lock.json file")
    p_mon.add_argument("--impl", required=True, help="Path to .zeta implementation file")
    p_mon.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_mon.add_argument("--cases", default=None, metavar="FILE", help="Also compare this golden case file with the lockfile")
    _add_review_options(p_mon)
    p_mon.set_defaults(func=_cmd_monitor)

    # build (verified-only Python/Rust/Cargo-crate/Wasm codegen)
    p_build = sub.add_parser("build", help="Emit Python, Rust, Cargo crate, or Wasm code ONLY after monitor + Z3 verify both pass")
    p_build.add_argument("--spec", required=True, help="Path to .zeta.spec file")
    p_build.add_argument("--lock", required=True, help="Path to .zeta.lock.json file")
    p_build.add_argument("--impl", required=True, help="Path to .zeta implementation file")
    p_build.add_argument("--target", required=True, choices=["python", "rust", "rust-crate", "wasm"], help="Target output format")
    p_build.add_argument("-o", "--out", default=None, help="Output file path (or crate directory for rust-crate)")
    p_build.add_argument("--nostd", dest="no_std", action="store_true", default=False, help="Emit `#![no_std]` Rust code (rust/rust-crate/wasm)")
    p_build.add_argument("--compile-check", action="store_true", default=False, help="Compile-check emitted code with rustc/python")
    p_build.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-obligation Z3 timeout in ms")
    p_build.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    _add_plugin_options(p_build, "build")
    p_build.add_argument("--receipt", default=None, metavar="FILE", help="Write a JSON verification receipt here (enables the receipt plugin)")
    p_build.add_argument("--receipt-md", default=None, metavar="FILE", help="Also write the receipt as Markdown")
    p_build.add_argument("--sign-key", default=None, metavar="FILE", help="Sign the receipt with the build system's private key (<receipt>.sig.json)")
    p_build.add_argument("--sign-key-passphrase-env", default=None, metavar="ENV", help="Environment variable holding the build signing key passphrase")
    p_build.set_defaults(func=_cmd_build)

    # run-agent (model-agnostic agent dispatch with circuit breaker)
    p_agent = sub.add_parser("run-agent", help="Run model-agnostic repair loop with anticheat & circuit breaker")
    p_agent.add_argument("--spec", required=True, help="Path to .zeta.spec file")
    p_agent.add_argument("--lock", required=True, help="Path to .zeta.lock.json file")
    p_agent.add_argument("--impl", required=True, help="Path to .zeta implementation file")
    p_agent.add_argument(
        "--agent-cmd",
        required=True,
        help="External command template supporting {spec_file} {lock_file} {impl_file} {feedback_json} {feedback_md} {iteration}",
    )
    p_agent.add_argument("--max-iters", type=_positive_int, default=5, help="Maximum verification iterations")
    p_agent.add_argument("--max-same-error", type=_positive_int, default=2, help="Trip breaker after N identical consecutive failures")
    p_agent.add_argument("--max-cheat-strikes", type=_positive_int, default=2, help="Trip breaker after N anticheat violations")
    p_agent.add_argument("--agent-timeout-s", type=_positive_int, default=60, help="Subprocess timeout per agent invocation")
    p_agent.add_argument("--work-dir", default=None, help="Directory for iteration feedback artifacts")
    p_agent.add_argument("--timeout-ms", type=_positive_int, default=5000, help="Per-obligation Z3 timeout in ms")
    p_agent.add_argument("--auto-suggest", action="store_true", default=False, help="Run Houdini loop invariant discovery (`zeta suggest`) and embed hints in feedback")
    p_agent.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit structured JSON output")
    p_agent.set_defaults(func=_cmd_run_agent)

    _add_people_parsers(sub)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if not hasattr(args, "json"):
        args.json = False
    try:
        return int(args.func(args))
    except (PluginConfigError, CasesError, ReviewError) as exc:
        rule = {CasesError: "CASES_INVALID", ReviewError: "REVIEW_INVALID"}.get(type(exc), "PLUGIN_CONFIG_INVALID")
        payload = {"command": args.subcommand, "status": "FAIL", "errors": [{"rule": rule, "message": str(exc)}]}
        _emit(payload, args.json, [f"[FAIL] {args.subcommand}: {rule}: {_printable(exc)}"])
        return 1
    except Exception as exc:  # fail closed, and keep --json output parseable for orchestrators
        traceback.print_exc(file=sys.stderr)
        message = f"{type(exc).__name__}: {exc}"
        payload = {"command": args.subcommand, "status": "FAIL", "errors": [{"rule": "INTERNAL_ERROR", "message": message}]}
        _emit(payload, args.json, [f"[FAIL] {args.subcommand}: internal error: {message}"])
        return 1


if __name__ == "__main__":
    sys.exit(main())

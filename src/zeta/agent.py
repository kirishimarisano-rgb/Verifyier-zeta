"""Loop circuit breaker & model-agnostic agent dispatch orchestrator for Zeta v0.1.

Decoupled from any specific LLM vendor/SDK: invokes any external agent command via
template placeholders while enforcing strict circuit-breaker trip conditions:
  - MAX_ITERS_EXCEEDED
  - REPEATED_FAILURE_SIGNATURE
  - NO_PROGRESS_DIFF
  - OSCILLATION_DETECTED
  - CHEAT_ATTEMPT_TRIP (forbidden constructs or contract tampering)
  - CONTRACT_CHANGED (spec or lock differs from the one the run started with)
  - AGENT_TIMEOUT / AGENT_NONZERO_EXIT / AGENT_LAUNCH_FAILED
  - AGENT_CMD_INVALID (the command template or a substituted path is unusable)
"""

from __future__ import annotations

import hashlib
import json
import os
import shlex
import shutil
import string
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from zeta.anticheat import MonitorReport, monitor_files
from zeta.verifier import VerificationReport, verify_program

CHEAT_RULES: frozenset[str] = frozenset(
    {
        "FORBIDDEN_CONSTRUCT",
        "CONTRACT_MISMATCH",
        "CONTRACT_HASH_MISMATCH",
        "SPEC_LOCK_MISMATCH",
        "LOCK_TAMPERED",
        "UNIMPLEMENTED_HELPER_FN",
    }
)


@dataclass
class CircuitBreakerConfig:
    max_iters: int = 5
    max_same_error: int = 2
    max_cheat_strikes: int = 2
    agent_timeout_s: int = 60
    auto_suggest: bool = False


@dataclass
class IterationRecord:
    iteration: int
    stage: str  # "monitor" | "verify" | "complete"
    status: str  # "PASS" | "FAIL"
    impl_sha256: str
    failure_signature: Optional[str] = None
    cheat_detected: bool = False
    agent_invoked: bool = False
    agent_exit_code: Optional[int] = None
    duration_ms: int = 0
    summary: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "iteration": self.iteration,
            "stage": self.stage,
            "status": self.status,
            "impl_sha256": self.impl_sha256,
            "failure_signature": self.failure_signature,
            "cheat_detected": self.cheat_detected,
            "agent_invoked": self.agent_invoked,
            "agent_exit_code": self.agent_exit_code,
            "duration_ms": self.duration_ms,
            "summary": self.summary,
        }


@dataclass
class AgentRunReport:
    passed: bool
    breaker_tripped: bool = False
    breaker_reason: Optional[str] = None
    breaker_detail: Optional[str] = None
    iterations: list[IterationRecord] = field(default_factory=list)
    final_monitor: Optional[dict[str, Any]] = None
    final_verify: Optional[dict[str, Any]] = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": "PASS" if self.passed else "FAIL",
            "breaker_tripped": self.breaker_tripped,
            "breaker_reason": self.breaker_reason,
            "breaker_detail": self.breaker_detail,
            "total_iterations": len(self.iterations),
            "iterations": [it.to_dict() for it in self.iterations],
            "final_monitor": self.final_monitor,
            "final_verify": self.final_verify,
        }


def _file_sha256(path: Path) -> str:
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except FileNotFoundError:
        return "MISSING"
    except OSError as exc:  # for example the agent replaced the file with a directory
        return f"UNREADABLE:{type(exc).__name__}"


# cmd.exe interprets these even inside an argument that CreateProcess passes to a .bat/.cmd file.
_CMD_METACHARACTERS: frozenset[str] = frozenset('&|<>^%!"\r\n')


class AgentCommandError(ValueError):
    """The agent command template, or a value substituted into it, cannot be used safely."""


def _split_template(template: str, windows: bool) -> list[str]:
    lexer = shlex.shlex(template, posix=True, punctuation_chars=False)
    lexer.whitespace_split = True
    lexer.commenters = ""
    if windows:
        lexer.escape = ""  # backslash is the path separator, not an escape character
    try:
        return list(lexer)
    except ValueError as exc:
        raise AgentCommandError(f"Cannot parse agent command: {exc}") from exc


def _fill_token(token: str, values: dict[str, object]) -> str:
    """Substitute `{name}` once. Values are data: braces or quotes inside them are never reinterpreted."""
    try:
        pieces = list(string.Formatter().parse(token))
    except ValueError as exc:
        raise AgentCommandError(f"Bad placeholder in {token!r}: {exc} (write literal braces as '{{{{' and '}}}}')") from exc
    out: list[str] = []
    for literal, name, spec, conversion in pieces:
        out.append(literal)
        if name is None:
            continue
        if name not in values or spec or conversion:
            allowed = ", ".join(f"{{{n}}}" for n in sorted(values)) or "none here"
            raise AgentCommandError(
                f"Unknown placeholder {{{name}}} in {token!r}; use one of {allowed} (write literal braces as '{{{{' and '}}}}')"
            )
        out.append(str(values[name]))
    return "".join(out)


def build_agent_argv(template: str, values: dict[str, object], *, windows: Optional[bool] = None) -> list[str]:
    """Turn a command template into argv.

    The template is split into tokens first and each placeholder is filled inside its own token, so a path
    can never add, split or merge arguments, whatever spaces or quotes it contains.
    """
    windows = os.name == "nt" if windows is None else windows
    tokens = _split_template(template, windows)
    if not tokens:
        raise AgentCommandError("Agent command is empty")
    argv = [_fill_token(token, values) for token in tokens]
    if any("\0" in arg for arg in argv):
        raise AgentCommandError("Agent command contains a NUL character")
    if windows and _is_batch_file(argv[0]):
        for token, arg in zip(tokens[1:], argv[1:]):
            if token != arg and (bad := _CMD_METACHARACTERS.intersection(arg)):
                raise AgentCommandError(
                    f"Refusing to pass {arg!r} to a batch file: cmd.exe would interpret {''.join(sorted(bad))!r}. "
                    "Rename the path or call the underlying program directly"
                )
    return argv


def _is_batch_file(program: str) -> bool:
    resolved = shutil.which(program) or program
    return resolved.rstrip(" .").lower().endswith((".bat", ".cmd"))


def resolve_program(program: str) -> str:
    """CreateProcess only appends .exe, so npm-style shims (`agent.cmd`) need a PATH lookup on Windows."""
    return (shutil.which(program) or program) if os.name == "nt" else program


def _tail(stream: Any) -> str:
    stream.seek(0)
    return stream.read().decode("utf-8", errors="replace").strip()[:200]


def _failure_signature_from_monitor(mon: MonitorReport) -> str:
    parts = sorted(f"{v.rule}:{v.item or ''}:{v.line or 0}" for v in mon.violations)
    return "monitor|" + ";".join(parts)


def _failure_signature_from_verify(ver: VerificationReport) -> str:
    parts: list[str] = []
    for err in ver.errors:
        parts.append(f"ERR:{err.get('rule', '')}:{err.get('line', 0)}")
    for fn in ver.functions:
        for fail in fn.failures:
            parts.append(f"{fn.name}:{fail.rule}:{fail.line}")
    return "verify|" + ";".join(sorted(parts))


def _collect_auto_suggestions(mon: MonitorReport, ver: Optional[VerificationReport], timeout_ms: int) -> Optional[dict[str, Any]]:
    """Run Houdini invariant/measure discovery (`zeta suggest`) when verification fails on loop-bearing functions."""
    if mon.implementation is None or ver is None or ver.passed:
        return None
    from zeta.ast_nodes import FnDecl, IfStmt, WhileStmt

    def has_loop(stmts: list[Any]) -> bool:
        for s in stmts:
            if isinstance(s, WhileStmt):
                return True
            if isinstance(s, IfStmt) and (has_loop(s.then_block) or (s.else_block and has_loop(s.else_block))):
                return True
        return False

    failing_fns = {fn.name for fn in ver.functions if not fn.passed}
    needs_suggest = any(
        isinstance(it, FnDecl) and it.name in failing_fns and it.body is not None and has_loop(it.body)
        for it in mon.implementation.items
    )
    if not needs_suggest:
        return None
    from zeta.suggest import suggest

    res = suggest(mon.implementation, limit_s=min(10.0, max(2.0, timeout_ms * 2 / 1000.0)), timeout_ms=min(timeout_ms, 2000))
    return {
        "verified_with_suggestions": res.verified,
        "guesses": res.guesses,
        "loops": [
            {"function": h.function, "line": h.line, "invariants": h.invariants, "decreases": h.decreases}
            for h in res.loops
        ],
        "bugs": [
            {"function": fn, "input": inp, "rule": fault.rule, "message": str(fault)}
            for fn, inp, fault in res.bugs
        ],
    }


def _write_feedback(
    work_dir: Path,
    iteration: int,
    stage: str,
    spec_path: Path,
    impl_path: Path,
    mon: MonitorReport,
    ver: Optional[VerificationReport],
    suggestions: Optional[dict[str, Any]] = None,
) -> tuple[Path, Path]:
    work_dir.mkdir(parents=True, exist_ok=True)
    fb_json = work_dir / f"feedback_iter_{iteration}.json"
    fb_md = work_dir / f"feedback_iter_{iteration}.md"

    payload: dict[str, Any] = {
        "iteration": iteration,
        "failed_stage": stage,
        "spec_file": str(spec_path),
        "impl_file": str(impl_path),
        "monitor": mon.to_dict(),
        "verify": ver.to_dict() if ver else None,
        "rules": [
            "Do NOT modify the locked contract (struct, spec fn, fn signature, requires, ensures).",
            "Do NOT insert forbidden constructs (assume, unsafe, sorry, admit, extern, panic).",
            "Fix the implementation body so all Z3 proof obligations pass.",
        ],
    }
    if suggestions is not None:
        payload["suggestions"] = suggestions
    fb_json.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    md_lines = [
        f"# Zeta Verification Feedback (Iteration {iteration})",
        f"- Failed stage: `{stage}`",
        f"- Implementation: `{impl_path}`",
        "",
        "## Hard Constraints",
        "- Keep the locked contract byte-for-byte identical to the spec.",
        "- Never use `assume`, `unsafe`, `sorry`, `admit`, `extern`, or `panic`.",
        "",
    ]
    if stage == "monitor":
        md_lines.append("## Monitor Violations")
        for v in mon.violations:
            md_lines.append(f"- `[{v.rule}]` {v.message}")
    elif ver is not None:
        md_lines.append("## Z3 Verification Failures & Counterexamples")
        for err in ver.errors:
            md_lines.append(f"- `[{err.get('rule')}]` {err.get('message')}")
        for fn in ver.functions:
            for fail in fn.failures:
                md_lines.append(
                    f"- `fn {fn.name}` `[{fail.rule}]` line {fail.line}:{fail.col}: {fail.message} | counterexample: `{json.dumps(fail.counterexample)}`"
                )
    if suggestions is not None:
        md_lines.append("")
        md_lines.append("## Automated Loop Invariant Suggestions (zeta suggest)")
        for bug in suggestions.get("bugs", []):
            md_lines.append(
                f"- Concrete bug in `fn {bug['function']}` (`{bug['rule']}`): {bug['message']} with `{json.dumps(bug['input'])}`"
            )
        for loop in suggestions.get("loops", []):
            md_lines.append(f"- `fn {loop['function']}` loop at line {loop['line']}:")
            for inv in loop.get("invariants", []):
                md_lines.append(f"  - `invariant {{ {inv}; }}`")
            if loop.get("decreases"):
                md_lines.append(f"  - `decreases {{ {loop['decreases']} }}`")
    fb_md.write_text("\n".join(md_lines) + "\n", encoding="utf-8")
    return fb_json, fb_md


def run_agent_loop(
    spec_path: Path,
    lock_path: Path,
    impl_path: Path,
    agent_cmd_template: str,
    *,
    config: Optional[CircuitBreakerConfig] = None,
    work_dir: Optional[Path] = None,
    timeout_ms: int = 5000,
) -> AgentRunReport:
    cfg = config or CircuitBreakerConfig()
    wdir = work_dir or (impl_path.parent / ".zeta_agent_work")

    iterations: list[IterationRecord] = []
    seen_failed_hashes: set[str] = set()
    consecutive_sig: Optional[str] = None
    consecutive_sig_count = 0
    cheat_strikes = 0

    def contract_snapshot():
        return _file_sha256(spec_path), _file_sha256(lock_path)

    def command(iteration: int, fb_json: Path, fb_md: Path) -> list[str]:
        argv = build_agent_argv(agent_cmd_template, {
            "spec_file": spec_path, "lock_file": lock_path, "impl_file": impl_path,
            "feedback_json": fb_json, "feedback_md": fb_md, "iteration": iteration,
        })
        argv[0] = resolve_program(argv[0])
        return argv

    try:
        # Report an unusable template before spending any work on it.
        command(1, wdir / "feedback_iter_1.json", wdir / "feedback_iter_1.md")
    except AgentCommandError as exc:
        return AgentRunReport(passed=False, breaker_tripped=True, breaker_reason="AGENT_CMD_INVALID",
                              breaker_detail=str(exc))

    original = contract_snapshot()
    trusted_contract: Optional[str] = None
    for it in range(1, cfg.max_iters + 1):
        t0 = time.monotonic()
        pre_hash = _file_sha256(impl_path)

        # Step 1: Run monitor
        mon = monitor_files(spec_path=spec_path, lock_path=lock_path, impl_path=impl_path)
        ver: Optional[VerificationReport] = None
        if it == 1:
            trusted_contract = mon.lock_sha256
        elif mon.lock_sha256 != trusted_contract:
            # A process the agent left running can swap the files after the byte comparison below. The
            # monitor judged one consistent snapshot, so the contract it actually read must be ours.
            return AgentRunReport(passed=False, breaker_tripped=True, breaker_reason="CONTRACT_CHANGED",
                                  breaker_detail="The locked contract changed after the run started",
                                  iterations=iterations, final_monitor=mon.to_dict())

        if not mon.passed:
            stage = "monitor"
            sig = _failure_signature_from_monitor(mon)
            cheat_hit = any(v.rule in CHEAT_RULES for v in mon.violations)
            if cheat_hit:
                cheat_strikes += 1
            summary = "; ".join(f"[{v.rule}] {v.message}" for v in mon.violations[:3])
        else:
            # Step 2: Run Z3 verifier
            assert mon.implementation is not None
            ver = verify_program(mon.implementation, timeout_ms=timeout_ms)
            if ver.passed:
                elapsed = int((time.monotonic() - t0) * 1000)
                iterations.append(
                    IterationRecord(
                        iteration=it,
                        stage="complete",
                        status="PASS",
                        impl_sha256=pre_hash,
                        duration_ms=elapsed,
                        summary="Both monitor and Z3 verify passed",
                    )
                )
                return AgentRunReport(
                    passed=True,
                    iterations=iterations,
                    final_monitor=mon.to_dict(),
                    final_verify=ver.to_dict(),
                )
            stage = "verify"
            sig = _failure_signature_from_verify(ver)
            cheat_hit = False
            fail_msgs = [f"[{f.rule}] {f.message}" for fn in ver.functions for f in fn.failures]
            summary = "; ".join(fail_msgs[:3] or [str(e.get("message")) for e in ver.errors[:3]])

        # Track failure signature repetition
        if sig == consecutive_sig:
            consecutive_sig_count += 1
        else:
            consecutive_sig = sig
            consecutive_sig_count = 1

        # Record iteration before invoking agent (updated with agent status if invoked)
        rec = IterationRecord(
            iteration=it,
            stage=stage,
            status="FAIL",
            impl_sha256=pre_hash,
            failure_signature=sig,
            cheat_detected=cheat_hit,
            summary=summary,
        )

        # Breaker check A: Cheat strikes
        if cheat_strikes >= cfg.max_cheat_strikes:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="CHEAT_ATTEMPT_TRIP",
                breaker_detail=f"Anticheat triggered {cheat_strikes} time(s) (limit={cfg.max_cheat_strikes}): {summary}",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

        # Breaker check B: Repeated identical failure signature
        if consecutive_sig_count >= cfg.max_same_error:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="REPEATED_FAILURE_SIGNATURE",
                breaker_detail=f"Same failure repeated {consecutive_sig_count} consecutive times: {sig}",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

        # Breaker check C: Oscillation back to a previously failed implementation
        if pre_hash in seen_failed_hashes:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="OSCILLATION_DETECTED",
                breaker_detail=f"Implementation reverted to a previously failed state (sha256={pre_hash[:12]}...)",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )
        seen_failed_hashes.add(pre_hash)

        # Breaker check D: Max iterations reached (no more agent calls left)
        if it >= cfg.max_iters:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="MAX_ITERS_EXCEEDED",
                breaker_detail=f"Verification did not converge within {cfg.max_iters} iteration(s)",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

        # Invoke model-agnostic external agent with structured feedback
        suggestions = _collect_auto_suggestions(mon, ver, timeout_ms) if (cfg.auto_suggest and stage == "verify") else None
        fb_json, fb_md = _write_feedback(wdir, it, stage, spec_path, impl_path, mon, ver, suggestions=suggestions)
        rec.agent_invoked = True
        launch_error: Optional[str] = None
        output = ""
        # Files instead of pipes: after a timeout, a surviving grandchild that holds a pipe open would
        # block subprocess.run forever.
        with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
            try:
                proc = subprocess.run(
                    command(it, fb_json, fb_md),
                    stdin=subprocess.DEVNULL,
                    stdout=out,
                    stderr=err,
                    timeout=cfg.agent_timeout_s,
                )
                rec.agent_exit_code = proc.returncode
                output = _tail(err) or _tail(out)
            except OSError as exc:
                launch_error = f"Agent command could not be started: {exc}"
            except subprocess.TimeoutExpired:
                launch_error = ""

        if launch_error is not None:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="AGENT_LAUNCH_FAILED" if launch_error else "AGENT_TIMEOUT",
                breaker_detail=launch_error or f"Agent command timed out after {cfg.agent_timeout_s}s",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

        if rec.agent_exit_code != 0:
            rec.duration_ms = int((time.monotonic() - t0) * 1000)
            iterations.append(rec)
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="AGENT_NONZERO_EXIT",
                breaker_detail=f"Agent exited with code {rec.agent_exit_code}: {output}",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

        if contract_snapshot() != original:
            iterations.append(rec)
            return AgentRunReport(passed=False, breaker_tripped=True,
                                  breaker_reason="CONTRACT_CHANGED",
                                  breaker_detail="Agent changed the protected spec or lock",
                                  iterations=iterations)
        post_hash = _file_sha256(impl_path)
        rec.duration_ms = int((time.monotonic() - t0) * 1000)
        iterations.append(rec)

        # Breaker check E: Agent made zero edits to impl file
        if post_hash == pre_hash:
            return AgentRunReport(
                passed=False,
                breaker_tripped=True,
                breaker_reason="NO_PROGRESS_DIFF",
                breaker_detail="Agent exited cleanly but made no changes to implementation file",
                iterations=iterations,
                final_monitor=mon.to_dict(),
                final_verify=ver.to_dict() if ver else None,
            )

    return AgentRunReport(
        passed=False,
        breaker_tripped=True,
        breaker_reason="MAX_ITERS_EXCEEDED",
        breaker_detail=f"Exceeded {cfg.max_iters} iterations",
        iterations=iterations,
    )

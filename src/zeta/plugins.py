"""Plugin bus: extra checks that can only make a verdict stricter.

The bus is monotonic by construction. A plugin never sees the core verdict object: it receives copies and
returns findings, and `PluginSession.passed` is ANDed with the core verdict by the caller. There is no
return value, flag or file through which a plugin could turn a failure into a pass, relax a contract or
skip a gate. Crashes, timeouts, malformed answers, undecided solver queries and touched input files fail.

Two kinds of plugin exist:
  - built-in, enabled by name (`--plugin`) or profile (`--profile deep`). registry.py lists them; their
    modules, and this one, load on first use, so a run without plugins costs nothing extra.
  - external (`--external-plugin CMD`): a subprocess that reads one JSON snapshot on stdin and prints one
    JSON verdict. It runs outside the trusted code base; its PASS proves nothing and only means "no objection".
"""

from __future__ import annotations

import copy
import hashlib
import importlib
import json
import os
import signal
import stat
import subprocess
import sys
import tempfile
import time
import traceback
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, Any, Callable, Iterable, Optional

from zeta.agent import AgentCommandError, build_agent_argv, resolve_program
from zeta.anticheat import extract_contract_surface
from zeta.ast_nodes import Program
from zeta.cases import GoldenCases, load_cases, strict_json
from zeta.registry import COMPANIONS, CONTRACT_PLUGINS, IMPLEMENTATION_PLUGINS, PLUGINS, PROFILES, PluginConfigError, plugins_for
from zeta.typecheck import typecheck_program

if TYPE_CHECKING:
    from zeta.review import ReviewRequest

PLUGIN_SCHEMA_VERSION = "zeta-plugin-v0.2"
SEVERITIES = ("ERROR", "WARNING", "INFO")
MAX_PLUGIN_OUTPUT = 4 * 1024 * 1024
MAX_PLUGIN_FINDINGS = 1000


class Budget:
    """Wall-clock allowance. Every solver call and subprocess of a plugin takes its timeout from here."""

    def __init__(self, timeout_ms: float) -> None:
        self._deadline = time.monotonic() + timeout_ms / 1000

    def left_ms(self) -> int:
        return max(0, int((self._deadline - time.monotonic()) * 1000))

    def share(self, parts: int) -> Budget:
        """An equal slice of what is left, so one hard function cannot starve the others."""
        return Budget(self.left_ms() / max(1, parts))


@dataclass
class Finding:
    severity: str  # "ERROR" blocks; "WARNING" and "INFO" only inform
    rule: str
    message: str
    function: Optional[str] = None
    line: Optional[int] = None
    col: Optional[int] = None
    evidence: Any = None

    def to_dict(self) -> dict[str, Any]:
        optional = {"function": self.function, "line": self.line, "col": self.col, "evidence": self.evidence}
        return {"severity": self.severity, "rule": self.rule, "message": self.message,
                **{key: value for key, value in optional.items() if value is not None}}


@dataclass
class PluginOutput:
    """What a built-in plugin returns. There is deliberately no field for a verdict."""

    findings: list[Finding] = field(default_factory=list)
    details: dict[str, Any] = field(default_factory=dict)
    code: str = ""  # build plugins only: text appended after the verified code


@dataclass
class PluginResult:
    name: str
    passed: bool
    findings: list[Finding] = field(default_factory=list)
    details: dict[str, Any] = field(default_factory=dict)
    duration_ms: int = 0
    skipped: bool = False
    code: str = ""

    @property
    def status(self) -> str:
        return "SKIPPED" if self.skipped else "PASS" if self.passed else "FAIL"

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "status": self.status, "duration_ms": self.duration_ms,
                "findings": [f.to_dict() for f in self.findings], "details": self.details}


@dataclass(frozen=True)
class PluginContext:
    """Private copies of everything a built-in plugin may look at."""

    command: str
    program: Program  # the contract: the spec, or for `zeta verify` the implementation file
    budget: Budget
    cases: Optional[GoldenCases] = None
    data: dict[str, Any] = field(default_factory=dict)
    review: Optional[ReviewRequest] = None
    proof_checker: Optional[str] = None


@dataclass(frozen=True)
class PluginConfig:
    plugins: tuple[str, ...] = ()
    profile: str = "fast"
    external: tuple[str, ...] = ()
    timeout_ms: int = 5000  # for each plugin on its own
    cases_path: Optional[Path] = None
    receipt_path: Optional[Path] = None
    receipt_md_path: Optional[Path] = None
    review_paths: tuple[Path, ...] = ()
    reviewers: Optional[int] = None
    signers_path: Optional[Path] = None
    signers_sha256: Optional[str] = None
    sign_key_path: Optional[Path] = None  # signs the receipt
    sign_key_passphrase_env: Optional[str] = None
    slow_timeout_ms: int = 600_000  # for plugins that are marked as slow
    proof_checker: Optional[str] = None  # the program that has to accept every proof of wp-cross-check

    def limit_ms(self, name: str) -> int:
        return self.slow_timeout_ms if PLUGINS[name].slow else self.timeout_ms

    def load_review(self) -> Optional[ReviewRequest]:
        if not self.review_paths:
            return None
        from zeta.review import ReviewRequest

        return ReviewRequest.load(self.review_paths, self.reviewers, self.signers_path, self.signers_sha256)

    def names(self, command: str) -> list[str]:
        """The built-in plugins to run, in registry order. Raises instead of ignoring a request."""
        if self.profile not in PROFILES:
            raise PluginConfigError(f"Unknown profile {self.profile!r}; use one of {', '.join(PROFILES)}")
        available = plugins_for(command)
        wanted = set(self.plugins)
        for name in self.plugins:
            if name not in available:
                raise PluginConfigError(f"Plugin {name!r} is not available for 'zeta {command}'; use one of {', '.join(available)}")
        if self.profile == "deep":
            wanted |= {name for name in available if PLUGINS[name].deep}
        for implied, path in (("golden-cases", self.cases_path), ("receipt", self.receipt_path), ("receipt", self.receipt_md_path),
                              ("human-review", next(iter(self.review_paths), None)), ("wp-cross-check", self.proof_checker)):
            if path is not None:
                if implied not in available:
                    raise PluginConfigError(f"{path}: plugin {implied!r} is not available for 'zeta {command}'")
                wanted.add(implied)
        if "golden-cases" in wanted and self.cases_path is None:
            raise PluginConfigError("Plugin 'golden-cases' needs a case file: --cases <file.zeta.cases.json>")
        if "human-review" in wanted and not self.review_paths:
            raise PluginConfigError("Plugin 'human-review' needs the answers of a reviewer: --review <file.zeta.review.json>")
        if "human-review" not in wanted and (self.reviewers is not None or self.signers_path is not None):
            raise PluginConfigError("--reviewers and --signers need the answers of a reviewer: --review <file.zeta.review.json>")
        if self.signers_sha256 is not None and self.signers_path is None:
            raise PluginConfigError("--signers-sha256 needs a signers file: --signers <file>")
        if self.sign_key_path is not None and "receipt" not in wanted:
            raise PluginConfigError("--sign-key signs a receipt: add --receipt <file>")
        for name in [n for n in wanted if n in COMPANIONS]:
            wanted.update(COMPANIONS[name])
        return [name for name in PLUGINS if name in wanted]

    def active(self, command: str) -> bool:
        return bool(self.names(command) or self.external)


def _crash(rule: str, message: str) -> PluginOutput:
    return PluginOutput([Finding("ERROR", rule, message)])


def _run_guarded(name: str, timeout_ms: int, body: Callable[[Budget], PluginOutput]) -> PluginResult:
    """Run one built-in plugin and turn every way it can go wrong into a blocking finding."""
    start = time.monotonic()
    try:
        output = body(Budget(timeout_ms))
        if not isinstance(output, PluginOutput) or not all(
                isinstance(f, Finding) and f.severity in SEVERITIES for f in output.findings):
            output = _crash("PLUGIN_BAD_RESULT", f"Plugin '{name}' did not return a list of findings")
    except (Exception, SystemExit) as exc:  # `sys.exit(0)` inside a plugin must not become exit code 0
        traceback.print_exc(file=sys.stderr)
        output = _crash("PLUGIN_CRASHED", f"Plugin '{name}' raised {type(exc).__name__}: {exc}")
    elapsed = int((time.monotonic() - start) * 1000)
    if elapsed > timeout_ms:
        output.findings.append(Finding("ERROR", "PLUGIN_TIMEOUT", f"Plugin '{name}' exceeded its time budget after {elapsed} ms"))
    passed = not any(f.severity == "ERROR" for f in output.findings)
    return PluginResult(name, passed, output.findings, output.details, elapsed, code=output.code if passed else "")


# ---------------------------------------------------------------------------
# External plugins
# ---------------------------------------------------------------------------

_FINDING_KEYS = {"severity": str, "rule": str, "message": str, "function": str, "line": int, "col": int, "evidence": object}


def parse_plugin_verdict(raw: bytes) -> tuple[bool, list[Finding]]:
    """Read `{"status": "PASS"|"FAIL", "findings": [...]}`. Raises ValueError on anything else."""
    document = strict_json(raw.decode("utf-8"), allow_floats=True)
    if not isinstance(document, dict) or document.keys() != {"status", "findings"}:
        raise ValueError("the verdict must be an object with exactly the keys status and findings")
    if document["status"] not in ("PASS", "FAIL"):
        raise ValueError("status must be \"PASS\" or \"FAIL\"")
    if not isinstance(document["findings"], list) or len(document["findings"]) > MAX_PLUGIN_FINDINGS:
        raise ValueError(f"findings must be a list of at most {MAX_PLUGIN_FINDINGS} entries")
    findings = []
    for entry in document["findings"]:
        if not isinstance(entry, dict) or not {"rule", "message"} <= entry.keys() <= _FINDING_KEYS.keys():
            raise ValueError(f"a finding needs rule and message, and may have {', '.join(sorted(_FINDING_KEYS))}")
        for key, value in entry.items():
            if not isinstance(value, _FINDING_KEYS[key]) or (_FINDING_KEYS[key] is int and isinstance(value, bool)):
                raise ValueError(f"finding key {key!r} has the wrong type")
        finding = Finding(**{"severity": "ERROR", **entry})
        if finding.severity not in SEVERITIES:
            raise ValueError(f"severity must be one of {', '.join(SEVERITIES)}")
        findings.append(finding)
    # An ERROR finding blocks even next to "PASS": of two contradictory statements the stricter one counts.
    passed = document["status"] == "PASS" and not any(f.severity == "ERROR" for f in findings)
    if not passed and not any(f.severity == "ERROR" for f in findings):
        findings.append(Finding("ERROR", "PLUGIN_REPORTED_FAIL", "The external plugin reported FAIL"))
    return passed, findings


def _kill_tree(proc: subprocess.Popen) -> None:
    """Stop the plugin and, where the platform lets us find them, the processes it started."""
    if os.name == "nt":
        if proc.poll() is None:
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True, timeout=10)
    else:
        try:
            os.killpg(proc.pid, signal.SIGKILL)  # start_new_session made it a group leader
        except (ProcessLookupError, PermissionError):
            pass
    if proc.poll() is None:
        proc.kill()
    try:
        proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        pass  # held by the operating system or a security product; the verdict is a failure either way


def _execute(argv: list[str], payload: bytes, timeout_ms: int) -> tuple[Optional[int], bytes, str, Optional[Finding]]:
    """Run argv without a shell. Files replace pipes: a full or inherited pipe can block past any timeout."""
    with tempfile.TemporaryFile() as stdin, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        stdin.write(payload)
        stdin.seek(0)
        deadline = time.monotonic() + timeout_ms / 1000
        try:
            proc = subprocess.Popen(argv, stdin=stdin, stdout=out, stderr=err, start_new_session=os.name != "nt")
        except (OSError, ValueError) as exc:
            return None, b"", "", Finding("ERROR", "PLUGIN_LAUNCH_FAILED", f"External plugin could not be started: {exc}")
        problem: Optional[Finding] = None
        try:
            while problem is None:
                left = deadline - time.monotonic()
                try:
                    proc.wait(timeout=max(0.0, min(left, 0.1)))
                    break
                except subprocess.TimeoutExpired:
                    if left <= 0:
                        problem = Finding("ERROR", "PLUGIN_TIMEOUT", f"External plugin did not finish within {timeout_ms} ms")
                    elif os.fstat(out.fileno()).st_size + os.fstat(err.fileno()).st_size > 2 * MAX_PLUGIN_OUTPUT:
                        problem = Finding("ERROR", "PLUGIN_BAD_OUTPUT", "External plugin printed too much output")
        finally:
            _kill_tree(proc)
        out.seek(0)
        err.seek(0)
        output = out.read(MAX_PLUGIN_OUTPUT + 1)
        if problem is None and len(output) > MAX_PLUGIN_OUTPUT:
            problem = Finding("ERROR", "PLUGIN_BAD_OUTPUT", f"External plugin printed more than {MAX_PLUGIN_OUTPUT} bytes")
        return proc.poll(), output, err.read(2000).decode("utf-8", "replace").strip()[:200], problem


def run_external(command: str, payload: bytes, timeout_ms: int) -> tuple[bool, list[Finding]]:
    try:
        argv = build_agent_argv(command, {})
    except AgentCommandError as exc:
        return False, [Finding("ERROR", "PLUGIN_CMD_INVALID", str(exc))]
    argv[0] = resolve_program(argv[0])
    code, output, stderr, problem = _execute(argv, payload, timeout_ms)
    if problem is not None:
        return False, [problem]
    try:
        passed, findings = parse_plugin_verdict(output)
    except ValueError as exc:
        passed, findings = False, []
        if code == 0:
            findings.append(Finding("ERROR", "PLUGIN_BAD_OUTPUT", f"External plugin did not print a valid verdict: {exc}"))
    if code != 0:
        passed = False
        findings.append(Finding("ERROR", "PLUGIN_NONZERO_EXIT", f"External plugin exited with code {code}: {stderr}"))
    return passed, findings


# ---------------------------------------------------------------------------
# One command's plugin run
# ---------------------------------------------------------------------------


def _as_read(data: bytes) -> str:
    """The text Path.read_text() yields for these bytes: UTF-8 with universal newlines."""
    return data.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")


def _read_or_none(path: Path) -> Optional[bytes]:
    try:
        return path.read_bytes()
    except OSError:
        return None


def _output_snapshot(path: Path) -> tuple[bytes, int] | None:
    """Contents and permission bits. Only absence counts as None. Never read a directory, link or special file."""
    try:
        mode = path.lstat().st_mode
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(mode):
        raise OSError(f"Not a regular output file: {path}")
    return path.read_bytes(), stat.S_IMODE(mode)


def _restore_output(path: Path, before: tuple[bytes, int] | None) -> str:
    try:
        if path.is_dir() and not path.is_symlink():
            path.rmdir()  # Never recursively delete contents supplied by another process.
        else:
            path.unlink(missing_ok=True)
        if before is not None:
            data, mode = before
            # Private until complete, so a restricted file is never readable by others in between.
            with open(path, "xb", opener=lambda name, flags: os.open(name, flags, 0o600)) as stream:
                stream.write(data)
            path.chmod(mode)
    except OSError as exc:
        return f"could not restore output: {exc}"
    return "the change was undone"


class PluginSession:
    """Runs the enabled plugins of one zeta command and watches the files its verdict is about.

    `sources` maps a label to (path, text the core actually judged). A file that no longer matches, at the
    start or after any plugin, fails the session.
    """

    def __init__(self, config: PluginConfig, command: str, sources: dict[str, tuple[Path, str]],
                 outputs: Iterable[Path] = (), cases: Optional[GoldenCases] = None, review: Optional[ReviewRequest] = None) -> None:
        self.config, self.command = config, command
        self.names = config.names(command)
        self.cases = load_cases(config.cases_path) if cases is None and config.cases_path is not None else cases
        self.review = config.load_review() if review is None else review
        self.results: list[PluginResult] = []
        self._outputs = tuple(outputs)
        self._texts = {label: text for label, (_, text) in sources.items()}
        self._files: dict[str, tuple[Path, Optional[bytes]]] = {
            label: (path, _read_or_none(path)) for label, (path, _) in sources.items()}
        if self.cases is not None:
            self._files["cases"] = (self.cases.path, self.cases.data)
        if self.review is not None:
            self._files.update(self.review.files())
        stale = [label for label, text in self._texts.items() if not self._matches(self._files[label][1], text)]
        self._reported = set(stale)
        if stale:
            self._report_changed(stale, "between the core check and the plugin run")

    @staticmethod
    def _matches(data: Optional[bytes], text: str) -> bool:
        try:
            return data is not None and _as_read(data) == text
        except UnicodeDecodeError:
            return False

    @property
    def passed(self) -> bool:
        return all(result.passed for result in self.results)

    def sha256(self, label: str) -> Optional[str]:
        """Digest of the exact bytes whose text the core judged."""
        entry = self._files.get(label)
        return hashlib.sha256(entry[1]).hexdigest() if entry is not None and entry[1] is not None else None

    def _report_changed(self, labels: list[str], when: str) -> None:
        names = ", ".join(f"{label} ({self._files[label][0].name})" for label in labels)
        self.results.append(PluginResult("input-guard", False, [
            Finding("ERROR", "INPUT_CHANGED", f"Input file changed {when}: {names}")]))

    def check_inputs(self, when: str = "while plugins were running") -> None:
        changed = [label for label, (path, data) in self._files.items()
                   if label not in self._reported and _read_or_none(path) != data]
        if changed:
            self._reported.update(changed)
            self._report_changed(changed, when)

    def skip(self, reason: str) -> None:
        """Record the plugins that did not run because something before them already failed."""
        done = {result.name for result in self.results}
        for name in [n for n in [*self.names, *self._external_names()] if n not in done]:
            self.results.append(PluginResult(name, False, [Finding("INFO", "PLUGIN_SKIPPED", reason)], skipped=True))

    def _external_names(self) -> list[str]:
        return [f"external[{i}]" for i in range(1, len(self.config.external) + 1)]

    def run_builtin(self, name: str, program: Program, **data: Any) -> PluginResult:
        def body(budget: Budget) -> PluginOutput:
            private = copy.deepcopy(program)
            typecheck_program(private)
            module, function = PLUGINS[name].target.split(":")
            return getattr(importlib.import_module(module), function)(
                PluginContext(self.command, private, budget, self.cases, data, self.review, self.config.proof_checker))

        result = _run_guarded(name, self.config.limit_ms(name), body)
        self.results.append(result)
        return result

    def run_contract_plugins(self, program: Program) -> None:
        for name in CONTRACT_PLUGINS:
            if name in self.names:
                self.run_builtin(name, program)

    def run_implementation_plugins(self, program: Program) -> None:
        for name in IMPLEMENTATION_PLUGINS:
            if name in self.names:
                self.run_builtin(name, program)

    def run_external_plugins(self, contract: Program, report: dict[str, Any], artifact: Optional[dict[str, str]] = None) -> None:
        if not self.config.external:
            return
        files = {label: {"name": path.name, "sha256": self.sha256(label), "text": self._texts.get(label)}
                 for label, (path, _) in self._files.items() if label != "cases"}
        if self.review is not None:
            for label, (_, data) in self.review.files().items():
                files[label]["text"] = data.decode("utf-8-sig")
        if self.cases is not None:
            files["cases"] = {"name": self.cases.path.name, "sha256": self.sha256("cases"),
                              "text": self.cases.data.decode("utf-8-sig")}
        payload = json.dumps({
            "schema_version": PLUGIN_SCHEMA_VERSION, "command": self.command, "timeout_ms": self.config.timeout_ms,
            "files": files, "contract": extract_contract_surface(contract)[0], "report": report,
            **({"artifact": artifact} if artifact is not None else {}),
        }, ensure_ascii=True).encode("ascii")
        for name, command in zip(self._external_names(), self.config.external):
            try:
                snapshots = {path: _output_snapshot(path) for path in self._outputs}
            except OSError as exc:
                self.results.append(PluginResult(name, False, [
                    Finding("ERROR", "PLUGIN_OUTPUT_UNREADABLE", f"Cannot snapshot output: {exc}")]))
                continue
            start = time.monotonic()
            passed, findings = run_external(command, payload, self.config.timeout_ms)
            for path, before in snapshots.items():
                try:
                    now = _output_snapshot(path)
                    if (now and now[0]) == (before and before[0]):
                        continue
                except OSError:
                    pass  # An unreadable replacement also vetoes the build.
                passed = False
                restoration = _restore_output(path, before)
                findings.append(Finding("ERROR", "PLUGIN_WROTE_OUTPUT",
                                        f"External plugin changed the output file {path.name}; {restoration}"))
            self.results.append(PluginResult(name, passed, findings, {"command": command}, int((time.monotonic() - start) * 1000)))
            self.check_inputs(f"while {name} was running")

    def failed_names(self) -> str:
        return ", ".join(result.name for result in self.results if not result.passed and not result.skipped)

    def to_list(self) -> list[dict[str, Any]]:
        return [result.to_dict() for result in self.results]

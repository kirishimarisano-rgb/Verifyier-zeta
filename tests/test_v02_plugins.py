"""v0.2: plugin bus, contract plugins, golden cases, receipts and entry guards.

The common theme is monotonicity: whatever a plugin does, a failing command stays failed and no file appears.
External plugins are real subprocesses; guards are run with Python and with a rustc-built executable.
"""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

import pytest
import z3

import zeta.cli as cli
import zeta.contract_checks as contract_checks
from zeta.anticheat import _canon_expr, lock_spec_file, monitor_files
from zeta.ast_nodes import FnDecl, SpecFnDecl
from zeta.cases import load_cases
from zeta.codegen import build_verified
from zeta.parser import parse_source, read_source
from zeta.plugins import PluginConfig, PluginOutput, PluginSession, parse_plugin_verdict
from zeta.pretty import format_expr
from zeta.registry import BUILTIN_PLUGINS, CasesError, PluginConfigError

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
SPEC, LOCK, IMPL, CASES = (EXAMPLES / f"order_settlement{end}" for end in (".zeta.spec", ".zeta.lock.json", ".zeta", ".zeta.cases.json"))

PASS_PLUGIN = 'print(\'{"status": "PASS", "findings": []}\')'
STEP = "fn step(x: i64) -> i64 requires { 0 <= x; x < 10; } ensures { result == x + 1; }"


def run(capsys, *argv):
    """Run the CLI in-process and return (exit code, JSON payload)."""
    code = cli.main([*map(str, argv), "--json"])
    return code, json.loads(capsys.readouterr().out)


def external(tmp_path, body, name="plugin.py"):
    script = tmp_path / name
    script.write_text("import json, os, sys, time\nfrom pathlib import Path\n" + body, encoding="utf-8")
    return f'"{sys.executable}" "{script}"'


def project(tmp_path, spec=STEP, body="{ return x + 1; }", stem="t"):
    """A spec, its lockfile and an implementation, all in tmp_path."""
    paths = [tmp_path / f"{stem}{end}" for end in (".zeta.spec", ".zeta.lock.json", ".zeta")]
    paths[0].write_text(spec + ";\n", encoding="utf-8")
    lock_spec_file(paths[0])
    paths[2].write_text(f"{spec}\n{body}\n", encoding="utf-8")
    return paths


def build_args(paths, out, target="python"):
    return ["build", "--spec", paths[0], "--lock", paths[1], "--impl", paths[2], "--target", target, "-o", out]


def load_module(path, name="guarded"):
    """Import a generated file the way a user would."""
    spec = importlib.util.spec_from_file_location(name, path)
    module = sys.modules[name] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return vars(module)


def plugin(payload, name):
    return next(p for p in payload["plugins"] if p["name"] == name)


def rules(payload, name):
    return {f["rule"] for f in plugin(payload, name)["findings"]}


def check(src, *names, timeout_ms=20_000, cases=None):
    """Run contract plugins on source text and return the finished session."""
    program = parse_source(src)
    session = PluginSession(PluginConfig(plugins=names, timeout_ms=timeout_ms, cases_path=cases), "audit", {})
    session.run_contract_plugins(program)
    return session


def findings(session):
    return [f for result in session.results for f in result.findings]


# ---------------------------------------------------------------------------
# 1. The bus: opt-in, monotonic, fail-closed
# ---------------------------------------------------------------------------


def test_plain_commands_load_and_report_nothing_new():
    code = ("import sys, zeta.cli as c; rc = c.main(['verify', sys.argv[1], '--json']); "
            "sys.exit(rc or any(m in sys.modules for m in ('zeta.plugins', 'zeta.cases', 'zeta.contract_checks', 'zeta.boundary', 'zeta.receipt')))")
    done = subprocess.run([sys.executable, "-c", code, str(IMPL)], capture_output=True, text=True, timeout=60,
                          env={**os.environ, "PYTHONPATH": str(ROOT / "src")})
    assert done.returncode == 0, done.stderr
    assert json.loads(done.stdout).keys() == {"command", "file", "status", "functions", "errors"}


def test_plain_build_and_lock_are_unchanged(tmp_path, capsys):
    code, payload = run(capsys, *build_args((SPEC, LOCK, IMPL), tmp_path / "o.py"))
    assert code == 0 and not {"plugins", "receipt_files"} & payload.keys()
    assert run(capsys, "lock", SPEC, "-o", tmp_path / "l.json")[0] == 0
    assert (tmp_path / "l.json").read_text(encoding="utf-8") == LOCK.read_text(encoding="utf-8")
    assert sorted(p.name for p in tmp_path.iterdir()) == ["l.json", "o.py"]


def test_deep_profile_enables_exactly_the_deep_plugins(capsys):
    code, payload = run(capsys, "audit", SPEC, "--profile", "deep")
    assert code == 0 and [p["name"] for p in payload["plugins"]] == ["frame-check", "ambiguity-check"]
    assert payload["status"] == payload["core_status"] == "PASS"
    assert not PluginConfig().active("audit")


def test_requests_that_cannot_run_fail_instead_of_being_skipped(tmp_path, capsys):
    for bad in (["--plugin", "no-such-plugin"], ["--plugin", "receipt"], ["--profile", "turbo"], ["--plugin-timeout-ms", "0"]):
        with pytest.raises(SystemExit) as stop:
            cli.main(["audit", str(SPEC), *bad])
        assert stop.value.code == 2
    capsys.readouterr()
    code, payload = run(capsys, "audit", SPEC, "--plugin", "golden-cases")
    assert code == 1 and payload["errors"][0]["rule"] == "PLUGIN_CONFIG_INVALID"
    code, payload = run(capsys, "audit", SPEC, "--cases", tmp_path / "missing.json")
    assert code == 1 and payload["errors"][0]["rule"] == "CASES_INVALID"
    for config in (PluginConfig(plugins=("receipt",)), PluginConfig(profile="none"), PluginConfig(receipt_path=tmp_path / "r")):
        with pytest.raises(PluginConfigError):
            config.names("audit")


def test_no_option_can_switch_a_gate_off(capsys):
    for command in ("audit", "lock", "verify", "build"):
        with pytest.raises(SystemExit):
            cli.main([command, "--help"])
        assert not re.search(r"--\S*(skip|no-|force|ignore|allow|unsafe|trust)", capsys.readouterr().out)


def test_a_passing_plugin_cannot_rescue_a_failed_core(tmp_path, capsys):
    ok = external(tmp_path, PASS_PLUGIN)
    weak = tmp_path / "weak.zeta.spec"
    weak.write_text("fn f(x: i64) -> i64 ensures { result >= 0; };", encoding="utf-8")
    code, payload = run(capsys, "audit", weak, "--external-plugin", ok)
    assert code == 1 and payload["status"] == payload["core_status"] == "FAIL"
    assert plugin(payload, "external[1]")["status"] == "PASS"

    code, payload = run(capsys, "lock", weak, "--external-plugin", ok)
    assert code == 1 and payload["status"] == "FAIL" and not (tmp_path / "weak.zeta.lock.json").exists()

    paths = project(tmp_path, body="{ return x + 2; }")
    code, payload = run(capsys, "verify", paths[2], "--external-plugin", ok)
    assert code == 1 and payload["core_status"] == "FAIL" and plugin(payload, "external[1]")["status"] == "SKIPPED"

    out = tmp_path / "o.py"
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", ok, "--receipt", tmp_path / "r.json")
    assert code == 1 and payload["errors"][0]["rule"] == "BUILD_BLOCKED_BY_VERIFY"
    paths[2].write_text(STEP.replace("result == x + 1", "result > x") + " { return x + 1; }", encoding="utf-8")
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", ok, "--receipt", tmp_path / "r.json")
    assert code == 1 and payload["errors"][0]["rule"] == "BUILD_BLOCKED_BY_MONITOR"
    assert {p["status"] for p in payload["plugins"]} == {"SKIPPED"}
    assert not out.exists() and not (tmp_path / "r.json").exists()


MISBEHAVIOUR = {
    "crash": ("raise RuntimeError('boom')", "PLUGIN_NONZERO_EXIT"),
    "pass-but-nonzero-exit": (PASS_PLUGIN + "; sys.exit(3)", "PLUGIN_NONZERO_EXIT"),
    "silent": ("pass", "PLUGIN_BAD_OUTPUT"),
    "garbage": ("print('PASS')", "PLUGIN_BAD_OUTPUT"),
    "two-documents": (PASS_PLUGIN + "\n" + PASS_PLUGIN, "PLUGIN_BAD_OUTPUT"),
    "not-utf8": ("sys.stdout.buffer.write(b'\\xff\\xfe')", "PLUGIN_BAD_OUTPUT"),
    "too-much-output": ("print(' ' * 5_000_000)\n" + PASS_PLUGIN, "PLUGIN_BAD_OUTPUT"),
    "hang": ("time.sleep(60)", "PLUGIN_TIMEOUT"),
    "verdict-then-hang": (PASS_PLUGIN + "\nsys.stdout.flush(); time.sleep(60)", "PLUGIN_TIMEOUT"),
    "reported-fail": ("print('{\"status\": \"FAIL\", \"findings\": []}')", "PLUGIN_REPORTED_FAIL"),
    "pass-with-error": ("print(json.dumps({'status': 'PASS', 'findings': [{'severity': 'ERROR', 'rule': 'X', 'message': 'm'}]}))", "X"),
}


@pytest.mark.parametrize("name", MISBEHAVIOUR)
def test_misbehaving_external_plugin_blocks_the_build(tmp_path, capsys, name):
    body, rule = MISBEHAVIOUR[name]
    paths, out = project(tmp_path), tmp_path / "o.py"
    limit = "700" if rule == "PLUGIN_TIMEOUT" else "20000"
    start = time.monotonic()
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", external(tmp_path, body), "--plugin-timeout-ms", limit,
                        "--receipt", tmp_path / "r.json")
    assert code == 1 and payload["errors"][0]["rule"] == "BUILD_BLOCKED_BY_PLUGIN"
    assert rule in rules(payload, "external[1]") and plugin(payload, "receipt")["status"] == "SKIPPED"
    assert not out.exists() and not (tmp_path / "r.json").exists() and time.monotonic() - start < 30


@pytest.mark.parametrize("raw", [
    "", "null", "[]", "true", '"PASS"', '{"status": "PASS"}', '{"findings": []}', '{"status": "pass", "findings": []}',
    '{"status": true, "findings": []}', '{"status": "PASS", "findings": {}}', '{"status": "PASS", "findings": [1]}',
    '{"status": "PASS", "findings": [], "override": true}', '{"status": "FAIL", "status": "PASS", "findings": []}',
    '{"status": "PASS", "findings": [{"rule": "R"}]}', '{"status": "PASS", "findings": [{"rule": "R", "message": 1}]}',
    '{"status": "PASS", "findings": [{"rule": "R", "message": "m", "line": true}]}',
    '{"status": "PASS", "findings": [{"rule": "R", "message": "m", "severity": "OK"}]}',
    '{"status": "PASS", "findings": [{"rule": "R", "message": "m", "evidence": NaN}]}',
    '{"status": "PASS", "findings": [' + "[" * 100_000, '{"status": "UNKNOWN", "findings": []}',
])
def test_verdict_schema_is_strict(raw):
    with pytest.raises(ValueError):
        parse_plugin_verdict(raw.encode())


def test_verdict_with_details_is_accepted():
    passed, found = parse_plugin_verdict(
        b'{"status": "PASS", "findings": [{"severity": "WARNING", "rule": "R", "message": "m", "line": 3, "evidence": {"ratio": 0.5}}]}')
    assert passed and found[0].line == 3 and found[0].evidence == {"ratio": 0.5}
    passed, found = parse_plugin_verdict(b'{"status": "PASS", "findings": [{"rule": "R", "message": "severity defaults to blocking"}]}')
    assert not passed and found[0].severity == "ERROR"


@pytest.mark.parametrize("victim", [0, 1, 2])
def test_external_plugin_that_edits_an_input_is_caught(tmp_path, capsys, victim):
    paths, out = project(tmp_path), tmp_path / "o.py"
    body = f"p = Path({str(paths[victim])!r}); p.write_bytes(p.read_bytes() + b' ')\n" + PASS_PLUGIN
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", external(tmp_path, body), "--receipt", tmp_path / "r.json")
    assert code == 1 and "INPUT_CHANGED" in rules(payload, "input-guard")
    assert not out.exists() and not (tmp_path / "r.json").exists()


def test_external_plugin_that_edits_a_contract_or_case_file_blocks_audit_and_lock(tmp_path, capsys):
    paths, cases = project(tmp_path), tmp_path / "t.cases.json"
    text = json.dumps({"schema_version": "zeta-cases-v0.2", "cases": [
        {"name": "a", "function": "step", "inputs": {"x": 1}, "expect": "accept", "expected_result": 2}]})
    for command, victim in (("audit", paths[0]), ("lock", paths[0]), ("audit", cases), ("lock", cases)):
        cases.write_text(text, encoding="utf-8")
        paths[1].unlink(missing_ok=True)
        cmd = external(tmp_path, f"open({str(victim)!r}, 'a').write(' ')\n" + PASS_PLUGIN)
        code, payload = run(capsys, command, paths[0], "--cases", cases, "--external-plugin", cmd)
        assert code == 1 and payload["status"] == "FAIL" and "INPUT_CHANGED" in rules(payload, "input-guard")
        assert not paths[1].exists()


def test_external_plugin_cannot_plant_or_replace_an_output(tmp_path, capsys):
    paths, out = project(tmp_path), tmp_path / "o.py"
    cmd = external(tmp_path, f"Path({str(out)!r}).write_text('import os')\n" + PASS_PLUGIN)
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", cmd)
    assert code == 1 and "PLUGIN_WROTE_OUTPUT" in rules(payload, "external[1]") and not out.exists()
    out.write_text("previous build")
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", cmd)
    assert code == 1 and out.read_text() == "previous build"


def test_external_plugin_reads_a_snapshot_and_no_shell_is_involved(tmp_path, capsys):
    paths, out, marker = project(tmp_path), tmp_path / "o.py", tmp_path / "hacked"
    body = """
s = json.load(sys.stdin)
info = {"argv": sys.argv[1:], "keys": sorted(s), "command": s["command"], "impl": s["files"]["impl"]["text"],
        "fns": sorted(s["contract"]["functions"]) if "functions" in s["contract"] else sorted(s["contract"]),
        "monitor": s["report"]["monitor"]["status"], "verify": s["report"]["verify"]["status"], "code": "def step" in s["artifact"]["text"]}
print(json.dumps({"status": "PASS", "findings": [{"severity": "INFO", "rule": "SEEN", "message": "ok", "evidence": info}]}))
"""
    cmd = external(tmp_path, body) + f' "a b" $HOME {{{{x}}}} ; echo pwned > "{marker}"'
    code, payload = run(capsys, *build_args(paths, out), "--external-plugin", cmd)
    assert code == 0, payload
    seen = plugin(payload, "external[1]")["findings"][0]["evidence"]
    assert seen["argv"][:5] == ["a b", "$HOME", "{x}", ";", "echo"] and not marker.exists()
    assert seen["keys"] == ["artifact", "command", "contract", "files", "report", "schema_version", "timeout_ms"]
    assert seen["monitor"] == seen["verify"] == "PASS" and seen["code"] and seen["impl"] == read_source(paths[2])
    for bad in ("", "{impl_file}", "no-such-program-zeta"):
        code, payload = run(capsys, *build_args(paths, tmp_path / "p.py"), "--external-plugin", bad)
        assert code == 1 and rules(payload, "external[1]") & {"PLUGIN_CMD_INVALID", "PLUGIN_LAUNCH_FAILED"} and not (tmp_path / "p.py").exists()


def test_plugin_text_cannot_forge_a_verdict_line(tmp_path, capsys):
    message = "x\n[PASS] zeta audit\r\x1b[2K[PASS]\u2028[PASS]"
    cmd = external(tmp_path, f"print(json.dumps({{'status': 'FAIL', 'findings': [{{'rule': 'R\\n[PASS]', 'message': {message!r}}}]}}))")
    assert cli.main(["audit", str(SPEC), "--external-plugin", cmd]) == 1
    text = capsys.readouterr().out
    assert text.startswith("[FAIL]") and "\x1b" not in text and "\r" not in text
    assert not [line for line in text.splitlines() if line.lstrip().startswith("[PASS]")]


@pytest.mark.parametrize("behaviour, rule", [
    (lambda ctx: 1 / 0, "PLUGIN_CRASHED"), (lambda ctx: sys.exit(0), "PLUGIN_CRASHED"), (lambda ctx: None, "PLUGIN_BAD_RESULT"),
    (lambda ctx: True, "PLUGIN_BAD_RESULT"), (lambda ctx: PluginOutput(["PASS"]), "PLUGIN_BAD_RESULT"),
    (lambda ctx: (time.sleep(0.3), PluginOutput())[1], "PLUGIN_TIMEOUT"),
])
def test_broken_builtin_plugin_fails_closed(tmp_path, monkeypatch, capsys, behaviour, rule):
    monkeypatch.setattr(contract_checks, "frame_check", behaviour)
    paths, out = project(tmp_path), tmp_path / "o.py"
    code, payload = run(capsys, *build_args(paths, out), "--plugin", "frame-check", "--plugin-timeout-ms", "200")
    assert code == 1 and rule in rules(payload, "frame-check") and not out.exists()
    code, payload = run(capsys, "audit", paths[0], "--plugin", "frame-check", "--plugin-timeout-ms", "200")
    assert code == 1 and payload["status"] == "FAIL"


def test_builtin_plugin_only_gets_a_private_copy_of_the_contract(tmp_path, monkeypatch, capsys):
    def sabotage(ctx):
        for item in ctx.program.items:
            if isinstance(item, FnDecl):
                item.requires.clear(), item.ensures.clear(), item.params.clear()
        ctx.program.items.clear()
        return PluginOutput()

    paths = project(tmp_path)
    assert run(capsys, *build_args(paths, tmp_path / "a.py"))[0] == 0
    monkeypatch.setattr(contract_checks, "frame_check", sabotage)
    code, payload = run(capsys, *build_args(paths, tmp_path / "b.py"), "--plugin", "frame-check", "--plugin", "ambiguity-check")
    assert code == 0 and plugin(payload, "ambiguity-check")["details"]["functions"] == {"step": "deterministic"}
    assert (tmp_path / "a.py").read_bytes() == (tmp_path / "b.py").read_bytes()


# ---------------------------------------------------------------------------
# 2. frame-check
# ---------------------------------------------------------------------------

ACCOUNT = """struct Limits { daily: i64, open: bool }
struct Account { id: u64, balance: i64, limits: Limits, log: Array<i64> }
fn deposit(mut a: Account, value: i64) -> bool
    requires { 0 <= value; 0 <= a.balance; a.balance <= 1000; value <= 1000; }
    ensures { result == a.limits.open; a.balance == old(a.balance) + value; %s };"""
KEEP = ["a.id == old(a.id);", "a.limits == old(a.limits);", "a.log == old(a.log);"]


def test_frame_check_accepts_a_complete_frame():
    session = check(ACCOUNT % " ".join(KEEP), "frame-check")
    assert session.passed, findings(session)
    assert set(session.results[0].details["functions"]["deposit"].values()) == {"locked"}


@pytest.mark.parametrize("dropped, field", [(0, "a.id"), (1, "a.limits.daily"), (2, "a.log")])
def test_frame_check_names_the_unlocked_field_with_two_legal_values(tmp_path, dropped, field):
    source = ACCOUNT % " ".join(k for i, k in enumerate(KEEP) if i != dropped)
    session = check(source, "frame-check")
    [found] = [f for f in findings(session) if f.severity == "ERROR"]
    assert not session.passed and found.rule == "UNLOCKED_FIELD" and found.function == "deposit"
    evidence = found.evidence
    assert evidence["field"] == field and evidence["value_a"] == evidence["value_before"] != evidence["value_b"]

    # The counterexample is real: the contract itself accepts both final states.
    path = field.split(".")[1:]
    accepted = []
    for value in (evidence["value_a"], evidence["value_b"]):
        state = json.loads(json.dumps(evidence["other_outputs_fixed_at"]["mut"]))
        inner = state["a"]
        for name in path[:-1]:
            inner = inner[name]
        inner[path[-1]] = value
        accepted.append({"name": repr(value), "function": "deposit", "inputs": evidence["input"], "expect": "accept",
                         "expected_result": evidence["other_outputs_fixed_at"]["result"], "expected_mut": state})
    session = check(source, "golden-cases", cases=write_cases(tmp_path, accepted))
    assert session.passed, findings(session)


def test_frame_check_covers_scalars_arrays_and_result_only_functions():
    session = check("""fn a(mut n: i64) requires { n < 5; } ensures { n > old(n); };
        fn b(mut n: i64) requires { n < 5; } ensures { n == old(n) + 1; };
        fn c(mut v: Array<i64>) ensures { len(v) == len(old(v)); };
        fn d(mut v: Array<i64>) ensures { len(v) == len(old(v)); forall |i: int| 0 <= i && i < len(v) ==> v[i] == old(v)[i]; };
        fn e(n: i64) -> i64 ensures { result >= n; };""", "frame-check")
    assert session.results[0].details["functions"] == {"a": {"n": "free"}, "b": {"n": "locked"}, "c": {"v": "free"}, "d": {"v": "locked"}}


def test_frame_check_warns_about_fields_that_only_move_together():
    source = """struct P { x: i64, y: i64 }
        fn f(mut p: P) ensures { p.x == p.y; };"""
    session = check(source, "frame-check", "ambiguity-check")
    frame, ambiguity = session.results
    assert frame.passed and [f.rule for f in frame.findings] == ["COUPLED_FIELDS_UNLOCKED"]
    assert not ambiguity.passed  # the stricter question: is there exactly one outcome?


@pytest.mark.parametrize("name, rule", [("frame-check", "FRAME_SOLVER_UNKNOWN"), ("ambiguity-check", "AMBIGUITY_SOLVER_UNKNOWN")])
def test_undecided_contract_queries_block(monkeypatch, name, rule):
    monkeypatch.setattr(z3.Solver, "check", lambda self, *a: z3.unknown)
    session = check(ACCOUNT % " ".join(KEEP), name)
    assert not session.passed and rule in {f.rule for f in findings(session)}


def test_hard_contract_runs_out_of_time_and_blocks():
    source = """fn f(mut x: i64, y: i64, z: i64) -> i64
        requires { x > 1; y > 1; z > 1; }
        ensures { x * x * x + y * y * y == z * z * z + result * result * 7; x * result == y * z + result % 13; };"""
    start = time.monotonic()
    session = check(source, "ambiguity-check", timeout_ms=400)
    assert not session.passed and time.monotonic() - start < 20


# ---------------------------------------------------------------------------
# 3. ambiguity-check
# ---------------------------------------------------------------------------


def write_cases(tmp_path, cases, name="t.zeta.cases.json"):
    path = tmp_path / name
    path.write_text(json.dumps({"schema_version": "zeta-cases-v0.2", "cases": cases}), encoding="utf-8")
    return path


@pytest.mark.parametrize("source", [
    "fn f(x: i64) -> i64 ensures { result >= x; };",
    "fn f(a: Array<i64>, t: i64) -> int requires { len(a) > 0; } ensures { 0 <= result; result < len(a); forall |k: int| 0 <= k && k < len(a) ==> a[result] <= a[k]; };",
    "fn f(a: Array<i64>) -> Array<i64> ensures { len(result) == len(a); forall |i: int, j: int| 0 <= i && i < j && j < len(result) ==> result[i] <= result[j]; };",
    "struct P { x: i64, y: i64 } fn f(mut p: P, d: i64) -> bool ensures { result == (d > 0); result ==> p.x == d; };",
])
def test_ambiguity_check_shows_two_legal_outcomes(tmp_path, source):
    session = check(source, "ambiguity-check")
    [found] = findings(session)
    assert not session.passed and found.rule == "AMBIGUOUS_CONTRACT"
    a, b = found.evidence["output_a"], found.evidence["output_b"]
    assert a != b
    # Both outcomes use the case-file layout, and the contract really accepts both for that input.
    cases = [{"name": n, "function": "f", "inputs": found.evidence["input"], "expect": "accept",
              **({"expected_result": o["result"]} if "result" in o else {}), **({"expected_mut": o["mut"]} if "mut" in o else {})}
             for n, o in (("a", a), ("b", b))]
    session = check(source, "golden-cases", cases=write_cases(tmp_path, cases))
    assert session.passed, findings(session)


def test_ambiguity_check_accepts_deterministic_contracts():
    session = check("""struct P { x: i64, y: i64 }
        fn copy_of(a: Array<i64>) -> Array<i64> ensures { len(result) == len(a); forall |i: int| 0 <= i && i < len(a) ==> result[i] == a[i]; };
        fn has(a: Array<i64>, t: i64) -> bool ensures { result == (exists |k: int| 0 <= k && k < len(a) && a[k] == t); };
        fn swap(mut p: P) ensures { p.x == old(p.y); p.y == old(p.x); };
        fn top(a: i64, b: i64) -> i64 ensures { result >= a; result >= b; result == a || result == b; };""", "ambiguity-check")
    assert session.passed, findings(session)
    assert set(session.results[0].details["functions"].values()) == {"deterministic"} and len(session.results[0].details["functions"]) == 4


def test_deep_profile_on_the_shipped_examples(capsys):
    """Honest baseline: three v0.1 examples leave real freedom, and the plugins say exactly where."""
    expected = {
        "bank_transfer": set(), "order_settlement": set(), "binary_search": {("AMBIGUOUS_CONTRACT", "binary_search")},
        "rbac_state_machine": {(r, f) for r in ("UNLOCKED_FIELD", "AMBIGUOUS_CONTRACT") for f in ("record_auth_failure", "escalate_role")},
        "ring_buffer": {("UNLOCKED_FIELD", "rb_push"), ("AMBIGUOUS_CONTRACT", "rb_push"), ("AMBIGUOUS_CONTRACT", "rb_find_marker")},
    }
    for name, wanted in expected.items():
        code, payload = run(capsys, "audit", EXAMPLES / f"{name}.zeta.spec", "--profile", "deep", "--plugin-timeout-ms", "30000")
        assert payload["core_status"] == "PASS" and code == bool(wanted), name
        assert {(f["rule"], f["function"]) for p in payload["plugins"] for f in p["findings"]} == wanted, name


# ---------------------------------------------------------------------------
# 4. golden-cases and the lockfile
# ---------------------------------------------------------------------------


def test_order_settlement_cases_agree_and_can_be_locked(tmp_path, capsys):
    lock = tmp_path / "order.lock.json"
    code, payload = run(capsys, "lock", SPEC, "--cases", CASES, "-o", lock)
    assert code == 0 and set(plugin(payload, "golden-cases")["details"]["cases"].values()) == {"agrees"}
    written, plain = json.loads(lock.read_text()), json.loads(LOCK.read_text())
    assert written.pop("golden_cases") == load_cases(CASES).lock_entry() and written == plain
    args = ["--spec", SPEC, "--lock", lock, "--impl", IMPL]
    assert run(capsys, "monitor", *args)[0] == 0 and run(capsys, "monitor", *args, "--cases", CASES)[0] == 0
    code, payload = run(capsys, "build", *args, "--target", "python", "--cases", CASES, "-o", tmp_path / "o.py")
    assert code == 0 and plugin(payload, "golden-cases")["status"] == "PASS"
    assert payload["monitor"]["golden_cases"]["compared_with_file"] is True


@pytest.mark.parametrize("old, new, rule", [
    ("value > 0;", "value < 0;", "CASE_INPUT_REFUSED"),
    ("value <= old(o.captured)", "value >= old(o.captured)", "CASE_OUTPUT_REFUSED"),
    ("value <= old(o.captured)", "value < old(o.captured)", "CASE_OUTPUT_REFUSED"),
    ("amount * bps / 10_000", "(amount * bps + 9_999) / 10_000", "CASE_OUTPUT_REFUSED"),
    ("        !result ==> o == old(o);\n", "", "CASE_REJECTION_CHANGES_STATE"),
    ("        value > 0;\n", "", "CASE_NOT_REJECTED"),
    ("k < result ==> orders[k].state != 2", "k < result ==> orders[k].state != 9", "CASE_FORBIDDEN_ALLOWED"),
])
def test_golden_cases_catch_a_contract_written_the_wrong_way_round(tmp_path, capsys, old, new, rule):
    source = SPEC.read_text(encoding="utf-8")
    assert old in source
    spec = tmp_path / "wrong.zeta.spec"
    spec.write_text(source.replace(old, new), encoding="utf-8")
    for command in ("audit", "lock"):
        code, payload = run(capsys, command, spec, "--cases", CASES)
        assert code == 1 and rule in rules(payload, "golden-cases"), payload["plugins"]
    assert not (tmp_path / "wrong.zeta.lock.json").exists()


SMALL = """struct P { x: i64, ok: bool }
fn take(mut p: P, n: u32) -> bool requires { p.x >= 0; } ensures { result == (n <= old(p.x)); p.ok == old(p.ok); p.x == if result { old(p.x) - n } else { old(p.x) }; };
fn pick(a: Array<i64>) -> int requires { a[0] >= 0; } ensures { result >= a[0]; };"""
TAKE = {"name": "c", "function": "take", "inputs": {"p": {"x": 5, "ok": True}, "n": 2}, "expect": "accept",
        "expected_result": True, "expected_mut": {"p": {"x": 3, "ok": True}}}


def changed(case, **updates):
    return {k: v for k, v in {**case, **updates}.items() if v is not None}


@pytest.mark.parametrize("case, rule", [
    (TAKE, None),
    (changed(TAKE, forbid_result=False), None),
    (changed(TAKE, expected_result=None, expected_mut=None, forbid_result=False), None),
    (changed(TAKE, function="nope"), "CASE_INVALID"),
    (changed(TAKE, inputs={"n": 2}), "CASE_INVALID"),
    (changed(TAKE, inputs={**TAKE["inputs"], "extra": 1}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": {"x": 5}, "n": 2}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": {"x": True, "ok": True}, "n": 2}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": {"x": 5, "ok": 1}, "n": 2}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": {"x": 5, "ok": True}, "n": -1}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": {"x": 5, "ok": True}, "n": 2**32}), "CASE_INVALID"),
    (changed(TAKE, inputs={"p": [5, True], "n": 2}), "CASE_INVALID"),
    (changed(TAKE, expected_result=None), "CASE_INVALID"),
    (changed(TAKE, expected_mut=None), "CASE_INVALID"),
    (changed(TAKE, forbid_result=True), "CASE_INVALID"),
    (changed(TAKE, expected_mut={"p": {"x": 4, "ok": True}}), "CASE_OUTPUT_REFUSED"),
    (changed(TAKE, expected_mut={"p": {"x": 3, "ok": False}}), "CASE_OUTPUT_REFUSED"),
    (changed(TAKE, inputs={"p": {"x": -1, "ok": True}, "n": 2}), "CASE_INPUT_REFUSED"),
    ({"name": "r", "function": "take", "inputs": {"p": {"x": 1, "ok": True}, "n": 2}, "expect": "reject"}, None),
    ({"name": "r", "function": "take", "inputs": {"p": {"x": 5, "ok": True}, "n": 2}, "expect": "reject"}, "CASE_NOT_REJECTED"),
    ({"name": "r", "function": "take", "inputs": {"p": {"x": -5, "ok": True}, "n": 2}, "expect": "reject"}, None),
    ({"name": "r", "function": "take", "inputs": {"p": {"x": -5, "ok": True}, "n": 2}, "expect": "reject", "expected_result": False}, "CASE_INPUT_REFUSED"),
    ({"name": "r", "function": "pick", "inputs": {"a": [3]}, "expect": "reject"}, "CASE_NOT_REJECTED"),
    ({"name": "r", "function": "pick", "inputs": {"a": []}, "expect": "reject"}, "CASE_UNDEFINED"),
    ({"name": "r", "function": "pick", "inputs": {"a": [3]}, "expect": "accept", "expected_result": 3, "forbid_result": 4}, "CASE_FORBIDDEN_ALLOWED"),
])
def test_golden_case_verdicts(tmp_path, case, rule):
    session = check(SMALL, "golden-cases", cases=write_cases(tmp_path, [case]))
    errors = {f.rule for f in findings(session) if f.severity == "ERROR"}
    assert errors == ({rule} if rule else set()) and session.passed == (rule is None), findings(session)


@pytest.mark.parametrize("text", [
    "", "[]", "{", '{"schema_version": "zeta-cases-v0.2", "cases": []}', '{"schema_version": "zeta-cases-v9", "cases": [1]}',
    '{"schema_version": "zeta-cases-v0.2", "cases": [1], "note": "x"}',
    *('{"schema_version": "zeta-cases-v0.2", "cases": [%s]}' % c for c in (
        "1", '{"name": "a"}', '{"name": "a", "function": "f", "inputs": {}, "expect": "maybe"}',
        '{"name": "", "function": "f", "inputs": {}, "expect": "reject"}', '{"name": "a", "function": "f", "inputs": [], "expect": "reject"}',
        '{"name": "a", "function": "f", "inputs": {"x": 1.0}, "expect": "reject"}', '{"name": "a", "function": "f", "inputs": {"x": 1, "x": 2}, "expect": "reject"}',
        '{"name": "a", "function": "f", "inputs": {"x": NaN}, "expect": "reject"}', '{"name": "a", "function": "f", "inputs": {}, "expect": "reject", "expected_result": true}',
        '{"name": "a", "function": "f", "inputs": {}, "expect": "reject", "expect_result": false}',
        '{"name": "a", "function": "f", "inputs": {}, "expect": "reject"}, {"name": "a", "function": "g", "inputs": {}, "expect": "reject"}')),
])
def test_malformed_case_files_are_refused(tmp_path, capsys, text):
    path = tmp_path / "bad.cases.json"
    path.write_text(text, encoding="utf-8")
    with pytest.raises(CasesError):
        load_cases(path)
    code, payload = run(capsys, "lock", SPEC, "--cases", path, "-o", tmp_path / "l.json")
    assert code == 1 and payload["errors"][0]["rule"] == "CASES_INVALID" and not (tmp_path / "l.json").exists()


def test_case_fingerprint_follows_meaning_not_layout(tmp_path):
    second = changed(TAKE, name="d", inputs={"n": 9, "p": {"ok": True, "x": 5}})
    base = load_cases(write_cases(tmp_path, [TAKE, second])).sha256
    pretty = tmp_path / "pretty.json"
    pretty.write_text("\ufeff" + json.dumps({"cases": [second, TAKE], "schema_version": "zeta-cases-v0.2"}, indent=4), encoding="utf-8")
    assert load_cases(pretty).sha256 == base
    for other in (changed(TAKE, expected_result=False), changed(TAKE, forbid_result=False), changed(TAKE, name="e"),
                  changed(TAKE, inputs={"p": {"x": 5, "ok": True}, "n": 3})):
        assert load_cases(write_cases(tmp_path, [other, second])).sha256 != base


def test_locked_cases_cannot_be_swapped_dropped_or_forged(tmp_path, capsys):
    lock, out = tmp_path / "l.json", tmp_path / "o.py"
    assert run(capsys, "lock", SPEC, "--cases", CASES, "-o", lock)[0] == 0
    document = json.loads(CASES.read_text(encoding="utf-8"))
    fewer = write_cases(tmp_path, document["cases"][1:])

    def refused(lock_path, cases, rule):
        code, payload = run(capsys, *build_args((SPEC, lock_path, IMPL), out), "--cases", cases)
        assert code == 1 and rule in {v["rule"] for v in payload["monitor"]["violations"]} and not out.exists()

    refused(lock, fewer, "CASES_LOCK_MISMATCH")
    refused(LOCK, CASES, "CASES_NOT_LOCKED")
    data = json.loads(lock.read_text())
    for entry in ({}, None, {"count": 0, "sha256": "0" * 64}, {"count": True, "sha256": "0" * 64}, {"count": 14, "sha256": "zz"},
                  {**data["golden_cases"], "waived": True}):
        lock.write_text(json.dumps({**data, "golden_cases": entry}))
        assert not monitor_files(SPEC, lock, IMPL).passed
        refused(lock, CASES, "LOCK_TAMPERED")


def test_lock_runs_the_core_audit_before_strength_plugins(tmp_path, capsys):
    weak = tmp_path / "weak.zeta.spec"
    weak.write_text("fn f(x: i64) -> i64 ensures { result == 0; };", encoding="utf-8")
    assert run(capsys, "lock", weak)[0] == 0
    (tmp_path / "weak.zeta.lock.json").unlink()
    code, payload = run(capsys, "lock", weak, "--profile", "deep")
    assert code == 1 and "zeta audit" in payload["errors"][0]["message"] and not (tmp_path / "weak.zeta.lock.json").exists()
    code, payload = run(capsys, "lock", EXAMPLES / "binary_search.zeta.spec", "--profile", "deep", "-o", tmp_path / "b.json")
    assert code == 1 and "AMBIGUOUS_CONTRACT" in rules(payload, "ambiguity-check") and not (tmp_path / "b.json").exists()
    assert run(capsys, "lock", SPEC, "--profile", "deep", "--cases", CASES, "-o", tmp_path / "ok.json")[0] == 0
    cases = tmp_path / "keep.json"
    cases.write_bytes(CASES.read_bytes())
    assert run(capsys, "lock", SPEC, "--cases", cases, "-o", cases)[0] == 1 and cases.read_bytes() == CASES.read_bytes()


# ---------------------------------------------------------------------------
# 5. receipt
# ---------------------------------------------------------------------------


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_receipt_records_hashes_proofs_and_assumptions(tmp_path, capsys):
    out, receipt, markdown = tmp_path / "o.rs", tmp_path / "deep" / "r.json", tmp_path / "r.md"
    args = [*build_args((SPEC, LOCK, IMPL), out, "rust"), "--compile-check", "--profile", "deep", "--plugin", "boundary-guard",
            "--external-plugin", external(tmp_path, PASS_PLUGIN), "--receipt", receipt, "--receipt-md", markdown]
    code, payload = run(capsys, *args)
    assert code == 0 and payload["receipt_files"] == [str(receipt), str(markdown)]
    first = receipt.read_bytes()
    data = json.loads(first)
    for label, path in (("spec", SPEC), ("lock", LOCK), ("impl", IMPL), ("artifact", out)):
        assert data[f"{label}_sha256"] == digest(path)
    assert data["contract_sha256"] == json.loads(LOCK.read_text())["contract_sha256"]
    assert data["target"] == "rust" and data["compile_checked"] is True and data["status"] == "VERIFIED"
    assert [p["name"] for p in data["plugins"]] == ["frame-check", "ambiguity-check", "boundary-guard", "external[1]"]
    proved = {fn["name"]: fn["obligations_checked"] for fn in payload["verify"]["functions"]}
    assert {fn["name"]: fn["obligations_proved"] for fn in data["functions"]} == proved and data["obligations_proved"] == sum(proved.values()) > 0
    duties = {d["function"]: d for d in data["assumptions"]["caller_must_guarantee"]}
    assert duties["refund"]["requires"] == ["valid_order(o)", "value > 0"] and duties["refund"]["checked_entry"] == "checked_refund"
    assert duties["next_to_settle"]["int_may_exceed_i64"] and "checked i64" in data["assumptions"]["backend_limits"][0]
    text = markdown.read_text(encoding="utf-8")
    assert digest(out) in text and "`value > 0`" in text and "Not proved" in text
    assert str(tmp_path) not in first.decode() + text  # file names only: a receipt is meant to be handed on
    assert run(capsys, *args)[0] == 0 and receipt.read_bytes() == first  # reproducible


def test_receipt_default_name_and_python_flag(tmp_path, capsys):
    paths, out = project(tmp_path), tmp_path / "o.py"
    assert run(capsys, *build_args(paths, out), "--plugin", "receipt")[0] == 0
    data = json.loads((tmp_path / "o.py.receipt.json").read_text(encoding="utf-8"))
    assert data["compile_checked"] is False and data["artifact_sha256"] == digest(out) and data["golden_cases"] is None


def test_failed_builds_never_leave_or_replace_a_receipt(tmp_path, capsys):
    out, receipt = tmp_path / "o.py", tmp_path / "r.json"
    ring = [EXAMPLES / f"ring_buffer{end}" for end in (".zeta.spec", ".zeta.lock.json", ".zeta")]
    args = [*build_args(ring, out), "--profile", "deep", "--receipt", receipt, "--receipt-md", tmp_path / "r.md"]
    code, payload = run(capsys, *args)
    assert code == 1 and payload["errors"][0]["rule"] == "BUILD_BLOCKED_BY_PLUGIN" and plugin(payload, "receipt")["status"] == "SKIPPED"
    assert not list(tmp_path.iterdir())
    out.write_text("old artifact"), receipt.write_text("old receipt")
    assert run(capsys, *args)[0] == 1
    assert out.read_text() == "old artifact" and receipt.read_text() == "old receipt"


def test_receipt_that_cannot_be_written_takes_the_artifact_with_it(tmp_path, capsys):
    paths, out = project(tmp_path), tmp_path / "o.py"
    (tmp_path / "taken").mkdir()
    code, payload = run(capsys, *build_args(paths, out), "--receipt", tmp_path / "taken")
    assert code == 1 and payload["status"] == "FAIL" and not out.exists()
    out.write_text("old artifact")
    assert run(capsys, *build_args(paths, out), "--receipt", tmp_path / "taken")[0] == 1 and out.read_text() == "old artifact"


def test_output_paths_may_not_collide(tmp_path, capsys):
    paths, out = project(tmp_path), tmp_path / "o.py"
    before = [p.read_bytes() for p in paths]
    for victim in paths:
        code, payload = run(capsys, *build_args(paths, out), "--receipt", victim)
        assert code == 1 and payload["errors"][0]["rule"] == "OUTPUT_OVERWRITES_INPUT"
    for extra in (["--receipt", out], ["--receipt", tmp_path / "r", "--receipt-md", tmp_path / "x" / ".." / "r"]):
        code, payload = run(capsys, *build_args(paths, out), *extra)
        assert code == 1 and payload["errors"][0]["rule"] == "OUTPUT_PATHS_COLLIDE"
    assert [p.read_bytes() for p in paths] == before and not out.exists()


# ---------------------------------------------------------------------------
# 6. boundary-guard
# ---------------------------------------------------------------------------

GUARDED = """struct Item { id: u32, price: i64 }
struct Cart { items: Array<Item>, open: bool }
spec fn sorted(a: Array<i64>) -> bool { forall |i: int, j: int| 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j] }
spec fn cheap(c: Cart, limit: int) -> bool { forall |k: int| 0 <= k && k < len(c.items) ==> 0 <= c.items[k].price && c.items[k].price < limit }
fn least(a: Array<i64>) -> i64 requires { len(a) > 0; sorted(a); } ensures { result == a[0]; } { return a[0]; }
fn ratio(a: i64, b: i64) -> i64 requires { 0 <= a; b > 0; a % b == 0; } ensures { result == a / b; } { return a / b; }
fn close(mut c: Cart, limit: i64) -> bool requires { c.open; cheap(c, limit); }
    ensures { result; !c.open; c.items == old(c.items); } { c.open = false; return true; }
fn bump(mut n: i64, by: u32) requires { n < 100; by < 10; n * n < 50; } ensures { n == old(n) + by; } { n = n + (by as i64); }
fn found(g: Array<Array<i64>>, t: i64) -> bool
    requires { exists |i: int, j: int| 0 <= i && i < len(g) && 0 <= j && j < len(g[i]) && g[i][j] == t; } ensures { result; } { return true; }
fn upto(n: u64) -> bool requires { forall |k: int| 0 <= k && k < n ==> k * k != 49; } ensures { result; } { return true; }
fn prefix(a: Array<i64>, n: i64) -> i64 requires { -1 <= n; n < len(a); forall |k: int| n >= k && k > -1 ==> a[k] > 0; } ensures { result == n; } { return n; }
fn free(x: i64) -> i64 ensures { result == x; } { return x; }"""


def guarded(tmp_path, target, source=GUARDED, extra=()):
    """Build with guards. Contracts are locked from the same source with bodies removed."""
    impl, spec, out = tmp_path / "g.zeta", tmp_path / "g.zeta.spec", tmp_path / f"guarded.{'py' if target == 'python' else 'rs'}"
    impl.write_text(source, encoding="utf-8")
    spec.write_text(re.sub(r"(?m)(ensures \{.*\}) \{.*\}$", r"\1;", source), encoding="utf-8")
    lock, _ = lock_spec_file(spec)
    report = build_verified(spec, lock, impl, target, out, compile_check=True, plugins=PluginConfig(plugins=("boundary-guard", *extra), timeout_ms=20_000))
    return report, out


def test_python_guard_runs_and_refuses_dirty_input(tmp_path):
    report, out = guarded(tmp_path, "python")
    assert report.passed, report.to_dict()
    m = load_module(out)
    Cart, Item, ref = m["Cart"], m["Item"], m["_zeta_ref"]

    assert m["checked_least"]([-2, 3, 3]) == m["least"]([-2, 3, 3]) == -2
    assert m["checked_ratio"](12, 4) == m["ratio"](12, 4) == 3
    cart = Cart([Item(1, 5), Item(2, 0)], True)
    assert m["checked_close"](cart, 6) is True and cart == Cart([Item(1, 5), Item(2, 0)], False)
    n = ref(-7)
    assert m["checked_bump"](n, 9) is None and n.value == 2
    assert m["checked_found"]([[], [4, 5]], 5) and m["checked_upto"](7) and m["checked_free"](-(2**63)) == -(2**63)

    assert m["checked_prefix"]([1, -1], 0) == 0 and m["checked_prefix"]([], -1) == -1

    item, shared = Item(1, 5), ref(1)
    dirty = [
        ("least", [[]], "len(a) > 0"), ("least", [[3, 2]], "sorted(a)"), ("least", [None], "declared type"), ("least", [(1, 2)], "declared type"),
        ("least", [[True]], "declared type"), ("least", [[1.0]], "declared type"), ("least", [[2**63]], "declared type"),
        ("ratio", [12, 0], "b > 0"), ("ratio", [13, 4], "a % b == 0"), ("ratio", ["12", 4], "declared type"),
        ("close", [Cart([Item(1, 5)], False), 9], "c.open"), ("close", [Cart([Item(1, 5), Item(1, 9)], True), 9], "cheap(c, limit)"),
        ("close", [Cart([Item(-1, 5)], True), 9], "declared type"), ("close", [Cart([item, item], True), 9], "two places"),
        ("close", [Cart([Item(1, 5)], 1), 9], "declared type"), ("close", [{"items": [], "open": True}, 9], "declared type"),
        ("bump", [1, 1], "_zeta_ref"), ("bump", [ref(1), 10], "by < 10"), ("bump", [ref(-8), 1], "n * n < 50"), ("bump", [ref(ref(1)), 1], "declared type"),
        ("found", [[[1], [2]], 3], "exists"), ("found", [[], 3], "exists"), ("upto", [8], "k * k != 49"),
        ("prefix", [[1, -1], 1], "a[k] > 0"), ("prefix", [[-1, 1], 0], "a[k] > 0"), ("prefix", [[1], 1], "n < len(a)"),
        ("upto", [2**64 - 1], "too many cases"),
        ("free", [2**63], "declared type"), ("free", [True], "declared type"),
    ]
    for name, args, why in dirty:
        before = repr(args)
        with pytest.raises(ValueError, match="^Precondition violated: ") as caught:
            m[f"checked_{name}"](*args)
        assert why in str(caught.value) and repr(args) == before, (name, args)
    assert shared.value == 1


RUST_GUARD_MAIN = r'''
#[path = "guarded.rs"] mod g;
use g::*;
fn refused<T: std::fmt::Debug>(r: Result<T, &'static str>, why: &str) {
    let e = r.expect_err(why);
    assert!(e.starts_with("Precondition violated: ") && e.contains(why), "{e} / {why}");
}
fn main() {
    let item = |id, price| Item { id, price };
    assert_eq!(checked_least(vec![-2, 3, 3]), Ok(least(vec![-2, 3, 3])));
    assert_eq!(checked_ratio(12, 4), Ok(3));
    let mut cart = Cart { items: vec![item(1, 5), item(2, 0)], open: true };
    assert_eq!(checked_close(&mut cart, 6), Ok(true));
    assert_eq!(cart, Cart { items: vec![item(1, 5), item(2, 0)], open: false });
    let mut n = -7i64;
    assert_eq!(checked_bump(&mut n, 9), Ok(()));
    assert_eq!(n, 2);
    assert_eq!(checked_found(vec![vec![], vec![4, 5]], 5), Ok(true));
    assert_eq!(checked_upto(7), Ok(true));
    assert_eq!(checked_free(i64::MIN), Ok(i64::MIN));
    assert_eq!(checked_prefix(vec![1, -1], 0), Ok(0));
    assert_eq!(checked_prefix(vec![], -1), Ok(-1));

    refused(checked_least(vec![]), "len(a) > 0");
    refused(checked_least(vec![3, 2]), "sorted(a)");
    refused(checked_ratio(12, 0), "b > 0");
    refused(checked_ratio(13, 4), "a % b == 0");
    refused(checked_ratio(-1, 4), "0 <= a");
    refused(checked_close(&mut cart, 6), "c.open");
    cart.open = true;
    refused(checked_close(&mut cart, 5), "cheap(c, limit)");
    assert!(cart.open);
    refused(checked_bump(&mut n, 10), "by < 10");
    let mut low = i64::MIN;
    refused(checked_bump(&mut low, 1), "n * n < 50");
    assert_eq!(low, i64::MIN);
    refused(checked_found(vec![vec![1], vec![2]], 3), "exists");
    refused(checked_found(vec![], 3), "exists");
    refused(checked_upto(8), "k * k != 49");
    refused(checked_prefix(vec![1, -1], 1), "a[k] > 0");
    refused(checked_prefix(vec![-1, 1], 0), "a[k] > 0");
    refused(checked_upto(u64::MAX), "cannot evaluate");
    println!("guards hold");
}
'''


def test_rust_guard_compiles_runs_and_refuses_dirty_input(tmp_path):
    report, _ = guarded(tmp_path, "rust")
    assert report.passed and report.compile_check_passed, report.to_dict()
    main, exe = tmp_path / "main.rs", tmp_path / "guards.exe"
    main.write_text(RUST_GUARD_MAIN, encoding="utf-8")
    done = subprocess.run(["rustc", "--edition=2021", "-O", str(main), "-o", str(exe)], capture_output=True, text=True, timeout=60)
    assert done.returncode == 0, done.stderr
    done = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
    assert done.returncode == 0 and "guards hold" in done.stdout, done.stderr


@pytest.mark.parametrize("target", ["python", "rust"])
@pytest.mark.parametrize("clause", [
    "forall |k: int| k * k >= x - x",
    "forall |k: int| 0 <= k ==> k + x >= x",
    "forall |k: int| k < 10 ==> k < 11",
    "exists |k: int| k == k + 0 && x == x",
    "forall |k: i64| k <= x || k > x",
    "forall |k: int| 0 <= k || k < 10",
    "forall |i: int, j: int| i <= j && j <= i ==> i == j",
])
def test_unbounded_quantifiers_are_refused_not_dropped(tmp_path, target, clause):
    source = f"fn f(x: i64) -> i64 requires {{ x > 0; {clause}; }} ensures {{ result == x; }} {{ return x; }}"
    report, out = guarded(tmp_path, target, source, extra=("receipt",))
    assert not report.passed and report.errors[0]["rule"] == "BUILD_BLOCKED_BY_PLUGIN" and report.verify_report.passed
    [found] = [f for p in report.plugins for f in p["findings"] if f["severity"] == "ERROR"]
    assert found["rule"] == "GUARD_NOT_EXECUTABLE" and found["function"] == "f"
    assert not out.exists() and not list(tmp_path.glob("*.receipt.json"))


def test_unbounded_quantifier_inside_a_spec_fn_is_refused_too(tmp_path):
    report, out = guarded(tmp_path, "python", """spec fn odd(x: int) -> bool { exists |k: int| x == 2 * k + 1 }
fn f(x: i64) -> i64 requires { odd(x); } ensures { result == x; } { return x; }""")
    assert not report.passed and "spec fn 'odd'" in report.plugins[0]["findings"][0]["message"] and not out.exists()


@pytest.mark.parametrize("target", ["python", "rust"])
def test_guard_never_shadows_a_user_declaration(tmp_path, target):
    impl = """fn f(x: i64) -> i64 requires { x > 0; } ensures { result == x; } { return checked_f(x); }"""
    spec, helper = impl.replace(" { return checked_f(x); }", ""), "fn checked_f(x: i64) -> i64 ensures { result == x; } { return x; }"
    paths = project(tmp_path, spec, "{ return checked_f(x); }\n" + helper)
    out = tmp_path / "o"
    assert build_verified(*paths, target, out).passed
    out.unlink()
    report = build_verified(*paths, target, out, plugins=PluginConfig(plugins=("boundary-guard",)))
    assert not report.passed and report.plugins[0]["findings"][0]["rule"] == "GUARD_NAME_COLLISION" and not out.exists()


def test_guard_leaves_verified_code_and_hostile_names_alone(tmp_path):
    source = """struct ValueError { len: i64 }
fn _zeta_guard_at(range: Array<i64>, all: i64) -> i64 requires { forall |type: int| 0 <= type && type < len(range) ==> range[type] < all; } ensures { result == all; } { return all; }
fn max(id: ValueError, lambda: i64) -> i64 requires { id.len < lambda; } ensures { result == lambda; } { return lambda; }"""
    for target in ("python", "rust"):
        report, out = guarded(tmp_path, target, source)
        assert report.passed, report.to_dict()
        with_guard = out.read_text(encoding="utf-8")
        assert build_verified(*[tmp_path / f"g.zeta{end}" for end in (".spec", ".lock.json", "")], target, out).passed
        assert with_guard.startswith(out.read_text(encoding="utf-8"))
        if target == "python":
            out.write_text(with_guard, encoding="utf-8")
            m = load_module(out)
            assert m["checked__zeta_guard_at"]([1, 2], 3) == 3 and m["checked_max"](m["ValueError"](1), 2) == 2
            for call in (lambda: m["checked__zeta_guard_at"]([1, 3], 3), lambda: m["checked_max"](m["ValueError"](2), 2)):
                with pytest.raises(ValueError, match="Precondition violated"):
                    call()


@pytest.mark.parametrize("name", ["bank_transfer", "binary_search", "order_settlement", "rbac_state_machine", "ring_buffer"])
def test_every_example_gets_guards_in_both_languages(tmp_path, name):
    paths = [EXAMPLES / f"{name}{end}" for end in (".zeta.spec", ".zeta.lock.json", ".zeta")]
    for target in ("python", "rust"):
        report = build_verified(*paths, target, tmp_path / target, compile_check=True, plugins=PluginConfig(plugins=("boundary-guard",)))
        assert report.passed, report.to_dict()
        locked = {it.name for it in parse_source(read_source(paths[0])).items if isinstance(it, FnDecl)}
        assert report.plugins[0]["details"]["guards"] == {f: f"checked_{f}" for f in locked}


# ---------------------------------------------------------------------------
# 7. Clause printer, shared by every message above
# ---------------------------------------------------------------------------


def test_printed_clauses_parse_back_to_the_same_tree():
    extra = """struct S { a: i64, b: Array<i64> }
        spec fn g(x: int, s: S) -> int { if (x > 0) == true { -(-x) - (3 - x) } else { (x + 1) * -2 % 7 } }
        fn f(x: int, s: S) -> S ensures { !(x > 0 && s.a == 1) || x - (1 - 2) == (x - 1) - 2; (x > 0 ==> x > 1) ==> x > 2;
            x > 0 ==> x > 1 ==> x > 2; (forall |k: int| 0 <= k && k < 3 ==> k < 4) && x == 1; result == S { a: x as i64, b: [1, 2] };
            (if x > 0 { s } else { result }).a == old(s).b[g(x, s)] as int; };"""
    count = 0
    for source in [extra, *(read_source(p) for p in sorted(EXAMPLES.glob("*.zeta.spec")))]:
        for item in parse_source(source).items:
            clauses = [*getattr(item, "requires", []), *getattr(item, "ensures", []), *([item.body] if isinstance(item, SpecFnDecl) else [])]
            for clause in clauses:
                again = parse_source("fn f() ensures { " + format_expr(clause) + "; };").items[0].ensures[0]
                assert _canon_expr(again) == _canon_expr(clause), format_expr(clause)
                count += 1
    assert count > 100


def test_documented_case_file_and_verdict_are_valid(tmp_path):
    manual = (ROOT / "docs" / "zeta-lang.md").read_text(encoding="utf-8")
    source = re.findall(r"```zeta\n(.*?)```", manual, re.S)[0]
    cases, verdict = re.findall(r"```json\n(.*?)```", manual, re.S)
    path = tmp_path / "manual.zeta.cases.json"
    path.write_text(cases, encoding="utf-8")
    session = check(source, "golden-cases", "frame-check", "ambiguity-check", cases=path)
    assert session.passed and len(session.results) == 3, findings(session)
    passed, found = parse_plugin_verdict(verdict.encode())
    assert not passed and found[0].severity == "ERROR"


def test_plugin_registry_points_at_real_functions():
    assert list(BUILTIN_PLUGINS) == ["golden-cases", "frame-check", "ambiguity-check", "boundary-guard", "receipt"]
    for entry in BUILTIN_PLUGINS.values():
        module, function = entry.target.split(":")
        assert callable(getattr(importlib.import_module(module), function))

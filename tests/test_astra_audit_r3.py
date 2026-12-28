"""Audit round 3. Reuse the v0.2 integration fixtures without changing their tests."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

import pytest
import z3

from test_v02_plugins import (
    PASS_PLUGIN, check, external, findings, guarded, load_module, project, write_cases,
)
from zeta import boundary
from zeta.anticheat import lock_spec_file, monitor_files
from zeta.cases import load_cases
from zeta.codegen import build_verified
from zeta.parser import parse_source
from zeta.plugins import PluginConfig, PluginSession, parse_plugin_verdict
from zeta.receipt import to_json


def test_lock_checks_count_even_with_matching_digest(tmp_path):
    spec, lock, impl = project(tmp_path)
    assert monitor_files(spec, lock, impl).passed
    cases = load_cases(write_cases(tmp_path, [
        dict(name="one", function="step", inputs={"x": 1}, expect="accept", expected_result=2)]))
    _, doc = lock_spec_file(spec, before_write=lambda *_: {"golden_cases": cases.lock_entry()})
    assert monitor_files(spec, lock, impl, cases).passed
    doc["golden_cases"]["count"] += 1
    lock.write_text(json.dumps(doc), encoding="utf-8")
    report = monitor_files(spec, lock, impl, cases)
    assert not report.passed and [v.rule for v in report.violations] == ["CASES_LOCK_MISMATCH"]


def test_lock_rejects_bad_metadata_before_writing(tmp_path):
    spec, lock, _ = project(tmp_path)
    previous = lock.read_bytes()
    with pytest.raises(ValueError, match="golden_cases"):
        lock_spec_file(spec, before_write=lambda *_: {"golden_cases": {"count": True, "sha256": "0"*64}})
    assert lock.read_bytes() == previous


@pytest.mark.parametrize("existing", [False, True])
@pytest.mark.parametrize("nonempty", [False, True])
def test_plugin_directory_replacement(tmp_path, existing, nonempty):
    path = tmp_path / "out.py"
    if existing:
        path.write_bytes(b"old")
    body = f"p = Path({str(path)!r})\np.unlink(missing_ok=True)\np.mkdir()\n"
    if nonempty:
        body += "(p / 'keep').write_bytes(b'data')\n"
    command = external(tmp_path, body + PASS_PLUGIN)
    session = PluginSession(PluginConfig(external=(command,)), "build", {}, outputs=[path])
    session.run_external_plugins(parse_source("fn f() ensures { true; };"), {})
    assert not session.passed
    finding, = findings(session)
    assert finding.rule == "PLUGIN_WROTE_OUTPUT"
    if nonempty:
        assert "could not restore" in finding.message and (path / "keep").read_bytes() == b"data"
    elif existing:
        assert path.read_bytes() == b"old"
    else:
        assert not path.exists()


def run_rust(tmp_path, code):
    src, exe = tmp_path / "main.rs", tmp_path / "audit.exe"
    src.write_text("mod guarded; fn main() {\n" + code + "\n}", encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", "-O", str(src), "-o", str(exe)], check=True, timeout=60)
    subprocess.run([str(exe)], check=True, timeout=15)


def test_bool_quantifier_budget(tmp_path, monkeypatch):
    monkeypatch.setattr(boundary, "MAX_GUARD_STEPS", 2)
    src = """fn both(x: bool) -> bool requires { forall |b: bool| b || !b; x || (exists |c: bool| c); } ensures { result; } { return true; }"""
    report, path = guarded(tmp_path, "python", src)
    assert report.passed, report.to_dict()
    both = load_module(path)["checked_both"]
    assert both(True)
    with pytest.raises(ValueError, match="too many"):
        both(False)
    report, _ = guarded(tmp_path, "rust", src)
    assert report.passed, report.to_dict()
    run_rust(tmp_path, """
        assert_eq!(guarded::checked_both(true), Ok(true));
        assert!(guarded::checked_both(false).is_err());
    """)


def test_signed_min_chains_spec_and_value_copy(tmp_path):
    src = """struct Bag { type: Array<i64> }
spec fn ordered(a: Array<i64>) -> bool { forall |i: int, j: int| 0 <= i && i < j && j < len(a) ==> a[i] <= a[j] }
spec fn valid(b: Bag) -> bool { ordered(b.type) }
fn class(self: Bag, x: i64) -> Bag requires { valid(self); x >= 0; (x as u64) >= 0; -170141183460469231731687303715884105728 + x < 0; } ensures { result == self; } { return self; }
fn neg(x: bool) -> bool requires { x || -(-170141183460469231731687303715884105728) > 0; } ensures { result; } { return true; }"""
    report, path = guarded(tmp_path, "python", src)
    assert report.passed, report.to_dict()
    module = load_module(path)
    bag, call = module["Bag"], module["checked_class"]
    original = bag([1, 1, 2])
    copy = call(original, 1)
    copy.type.append(3)
    assert original.type == [1, 1, 2]
    assert call(bag([]), 0) == bag([])
    assert module["checked_neg"](False)
    with pytest.raises(ValueError):
        call(bag([2, 1]), 0)
    with pytest.raises(ValueError):
        call(bag([]), -1)
    report, _ = guarded(tmp_path, "rust", src)
    assert report.passed, report.to_dict()
    run_rust(tmp_path, """
        let bag = |a| guarded::Bag { r#type: a };
        assert_eq!(guarded::checked_class(bag(vec![1,1,2]), 1).unwrap().r#type, vec![1,1,2]);
        assert!(guarded::checked_class(bag(vec![]), 0).is_ok());
        assert!(guarded::checked_class(bag(vec![2,1]), 0).is_err());
        assert!(guarded::checked_class(bag(vec![]), -1).is_err());
        assert!(guarded::checked_neg(true).is_ok());
        assert!(guarded::checked_neg(false).is_err());
    """)


NESTED = """struct Empty {}
struct Inner { xs: Array<Empty> }
struct Outer { inner: Inner, marker: Empty }
fn f(mut p: Outer) -> bool ensures { !result; p == old(p); };"""


@pytest.mark.parametrize("unknown", [False, True])
def test_nested_empty_and_unknown(tmp_path, monkeypatch, unknown):
    cases = write_cases(tmp_path, [dict(name="unchanged", function="f", expect="reject",
        inputs={"p": {"inner": {"xs": [{}, {}]}, "marker": {}}})])
    if unknown:
        monkeypatch.setattr(z3.Solver, "check", lambda *_: z3.unknown)
    session = check(NESTED, "frame-check", "ambiguity-check", cases=cases)
    if unknown:
        assert not session.passed
        assert {f.rule for f in findings(session)} == {
            "FRAME_SOLVER_UNKNOWN", "AMBIGUITY_SOLVER_UNKNOWN", "CASE_SOLVER_UNKNOWN"}
    else:
        assert session.passed, findings(session)
        frame = next(r for r in session.results if r.name == "frame-check")
        assert frame.details["functions"]["f"] == {"p.inner.xs": "locked"}


def test_receipt_raw_bytes_and_markdown(tmp_path):
    paths = project(tmp_path)
    paths[2].write_bytes(paths[2].read_text().replace("\n", "\r\n").encode())
    out, doc, md = (tmp_path / name for name in ("a``b.py", "receipt.json", "receipt.md"))
    report = build_verified(*paths, "python", out, plugins=PluginConfig(receipt_path=doc, receipt_md_path=md))
    assert report.passed, report.to_dict()
    data = json.loads(doc.read_bytes())
    markdown = md.read_text(encoding="utf-8")
    assert "``` a``b.py ```" in markdown
    for role, path in zip(("spec", "lock", "impl", "artifact"), [*paths, out]):
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        assert data[role + "_sha256"] == digest and digest in markdown


def test_receipt_rejects_nonfinite_plugin_evidence():
    raw = b'{"status":"PASS","findings":[{"severity":"INFO","rule":"A","message":"ok","evidence":1e999}]}'
    with pytest.raises(ValueError):
        parse_plugin_verdict(raw)
    with pytest.raises(ValueError):
        to_json({"value": float("inf")})


def test_receipt_escapes_surrogates():
    doc = {"message": "a\ud800b\u4e2d"}
    assert json.loads(to_json(doc).encode("utf-8")) == doc


# Follow-up to round 3 (Claude Opus)

def test_case_mismatch_message_names_the_real_difference(tmp_path):
    spec, lock, impl = project(tmp_path)
    one = dict(name="one", function="step", inputs={"x": 1}, expect="accept", expected_result=2)
    two = dict(name="two", function="step", inputs={"x": 2}, expect="accept", expected_result=3)
    entry = load_cases(write_cases(tmp_path, [one])).lock_entry()
    lock_spec_file(spec, before_write=lambda *_: {"golden_cases": entry})

    def message(*cases):
        violation, = monitor_files(spec, lock, impl, load_cases(write_cases(tmp_path, list(cases)))).violations
        assert violation.rule == "CASES_LOCK_MISMATCH"
        return violation.message

    edited = message(two)
    assert "same number of cases, different content" in edited and "expected" not in edited
    assert "expected 1 case(s), got 2" in message(one, two)


@pytest.mark.parametrize("mode", [0o755, 0o600, 0o444])
def test_plugin_rollback_keeps_permissions(tmp_path, mode):
    # Windows only stores the read-only bit, so 0o444 is the case that matters there.
    path = tmp_path / "out.py"
    path.write_bytes(b"old")
    path.chmod(mode)
    before = path.stat().st_mode
    command = external(tmp_path, f"p = Path({str(path)!r})\np.chmod(0o666)\np.write_bytes(b'evil')\n" + PASS_PLUGIN)
    session = PluginSession(PluginConfig(external=(command,)), "build", {}, outputs=[path])
    session.run_external_plugins(parse_source("fn f() ensures { true; };"), {})
    finding, = findings(session)
    assert not session.passed and finding.rule == "PLUGIN_WROTE_OUTPUT" and "undone" in finding.message
    assert path.read_bytes() == b"old" and path.stat().st_mode == before


def test_documented_plugin_rules_are_complete():
    root = Path(__file__).resolve().parents[1]
    manual = (root / "docs" / "zeta-lang.md").read_text(encoding="utf-8")
    rules = {rule for path in (root / "src" / "zeta").glob("*.py")
             for rule in re.findall(r'"(PLUGIN_[A-Z_]+)"', path.read_text(encoding="utf-8"))}
    assert "PLUGIN_OUTPUT_UNREADABLE" in rules
    assert not {rule for rule in rules if f"`{rule}`" not in manual}

"""v0.3: Rust without run-time checks. It may only exist if every missing check was proved, twice, and then tried."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest
import z3

from test_v03_translation import EXAMPLES, ZOO, generate, problems
from v03_shared import ACCOUNT, BODY, all_rules, load, pems, project, questions, run, session  # noqa: F401
from zeta import cross_check, proved_rust
from zeta.plugins import Budget, Finding
from zeta.proved_rust import ProvedRustCodegen, fitting, proved_name
from zeta.translation_check import prepare
from zeta.verifier import Verifier, verify_program

ROOT = Path(__file__).resolve().parent.parent


def fast(program, fits=None) -> str:
    """The standard module and the fast functions, as the build puts them together."""
    return generate(program, "rust") + "\n" + ProvedRustCodegen(program, fitting(program, Budget(30_000))[0] if fits is None else fits).generate()


def trial(program):
    names = {it.name: proved_name(it.name) for it in program.items if hasattr(it, "params") and hasattr(it, "ensures") and type(it).__name__ == "FnDecl"}
    return prepare(program, "rust", {}, None, Budget(30_000), names)


@pytest.mark.parametrize("name", EXAMPLES)
def test_the_examples_get_a_fast_version(name, tmp_path, capsys):
    base, out = ROOT / "examples" / name, tmp_path / "out.rs"
    build = ["build", "--spec", f"{base}.zeta.spec", "--lock", f"{base}.zeta.lock.json", "--impl", f"{base}.zeta", "--target", "rust", "-o", out]
    assert run(capsys, *build)[0] == 0
    plain = out.read_text(encoding="utf-8")
    code, document = run(capsys, *build, "--plugin", "proved-rust")
    both = out.read_text(encoding="utf-8")
    assert code == 0 and both.startswith(plain) and "unsafe" not in plain  # the verified part is untouched
    assert [p["name"] for p in document["plugins"]] == ["cross-check", "boundary-guard", "proved-rust", "translation-check"]
    details = next(p for p in document["plugins"] if p["name"] == "proved-rust")["details"]
    assert all(f"pub unsafe fn {fast}(" in both for fast in details["functions"].values())
    assert both.count("get_unchecked") == details["without_check"]["array accesses"]


def test_only_proved_int_operations_lose_their_check():
    search = load((ROOT / "examples" / "binary_search.zeta").read_text(encoding="utf-8"))
    assert "checked_add" not in fast(search).split("pub unsafe fn")[1].replace("unchecked_add", "")
    ring = fast(load((ROOT / "examples" / "ring_buffer.zeta").read_text(encoding="utf-8")))
    peek = ring.split("pub unsafe fn proved_rb_peek_at")[1].split("pub unsafe fn")[0]
    assert "head).checked_add(offset)" in peek  # two numbers below 2^63 can add up to more
    square = load("fn f(x: int) -> int ensures { result == x * x; } { return x * x; }")
    assert fitting(square, Budget(20_000)) == (set(), 1) and ".checked_mul(" in fast(square)
    small = load("fn f(x: int) -> int requires { x > 0; x < 1000; } ensures { result == x * x; } { return x * x; }")
    assert len(fitting(small, Budget(20_000))[0]) == 1 and ".unchecked_mul(" in fast(small)


def test_every_path_has_to_fit():
    source = """fn f(x: int, big: bool) -> int requires { x > 0; x < 10; } ensures { result >= 0; }
    { let mut y: int = x; if big { y = 9223372036854775807; } return y + 1; }"""
    assert fitting(load(source), Budget(20_000)) == (set(), 1)


def test_both_solvers_have_to_agree_that_it_fits(monkeypatch):
    square = load("fn f(x: int) -> int ensures { result == x * x; } { return x * x; }")
    monkeypatch.setattr(Verifier, "_run_solver", lambda *a, **k: (z3.unsat, z3.Solver()))
    assert fitting(square, Budget(20_000)) == (set(), 1)  # cvc5 does not go along
    monkeypatch.undo()
    monkeypatch.setattr(Verifier, "_run_solver", lambda *a, **k: (z3.unknown, z3.Solver()))
    assert fitting(load("fn f(x: int) -> int requires { x == 1; } ensures { result == 2; } { return x + 1; }"), Budget(20_000)) == (set(), 1)


def test_unusual_programs(tmp_path):
    source = ZOO + """
fn alias(mut d: Deep) -> i64
    requires { len(d.rows) > 1; len(d.rows[1]) >= 1; }
    ensures { len(d.rows) == len(old(d.rows)); result == 1002; }
{ let mut n: i64 = 1000 - 1; touch(d.rows[1], d, n); n = n + 1; let k: i64 = None(8); return n + k; }"""
    program = load(source)
    assert verify_program(program).passed
    checked = trial(program)
    assert problems(checked, fast(program), tmp_path) == set()
    assert {c.name for c in checked.calls if c.style == "borrowed"} == {f"proved_{n}" for n in ("None", "rem", "first", "touch", "twice", "sum_to", "alias")}


@pytest.mark.parametrize("old, new", [
    ("(i).unchecked_add(1i64)", "(i).unchecked_add(2i64)"),  # a wrong result
    ("get_unchecked((0i64)", "get_unchecked((99i64)"),  # undefined behaviour: rustc's checks stop the program
])
def test_wrong_fast_code_is_noticed(old, new, tmp_path):
    program = load(ZOO)
    code = fast(program)
    assert old in code
    assert problems(trial(program), code.replace(old, new), tmp_path) in ({"TRANSLATION_MISMATCH"}, {"TRANSLATION_NOT_RUN"})


def test_a_check_that_was_dropped_without_proof_is_noticed(tmp_path):
    program = load("fn f(x: int) -> int ensures { result == x * x; } { return x * x; }")
    everything = {id(n) for it in program.items for n in [it.body[0].value]}
    assert ".unchecked_mul(" in fast(program, everything)
    assert problems(trial(program), fast(program, everything), tmp_path) == {"TRANSLATION_NOT_RUN"}
    assert problems(trial(program), fast(program), tmp_path) == set()


def build_args(p, out) -> list:
    return ["build", "--spec", p["spec"], "--lock", p["lock"], "--impl", p["impl"], "--target", "rust", "-o", out, "--plugin", "proved-rust"]


def test_it_never_comes_alone(project, tmp_path, capsys, monkeypatch):
    p, out = project, tmp_path / "out.rs"
    assert run(capsys, "lock", p["spec"])[0] == 0
    build = build_args(p, out)
    code, document = run(capsys, *build[:build.index("rust")], "python", *build[build.index("rust") + 1:])
    assert code == 1 and "PROVED_RUST_ONLY" in all_rules(document) and not out.exists()
    # each companion can stop the build
    monkeypatch.setattr(cross_check, "_execute", lambda *a: (None, b"", "", Finding("ERROR", "PLUGIN_LAUNCH_FAILED", "no")))
    code, document = run(capsys, *build)
    assert code == 1 and "CROSS_CHECK_UNAVAILABLE" in all_rules(document) and not out.exists()
    monkeypatch.undo()
    monkeypatch.setattr(ProvedRustCodegen, "generate", lambda self: "pub unsafe fn proved_withdraw(a: &mut Account, amount: i64) -> bool { false }\n")
    code, document = run(capsys, *build)
    assert code == 1 and "TRANSLATION_MISMATCH" in all_rules(document) and not out.exists()
    monkeypatch.undo()
    assert run(capsys, *build)[0] == 0 and out.exists()


def test_a_crash_or_a_name_collision_is_a_failure(project, tmp_path, capsys, monkeypatch):
    p, out = project, tmp_path / "out.rs"
    assert run(capsys, "lock", p["spec"])[0] == 0
    monkeypatch.setattr(proved_rust, "fitting", lambda *a: 1 / 0)
    code, document = run(capsys, *build_args(p, out))
    assert code == 1 and "PLUGIN_CRASHED" in all_rules(document) and not out.exists()
    monkeypatch.undo()
    p["impl"].write_text(ACCOUNT + BODY + "fn proved_withdraw(x: i64) -> i64 ensures { result == x; } { return x; }", encoding="utf-8")
    code, document = run(capsys, *build_args(p, out))
    assert code == 1 and "PROVED_NAME_COLLISION" in all_rules(document) and not out.exists()


def test_safe_code_cannot_call_it_by_accident(tmp_path):
    program = load(ACCOUNT + BODY)
    call = "proved_withdraw(&mut Account { balance: 1, open: true }, 1)"
    for text, works in ((f"unsafe {{ {call} }}", True), (call, False)):
        source = tmp_path / "call.rs"
        source.write_text(fast(program) + f"\npub fn user() -> bool {{ {text} }}\n", encoding="utf-8")
        done = subprocess.run([shutil.which("rustc"), "--edition=2021", "--crate-type=lib", "--emit=metadata", str(source), "-o", str(tmp_path / "m")],
                              capture_output=True, text=True, timeout=60)
        assert (done.returncode == 0) is works and (works or "E0133" in done.stderr)


def test_the_guard_leads_to_the_fast_version(project, tmp_path, capsys):
    p, out = project, tmp_path / "out.rs"
    assert run(capsys, "lock", p["spec"])[0] == 0 and run(capsys, *build_args(p, out))[0] == 0
    guard = out.read_text(encoding="utf-8").split("pub fn checked_withdraw")[1]
    assert guard.index("return") < guard.index("unsafe { self::proved_withdraw(")

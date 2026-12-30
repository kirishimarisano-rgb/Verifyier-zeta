"""v0.3: `zeta suggest` guesses loop invariants. A guess is worth nothing until `zeta verify` has proved it."""

from __future__ import annotations

import copy

import pytest

from v03_shared import load, run
from zeta import suggest as module
from zeta.interp import Fault, Interpreter
from zeta.parser import parse_source
from zeta.review import contract_sha256
from zeta.suggest import LoopHints, SuggestionError, Suggestions, insert, suggest
from zeta.typecheck import typecheck_program
from zeta.verifier import verify_program

FILL = """// Fills an array.
fn fill(mut a: Array<i64>, value: i64)
    ensures { len(a) == len(old(a)); forall |k: int| 0 <= k && k < len(a) ==> a[k] == value; }
{
    let mut i: int = 0;
    while i < len(a) { a[i] = value; i = i + 1; } // from left to right
}
"""
HALVE = """fn halve(n: int) -> int
    requires { n >= 0; }
    ensures { 2 * result <= n; n < 2 * result + 2; }
{
    let mut left: int = n;
    let mut half: int = 0;
    while left >= 2 { left = left - 2; half = half + 1; }
    return half;
}
"""
ALL_POSITIVE = """fn all_positive(a: Array<i64>) -> bool
    ensures { result == (forall |k: int| 0 <= k && k < len(a) ==> a[k] > 0); }
{
    let mut good: bool = true;
    let mut i: int = 0;
    while i < len(a) { if a[i] <= 0 { good = false; } i = i + 1; }
    return good;
}
"""
CONTAINS = """fn contains(a: Array<i64>, x: i64) -> bool
    ensures { result == (exists |k: int| 0 <= k && k < len(a) && a[k] == x); }
{
    let mut i: int = 0;
    while i < len(a) { if a[i] == x { return true; } i = i + 1; }
    return false;
}
"""
TWO_LOOPS = """fn twice(mut a: int, mut b: int)
    requires { a >= 0; b >= 0; }
    ensures { a == 0; b == old(a) + old(b); }
{
    let mut i: int = 0;
    while i < 3 { i = i + 1; }
    while a > 0 { a = a - 1; b = b + 1; }
}
"""


@pytest.mark.parametrize("text", [FILL, HALVE, ALL_POSITIVE, CONTAINS, TWO_LOOPS], ids=["ranges", "equation", "inside", "exists", "two loops"])
def test_programs_without_a_single_invariant_verify_afterwards(text: str) -> None:
    assert not verify_program(load(text)).passed
    result = suggest(load(text))
    assert result.verified and not result.bugs and not result.failures
    changed = insert(text, result)
    program = parse_source(changed)
    typecheck_program(program)
    assert verify_program(program).passed
    assert contract_sha256(program) == contract_sha256(load(text))


def test_only_lines_are_added_and_only_needed_ones() -> None:
    result = suggest(load(FILL))
    assert result.loops == [LoopHints("fill", 6, ["0 <= i", "len(a) == len(old(a))", "forall |k: int| 0 <= k && k < i ==> a[k] == value"], "len(a) - i")]
    changed = insert(FILL, result)
    assert [line for line in changed.split("\n") if "invariant" not in line and "decreases" not in line] == [
        *FILL.split("\n")[:5], "    while i < len(a)", "    { a[i] = value; i = i + 1; } // from left to right", "}", ""]


def test_existing_invariants_and_measures_stay() -> None:
    text = FILL.replace("while i < len(a) {", "while i < len(a)\n        invariant { i >= 0; }\n        decreases { len(a) + 7 - i }\n    {")
    result = suggest(load(text))
    assert result.verified and result.loops[0].decreases is None and "0 <= i" not in result.loops[0].invariants
    changed = insert(text, result)
    assert "invariant { i >= 0; }" in changed and "decreases { len(a) + 7 - i }" in changed and changed.count("decreases") == 1


def test_a_finished_program_needs_nothing() -> None:
    result = suggest(load(insert(FILL, suggest(load(FILL)))))
    assert result.verified and not result.loops


def test_a_wrong_program_gets_an_example_and_not_an_invariant() -> None:
    program = load(FILL.replace("while i < len(a) {", "while i < len(a) - 1 {"))
    result = suggest(program)
    assert not result.verified and not result.loops
    (name, inputs, fault), = result.bugs
    assert (name, fault.rule) == ("fill", "postcondition")
    with pytest.raises(Fault):  # the example can be replayed
        bare = copy.deepcopy(program)
        bare.items[0].body[1].invariants, bare.items[0].body[1].decreases = [], None
        Interpreter(bare.items).call(name, inputs)


def test_one_wrong_function_does_not_stop_the_others() -> None:
    result = suggest(load(FILL.replace("while i < len(a) {", "while i < len(a) - 1 {") + HALVE))
    assert [name for name, _, _ in result.bugs] == ["fill"] and [h.function for h in result.loops] == ["halve"]
    assert not result.verified


# ---------------------------------------------------------------------------
# Nothing that this module believes can turn into a PASS
# ---------------------------------------------------------------------------


def test_the_last_word_belongs_to_the_verifier(monkeypatch: pytest.MonkeyPatch) -> None:
    """Even if the search takes everything for proved, the result is measured by `zeta verify`."""
    def lie(program, loop, changed):
        return [parse_source("fn f(i: int) requires { i == 0; } { }").items[0].requires[0]], []

    monkeypatch.setattr(module, "_guess", lie)
    monkeypatch.setattr(module._Workshop, "try_out", lambda self, budget, count=60: None)
    monkeypatch.setattr(module._Prover, "_solve_obligation", lambda self, ob: None)
    monkeypatch.setattr(module, "_shorten", lambda *args: None)  # it would leave the lie out as "not needed"
    result = suggest(load(FILL))
    assert result.loops and not result.verified
    assert "loop_invariant_preserve" in {f.rule for f in result.failures}


def test_wrong_guesses_are_dropped(monkeypatch: pytest.MonkeyPatch) -> None:
    real = module._guess
    wrong = parse_source("fn f(i: int, a: Array<i64>, value: i64) requires { i == 0; i <= 1000; value == 7 ==> i == i + 1; } { }").items[0].requires
    monkeypatch.setattr(module, "_guess", lambda *args: ([*wrong, *real(*args)[0]], real(*args)[1]))
    result = suggest(load(FILL))
    assert result.verified and not {"i == 0", "i <= 1000", "value == 7 ==> i == i + 1"} & set(result.loops[0].invariants)


def test_unknown_is_not_a_proof(monkeypatch: pytest.MonkeyPatch) -> None:
    import z3

    program = load(FILL)
    monkeypatch.setattr(z3.Solver, "check", lambda self, *assumptions: z3.unknown)
    result = suggest(program, limit_s=20)
    assert not result.verified and result.failures


def test_hints_that_do_not_prove_the_program_are_not_written() -> None:
    program = load(FILL)
    with pytest.raises(SuggestionError):
        insert(FILL, Suggestions(program, [LoopHints("fill", 6, ["0 <= i"], "len(a) - i")], verified=True))


def test_a_hint_cannot_change_the_contract() -> None:
    text = "fn f() -> int\n    ensures { result == 1; }\n{ let mut i: int = 0; while i < 1 { i = i + 1; } return i; }\n"
    smuggled = "true } decreases { 1 - i } { i = i + 1; } return 1; } fn g() -> int ensures { true; } { let mut i: int = 0; while i < 1 invariant { true"
    with pytest.raises(SuggestionError):
        insert(text, Suggestions(load(text), [LoopHints("f", 3, [smuggled], "1 - i")], verified=True))


def test_the_search_ends(monkeypatch: pytest.MonkeyPatch) -> None:
    text = FILL.replace("ensures {", "ensures { forall |x: int| x * x * x != 114 * value + 7 * len(a);")
    result = suggest(load(text), limit_s=3, timeout_ms=200)
    assert not result.verified


def test_long_runs_do_not_make_true_guesses_look_false() -> None:
    """A run with a million rounds is cut off. Before, the guesses were evaluated without fuel and thrown away."""
    text = "fn down(n: int) -> int\n    requires { n >= 1000000; }\n    ensures { result == 0; }\n{ let mut i: int = n; while i > 0 { i = i - 1; } return i; }\n"
    result = suggest(load(text))
    assert result.verified and result.loops[0].decreases == "i"


def test_equations_are_exact() -> None:
    x, y = (parse_source(f"fn f({n}: int) requires {{ {n} == 0; }} {{ }}").items[0].requires[0].left for n in "xy")
    rows = [[v, 3 * v + 2] for v in range(8)]
    assert [module.format_expr(e) for e in module._equations([x, y], rows)] == ["3 * x + 2 == y"]
    assert list(module._equations([x, y], [*rows, [9, 9]])) == []
    assert list(module._equations([x, y], rows[:3])) == []  # too few runs prove nothing


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------


def test_command_line(tmp_path, capsys) -> None:
    source, out = tmp_path / "fill.zeta", tmp_path / "new.zeta"
    source.write_text(FILL, encoding="utf-8")
    code, payload = run(capsys, "suggest", str(source), "-o", str(out), "--json")
    assert code == 0 and payload["command"] == "suggest" and payload["loops"][0]["decreases"] == "len(a) - i"
    assert run(capsys, "verify", str(out), "--json")[0] == 0
    assert source.read_text(encoding="utf-8") == FILL
    code, payload = run(capsys, "suggest", str(source), "-o", str(source), "--json")
    assert code == 1 and source.read_text(encoding="utf-8") == FILL


def test_command_line_writes_nothing_for_a_wrong_program(tmp_path, capsys) -> None:
    source, out = tmp_path / "fill.zeta", tmp_path / "new.zeta"
    source.write_text(FILL.replace("a[i] = value;", "a[i] = 0;"), encoding="utf-8")
    code, payload = run(capsys, "suggest", str(source), "-o", str(out), "--json")
    assert code == 1 and not out.exists() and payload["bugs"][0]["rule"] == "postcondition"

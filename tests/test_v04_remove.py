"""`remove(m, key)`: the same meaning in both frontends, in the interpreter, in Python, in Rust, in the guards and in a review."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest
from test_v04_build import EVERYTHING, GUARDED, build
from test_v04_frontends import backward, forward

from zeta.mutate import contract_items, edit_mutants
from zeta.parser import parse_source
from zeta.verifier import verify_program
from zeta.typecheck import TypeCheckError, typecheck_program

CONTRACT = """
enum Door { Front, Back }
struct Visit { who: u32, left: i64 }

fn close(mut open: Map<u64, Visit>, id: u64) -> bool
    ensures {
        !has_key(open, id);
        open == remove(old(open), id);
        result == has_key(old(open), id);
        forall |k: u64| k != id ==> has_key(open, k) == has_key(old(open), k);
    }
@
fn without(open: Map<Door, Visit>, door: Door) -> Map<Door, Visit>
    requires { get_or(remove(open, Door::Front), door, Visit { who: 0, left: 1 }).left >= 1; }
    ensures { result == remove(open, door); forall |d: Door| has_key(result, d) ==> d != door && result[d] == open[d]; }
@
fn forget_two(mut open: Map<u64, Visit>, a: u64, b: u64) -> i64
    requires { !has_key(remove(open, a), b); }
    ensures { open == remove(remove(old(open), a), b); result == 0; }
@
"""
BODIES = {
    "close": "let was: bool = has_key(open, id); open = remove(open, id); return was;",
    "without": "let mut left: Map<Door, Visit> = remove(open, door); left = remove(left, door); return left;",
    "forget_two": "open = remove(remove(open, a), b); return 0;",
}


def program(contract: str = CONTRACT, bodies: dict[str, str] = BODIES) -> str:
    for body in bodies.values():
        contract = contract.replace("@", "{" + body + "}", 1)
    return contract


def test_both_frontends_prove_it() -> None:
    assert forward(program()) == set() and backward(program()) == set()


@pytest.mark.parametrize("name, before, after", [
    ("close", "open = remove(open, id);", ""),
    ("close", "remove(open, id)", "remove(open, 0)"),
    ("close", "remove(open, id)", "remove(remove(open, id), 7)"),
    ("without", "left = remove(left, door); return left;", "return open;"),
    ("without", "remove(open, door);", "remove(open, Door::Back);"),
    ("forget_two", "remove(remove(open, a), b)", "remove(open, b)"),
])
def test_both_frontends_refuse_the_wrong_ones(name: str, before: str, after: str) -> None:
    assert before in BODIES[name]
    wrong = program(bodies={**BODIES, name: BODIES[name].replace(before, after, 1)})
    assert forward(wrong) == {"postcondition"} and "WP_FRONTENDS_DISAGREE" in backward(wrong), "the second one is not convinced either"


@pytest.mark.parametrize("call", ["remove(m)", "remove(m, 1, 2)", "remove(a, 1)", "remove(m, true)", "remove(1, 1)"])
def test_what_it_takes(call: str) -> None:
    with pytest.raises(TypeCheckError, match=r"remove\(\)"):
        typecheck_program(parse_source(f"fn f(m: Map<u32, i64>, a: Array<i64>) -> bool ensures {{ true; }} {{ let x: Map<u32, i64> = {call}; return true; }}"))
    with pytest.raises(TypeCheckError):  # a word with a meaning
        typecheck_program(parse_source("fn remove(n: int) -> int ensures { result == n; } { return n; }"))


def test_an_example_is_shown_even_if_it_needs_many_keys() -> None:
    """Counterexamples with two keys are tried first. If there is none, that means nothing."""
    source = """fn f(m: Map<u32, i64>) -> bool requires { has_key(m, 1); has_key(m, 2); has_key(m, 3); m[3] > m[2]; } ensures { result == (m[1] > m[3]); } { return %s; }"""
    for says, rules in (("m[1] > m[2]", {"postcondition"}), ("m[3] < m[1]", set())):
        assert forward(source % says) == rules
    [failure] = verify_program(parse_source(source % "m[1] > m[2]")).functions[0].failures
    given = failure.counterexample["m"]
    assert {"1", "2", "3"} <= set(map(str, given))


def test_working_out_the_key_changes_nothing() -> None:
    """The entry leaves the map in place, which is right because the key of `m = remove(m, key)` cannot change `m`."""
    with pytest.raises(TypeCheckError, match="A mut call must be a standalone statement"):
        typecheck_program(parse_source("""
            fn take(mut m: Map<u32, i64>) -> u32 ensures { result == 9; } { m = Map { 8: 1 }; return 9; }
            fn f(mut m: Map<u32, i64>) -> bool ensures { true; } { m = remove(m, take(m)); return true; }"""))


@pytest.mark.parametrize("target, options", [
    ("python", {"plugins": GUARDED}),
    ("rust", {"plugins": EVERYTHING, "compile_check": True}),
    ("rust", {"plugins": EVERYTHING, "no_std": True, "compile_check": True}),
])
def test_it_runs_like_the_interpreter(target: str, options: dict, tmp_path: Path) -> None:
    report = build(tmp_path, CONTRACT, target, BODIES, **options)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    details = next(p for p in report.plugins if p["name"] == "translation-check")["details"]
    assert all(f["inputs"] >= 20 for f in details["functions"].values())


def test_an_entry_leaves_the_map_without_a_copy(tmp_path: Path) -> None:
    for target, way in (("python", "open.value.pop("), ("rust", ".remove(&_zeta_key);")):
        assert build(tmp_path, CONTRACT, target, BODIES, out=f"o.{target}").passed
        code = (tmp_path / f"o.{target}").read_text(encoding="utf-8")
        close = code[code.index("def close(" if target == "python" else "pub fn close("):].split("\n\n")[0]
        assert ".remove(" in close or ".pop(" in close, close
        assert "deepcopy" not in close and "clone" not in close, (way, close)


def test_the_result_of_python_shares_nothing(tmp_path: Path) -> None:
    assert build(tmp_path, CONTRACT, "python", BODIES, plugins=GUARDED, out="doors.py").passed
    module: dict = {"__name__": "doors"}
    sys.modules["doors"] = type(sys)("doors")
    exec((tmp_path / "doors.py").read_text(encoding="utf-8"), module)
    door, visit = module["Door"], module["Visit"]
    given = {door.Front: visit(1, 2), door.Back: visit(3, 4)}
    left = module["checked_without"](given, door.Front)
    assert left == {door.Back: visit(3, 4)} and len(given) == 2
    left[door.Back].left = 99
    assert given[door.Back].left == 4
    with pytest.raises(ValueError):  # the guard works out remove() too
        module["checked_without"]({door.Back: visit(3, 0)}, door.Back)
    visits = {1: visit(1, 2), 2: visit(3, 4)}
    assert module["checked_close"](visits, 2) is True and visits == {1: visit(1, 2)}
    assert module["checked_close"](visits, 2) is False and visits == {1: visit(1, 2)}


def test_a_contract_that_forgets_to_remove_is_a_near_miss() -> None:
    parsed = parse_source(CONTRACT.replace("@", ";"))
    typecheck_program(parsed)
    assert any("open == old(open)" in m.after for m in edit_mutants(contract_items(parsed)))


def test_an_entry_leaves_only_the_map_it_is_taken_from(tmp_path: Path) -> None:
    contract = "fn other(a: Map<u32, i64>, mut b: Map<u32, i64>, k: u32) ensures { b == remove(a, k); }\n@"
    for target in ("python", "rust"):
        assert build(tmp_path, contract, target, {"other": "b = remove(a, k);"}, out=f"b.{target}", plugins=GUARDED).passed

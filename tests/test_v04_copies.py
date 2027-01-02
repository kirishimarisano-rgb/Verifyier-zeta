"""Rust that copies only what it has to: values move at their last use, and what is only looked at is borrowed.

Everything here is compiled, run, and compared with the interpreter by `translation-check`.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest
from test_v04_build import EVERYTHING, GUARDED, build

COPY = re.compile(r"::clone\(|\.to_vec\(\)")

TYPES = """
enum Kind { A, B }
struct Item { tag: u32, kind: Kind, notes: Array<u32> }
struct Box { items: Array<Item>, size: i64 }
"""
SAME = "forall |k: int| 0 <= k && k < len(a) ==> %s"

# name -> (contract, body, copies in the ordinary function, copies in the proved one)
SHAPES = {
    "the last use": ("fn f(n: u32) -> Item ensures { result.tag == n; len(result.notes) == 2; }",
                     "let mut x: Item = Item { tag: 0, kind: Kind::B, notes: [n, n] }; x.tag = n; let y: Item = x; return y;", 0, 0),
    "a field of something that is not needed any more": ("fn f(n: u32) -> Array<u32> ensures { result == [n, n]; }",
                                                         "let mut x: Item = Item { tag: 0, kind: Kind::B, notes: [n, n] }; x.tag = 3; return x.notes;", 0, 0),
    "needed again": ("fn f(n: u32) -> Box requires { n <= 9; } ensures { len(result.items) == 2; result.items[0] == result.items[1]; }",
                     "let mut x: Item = Item { tag: n, kind: Kind::B, notes: [n] }; x.tag = 1; return Box { items: [x, x], size: 2 };", 2, 2),
    "needed in the next round": ("fn f(n: i64) -> Array<Item> requires { 0 <= n; n <= 3; } ensures { len(result) == 1; }", """
        let mut x: Item = Item { tag: 1, kind: Kind::A, notes: [] }; let mut all: Array<Item> = [x]; let mut i: i64 = 0;
        while i < n invariant { 0 <= i; i <= n; len(all) == 1; } decreases { n - i } { x.tag = 2; all = [x]; i = i + 1; }
        return all;""", 2, 2),
    "a new one every round": ("fn f(n: i64) -> Array<Item> requires { 0 <= n; n <= 3; } ensures { len(result) <= 1; }", """
        let mut all: Array<Item> = []; let mut i: i64 = 0;
        while i < n invariant { 0 <= i; i <= n; len(all) <= 1; } decreases { n - i } {
            let mut x: Item = Item { tag: 1, kind: Kind::A, notes: [] }; x.tag = 2; all = [x]; i = i + 1; }
        return all;""", 0, 0),
    "left in the middle of a loop": ("fn f(n: i64) -> Item requires { 0 <= n; n <= 3; } ensures { result.tag == 1; }", """
        let x: Item = Item { tag: 1, kind: Kind::A, notes: [] }; let mut i: i64 = 0;
        while i < n invariant { 0 <= i; i <= n; x.tag == 1; } decreases { n - i } { if i == 2 { return x; } i = i + 1; }
        return x;""", 0, 0),
    "either way": ("fn f(up: bool) -> Array<Item> ensures { len(result) == 1; result[0].tag == if up { 1 } else { 2 }; }", """
        let mut x: Item = Item { tag: 1, kind: Kind::A, notes: [] }; let mut y: Array<Item> = [];
        if up { y = [x]; } else { x.tag = 2; y = [x]; }
        return y;""", 0, 0),
    "the same name again": ("fn f(up: bool) -> Item ensures { result.tag == 1; }", """
        let x: Item = Item { tag: 1, kind: Kind::A, notes: [] };
        if up { let x: Item = Item { tag: 7, kind: Kind::A, notes: [] }; let y: Item = x; assert(y.tag == 7); }
        return x;""", None, None),
    "only looked at": ("fn f(b: Box, i: i64) -> u32 requires { 0 <= i; i < len(b.items); len(b.items[i].notes) > 0; } ensures { result == b.items[i].notes[0]; }",
                       "let all: Array<Item> = b.items; let one: Item = all[i]; let notes: Array<u32> = one.notes; return notes[0];", None, 0),
    "looked at and handed out": ("fn f(b: Box) -> Array<Item> ensures { result == b.items; }",
                                 "let all: Array<Item> = b.items; assert(all == b.items); return all;", 0, 0),
    "looked at in something that stays": ("fn f(n: u32) -> u32 ensures { result == n; }",
                                          "let x: Item = Item { tag: n, kind: Kind::A, notes: [n] }; let notes: Array<u32> = x.notes; let z: Item = x; return if z.tag == n { notes[0] } else { 0 };", None, None),
    "looked at before it changes": ("fn f(mut b: Box) -> Array<Item> ensures { result == old(b).items; len(b.items) == 0; }",
                                    "let all: Array<Item> = b.items; b.items = []; return all;", 1, 1),
    "the variable changes afterwards": ("fn f(n: u32) -> Array<u32> ensures { result == [n]; }",
                                        "let mut x: Item = Item { tag: n, kind: Kind::A, notes: [n] }; let notes: Array<u32> = x.notes; x.notes = []; return notes;", 1, 1),
    "looked at and then given away": ("fn f(x: Item) -> Item requires { len(x.notes) >= 1; } ensures { result == x; }",
                                      "let notes: Array<u32> = x.notes; if notes[0] == 3 { return x; } return x;", None, 2),
    "a value of a map": ("fn f(m: Map<Kind, Item>, k: Kind) -> u32 requires { has_key(m, k); } ensures { result == m[k].tag; }",
                         "let found: Item = m[k]; return found.tag;", None, 0),
    "only the items change": ("fn f(mut a: Array<u32>, by: u32) requires { len(a) >= 2; } ensures { len(a) == len(old(a)); a[1] == by; }",
                              "a[1] = by;", 0, 0),
    "the whole array changes": ("fn f(mut a: Array<u32>, by: u32) ensures { a == [by]; }", "a = [by];", 0, 0),
    "the array is the result too": ("fn f(mut a: Array<u32>, by: u32) -> Array<u32> requires { len(a) >= 1; } ensures { result == a; }", "a[0] = by; return a;", 1, 1),
}


def code_of(text: str, name: str) -> str:
    return text[text.index(f"fn {name}("):].split("\n}", 1)[0]


@pytest.mark.parametrize("what", SHAPES)
def test_copies(what: str, tmp_path: Path) -> None:
    contract, body, ordinary, proved = SHAPES[what]
    report = build(tmp_path, TYPES + contract + "@", "rust", {"f": body}, plugins=EVERYTHING, out="o.rs")
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    text = (tmp_path / "o.rs").read_text(encoding="utf-8")
    for name, times in (("f", ordinary), ("proved_f", proved)):
        assert times is None or len(COPY.findall(code_of(text, name))) == times, code_of(text, name)


CALLS = """
struct Ring { buf: Array<i64>, next: i64 }

fn total(a: Array<i64>, r: Ring) -> i64 requires { len(a) >= 1; len(r.buf) >= 1; } ensures { result == a[0]; }
@
fn write(mut a: Array<i64>, from: Array<i64>, r: Ring) -> i64
    requires { len(a) >= 1; len(from) >= 1; len(r.buf) >= 1; } ensures { len(a) == len(old(a)); a[0] == from[0]; result == r.buf[0]; }
@
fn both(mut a: Array<i64>, mut r: Ring) -> i64
    requires { len(a) >= 1; len(r.buf) >= 1; } ensures { a[0] == old(r).buf[0]; result == old(r).buf[0]; r.buf == old(r).buf; len(a) == len(old(a)); }
@
fn inside(mut r: Ring) -> i64 requires { len(r.buf) >= 1; } ensures { result == 5; r.next == old(r).next; }
@
fn shrink(mut a: Array<i64>) ensures { a == [1]; }
@
fn through(mut a: Array<i64>) -> i64 requires { len(a) >= 1; } ensures { a == [1]; result == old(a)[0]; }
@
"""
CALL_BODIES = {
    "total": "return a[0];",
    "write": "a[0] = from[0]; return r.buf[0];",
    "both": "let n: i64 = write(a, r.buf, r); return n;",
    "inside": "let mut mine: Array<i64> = [5, 6]; let n: i64 = write(mine, mine, r); mine[0] = 5; return if n == n { mine[0] } else { 0 };",
    "shrink": "a = [1];",
    "through": "let first: i64 = a[0]; shrink(a); return first;",
}


@pytest.mark.parametrize("no_std", [False, True])
def test_arguments_are_borrowed_unless_the_callee_writes_to_them(no_std: bool, tmp_path: Path) -> None:
    report = build(tmp_path, CALLS, "rust", CALL_BODIES, plugins=EVERYTHING, out="c.rs", no_std=no_std, compile_check=True)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    text = (tmp_path / "c.rs").read_text(encoding="utf-8")
    assert not COPY.search(code_of(text, "proved_both")), "two arguments are read, a third one is written, and they are all different"
    assert len(COPY.findall(code_of(text, "proved_inside"))) == 1, "the same array is read and written"
    assert "a: &mut [" in code_of(text, "proved_write") and "a: &mut [" in code_of(text, "proved_both"), "only items change"
    assert "a: &mut [" not in code_of(text, "proved_shrink") and "a: &mut [" not in code_of(text, "proved_through"), "the length changes, here or further down"


def test_the_ordinary_code_hands_over_what_it_does_not_need(tmp_path: Path) -> None:
    contract = TYPES + """
fn relabel(x: Item, tag: u32) -> Item ensures { result.tag == tag; result.notes == x.notes; }
@
fn twice(x: Item) -> Item ensures { result.tag == 2; result.notes == x.notes; }
@
"""
    bodies = {"relabel": "let mut y: Item = x; y.tag = tag; return y;",
              "twice": "let mut y: Item = relabel(x, 1); y = relabel(y, 2); return y;"}
    assert build(tmp_path, contract, "rust", bodies, plugins=GUARDED, out="t.rs", compile_check=True).passed
    text = (tmp_path / "t.rs").read_text(encoding="utf-8")
    assert not COPY.search(code_of(text, "relabel")) and not COPY.search(code_of(text, "twice"))
    report = build(tmp_path, contract, "rust", bodies, plugins=EVERYTHING, out="u.rs", no_std=True, compile_check=True)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    text = (tmp_path / "u.rs").read_text(encoding="utf-8")
    for name in ("proved_relabel", "proved_twice", "checked_relabel"):
        assert not COPY.search(code_of(text, name)) and "x: Item" in code_of(text, name), "taken by value, because it is given away again"
    assert next(p for p in report.plugins if p["name"] == "proved-rust")["details"]["takes_by_value"] == ["relabel.x", "twice.x"]


def test_only_what_is_given_away_is_taken_by_value(tmp_path: Path) -> None:
    contract = TYPES + """
fn look(x: Item, y: Item, up: bool) -> Item ensures { result == if up { x } else { y }; }
@
fn count(x: Item) -> i64 ensures { result == 1; }
@
fn around(x: Item, y: Item) -> i64 ensures { result == 1; }
@
fn again(x: Item, y: Item) -> Box ensures { len(result.items) == 2; result.size == 1; }
@
"""
    bodies = {"look": "let z: Item = if up { x } else { y }; return z;", "count": "if len(x.notes) == 0 { return 1; } return 1;",
              "around": "let n: i64 = count(x); let z: Item = look(x, y, true); return count(z);",
              "again": "let z: Item = x; let n: i64 = count(x); return Box { items: [z, y], size: n };"}
    report = build(tmp_path, contract, "rust", bodies, plugins=EVERYTHING, out="w.rs", compile_check=True)
    assert report.passed, (report.errors, [p["findings"] for p in report.plugins])
    takes = next(p for p in report.plugins if p["name"] == "proved-rust")["details"]["takes_by_value"]
    assert takes == ["again.y", "around.x", "around.y", "look.x", "look.y"]

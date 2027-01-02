"""How much faster is code whose run-time checks were proved to be superfluous?

Four versions of each function, compiled with `rustc -O` into one program and measured in turn:
  standard   what `zeta build --target rust` has always produced; it takes arrays by value, so a caller who still needs
             the array has to copy it, and that copy is part of the measurement
  borrowed   the same with every check, but arrays and structs are borrowed instead of copied
  proved     what `--plugin proved-rust` adds: borrowed, and without the checks that were proved
  by hand    ordinary safe Rust, written the way a Rust programmer would write it

Each number is the median of many batches. The versions take turns, so that a slow moment hits all of them.
"""

from __future__ import annotations

import argparse
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta.codegen import RustCodegen  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.plugins import Budget  # noqa: E402
from zeta.proved_rust import ProvedRustCodegen, fitting  # noqa: E402
from zeta.typecheck import typecheck_program  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402

SOURCES = {"search": "examples/binary_search.zeta", "ring": "examples/ring_buffer.zeta", "orders": "examples/order_settlement.zeta", "kernels": "benchmarks/kernels.zeta",
           "frames": "examples/protocol_frame.zeta", "ledger": "examples/verified_ledger.zeta", "recursive": "examples/recursive_math.zeta"}

BY_HAND = """
pub fn search(a: &[i64], target: i64) -> i64 {
    let (mut lo, mut hi) = (0usize, a.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let v = a[mid];
        if v == target { return mid as i64; }
        if v < target { lo = mid + 1 } else { hi = mid }
    }
    -1
}
pub fn find(rb: &ring::RingBuffer, marker: i64) -> i64 {
    for i in 0..rb.count { if rb.buf[((rb.head + i) % rb.cap) as usize] == marker { return i; } }
    -1
}
pub fn next_order(orders: &[orders::Order]) -> i64 { orders.iter().position(|o| o.state == 2).map_or(-1, |i| i as i64) }
pub fn count_above(a: &[i64], limit: i64) -> i64 { a.iter().filter(|&&v| v > limit).count() as i64 }
pub fn largest(a: &[i64]) -> i64 { *a.iter().max().unwrap() }
pub fn cap_all(a: &mut Vec<i64>, limit: i64) { for v in a.iter_mut() { if *v > limit { *v = limit } } }
pub fn checksum(buf: &[u32], n: i64) -> i64 { buf[4..4 + n as usize].iter().map(|&v| v as i64).sum() }
pub fn deposit(ledger: &mut std::collections::BTreeMap<u64, i64>, acct: u64, amount: i64) -> i64 { let v = ledger.entry(acct).or_insert(0); *v += amount; *v }
pub fn triangular(n: i64) -> i64 { if n == 0 { 0 } else { triangular(n - 1) + n } }
pub fn relabel(x: &mut kernels::Shelf, label: i64) { x.label = label; x.items[0] = label; }
"""

# name, setup, and the call for standard, borrowed, proved and by hand
CASES = [
    ("binary_search, 1,000,000 elements", "let a: Vec<i64> = (0..1_000_000).map(|i| i * 3).collect(); let mut k = 1i64;",
     ["search::binary_search(a.clone(), NEXT)", "unsafe { search::borrowed_binary_search(&a, NEXT) }", "unsafe { search::proved_binary_search(&a, NEXT) }", "by_hand::search(&a, NEXT)"]),
    ("rb_find_marker, 2,000 elements", "let rb = ring::RingBuffer { buf: (0..2_000).collect(), head: 700, tail: 700, count: 2_000, cap: 2_000 };",
     ["ring::rb_find_marker(rb.clone(), black_box(-5))", "unsafe { ring::borrowed_rb_find_marker(&rb, black_box(-5)) }", "unsafe { ring::proved_rb_find_marker(&rb, black_box(-5)) }",
      "by_hand::find(&rb, black_box(-5))"]),
    ("next_to_settle, 10,000 orders", "let o: Vec<orders::Order> = (0..10_000).map(|i| ORDER).collect();",
     ["orders::next_to_settle(o.clone())", "unsafe { orders::borrowed_next_to_settle(&o) }", "unsafe { orders::proved_next_to_settle(&o) }", "by_hand::next_order(&o)"]),
    ("count_above, 100,000 elements", "let a: Vec<i64> = (0..100_000).map(|i| (i * 7919) % 1000).collect();",
     ["kernels::count_above(a.clone(), black_box(500))", "unsafe { kernels::borrowed_count_above(&a, black_box(500)) }", "unsafe { kernels::proved_count_above(&a, black_box(500)) }",
      "by_hand::count_above(&a, black_box(500))"]),
    ("largest, 100,000 elements", "let a: Vec<i64> = (0..100_000).map(|i| (i * 7919) % 100_003).collect();",
     ["kernels::largest(a.clone())", "unsafe { kernels::borrowed_largest(&a) }", "unsafe { kernels::proved_largest(&a) }", "by_hand::largest(&a)"]),
    ("cap_all, 100,000 elements", "let mut a: Vec<i64> = (0..100_000).map(|i| (i * 7919) % 1000).collect();",
     ["kernels::cap_all(&mut a, black_box(2000))", "unsafe { kernels::borrowed_cap_all(&mut a, black_box(2000)) }", "unsafe { kernels::proved_cap_all(&mut a, black_box(2000)) }",
      "by_hand::cap_all(&mut a, black_box(2000))"]),
    ("payload_checksum, 60,000 words", "let buf: Vec<u32> = (0..60_004).map(|i| if i == 2 { 60_000 } else { i % 256 }).collect();",
     ["frames::payload_checksum(buf.clone(), black_box(60_000))", "unsafe { frames::borrowed_payload_checksum(&buf, black_box(60_000)) }",
      "unsafe { frames::proved_payload_checksum(&buf, black_box(60_000)) }", "by_hand::checksum(&buf, black_box(60_000))"]),
    ("deposit, 10,000 accounts", "let mut m: std::collections::BTreeMap<u64, i64> = (0..10_000).map(|i| (i * 7, 5)).collect(); let mut k = 1u64;",
     ["ledger::deposit(&mut m, ACCOUNT, 1)", "unsafe { ledger::borrowed_deposit(&mut m, ACCOUNT, 1) }", "unsafe { ledger::proved_deposit(&mut m, ACCOUNT, 1) }",
      "by_hand::deposit(&mut m, ACCOUNT, 1)"]),
    ("triangular, 1,000 calls deep", "",
     ["recursive::triangular(black_box(1_000))", "unsafe { recursive::borrowed_triangular(black_box(1_000)) }", "unsafe { recursive::proved_triangular(black_box(1_000)) }",
      "by_hand::triangular(black_box(1_000))"]),
    ("relabel twice, 10,000 items", "let mut x = kernels::Shelf { label: 0, items: vec![1; 10_000] };",
     ["{ x = kernels::relabel_twice(OLD, black_box(3)); }", "{ x = unsafe { kernels::borrowed_relabel_twice(OLD, black_box(3)) }; }",
      "{ x = unsafe { kernels::proved_relabel_twice(OLD, black_box(3)) }; }", "{ by_hand::relabel(&mut x, black_box(3)); by_hand::relabel(&mut x, 4); }"]),
]

MAIN = """
use std::hint::black_box;
fn batch(mut call: impl FnMut(), times: u32) -> f64 { let t = std::time::Instant::now(); for _ in 0..times { call(); } t.elapsed().as_nanos() as f64 / times as f64 }
fn main() {
@BODY@
}
"""


def module(name: str, path: str) -> str:
    program = parse_source((ROOT / path).read_text(encoding="utf-8"))
    typecheck_program(program)
    assert verify_program(program).passed, f"{path} must verify"
    fits, _ = fitting(program, Budget(60_000))
    parts = [RustCodegen(program, "", "").generate().replace("#![allow", "// #![allow"),
             ProvedRustCodegen(program, fits, "borrowed_", elide=False).generate(), ProvedRustCodegen(program, fits).generate()]
    return f"pub mod {name} {{\n" + "\n".join(parts) + "}\n"


def program_text(batches: int) -> str:
    body = []
    for name, setup, calls in CASES:
        lines = [f"    {{ {setup}"]
        for i, call in enumerate(calls):
            call = call.replace("NEXT", "{ k = (k * 48271) % 2147483647; k % 3_000_000 }")
            call = call.replace("OLD", "std::mem::replace(&mut x, kernels::Shelf { label: 0, items: Vec::new() })")
            call = call.replace("ACCOUNT", "{ k = (k * 48271) % 2147483647; k % 10_000 * 7 }")
            lines.append(f"      macro_rules! f{i} {{ () => {{ || {{ black_box({call}); }} }} }}")
        for i in range(len(calls)):
            lines.append(f"      let mut n{i} = 1u32; while batch(f{i}!(), n{i}) * (n{i} as f64) < 1.0e6 {{ n{i} *= 2; }}")
        lines.append(f"      for _ in 0..{batches} {{")
        lines += [f"        println!(\"{name}|{i}|{{}}\", batch(f{i}!(), n{i}));" for i in range(len(calls))]
        lines.append("      } }")
        body.append("\n".join(lines))
    return MAIN.replace("@BODY@", "\n".join(body))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--batches", type=int, default=101)
    parser.add_argument("--folder", type=Path, default=None, help="where the test program may be started from")
    parser.add_argument("--keep", type=Path, default=None, help="write the Rust source here")
    args = parser.parse_args()

    text = program_text(args.batches)
    orders = parse_source((ROOT / SOURCES["orders"]).read_text(encoding="utf-8"))
    order = next(it for it in orders.items if getattr(it, "name", "") == "Order")
    literal = "orders::Order { " + ", ".join(f"{f.name}: " + ("false" if f.type_ann.name == "bool" else "1") for f in order.fields) + " }"
    source = "#![allow(warnings)]\n" + "".join(module(n, p) for n, p in SOURCES.items()) + "pub mod by_hand { use super::*;" + BY_HAND + "}\n" + text.replace("ORDER", literal)
    if args.keep:
        args.keep.write_text(source, encoding="utf-8", newline="\n")
    with tempfile.TemporaryDirectory(dir=args.folder, ignore_cleanup_errors=True) as folder:
        main_rs, exe = Path(folder) / "speed.rs", Path(folder) / ("speed.exe" if sys.platform == "win32" else "speed")
        main_rs.write_text(source, encoding="utf-8", newline="\n")
        subprocess.run(["rustc", "--edition=2021", "-O", "-C", "codegen-units=1", str(main_rs), "-o", str(exe)], check=True)
        lines = subprocess.run([str(exe)], check=True, capture_output=True, text=True).stdout.splitlines()
    times: dict[tuple[str, int], list[float]] = {}
    for line in lines:
        name, version, ns = line.split("|")
        times.setdefault((name, int(version)), []).append(float(ns))
    print("| function | standard | borrowed | proved | by hand | proved vs. standard | proved vs. borrowed |\n|---|---|---|---|---|---|---|")
    for name, _, calls in CASES:
        ns = [statistics.median(times[name, i]) for i in range(len(calls))]
        shown = " | ".join(f"{v / 1000:,.2f} µs" if v >= 1000 else f"{v:.1f} ns" for v in ns)
        print(f"| {name} | {shown} | {ns[0] / ns[2]:,.1f}x | {ns[1] / ns[2]:.2f}x |")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

"""How many programs verify after `zeta suggest`, if nobody writes a single loop invariant?

All invariants and measures are removed from the loops of the examples; the two loops files have none to begin with. loops_heldout.zeta
was written after `zeta suggest` was finished and never used to improve it: only its numbers say something about new code.
"""

from __future__ import annotations

import argparse
import copy
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from zeta.ast_nodes import FnDecl, Program  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.suggest import _loops, suggest  # noqa: E402
from zeta.typecheck import typecheck_program  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402

FILES = ("examples/binary_search.zeta", "examples/ring_buffer.zeta", "examples/order_settlement.zeta", "benchmarks/loops.zeta", "benchmarks/loops_heldout.zeta")


def bare(path: str) -> list[tuple[str, str, Program]]:
    """One program per fn with a loop: that fn without hints, all others without a body."""
    program = parse_source((ROOT / path).read_text(encoding="utf-8"))
    typecheck_program(program)
    found = []
    for fn in [it for it in program.items if isinstance(it, FnDecl) and any(True for _ in _loops(it))]:
        items = copy.deepcopy([it for it in program.items])
        for it in items:
            if isinstance(it, FnDecl) and it.name == fn.name:
                for loop in _loops(it):
                    loop.stmt.invariants, loop.stmt.decreases = [], None
        keep = [it for it in items if not isinstance(it, FnDecl) or it.name == fn.name or fn.name == "rb_find_marker" and it.name == "rb_peek_at"]
        found.append((path, fn.name, Program(keep)))
    return found


def attempt(path: str, name: str, program: Program, limit_s: float) -> tuple:
    before = verify_program(copy.deepcopy(program), timeout_ms=2000).passed
    began = time.perf_counter()
    result = suggest(program, limit_s=limit_s)
    return path, name, before, result.verified, result.guesses, time.perf_counter() - began, result.loops, [(f.rule, f.line) for f in result.failures]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--limit", type=float, default=60.0)
    parser.add_argument("--only", default=None)
    parser.add_argument("--file", default=None, help="only this source file")
    args = parser.parse_args()
    work = [(*w, args.limit) for path in FILES if args.file in (None, path) for w in bare(path) if args.only in (None, w[1])]
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(attempt, *zip(*work)))
    print("| function | verified before | verified after | guesses | needed | seconds |\n|---|---|---|---|---|---|")
    for _, name, before, after, guesses, seconds, loops, _ in rows:
        needed = sum(len(h.invariants) + (h.decreases is not None) for h in loops)
        print(f"| {name} | {'yes' if before else 'no'} | {'yes' if after else 'NO'} | {guesses} | {needed} | {seconds:.1f} |")
    print(f"\n{sum(r[3] for r in rows)} of {len(rows)} verified")
    for _, name, _, after, _, _, loops, failures in rows:
        print(f"\n{name}{'' if after else ': ' + str(failures[:4])}")
        for h in loops:
            print(f"  line {h.line}: invariant {{ {'; '.join(h.invariants)} }} decreases {{ {h.decreases} }}")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())

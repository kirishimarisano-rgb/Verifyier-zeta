"""What if a tool is wrong? Breaks the code generator and the solver on purpose and counts who notices.

    python benchmarks/broken_tools.py codegen   # the generated code is changed: operators, constants, lost lines, lost copies
    python benchmarks/broken_tools.py solver    # Z3 answers "proved" to everything, and the implementation is wrong

A change that makes no difference (`x <= 9` for `x < 10`) cannot be noticed by anyone. Survivors are listed, so that
somebody can look at them.
"""

from __future__ import annotations

import argparse
import copy
import multiprocessing
import random
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Iterator

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import z3  # noqa: E402

from zeta.ast_nodes import AssertStmt, AssignStmt, BinOp, BoolLit, Expr, FnDecl, IfStmt, IntLit, Program, TypeNode, UnaryOp, WhileStmt  # noqa: E402
from zeta.codegen import PythonCodegen, RustCodegen, _python_check  # noqa: E402
from zeta.cross_check import cross_check  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.plugins import Budget, PluginContext  # noqa: E402
from zeta.translation_check import compare, prepare  # noqa: E402
from zeta.typecheck import TypeCheckError, typecheck_program  # noqa: E402
from zeta.verifier import Verifier, verify_program  # noqa: E402

EXAMPLES = ("bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement")


def read(name: str) -> Program:
    program = parse_source((ROOT / "examples" / f"{name}.zeta").read_text(encoding="utf-8"))
    typecheck_program(program)
    return program


# ---------------------------------------------------------------------------
# A broken code generator
# ---------------------------------------------------------------------------

_BOTH = [(r" < ", " <= "), (r" <= ", " < "), (r" > ", " >= "), (r" >= ", " > "), (r" == ", " != "), (r" != ", " == "), (r" \+ ", " - "), (r" - ", " + "),
         (r" \* ", " + ")]
_CHANGES = {
    "python": [*_BOTH, (r" and ", " or "), (r" or ", " and "), (r"\bnot ", ""), (r"_zeta_tdiv\((.*?), ", r"_zeta_trem(\1, "), (r"_zeta_trem\((.*?), ", r"_zeta_tdiv(\1, "),
               (r"\bTrue\b", "False"), (r"\bFalse\b", "True"), (r"copy\.deepcopy\((\w+)\)", r"\1"), (r", borrowed=True", ""), (r"\bif ", "if not "),
               (r"(?<![\w.])(\d+)(?!\w)", lambda m: str(int(m[1]) + 1))],
    "rust": [*_BOTH, (r" && ", " || "), (r" \|\| ", " && "), (r"\(!\(", "((" ), (r"checked_add", "checked_sub"), (r"checked_sub", "checked_add"), (r" / ", " % "), (r" % ", " / "),
             (r"\btrue\b", "false"), (r"\bfalse\b", "true"), (r"\bif \(", "if !("), (r"(?<![\w.])(\d+)(i64|u32|u8|i32|u64)", lambda m: f"{int(m[1]) + 1}{m[2]}")],
}


def damaged(code: str, target: str) -> Iterator[tuple[str, str]]:
    """(what changed, the changed module) for every place in a generated function."""
    lines, inside = code.split("\n"), False
    for n, line in enumerate(lines):
        if re.match(r"def (?!_zeta)|pub fn ", line):
            inside = True
            continue
        if line and not line.startswith((" ", "}")):
            inside = False
        if not inside or not line.strip() or line.strip() in ("}", "} else {", "else:"):
            continue
        variants = {line[:m.start()] + m.expand(new) + line[m.end():] if isinstance(new, str) else line[:m.start()] + new(m) + line[m.end():]
                    for pattern, new in _CHANGES[target] for m in re.finditer(pattern, line)}
        if re.match(r"\s+[\w.()*\[\]]+ = .*", line) and "let " not in line:
            variants.add(re.match(r"\s*", line)[0] + ("pass" if target == "python" else "();"))
        for new in sorted(variants - {line}):
            yield f"{line.strip()[:110]}  =>  {new.strip()[:110]}", "\n".join([*lines[:n], new, *lines[n + 1:]])


def codegen(args: argparse.Namespace) -> None:
    print("| generated code | broken variants | refused by the compiler | noticed by translation-check | not noticed |\n|---|---|---|---|---|")
    survivors = []
    for target in args.targets:
        for name in args.examples:
            program = read(name)
            code = (PythonCodegen if target == "python" else RustCodegen)(program, "0" * 64, name).generate()
            trial = prepare(program, target, {}, None, Budget(60_000))
            with tempfile.TemporaryDirectory(dir=args.folder) as folder:
                assert not compare(trial, code, 60_000, Path(folder)), "the undamaged code must pass"
                variants = [v for v in damaged(code, target) if target != "python" or _python_check(v[1], "x")[0]]
                variants = random.Random(1).sample(variants, min(args.sample, len(variants)))
                with ThreadPoolExecutor(args.jobs) as pool:
                    results = list(pool.map(lambda v: {f.rule for f in compare(trial, v[1], 15_000, Path(folder))}, variants))
            compiler = sum("RUSTC_COMPILE_FAILED" in r for r in results)
            silent = [what for (what, _), r in zip(variants, results) if not r]
            survivors += [f"{target} {name}: {what}" for what in silent]
            print(f"| {name}, {target} | {len(variants)} | {compiler} | {len(variants) - compiler - len(silent)} | {len(silent)} |", flush=True)
    print(*survivors, sep="\n")


# ---------------------------------------------------------------------------
# A broken solver
# ---------------------------------------------------------------------------

_SWAP = {"<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==", "+": "-", "-": "+", "*": "+", "/": "%", "%": "/", "&&": "||", "||": "&&"}


def wrong_implementations(program: Program) -> Iterator[tuple[str, Program]]:
    """One mistake at a time, only in code that runs: not in contracts, assertions or invariants."""
    def places(node: Any) -> Iterator[Any]:
        if isinstance(node, (AssertStmt, TypeNode)):
            return
        if isinstance(node, (Expr, AssignStmt, IfStmt, WhileStmt)):
            yield node
        if isinstance(node, (list, tuple)):
            for item in node:
                yield from places(item)
        elif hasattr(node, "__dict__"):
            for key, value in vars(node).items():
                if key not in ("span", "inferred_type", "invariants", "decreases"):
                    yield from places(value)

    def change(node: Any) -> bool:
        if isinstance(node, BinOp):
            node.op = _SWAP[node.op]
        elif isinstance(node, IntLit):
            node.value += 1
        elif isinstance(node, BoolLit):
            node.value = not node.value
        elif isinstance(node, IfStmt):
            node.cond = UnaryOp(span=node.span, op="!", operand=node.cond)
        elif isinstance(node, AssignStmt):
            node.value = copy.deepcopy(node.target)
        else:
            return False
        return True

    count = sum(1 for it in program.items if isinstance(it, FnDecl) for _ in places(it.body))
    for i in range(count):
        broken = copy.deepcopy(program)
        node = [n for it in broken.items if isinstance(it, FnDecl) for n in places(it.body)][i]
        if change(node):
            try:
                typecheck_program(broken)
            except TypeCheckError:
                continue
            yield f"line {node.span.line}: {type(node).__name__} {getattr(node, 'op', '')}", broken


def examine(job: tuple[str, int]) -> tuple[bool, bool, bool] | None:
    """(passes with a broken Z3, noticed by cross-check, noticed by translation-check), or None if it is not known to be wrong."""
    name, index = job
    program = list(wrong_implementations(read(name)))[index][1]
    if not any(not f.rule.endswith("_unknown") for r in verify_program(program, 1000).functions for f in r.failures):
        return None
    Verifier._run_solver = lambda *a, **k: (z3.unsat, z3.Solver())  # type: ignore[method-assign]
    passed = verify_program(program).passed
    second = bool(cross_check(PluginContext("build", program, Budget(60_000))).findings)
    trial = prepare(program, "python", {}, None, Budget(6_000))
    return passed, second, any(f.severity == "ERROR" for f in trial.findings)


def solver(args: argparse.Namespace) -> None:
    print("| implementation | wrong implementations | pass with a broken Z3 | noticed by cross-check | noticed by translation-check | noticed by neither |\n|---|---|---|---|---|---|")
    jobs = []
    for name in args.examples:
        count = len(list(wrong_implementations(read(name))))
        jobs += [(name, i) for i in random.Random(1).sample(range(count), min(args.sample, count))]
    with multiprocessing.Pool(args.jobs, maxtasksperchild=1) as pool:  # one process per task: the solver is broken for good in there
        results = pool.map(examine, jobs, chunksize=1)
    for name in args.examples:
        mine = [r for (n, _), r in zip(jobs, results) if n == name and r is not None]
        print(f"| {name} | {len(mine)} | {sum(r[0] for r in mine)} | {sum(r[1] for r in mine)} | {sum(r[2] for r in mine)} | {sum(not r[1] and not r[2] for r in mine)} |")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("experiment", choices=("codegen", "solver"))
    parser.add_argument("--examples", nargs="*", default=list(EXAMPLES), choices=EXAMPLES)
    parser.add_argument("--targets", nargs="*", default=["python", "rust"], choices=("python", "rust"))
    parser.add_argument("--sample", type=int, default=40)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--folder", type=Path, default=None, help="where test programs may be started from")
    args = parser.parse_args()
    {"codegen": codegen, "solver": solver}[args.experiment](args)


if __name__ == "__main__":
    main()

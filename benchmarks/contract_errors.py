"""How many wrong contracts slip through? The v0.2 checks compared with the v0.3 review.

A copy of each example contract is broken in one place. The original plays the part of the person who knows
what is wanted. The question is who notices:

  v0.2    zeta audit, the deep plugins, the golden cases, and the existing implementation failing to verify
  review  zeta review ask for the BROKEN contract, answered as the ORIGINAL demands, and then zeta review check

Five sets of errors are used, because a tool that only finds the errors it was built for proves little:

  near        the near misses of zeta.mutate, from which the review itself is built
  heldout     random errors from operators that zeta.mutate does not have, one third of them at two places at once
  business    misunderstandings written by hand (business_errors.json)
  forgotten   the author never thought of one field or parameter: every condition about it is gone
  consistent  the author believes something wrong and writes it in every place, so nothing looks odd

The simulated person knows what is wanted and nothing else. "Harmless" are contracts that are stricter than the original:
whoever keeps them also keeps the original.

    python benchmarks/contract_errors.py                    a sample, about one minute
    python benchmarks/contract_errors.py --full -o out.json everything (about an hour on 12 cores)
    python benchmarks/contract_errors.py --group changing   other contracts, which the review was not developed with

The contracts in unseen/ were written when the review was finished and showed one more gap, which was closed. Those in fresh/
were written before that and not looked at until the end. They showed a forgotten exception, which is why there are
exception_mutants now. Those in sealed/ were written after that and showed two gaps, and those in changing/ after those were
closed: they are about data that changes, lists and several people. They showed rules that forgot something which is counted
anyway, which is why the review asks what can change the answer. Those in kinds/ use what came with v0.4: an enum with states, a
Map, and recursion. They were written when v0.4 was finished. For an honest number, write new ones.

The old implementation is proved under each broken contract by both frontends (zeta verify, and the wp-cross-check plugin). They
should always agree, and the last line says how often they did.
"""

from __future__ import annotations

import argparse
import copy
import dataclasses
import itertools
import json
import multiprocessing
import os
import random
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Callable, Iterator, Optional

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import z3  # noqa: E402

from zeta.ast_nodes import (  # noqa: E402
    BinOp,
    BoolLit,
    Expr,
    FieldExpr,
    FnDecl,
    IfExpr,
    IntLit,
    Item,
    PrimitiveType,
    Program,
    QuantifierExpr,
    SpecFnDecl,
    StructDecl,
    UnaryOp,
    VarExpr,
    types_equal,
)
from zeta.auditor import audit_program  # noqa: E402
from zeta.cases import load_cases  # noqa: E402
from zeta.contract_checks import ambiguity_check, frame_check, golden_cases  # noqa: E402
from zeta.mutate import _finish, amount_mutants, children, contract_items, edit_mutants, gap_mutants, inner_gap_mutants, replace_at, walk, with_clause, _parts  # noqa: E402
from zeta.parser import parse_source  # noqa: E402
from zeta.plugins import Budget, PluginContext  # noqa: E402
from zeta.pretty import format_expr  # noqa: E402
from zeta.review import Record, check, deck, make_session  # noqa: E402
from zeta.scenes import Explorer  # noqa: E402
from zeta.typecheck import TypeCheckError, typecheck_program  # noqa: E402
from zeta.verifier import verify_program  # noqa: E402
from zeta.wp import wp_cross_check  # noqa: E402

EXAMPLES = ("bank_transfer", "binary_search", "rbac_state_machine", "ring_buffer", "order_settlement")
GROUPS = {"examples": EXAMPLES, **{g: tuple(sorted(p.stem for p in (ROOT / "benchmarks" / g).glob("*.zeta"))) for g in ("unseen", "fresh", "sealed", "changing", "kinds")}}
Error = tuple[str, str, list[Item]]  # (set, description, broken contract)


def source_of(name: str, suffix: str) -> str:
    group = next(g for g, names in GROUPS.items() if name in names)
    return (ROOT / "examples" / f"{name}{suffix}" if group == "examples" else ROOT / "benchmarks" / group / f"{name}.zeta").read_text(encoding="utf-8")


def read(name: str, suffix: str) -> Program:
    program = parse_source(source_of(name, suffix))
    typecheck_program(program)
    return program


# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------


def near_errors(items: list[Item]) -> Iterator[Error]:
    for m in [*edit_mutants(items), *gap_mutants(items), *inner_gap_mutants(items), *amount_mutants(items)]:
        yield "near", f"{m.owner}/{m.part}/{m.operator}: {m.before or '(nothing)'}  =>  {m.after}", list(m.items)


def heldout_errors(items: list[Item], count: int, seed: int = 20261231) -> list[Error]:
    """Operators that zeta.mutate lacks: whole clauses gone, distant constants, transplanted expressions, two errors at once."""
    rng = random.Random(seed)
    known = {json.dumps([format_expr(c) for it in m.items for _, _, c in _parts(it)]) for m in edit_mutants(items)}
    sites = [(i, part, pos, clause) for i, it in enumerate(items) for part, pos, clause in _parts(it)]
    single = list(edit_mutants(items))
    pool = [(node, getattr(node, "inferred_type", None)) for _, _, _, c in sites for _, node, _, bound in walk(c) if not bound]
    found: dict[str, Error] = {}

    def once(base: list[Item]) -> Optional[tuple[str, list[Item]]]:
        i, part, pos, _ = rng.choice(sites)
        clause = next(c for p, q, c in _parts(base[i]) if (p, q) == (part, pos))
        kind = rng.choice(("drop", "constant", "transplant", "weaken", "strengthen"))
        nodes = list(walk(clause))
        if kind == "drop" and part != "body":
            new = BoolLit(True, clause.span)
        elif kind == "constant":
            literals = [(p, n) for p, n, _, _ in nodes if isinstance(n, IntLit)]
            if not literals:
                return None
            path, node = rng.choice(literals)
            value = rng.choice((node.value * 10, node.value // 10, node.value + 2, node.value * 2, max(0, node.value - 3), node.value + 7))
            new = replace_at(clause, path, IntLit(value, node.span))
        elif kind == "transplant":
            path, node, _, _ = rng.choice(nodes)
            other, t = rng.choice(pool)
            if t is None or getattr(node, "inferred_type", None) is None or type(t) is not type(node.inferred_type):
                return None
            new = replace_at(clause, path, other)
        else:
            other = rng.choice([c for j, p, _, c in sites if j == i and p == part] or [clause])
            parts = [n for _, n, _, b in walk(other) if isinstance(n, BinOp) and n.op in ("<", "<=", "==", ">", ">=", "!=") and not b]
            if not parts or part == "body":
                return None
            new = BinOp("||" if kind == "weaken" else "&&", clause, rng.choice(parts), clause.span)
        changed = with_clause(base, i, part, pos, copy.deepcopy(new))
        try:
            typecheck_program(Program(changed))
        except (TypeCheckError, Exception):  # noqa: BLE001  a nonsensical transplant is simply not used
            return None
        return f"{items[i].name}/{part}/{kind}: {format_expr(clause)}  =>  {format_expr(new)}", changed

    for _ in range(count * 60):
        if len(found) >= count:
            break
        twice = len(found) % 3 == 2
        first = rng.choice(single) if twice else None
        result = once(list(first.items) if first else items)
        if result is None:
            continue
        text = json.dumps([format_expr(c) for it in result[1] for _, _, c in _parts(it)])
        if text not in known and text not in found:
            found[text] = ("heldout", (f"{first.owner}/{first.operator}: {first.before} => {first.after}  AND  " if first else "") + result[0], result[1])
    return list(found.values())


def forget(e: Expr, name: str) -> Optional[Expr]:
    """The clause as somebody would write it who never thought of this field or parameter. None: nothing is left."""
    if not any(isinstance(n, FieldExpr) and n.field == name or isinstance(n, VarExpr) and n.name == name for _, n, _, _ in walk(e)):
        return e
    if isinstance(e, BinOp):
        if e.op == "==" and format_expr(e.left).replace("old(", "(").strip("()") == format_expr(e.right).replace("old(", "(").strip("()"):
            return e  # "stays as it was" is no thought about the field
        left, right = forget(e.left, name), forget(e.right, name)
        if e.op in ("&&", "||"):
            return left if right is None else right if left is None else dataclasses.replace(e, left=left, right=right)
        if e.op == "==>":
            return right if left is None or right is None else dataclasses.replace(e, left=left, right=right)
        return dataclasses.replace(e, left=left, right=right) if left is not None and right is not None else None
    if isinstance(e, (UnaryOp, QuantifierExpr)):
        part = "operand" if isinstance(e, UnaryOp) else "body"
        inner = forget(getattr(e, part), name)
        return dataclasses.replace(e, **{part: inner}) if inner is not None else None
    if isinstance(e, IfExpr):
        cond, then, other = (forget(part, name) for part in (e.cond, e.then_expr, e.else_expr))
        if cond is None or then is None or other is None:
            return other if then is None or cond is None and other is not None else then
        return dataclasses.replace(e, cond=cond, then_expr=then, else_expr=other)
    return None


def forgotten_errors(items: list[Item]) -> Iterator[Error]:
    """One author forgot about one field or parameter, in one place or everywhere."""
    fields = {f.name for it in items if isinstance(it, StructDecl) for f in it.fields}
    names = sorted(fields | {p.name for it in items if isinstance(it, FnDecl) for p in it.params if isinstance(p.type_ann, PrimitiveType)})
    owners = [i for i, it in enumerate(items) if list(_parts(it))]
    seen = {json.dumps([format_expr(c) for it in items for _, _, c in _parts(it)])}
    for name in names:
        for where in [*([i] for i in owners), owners]:
            changed = list(items)
            for i in where:
                for part, pos, clause in list(_parts(items[i])):
                    left = forget(clause, name)
                    changed = with_clause(changed, i, part, pos, copy.deepcopy(left if left is not None else BoolLit(True, clause.span)))
            text = json.dumps([format_expr(c) for it in changed for _, _, c in _parts(it)])
            if text in seen:
                continue
            seen.add(text)
            try:
                typecheck_program(Program(changed))
            except TypeCheckError:
                continue
            yield "forgotten", f"{name} forgotten in {items[where[0]].name if len(where) == 1 else 'all of it'}", changed


def rewrite(e: Expr, change: Callable[[Expr], Optional[Expr]]) -> Expr:
    """`change` applied everywhere, from the inside out."""
    for step, child in list(children(e)):
        new = rewrite(child, change)
        if new is not child:
            e = replace_at(e, (step,), new)
    return change(e) or e


def consistent_errors(items: list[Item]) -> Iterator[Error]:
    """A number, the edge of a comparison or the meaning of a field, wrong in the same way wherever it is written (at least twice)."""
    def plain(e: Expr) -> str:  # helpers and clauses write the same thing about different names
        return format_expr(e).replace("old(", "(")

    clauses = [(i, part, pos, c) for i, it in enumerate(items) for part, pos, c in _parts(it)]
    nodes = [n for _, _, _, c in clauses for _, n, _, _ in walk(c)]
    strict = {"<": "<=", "<=": "<", ">": ">=", ">=": ">"}
    changes: list[tuple[str, Callable[[Expr], Optional[Expr]]]] = []
    for v in sorted({n.value for n in nodes if isinstance(n, IntLit)}):
        for w in sorted({v + 1, max(0, v - 1), v * 2, v * 10} - {v}):
            changes.append((f"{v} is {w}", lambda e, v=v, w=w: IntLit(w, e.span) if isinstance(e, IntLit) and e.value == v else None))
    for text in sorted({plain(n) for n in nodes if isinstance(n, BinOp) and n.op in strict}):
        changes.append((f"the edge of {text}", lambda e, text=text: dataclasses.replace(e, op=strict[e.op]) if isinstance(e, BinOp) and e.op in strict and plain(e) == text else None))
    for item in items:
        named = [(f.name, f.type_ann) for f in item.fields] if isinstance(item, StructDecl) else [(p.name, p.type_ann) for p in item.params] if isinstance(item, FnDecl) else []
        for (a, t), (b, u) in itertools.combinations(named, 2):
            swap = {a: b, b: a}
            if types_equal(t, u):
                changes.append((f"{a} and {b} are mixed up", (lambda e, s=swap: dataclasses.replace(e, field=s[e.field]) if isinstance(e, FieldExpr) and e.field in s else None)
                                if isinstance(item, StructDecl) else (lambda e, s=swap: dataclasses.replace(e, name=s[e.name]) if isinstance(e, VarExpr) and e.name in s else None)))
    for text, change in changes:
        changed, places = list(items), 0

        def counted(e: Expr) -> Optional[Expr]:
            nonlocal places
            new = change(e)
            places += new is not None
            return new

        for i, part, pos, clause in clauses:
            if (new := rewrite(clause, counted)) is not clause:
                changed = with_clause(changed, i, part, pos, copy.deepcopy(new))
        try:
            typecheck_program(Program(changed))
        except TypeCheckError:
            continue
        if places >= 2:
            yield "consistent", f"{text}, in {places} places", changed


def business_errors(name: str) -> Iterator[Error]:
    source = source_of(name, ".zeta.spec")
    for entry in json.loads((Path(__file__).parent / "business_errors.json").read_text(encoding="utf-8")):
        if entry["example"] == name:
            assert entry["old"] in source, entry
            text = source.replace(entry["old"], entry["new"])
            if "also" in entry:
                text = text.replace(*entry["also"])
            program = parse_source(text)
            typecheck_program(program)
            yield "business", entry["mistake"], contract_items(program)


# ---------------------------------------------------------------------------
# Who notices?
# ---------------------------------------------------------------------------


def v02_checks(name: str, broken: list[Item]) -> dict[str, bool]:
    """True: the check rejects this contract."""
    program = Program(copy.deepcopy(broken))
    context = PluginContext("audit", program, Budget(20_000))
    noticed = {"audit": not audit_program(program, timeout_ms=3000).passed}
    noticed["deep"] = any(f.severity == "ERROR" for check in (frame_check, ambiguity_check)
                          for f in check(PluginContext("audit", program, Budget(20_000))).findings)
    path = ROOT / "examples" / f"{name}.zeta.cases.json"
    if path.exists():
        context = PluginContext("audit", program, Budget(20_000), load_cases(path))
        noticed["cases"] = any(f.severity == "ERROR" for f in golden_cases(context).findings)
    noticed["old implementation"] = not verify_program(transplant(name, broken), timeout_ms=3000).passed
    return noticed


def frontends(name: str, broken: list[Item]) -> dict[str, bool]:
    """Is the old implementation proved under the broken contract?"""
    second = wp_cross_check(PluginContext("verify", transplant(name, broken), Budget(120_000)))
    return {"forward": verify_program(transplant(name, broken), timeout_ms=10_000).passed, "backward": not any(f.severity == "ERROR" for f in second.findings)}


def transplant(name: str, broken: list[Item]) -> Program:
    """The existing implementation under the broken contract."""
    contract = {it.name: it for it in broken}
    items: list[Item] = []
    for it in read(name, ".zeta").items:
        new = contract.get(it.name)
        if isinstance(it, FnDecl) and isinstance(new, FnDecl):
            it.requires, it.ensures = copy.deepcopy(new.requires), copy.deepcopy(new.ensures)
        elif isinstance(it, SpecFnDecl) and isinstance(new, SpecFnDecl):
            it = copy.deepcopy(new)
        items.append(it)
    return Program(items)


def review(original: list[Item], broken: list[Item]) -> dict[str, Any]:
    """What happens in real life: a page is made for the broken contract, a person fills it in, the answers are checked."""
    program, person = Program(list(broken)), Explorer(original)
    asked = deck(program)
    session = make_session("Ideal", asked.contract_sha256, [(q, person.reply(q)) for q in asked.questions])
    errors = {f.rule for f in check(program, Record((session,))).findings if f.severity == "ERROR"}
    return {"questions": len(asked.questions), "rules": sorted(errors)}


def relation(original: list[Item], broken: list[Item]) -> str:
    """"same", "safe" (whoever keeps the broken contract also keeps the original) or "wrong", decided by Z3."""
    ours, theirs = Explorer(original), Explorer(broken)
    verdict = "same"
    for name, model in ours.models.items():
        twin = theirs.models.get(name)
        if twin is None:
            return "wrong"
        twin = ours._twin(model, broken)
        post = model.outcome("post")
        variables = model.typed(model.inputs) + model.typed(post)
        a, b = model.ensures(post), twin.ensures(post)
        if ours._same_meaning(model, twin):
            continue
        refines = ours._impossible(variables, z3.Or(z3.And(model.requires, z3.Not(twin.requires)), z3.And(model.requires, b, z3.Not(a))))
        verdict = "safe" if refines and verdict != "wrong" else "wrong"
        if verdict == "wrong":
            return verdict
    return verdict


def examine(job: tuple[str, str, str, list[Item], frozenset[str]]) -> dict[str, Any]:
    name, group, text, broken, useless = job
    start, original = time.monotonic(), contract_items(read(name, ".zeta.spec"))
    row: dict[str, Any] = {"example": name, "set": group, "error": text, "relation": relation(original, broken)}
    if row["relation"] != "same":
        row["v02"] = sorted(k for k, v in v02_checks(name, broken).items() if v and k not in useless)
        try:
            row["review"] = review(original, broken)
        except TypeCheckError as exc:
            row["review"] = {"questions": 0, "rules": ["TYPE_ERROR"], "note": str(exc)[:200]}
        row["frontends"] = frontends(name, broken)
    row["seconds"] = round(time.monotonic() - start, 1)
    return row


def _child(job: Any, pipe: Any) -> None:
    pipe.send(examine(job))


def _child_file(job: Any, path: Path) -> None:
    path.write_text(json.dumps(examine(job)), encoding="utf-8")


def _without_pipe(job: Any, limit_s: int) -> dict[str, Any]:
    """Restricted Windows sessions can start processes but deny named pipes."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "result.json"
        process = multiprocessing.Process(target=_child_file, args=(job, path), daemon=True)
        process.start()
        try:
            process.join(limit_s)
            if process.exitcode == 0:
                return json.loads(path.read_text(encoding="utf-8"))
            reason = "timeout" if process.exitcode is None else f"crashed with exit code {process.exitcode}"
        finally:
            if process.is_alive():
                process.kill()
                process.join()
        return {"example": job[0], "set": job[1], "error": job[2], "relation": "unknown", "failed": reason, "seconds": limit_s}


def isolated(job: tuple[str, str, str, list[Item], frozenset[str]], limit_s: int = 1200) -> dict[str, Any]:
    """One process per contract: a crash or a hang inside a solver must not take other results with it."""
    try:
        receive, send = multiprocessing.Pipe(duplex=False)
    except PermissionError:
        return _without_pipe(job, limit_s)
    process = multiprocessing.Process(target=_child, args=(job, send), daemon=True)
    process.start()
    send.close()
    try:
        if receive.poll(limit_s):
            return receive.recv()
        reason = "timeout"
    except EOFError:
        process.join(10)
        reason = f"crashed with exit code {process.exitcode}"
    finally:
        if process.is_alive():
            process.join(5)
            process.kill()
    return {"example": job[0], "set": job[1], "error": job[2], "relation": "unknown", "failed": reason, "seconds": limit_s}


def summary(rows: list[dict[str, Any]]) -> str:
    lines = ["| set | contract | wrong contracts | noticed by v0.2 | noticed only by the old implementation | silent in v0.2 | an answer contradicts it | only left open | silent with review | of these harmless | questions (median) |",
             "|---|---|---|---|---|---|---|---|---|---|---|"]
    groups = sorted({(r["set"], r["example"]) for r in rows}, key=lambda g: (("near", "heldout", "business", "forgotten", "consistent").index(g[0]), sum(GROUPS.values(), ()).index(g[1])))
    for group in [*groups, *((s, "all") for s in dict.fromkeys(g[0] for g in groups))]:
        mine = [r for r in rows if r["set"] == group[0] and group[1] in ("all", r["example"]) and r["relation"] in ("wrong", "safe")]
        early = [r for r in mine if set(r["v02"]) - {"old implementation"}]
        late = [r for r in mine if r["v02"] == ["old implementation"]]
        silent = [r for r in mine if not r["v02"]]
        missed = [r for r in mine if not r["review"]["rules"] and not set(r["v02"]) - {"old implementation"}]
        objected = [r for r in mine if set(r["review"]["rules"]) & {"REVIEW_DISAGREES", "TYPE_ERROR"}]
        open_ = [r for r in mine if r["review"]["rules"] and r not in objected]
        counts = sorted(r["review"]["questions"] for r in mine)
        lines.append(f"| {group[0]} | {group[1]} | {len(mine)} | {len(early)} | {len(late)} | {len(silent)} | {len(objected)} | {len(open_)} | {len(missed)} | "
                     f"{sum(r['relation'] == 'safe' for r in missed)} | {counts[len(counts) // 2] if counts else 0} |")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--full", action="store_true", help="examine every error instead of a sample")
    parser.add_argument("--sample", type=int, default=8, help="errors per set and contract without --full")
    parser.add_argument("--group", default="examples", choices=GROUPS, help="which contracts")
    parser.add_argument("--examples", nargs="*", default=[], choices=sum(GROUPS.values(), ()), help="only these contracts")
    parser.add_argument("--sets", nargs="*", default=["near", "heldout", "business", "forgotten"])
    parser.add_argument("--heldout", type=int, default=200, help="held-out errors per contract with --full")
    parser.add_argument("--seed", type=int, default=1, help="another seed examines other errors")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) - 3))
    parser.add_argument("-o", "--out", type=Path)
    args = parser.parse_args()

    jobs = []
    for name in args.examples or GROUPS[args.group]:
        items = contract_items(read(name, ".zeta.spec"))
        useless = frozenset(k for k, v in v02_checks(name, items).items() if v)  # a check that rejects the original says nothing
        for group, errors in (("near", list(near_errors(items))), ("heldout", heldout_errors(items, args.heldout if args.full else args.sample, 20261230 + args.seed)),
                              ("business", list(business_errors(name))), ("forgotten", list(forgotten_errors(items))), ("consistent", list(consistent_errors(items)))):
            if group in args.sets:
                if not args.full and group != "business":
                    errors = random.Random(args.seed).sample(errors, min(args.sample, len(errors)))
                jobs += [(name, group, text, broken, useless) for _, text, broken in errors]
    print(f"{len(jobs)} wrong contracts, {args.jobs} processes", flush=True)
    random.Random(2).shuffle(jobs)  # spreads the slow contracts evenly
    rows, start = [], time.monotonic()
    done = args.out.with_suffix(".jsonl").open("w", encoding="utf-8") if args.out else None
    with ThreadPoolExecutor(args.jobs) as pool:
        for future in as_completed([pool.submit(isolated, job) for job in jobs]):
            rows.append(future.result())
            if done:
                done.write(json.dumps(rows[-1]) + "\n")
                done.flush()
    rows.sort(key=lambda r: (r["example"], r["set"], r["error"]))
    if args.out:
        args.out.write_text(json.dumps(rows, indent=1), encoding="utf-8")
    print(summary(rows))
    both = [r["frontends"] for r in rows if "frontends" in r]
    print(f"both frontends prove it: {sum(b['forward'] and b['backward'] for b in both)}, both refuse it: {sum(not b['forward'] and not b['backward'] for b in both)}, "
          f"they disagree: {sum(b['forward'] != b['backward'] for b in both)}")
    for r in rows:
        if "failed" in r:
            print(f"NO RESULT ({r['failed']}) {r['example']} [{r['set']}] {r['error'][:300]}")
        elif r["relation"] != "same" and not set(r["v02"]) - {"old implementation"} and not r["review"]["rules"]:
            print(f"MISSED ({r['relation']}) {r['example']} [{r['set']}] {r['error'][:400]}")
    print(f"{time.monotonic() - start:.0f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())

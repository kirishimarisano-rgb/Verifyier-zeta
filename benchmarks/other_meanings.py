"""One set of questions, thousands of things that somebody could have meant instead. Do the answers tell them apart?

The other benchmarks change a contract in ways that somebody thought of. Here a random part of the contract is replaced by
something that the person means instead: the price times the number of pieces, the smaller of two amounts, another rule for
members, rounding to tens, a limit that depends on something else. src/zeta/mutate.py lists none of these. The questions are
made once for the contract as it is written, the person answers with something else in mind, and if no answer contradicts the
contract, the misunderstanding goes unnoticed. That is harmless if the contract promises more than this person wants.

    python benchmarks/other_meanings.py --sample 200
    python benchmarks/other_meanings.py --group unseen --sample 200 --seed 3
"""

from __future__ import annotations

import argparse
import copy
import random
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Iterator, Optional

sys.path.insert(0, str(Path(__file__).resolve().parent))

from contract_errors import GROUPS, read, relation  # noqa: E402  also makes zeta importable

from zeta.ast_nodes import (  # noqa: E402
    BinOp, Expr, FnDecl, IfExpr, IntLit, Item, OldExpr, Program, Span, SpecFnDecl, StructDecl, VarExpr, is_bool_type, is_int_type, types_equal,
)
from zeta.mutate import _before, _parts, _type_of, contract_items, leaves, replace_at, walk, with_clause  # noqa: E402
from zeta.pretty import format_expr  # noqa: E402
from zeta.review import deck  # noqa: E402
from zeta.scenes import Contract, Explorer, facts_of  # noqa: E402
from zeta.typecheck import TypeCheckError, typecheck_program  # noqa: E402

SPAN = Span(0, 0)


def number(value: int) -> IntLit:
    return IntLit(value, SPAN)


def op(kind: str, a: Expr, b: Expr) -> BinOp:
    return BinOp(kind, a, b, SPAN)


def meanings(items: list[Item], count: int, seed: int) -> Iterator[tuple[str, str, list[Item]]]:
    """(kind, what is different, the contract as the person means it)"""
    rng = random.Random(seed)
    structs = {it.name: it for it in items if isinstance(it, StructDecl)}
    sites = []
    for index, item in enumerate(items):
        if not isinstance(item, (FnDecl, SpecFnDecl)):
            continue
        mutable = {p.name for p in item.params if p.mutable}
        for part, position, clause in _parts(item):
            inputs = [(_before(e, mutable) if part == "ensures" else e, t) for p in item.params for e, t in leaves(VarExpr(p.name, SPAN), p.type_ann, structs)]
            nodes = list(walk(clause))
            for path, node, inside_old, bound in nodes:
                parent = next((n for p, n, _, _ in nodes if path and p == path[:-1]), None)
                if (t := _type_of(node)) is not None and not inside_old and not isinstance(parent, OldExpr) and (is_int_type(t) or is_bool_type(t)):
                    sites.append((index, part, position, clause, path, node, t, inputs))
    seen: set[str] = set()
    for _ in range(count * 40):
        if len(seen) >= count or not sites:
            return
        index, part, position, clause, path, node, t, inputs = rng.choice(sites)
        flags = [e for e, u in inputs if is_bool_type(u)]
        amounts = [(e, u) for e, u in inputs if is_int_type(u)]
        same = [e for e, u in amounts if types_equal(u, t) and format_expr(e) != format_expr(node)]

        def condition() -> Optional[Expr]:
            if flags and rng.random() < 0.4:
                return rng.choice(flags)
            if not amounts:
                return None
            a, u = rng.choice(amounts)
            others = [e for e, v in amounts if types_equal(u, v) and e is not a]
            b = rng.choice(others) if others and rng.random() < 0.5 else number(rng.choice((0, 1, 2, 3, 5, 10, 20, 50, 100, 1000)))
            return op(rng.choice(("<", "<=", ">", ">=", "==", "!=")), a, b)

        when = condition()
        single = isinstance(when, BinOp) and when.op in ("==", "!=") and isinstance(when.right, IntLit)
        if is_bool_type(t):
            kind = rng.choice(("only if", "also if", "unless"))
            if when is None:
                continue
            new = op("&&" if kind == "only if" else "||" if kind == "also if" else "!=", node, when)
        else:
            kind = rng.choice(("times", "minus", "the smaller", "the larger", "sometimes another", "sometimes more", "a share", "rounded", "a few more"))
            other = rng.choice(same) if same else None
            if kind in ("times", "minus", "the smaller", "the larger", "sometimes another") and other is None or kind.startswith("sometimes") and when is None:
                continue
            c = rng.choice((2, 3, 5, 10, 50))
            if kind == "times":
                new = op("*", node, other)
            elif kind == "minus":
                new = op("-", node, other)
            elif kind in ("the smaller", "the larger"):
                new = IfExpr(op("<" if kind == "the smaller" else ">", other, node), other, node, SPAN)
            elif kind == "sometimes another":
                new = IfExpr(when, other, node, SPAN)
            elif kind == "sometimes more":
                new = IfExpr(when, op("+", node, number(c)), node, SPAN)
            elif kind == "a share":
                new = op("/", op("*", node, number(100 - c)), number(100))
            elif kind == "rounded":
                new = op("*", op("/", node, number(c)), number(c))
            else:
                new = op("+", node, number(c))
        text = f"{items[index].name}/{part}: {format_expr(clause)}  =>  {format_expr(replace_at(clause, path, new))}"
        if text in seen:
            continue
        changed = with_clause(items, index, part, position, copy.deepcopy(replace_at(clause, path, new)))
        try:
            typecheck_program(Program(changed))
        except TypeCheckError:
            continue
        seen.add(text)
        yield "one special value" if single and format_expr(when) in format_expr(new) else kind, text, changed


def difference(explorer: Explorer, meant: list[Item]) -> str:
    """An example in which the two contracts differ, or "same"."""
    open_ = False
    for model in explorer.models.values():
        for variables, claims in explorer._differences(model, explorer._twin(model, meant)):
            never = explorer._never(variables, *claims)
            if never:
                continue
            open_ = open_ or never is None
            found = explorer._find(variables, *claims)
            if isinstance(found, list):
                # If whatever satisfies the contract also satisfies this person, nothing can go wrong.
                return f"{'harmless' if relation(meant, explorer.items) == 'safe' else 'MISSED'} {model.fn.name}{tuple(found)}"
    return "no result: Z3 cannot compare them" if open_ else "same"


def measure(job: tuple[str, int, int]) -> tuple[str, int, list[tuple[str, str, str]]]:
    """(the contract, how many questions, and for each other meaning its kind, what is different, and what became of it)"""
    name, sample, seed = job
    program = read(name, ".zeta.spec")
    explorer = Explorer(contract_items(program))
    questions = deck(program).questions
    facts = []
    for q in questions:
        answer = explorer.reply(q)
        assert answer is not None, q
        facts += facts_of(q, explorer.settled(q, answer))
    rows = []
    for kind, text, meant in meanings(explorer.items, sample, seed):
        if Contract(meant).contradicts(facts):
            rows.append((kind, text, "noticed"))
            continue
        try:
            person = Explorer(meant, examples=explorer.examples)
            result = "noticed" if any(person.agrees(f) is False for f in facts) else difference(explorer, meant)
        except Exception as error:  # noqa: BLE001  e.g. nothing is acceptable to this person
            result = f"no result: {type(error).__name__}"
        rows.append((kind, text, result))
    return name, len(questions), rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--group", default="examples", choices=GROUPS)
    parser.add_argument("--examples", nargs="*", default=[], choices=sum(GROUPS.values(), ()))
    parser.add_argument("--sample", type=int, default=200, help="other meanings for each contract")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    total: Counter[str] = Counter()
    kinds: dict[str, Counter[str]] = {}
    with ProcessPoolExecutor(args.jobs) as pool:
        for name, asked, rows in pool.map(measure, [(n, args.sample, args.seed) for n in args.examples or GROUPS[args.group]]):
            found = Counter(result.split(" ")[0] for _, _, result in rows)
            total += found
            for kind, text, result in rows:
                kinds.setdefault(kind, Counter())[result.split(" ")[0]] += 1
                if result.startswith(("MISSED", "no result")):
                    print(f"  {result} {name} [{kind}] {text}", flush=True)
            print(f"{name}: {asked} questions, noticed {found['noticed']}, missed {found['MISSED']}, harmless {found['harmless']}, no result {found['no']} ({found['same']} mean the same)", flush=True)
    for kind, found in sorted(kinds.items()):
        print(f"  {kind:18} noticed {found['noticed']} of {found['noticed'] + found['MISSED'] + found['no']}")
    print(f"All: noticed {total['noticed']} of {total['noticed'] + total['MISSED'] + total['no']}, {total['MISSED']} missed, {total['no']} without a result; "
          f"{total['harmless']} more are not noticed, but harmless")
    return 0


if __name__ == "__main__":
    sys.exit(main())

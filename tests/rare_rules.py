"""Proves the rewrite rules in src/zeta/alethe.rare with Z3: whoever accepts a proof with these rules relies on them."""

from __future__ import annotations

import itertools
import re
from typing import Any, Iterator, Optional

import z3

_NARY = {"and": z3.And, "or": z3.Or}


def read_rules(source: str) -> list[list[Any]]:
    tokens = re.findall(r'[()]|[^\s()]+', re.sub(r";.*", "", source))
    stack: list[list[Any]] = [[]]
    for token in tokens:
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    assert len(stack) == 1
    return stack[0]


def text(node: Any, layout: bool = False) -> str:
    if isinstance(node, str):
        return node
    if not layout:
        return "(" + " ".join(map(text, node)) + ")"
    parts = [f"  {node[i]} {text(node[i + 1])}" for i in range(3, len(node), 2)]
    return f"(declare-rare-rule {node[1]} {text(node[2])}\n" + "\n".join(parts) + ")"


def _sorts(rule: list[Any]) -> Iterator[dict[str, z3.SortRef]]:
    """Every type that the rule can be used with: numbers if it calculates, otherwise an unknown type stands for all."""
    variables = [p[0] for p in rule[2] if p[1] == "Type"]
    calculates = re.search(r"[(](<|>|[+*-] |abs)", text(rule[3:]))
    for choice in itertools.product([z3.IntSort(), z3.RealSort()] if calculates else [z3.DeclareSort("Any")], repeat=len(variables)):
        yield {"Int": z3.IntSort(), "Real": z3.RealSort(), "Bool": z3.BoolSort(), **dict(zip(variables, choice))}


def _value(node: Any, env: dict[str, list[Any]]) -> Any:
    if isinstance(node, str):
        if node in env:
            return env[node][0]
        if node in ("true", "false"):
            return z3.BoolVal(node == "true")
        return z3.RealVal(node) if "/" in node else z3.IntVal(node)
    op = node[0]
    if op == "let":
        return _value(node[2], {**env, **{name: [_value(v, env)] for name, v in node[1]}})
    args = [v for a in node[1:] for v in (env[a] if isinstance(a, str) and a in env else [_value(a, env)])]
    if op in _NARY:
        return _NARY[op](*args)
    if op in ("+", "*"):
        total = args[0]
        for a in args[1:]:
            total = total + a if op == "+" else total * a
        return total
    if op == "-":
        return -args[0] if len(args) == 1 else args[0] - args[1]
    simple = {
        "not": z3.Not, "=>": z3.Implies, "xor": z3.Xor, "ite": z3.If, "=": lambda a, b: a == b, "distinct": lambda a, b: a != b,
        "<": lambda a, b: a < b, "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b,
        "div": lambda a, b: a / b, "mod": lambda a, b: a % b, "abs": lambda a: z3.If(a < 0, -a, a),
        "to_int": z3.ToInt, "to_real": lambda a: z3.ToReal(a) if a.is_int() else a}
    return simple[op](*args)


def problem(rule: list[Any], limit_ms: int = 5_000) -> Optional[str]:
    """None if the rule is true for every value, for every type it can have, and for 0 to 3 elements of every list."""
    clauses = dict(zip(rule[3::2], rule[4::2]))
    lists = [p[0] for p in rule[2] if ":list" in p]
    for sorts in _sorts(rule):
        for sizes in itertools.product(range(4), repeat=len(lists)):
            length = dict(zip(lists, sizes))
            env = {p[0]: [z3.Const(f"{p[0]}!{i}", sorts[p[1]]) for i in range(length.get(p[0], 1))] for p in rule[2] if p[1] != "Type"}
            solver = z3.Solver()
            solver.set("timeout", limit_ms)
            solver.add(*(_value(p, env) for p in clauses.get(":premises", [])), z3.Not(_value(clauses[":conclusion"], env)))
            if (answer := solver.check()) != z3.unsat:
                return f"{answer} for {sizes}, {[str(s) for s in sorts.values()][3:]}" + (f": {solver.model()}" if answer == z3.sat else "")
    return None

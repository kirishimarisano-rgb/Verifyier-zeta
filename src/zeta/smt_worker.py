"""The process that asks cvc5. It sees SMT-LIB2 text and nothing else: no Z3, no contract, no verdict of the verifier.

stdin:  {"queries": [{"scripts": [text, ...], "tries": [milliseconds, ...], "required": bool}, ...]}
stdout: one JSON line per query, in order, after a first line that names the solver.
"""

from __future__ import annotations

import hashlib
import json
import sys
from typing import Any

# None of these can turn `sat` into `unsat`; they only choose where cvc5 looks first.
STRATEGIES: tuple[dict[str, str], ...] = ({}, {"enum-inst": "true"}, {"nl-ext-tplanes": "true"}, {"mbqi": "true"}, {"user-pat": "ignore"})


def run_script(cvc5: Any, text: str, options: dict[str, str], limit_ms: int) -> str:
    """Everything the solver printed. Only the exact answer `unsat` will count as a proof."""
    solver = cvc5.Solver(cvc5.TermManager())
    solver.setOption("tlimit-per", str(limit_ms))
    for name, value in options.items():
        solver.setOption(name, value)
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, "query")
    symbols, printed = parser.getSymbolManager(), []
    while not (command := parser.nextCommand()).isNull():
        printed.append(command.invoke(solver, symbols))
    return "".join(printed).strip()


def judge(cvc5: Any, scripts: list[str], limit_ms: int) -> dict[str, Any]:
    """unsat: some script is unsatisfiable. sat: the last, complete one is satisfiable. Anything else is no answer."""
    last, detail = len(scripts) - 1, ""
    for i, text in enumerate(scripts):
        for strategy, options in enumerate(STRATEGIES):
            try:
                answer = run_script(cvc5, text, options, limit_ms)
            except Exception as exc:  # cvc5 raises its own types; an unreadable script is no answer
                answer = f"error: {exc}"
            if answer == "unsat" or (answer == "sat" and i == last):
                return {"answer": answer, "script": i, "strategy": strategy, "limit_ms": limit_ms}
            if answer == "sat":
                break  # a weaker script is satisfiable, which says nothing: go on with the next one
            detail = answer
    return {"answer": "unknown", "detail": detail[:300]}


def judge_all(cvc5: Any, queries: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Short attempts for everything first. One question that is lost settles the verdict, so the rest is not worked on."""
    replies: list[dict[str, Any]] = [{"answer": "unknown", "detail": "not attempted"} for _ in queries]
    for turn in range(max((len(q["tries"]) for q in queries), default=0)):
        for i, query in enumerate(queries):
            if replies[i]["answer"] != "unknown" or turn >= len(query["tries"]):
                continue
            replies[i] = judge(cvc5, query["scripts"], query["tries"][turn])
            lost = replies[i]["answer"] == "sat" or (replies[i]["answer"] == "unknown" and turn == len(query["tries"]) - 1)
            if lost and query["required"]:
                return replies
    return replies


def main() -> None:
    queries = json.loads(sys.stdin.buffer.read())["queries"]
    out = sys.stdout
    try:
        import cvc5
    except ImportError as exc:
        print(json.dumps({"solver": None, "error": str(exc)}), file=out, flush=True)
        return
    print(json.dumps({"solver": f"cvc5 {cvc5.__version__}"}), file=out, flush=True)
    for i, (query, reply) in enumerate(zip(queries, judge_all(cvc5, queries))):
        digest = hashlib.sha256("\0".join(query["scripts"]).encode("utf-8")).hexdigest()
        print(json.dumps({"query": i, "sha256": digest, **reply}), file=out, flush=True)

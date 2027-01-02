"""Built-in plugin `cross-check`: every proof has to be found a second time, by cvc5.

Z3 alone decides `zeta verify`. If it had a bug that answers `unsat` to a satisfiable question, a wrong program would
pass and nothing would notice. Here the same questions go to a solver with another code base, in another process, as
text that Z3 did not print. Only an exact `unsat` agrees. A counterexample, no answer, a crash or a missing solver fail.

What it cannot see: a question that is itself wrong, because both solvers get it from the same symbolic execution.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Optional

from zeta.logic import Query, digest
from zeta.plugins import Budget, Finding, PluginContext, PluginOutput, _execute
from zeta.smt2 import NotPrintable, queries

TRIES_MS = [300, 3_000, 20_000]
_BOOT = "import sys; sys.path.insert(0, sys.argv[1]); from zeta.smt_worker import main; main()"


class NoSolver(Exception):
    """There is no usable set of answers."""


def ask(found: list[Query], budget: Budget, required: bool = True, proof_tries: tuple[int, ...] = (),
        proof_folder: Optional[Path] = None) -> tuple[str, list[dict[str, Any]]]:
    """The solver's name and one reply per query. Replies are matched to the exact text that was asked.

    With `required`, one lost proof ends the run and leaves the rest unanswered. Otherwise every query gets a short try.
    With `proof_tries`, each `unsat` also says what became of its proof (see smt_worker.py).
    """
    def optional(q: Query) -> bool:
        return not required or q.rule == "requires"

    payload = json.dumps({"queries": [
        {"scripts": q.scripts, "tries": TRIES_MS[:1] if optional(q) else TRIES_MS, "required": not optional(q)} for q in found],
        "proof_tries": proof_tries, "proof_folder": None if proof_folder is None else str(proof_folder)})
    argv = [sys.executable, "-P", "-c", _BOOT, str(Path(__file__).resolve().parent.parent)]
    code, output, stderr, problem = _execute(argv, payload.encode("utf-8"), max(1, budget.left_ms()))
    if problem is not None:
        raise NoSolver(problem.message)
    try:
        head, *replies = [json.loads(line) for line in output.decode("utf-8").splitlines()]
        if head["solver"] is None:
            raise NoSolver(f'cvc5 is not installed ({head["error"]}); run: pip install "verifyier-zeta[cvc5]"')
        if code != 0 or len(replies) != len(found):
            raise ValueError(f"exit code {code}, {len(replies)} of {len(found)} answers")
        for i, (query, reply) in enumerate(zip(found, replies)):
            if reply["query"] != i or reply["sha256"] != hashlib.sha256("\0".join(query.scripts).encode("utf-8")).hexdigest():
                raise ValueError(f"answer {i + 1} belongs to another question")
            if reply["answer"] not in ("unsat", "sat", "unknown"):
                raise ValueError(f"answer {i + 1} is {reply['answer']!r}")
            if proof_tries and reply["answer"] == "unsat" and not optional(query) and reply["proof"].keys() not in ({"sha256", "steps"}, {"problem"}):
                raise ValueError(f"answer {i + 1} does not say whether there is a proof")
        return str(head["solver"]), replies
    except (ValueError, KeyError, TypeError) as exc:
        raise NoSolver(f"cvc5 did not answer properly: {exc}. {stderr}".strip()) from exc


def verdict(query: Query, reply: dict[str, Any]) -> Optional[Finding]:
    where: dict[str, Any] = {"function": query.fn_name, "line": query.line, "col": query.col}
    if query.rule == "requires":  # asked the other way round: `unsat` means that every proof about this function is empty
        if reply["answer"] == "unsat":
            return Finding("ERROR", "CROSS_CHECK_VACUOUS", f"cvc5 proved that no input satisfies the requires clauses of '{query.fn_name}'", **where)
        return None
    if reply["answer"] == "unsat":
        return None
    if reply["answer"] == "sat":
        return Finding("ERROR", "SOLVERS_DISAGREE", f"Z3 proved this, and cvc5 has a counterexample: {query.message}", **where)
    return Finding("ERROR", "CROSS_CHECK_UNDECIDED", f"cvc5 could not confirm this proof: {query.message} ({reply.get('detail', '')})", **where)


def cross_check(ctx: PluginContext) -> PluginOutput:
    try:
        found = queries(ctx.program)
    except NotPrintable as exc:
        return PluginOutput([Finding("ERROR", "CROSS_CHECK_UNDECIDED", f"A proof cannot be written as SMT-LIB2: {exc}")])
    details: dict[str, Any] = {"smt2_sha256": digest(found), "proofs": sum(q.rule != "requires" for q in found)}
    try:
        solver, replies = ask(found, ctx.budget)
    except NoSolver as exc:
        return PluginOutput([Finding("ERROR", "CROSS_CHECK_UNAVAILABLE", str(exc))], details)
    findings = [f for f in map(verdict, found, replies) if f is not None]
    confirmed = sum(q.rule != "requires" and r["answer"] == "unsat" for q, r in zip(found, replies))
    reachable = {q.fn_name: r["answer"] == "sat" for q, r in zip(found, replies) if q.rule == "requires"}
    return PluginOutput(findings, {**details, "solver": solver, "confirmed": confirmed, "requires_satisfiable": reachable})

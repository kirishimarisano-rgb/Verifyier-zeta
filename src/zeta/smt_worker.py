"""The process that asks cvc5. It sees SMT-LIB2 text and nothing else: no Z3, no contract, no verdict of the verifier.

stdin:  {"queries": [{"scripts": [text, ...], "tries": [milliseconds, ...], "required": bool}, ...],
         "proof_tries": [milliseconds, ...], "proof_folder": path or null}
stdout: one JSON line per query, in order, after a first line that names the solver.

With `proof_tries`, cvc5 has to write its proof down. An `unsat` then says in `proof` what became of that:
  {"sha256": ..., "steps": n}   a complete proof in the Alethe format. cvc5 has checked its own proof before it was
                                translated, and every step of the translation names a rule. Nobody else has checked it yet.
  {"problem": "..."}            there is no such proof, and why. `unsat` is then cvc5's word and nothing more.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Optional

# None of these can turn `sat` into `unsat`; they only choose where cvc5 looks first.
STRATEGIES: tuple[dict[str, str], ...] = ({}, {"enum-inst": "true"}, {"nl-ext-tplanes": "true"}, {"mbqi": "true", "fmf-bound": "true"}, {"user-pat": "ignore"})
PROOFS = {"produce-proofs": "true", "proof-format-mode": "alethe", "proof-granularity": "dsl-rewrite", "check-proofs": "true"}


class NoProof(Exception):
    """cvc5 has no complete proof in the Alethe format."""


def read_proof(text: str) -> int:
    """The number of steps. Raises if this is not a proof of `false` in which every step names its rule."""
    if "(error" in text:
        raise NoProof(text.strip()[:200])
    rules = re.findall(r":rule ([^\s()]+)", text)
    if not rules or not re.search(r"\(step [^\s()]+ \(cl\) ", text):
        raise NoProof("the text does not end in a contradiction")
    missing = sum(r in ("hole", "trust", "undefined") for r in rules)
    if missing:
        raise NoProof(f"{missing} of {len(rules)} steps are not justified")
    return len(rules)


def run_script(cvc5: Any, text: str, options: dict[str, str], limit_ms: int) -> tuple[str, str]:
    """Everything the solver printed, and its proof if `options` asks for one."""
    solver = cvc5.Solver(cvc5.TermManager())
    solver.setOption("tlimit-per", str(limit_ms))
    if "(as const" in text:
        solver.setOption("arrays-exp", "true")
    for name, value in options.items():
        solver.setOption(name, value)
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, "query")
    symbols, printed = parser.getSymbolManager(), []
    while not (command := parser.nextCommand()).isNull():
        printed.append(command.invoke(solver, symbols))
    answer, proof = "".join(printed).strip(), ""
    if answer == "unsat" and "produce-proofs" in options:
        raw = solver.proofToString(solver.getProof()[0])
        proof = raw.decode("utf-8") if isinstance(raw, bytes) else str(raw)
    return answer, proof


def judge(cvc5: Any, scripts: list[str], limit_ms: int, save: Optional[Path] = None, *, proofs: bool = False) -> dict[str, Any]:
    """unsat: some script is unsatisfiable. sat: the last, complete one is satisfiable. Anything else is no answer."""
    last, detail = len(scripts) - 1, ""
    unproved: Optional[dict[str, Any]] = None
    for i, text in enumerate(scripts):
        for strategy, options in enumerate(STRATEGIES):
            try:
                answer, proof = run_script(cvc5, text, {**options, **(PROOFS if proofs else {})}, limit_ms)
            except Exception as exc:  # cvc5 raises its own types; an unreadable script is no answer
                answer, proof = f"error: {exc}", ""
            if answer == "unsat" or (answer == "sat" and i == last):
                found: dict[str, Any] = {"answer": answer, "script": i, "strategy": strategy, "limit_ms": limit_ms}
                if answer == "sat" or not proofs:
                    return found
                try:
                    found["proof"] = {"steps": read_proof(proof), "sha256": hashlib.sha256(proof.encode("utf-8")).hexdigest()}
                    if save is not None:
                        save.write_text(proof, encoding="utf-8")
                    return found
                except NoProof as exc:
                    unproved = unproved or {**found, "proof": {"problem": str(exc)}}
                    continue  # another strategy may find a proof that can be written down
            if answer == "sat":
                break  # a weaker script is satisfiable, which says nothing: go on with the next one
            detail = answer
    return unproved or {"answer": "unknown", "detail": detail[:300]}


def judge_all(cvc5: Any, queries: list[dict[str, Any]], proof_tries: tuple[int, ...] | list[int] = (), folder: Optional[Path] = None) -> list[dict[str, Any]]:
    """Short attempts for everything first. One question that is lost settles the verdict, so the rest is not worked on."""
    replies: list[dict[str, Any]] = [{"answer": "unknown", "detail": "not attempted"} for _ in queries]
    for limit in proof_tries:
        for i, query in enumerate(queries):
            if query["required"] and (replies[i]["answer"] == "unknown" or "problem" in replies[i].get("proof", {})):
                found = judge(cvc5, query["scripts"], limit, None if folder is None else folder / f"{i}.alethe", proofs=True)
                if found["answer"] != "unknown":
                    replies[i] = found
                if found["answer"] == "sat":
                    return replies
    for turn in range(max((len(q["tries"]) for q in queries), default=0)):
        for i, query in enumerate(queries):
            if replies[i]["answer"] != "unknown" or turn >= len(query["tries"]):
                continue
            replies[i] = judge(cvc5, query["scripts"], query["tries"][turn])
            if proof_tries and replies[i]["answer"] == "unsat":
                replies[i]["proof"] = {"problem": f"no answer within {max(proof_tries)} ms while writing a proof"}
            lost = replies[i]["answer"] == "sat" or (replies[i]["answer"] == "unknown" and turn == len(query["tries"]) - 1)
            if lost and query["required"]:
                return replies
    return replies


def main() -> None:
    request = json.loads(sys.stdin.buffer.read())
    queries, folder = request["queries"], request.get("proof_folder")
    out = sys.stdout
    try:
        import cvc5
    except ImportError as exc:
        print(json.dumps({"solver": None, "error": str(exc)}), file=out, flush=True)
        return
    print(json.dumps({"solver": f"cvc5 {cvc5.__version__}"}), file=out, flush=True)
    replies = judge_all(cvc5, queries, request.get("proof_tries", []), None if folder is None else Path(folder))
    for i, (query, reply) in enumerate(zip(queries, replies)):
        digest = hashlib.sha256("\0".join(query["scripts"]).encode("utf-8")).hexdigest()
        print(json.dumps({"query": i, "sha256": digest, **reply}), file=out, flush=True)

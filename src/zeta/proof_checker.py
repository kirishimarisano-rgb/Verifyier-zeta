"""A third opinion on cvc5's proofs: an independent program reads every one and repeats it step by step.

`zeta verify --proof-checker carcara` asks for it. Carcara (https://github.com/ufmg-smite/carcara, in Rust) shares no
code with cvc5 or Z3. It gets the question exactly as this process wrote it, and the proof exactly as cvc5 wrote it.

Once it was asked for there is no way around it. Every obligation needs a complete proof that the checker accepts. No
checker, no proof, a step without a reason, a time limit or any other answer than "valid" fails the run.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from zeta.plugins import Budget

RULES = Path(__file__).resolve().parent / "alethe.rare"  # tests/test_v04_proofs.py proves each of them

# The checker has to tell these two apart before its word counts for anything.
_QUESTION = "(set-logic ALL)\n(declare-fun p () Bool)\n(declare-fun q () Bool)\n(assert p)\n(assert (not {}))\n(check-sat)\n"
_PROOF = "(assume a0 p)\n(assume a1 (not p))\n(step t1 (cl) :rule resolution :premises (a0 a1))\n"


class CheckerProblem(Exception):
    """The checker cannot be used. That is never the same as a proof that was accepted."""


class ProofChecker:
    def __init__(self, program: str, budget: Budget) -> None:
        found = shutil.which(program)
        if found is None:
            raise CheckerProblem(f"the proof checker {program!r} was not found; see https://github.com/ufmg-smite/carcara")
        self.path, self.budget = Path(found).resolve(), budget
        version = self._run("--version").strip()
        if not re.fullmatch(r"carcara \d+\.\d+\.\d+[^\n]*", version):
            raise CheckerProblem(f"{self.path.name} is not Carcara: it calls itself {version[:80]!r}")
        self.about: dict[str, Any] = {
            "checker": version,
            "checker_sha256": hashlib.sha256(self.path.read_bytes()).hexdigest(),
            "rules_sha256": hashlib.sha256(RULES.read_bytes()).hexdigest(),
        }
        with tempfile.TemporaryDirectory() as folder:
            proof = Path(folder) / "trial.alethe"
            proof.write_text(_PROOF, encoding="utf-8")
            if (answer := self.check(_QUESTION.format("p"), proof)) != "valid":
                raise CheckerProblem(f"it does not accept a correct proof: {answer}")
            if self.check(_QUESTION.format("q"), proof) == "valid":
                raise CheckerProblem("it accepts a proof that belongs to another question")

    def _run(self, *args: str) -> str:
        from zeta.plugins import _execute

        code, output, stderr, problem = _execute([str(self.path), *args], b"", max(1, self.budget.left_ms()))
        if problem is not None:
            raise CheckerProblem(problem.message.replace("External plugin", "The proof checker"))
        text = output.decode("utf-8", "replace")
        return text if code == 0 else f"exit code {code}: {text} {stderr}"

    def check(self, question: str, proof: Path) -> str:
        """'valid', or what the checker said instead."""
        problem = proof.with_suffix(".smt2")
        problem.write_text(question, encoding="utf-8")
        answer = self._run("check", "--allow-int-real-subtyping", "--rare-file", str(RULES), str(proof), str(problem)).strip()
        return answer[:300] if answer else "no answer"

    def check_all(self, jobs: list[tuple[str, Path]]) -> list[str]:
        with ThreadPoolExecutor(max(1, min(8, os.cpu_count() or 1))) as pool:
            return list(pool.map(lambda job: self.check(*job), jobs))

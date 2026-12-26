# AGENTS.md — Verifyier-zeta Multi-Model Rules

This repository is operated in a multi-agent workflow (spec authoring, implementation synthesis, Z3 verification, and adversarial security audit). Every agent touching this repository MUST follow these guardrails:

## Non-Negotiable Red Lines
1. **Never weaken contracts or tests to make a run green.**
   - Do not modify `.zeta.spec` or `.zeta.lock.json` during implementation repair.
   - Do not delete, skip, or relax assertions in `tests/`.
   - Do not treat Z3 `unknown` or timeouts as `PASS`.
2. **Never add verification bypasses.**
   - Forbidden constructs (`assume`, `unsafe`, `sorry`, `admit`, `extern`, `panic`) must remain blocked at AST level in both `anticheat.py` and `verifier.py`.
   - `zeta build` must never gain a `--skip-verify`, `--no-monitor`, or `--force` option.
3. **Preserve soundness invariants.**
   - Any solver optimization (e.g., Stage 0 EUF `mod` abstraction or Stage 1 quantifier-free array bounds) may ONLY **weaken** assumptions / theory for `UNSAT` fast-paths; counterexamples (`SAT`) must always be validated against full semantics, and `unknown` must fail closed.
   - Unmeasured recursion and body-less `fn` declarations remain rejected in verified implementations.
4. **Verification Gate Before Commit.**
   - Run `pytest -v` and confirm 100% pass before committing or handing off.
   - Keep `HANDOFF.md` up to date with observed command outputs and known limitations.

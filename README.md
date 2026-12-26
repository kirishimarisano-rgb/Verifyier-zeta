# Verifyier-zeta (v0.1)

A mini Rust-like formal verification language (**Zeta**, `.zeta` / `.zeta.spec`) built on **Python 3.12 + Z3**, featuring:

- **Static Frontend & Purity Typechecker** (`lexer.py`, `ast_nodes.py`, `parser.py`, `typecheck.py`): `int`, `i64`, `u64`, `i32`, `u32`, `bool`, `Array<T>`, `struct`, `spec fn`, `requires`, `ensures`, `old(...)`, `invariant`, `decreases`, `assert`, `forall`, `exists`, `==>`, `let`, `let mut`, `if/else`, `while`, `return`, `as`.
- **AST-Level Anticheat & Lockfile Monitor** (`anticheat.py`): Blocks `assume`, `unsafe`, `sorry`, `admit`, `extern`, `panic` across the entire AST (plus ASCII-only identifiers blocking Unicode homoglyph spoofing), canonicalizes contract ASTs to SHA-256 lockfiles (`.zeta.lock.json`), and rejects any contract drift or unimplemented helper axioms.
- **Z3 Mathematical Verifier** (`verifier.py`): Automatically proves absence of div/mod by zero, signed `MIN / -1` overflow, fixed-width integer overflow (`+`, `-`, `*`, unary `-`, narrowing `as` casts), array read/write out-of-bounds, loop invariant entry/preservation, mandatory `decreases` termination, callee preconditions, `assert`, and `ensures`, emitting concrete Z3 counterexamples on failure.
- **Contract Auditor** (`auditor.py`): Detects contradictory `requires`, infeasible `ensures`, generates 2 valid + 2 invalid concrete inputs, and tests lazy/trivial implementations (`0`, `1`, `-1`, `false`, `true`, `[]`, zero-struct, no-op struct, unchanged param) to reject overly loose specs.
- **Verified-Only Code Generator** (`codegen.py`): `zeta build --target python|rust` emits executable Python 3.12 or Rust ONLY after both `monitor` and `verify` pass (no bypass flag), with optional `--compile-check` via `rustc` / Python compiler.
- **Model-Agnostic Agent Dispatch & Circuit Breaker** (`agent.py`): `zeta run-agent` orchestrates any external agent CLI with automatic trip conditions (`CHEAT_ATTEMPT_TRIP`, `REPEATED_FAILURE_SIGNATURE`, `NO_PROGRESS_DIFF`, `OSCILLATION_DETECTED`, `MAX_ITERS_EXCEEDED`, `AGENT_TIMEOUT`).

## Quickstart

```bash
python -m venv .venv
.venv/Scripts/pip install -e ".[dev]"   # Windows PowerShell
pytest -v
```

## CLI Reference (All Commands Support `--json`; Exit `0` = PASS, Non-Zero = FAIL)

```bash
# 1. Audit a contract specification
zeta audit examples/bank_transfer.zeta.spec --json

# 2. Lock the canonical contract AST to SHA-256
zeta lock examples/bank_transfer.zeta.spec

# 3. Verify anticheat + lock integrity + exact contract AST equivalence
zeta monitor --spec examples/bank_transfer.zeta.spec \
             --lock examples/bank_transfer.zeta.lock.json \
             --impl examples/bank_transfer.zeta

# 4. Run Z3 mathematical verification
zeta verify examples/bank_transfer.zeta --json

# 5. Build target code ONLY after monitor + verify both pass
zeta build --spec examples/bank_transfer.zeta.spec \
           --lock examples/bank_transfer.zeta.lock.json \
           --impl examples/bank_transfer.zeta \
           --target rust --compile-check -o build/bank_transfer.rs

# 6. Run model-agnostic agent repair loop with circuit breaker
zeta run-agent --spec examples/bank_transfer.zeta.spec \
               --lock examples/bank_transfer.zeta.lock.json \
               --impl work/bank_transfer.zeta \
               --agent-cmd 'python my_agent.py --feedback "{feedback_json}" --impl "{impl_file}"'
```

## Included Verified Examples

| Example | Highlights |
|---|---|
| `examples/bank_transfer` | `i64` arithmetic, `struct`, `spec fn`, `old(...)`, conservation of funds, overflow & non-negativity proof |
| `examples/binary_search` | `Array<i64>`, `forall`, `invariant`, `decreases`, bounds safety, termination, soundness + completeness |
| `examples/rbac_state_machine` | Multi-function modular verification, `u32` + `bool` state transitions, struct field mutation, lockout & non-escalation |
| `examples/ring_buffer` | Nested struct array mutation (`rb.buf[rb.tail] = val`), wrap-around modulo invariants, `forall` + `exists`, modular call inside loop |

## Repository Layout

```text
src/zeta/
  ast_nodes.py   # AST dataclasses & integer domain bounds
  lexer.py       # ASCII-enforced tokenizer with nested block comments
  parser.py      # Recursive-descent parser (captures forbidden constructs cleanly)
  typecheck.py   # Static typechecker, purity enforcer, mut-aliasing & shadowing checks
  anticheat.py   # AST anticheat scanner, canonical SHA-256 lockfile, monitor
  verifier.py    # Symbolic executor & 3-stage Z3 solver with concrete counterexamples
  auditor.py     # Contract satisfiability, sample generator, lazy-impl smuggling detector
  codegen.py     # Verified-only Python & Rust code generator
  agent.py       # Model-agnostic repair orchestrator & loop circuit breaker
  cli.py         # `zeta` CLI entry point
examples/        # 4 verified specs, lockfiles, and implementations
prompts/         # Role prompts for spec authoring, impl repair, and security audit
tests/           # 74 pytest tests (functional, bug-injection, rustc execution, red-team)
```

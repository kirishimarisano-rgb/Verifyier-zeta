# Verifyier-zeta (v0.4)

A mini Rust-like formal verification language (**Zeta**, `.zeta` / `.zeta.spec`) built on **Python 3.12 + Z3 + cvc5**, featuring:

- **Static Frontend & Purity Typechecker** (`lexer.py`, `ast_nodes.py`, `parser.py`, `typecheck.py`): `int`, `i64`, `u64`, `i32`, `u32`, `bool`, `Array<T>`, `Map<K, V>`, `enum` + exhaustive `match`, `struct`, `spec fn`, `requires`, `ensures`, `old(...)`, `invariant`, `decreases` (loops & terminating direct/mutual recursive `fn`), `assert`, `forall`, `exists`, `==>`, `let`, `let mut`, `if/else`, `while`, `return`, `as`, `len`, `has_key`, `get_or`.
  Contracts and code are read strictly: no chained comparisons, no invisible or bidirectional control characters, and clean errors for over-deep input. See the [language cheat sheet](docs/zeta-lang.md).
- **AST-Level Anticheat & Lockfile Monitor** (`anticheat.py`): Blocks `assume`, `unsafe`, `sorry`, `admit`, `extern`, `panic` across the entire AST (plus ASCII-only identifiers blocking Unicode homoglyph spoofing), canonicalizes contract ASTs to SHA-256 lockfiles (`.zeta.lock.json`), and rejects any contract drift or unimplemented helper axioms.
- **Z3 Mathematical Verifier & Minimal Counterexamples** (`verifier.py`): Automatically proves absence of div/mod by zero, signed `MIN / -1` overflow, fixed-width integer overflow (`+`, `-`, `*`, unary `-`, narrowing `as` casts), array read/write out-of-bounds, `Map` key presence (`map_key_present`), loop invariant entry/preservation, mandatory `decreases` termination (loops and direct/mutual recursion), callee preconditions, `assert`, and `ensures`, refining counterexamples with bounded `z3.Optimize` minimization for small, human-readable witnesses. Contracts must be well defined too: an out-of-range index, missing map key, zero divisor, narrowing cast or unmet `spec fn` precondition inside a specification is an error unless an earlier clause or guard rules it out.
- **Independent Dual-Frontend Verifier + cvc5 Alethe Proof Checking** (`wp.py`, `smt_worker.py`): `--plugin wp-cross-check` independently regenerates verification conditions via Dijkstra-style backward Weakest Precondition (with linear-size branch merging) and verifies them in cvc5 with Alethe proof checking (`produce-proofs=true`, `proof-format-mode=alethe`, `check-proofs=true`).
- **Contract Auditor** (`auditor.py`): Detects contradictory `requires` (including those of a `spec fn`), infeasible `ensures` and undefined contract expressions, generates 2 valid + 2 invalid concrete inputs, and rejects overly loose specs by trying lazy implementations (`false`, `true`, enum variants, `[]`, `Map {}`, zero-struct, no-op, unchanged param) and searching for **any** constant that satisfies `ensures` on every valid input.
- **Verified-Only Code Generator & First-Class Targets** (`codegen.py`, `proved_rust.py`): `zeta build --target python|rust|rust-crate|wasm [--nostd]` emits executable Python 3.12, standalone Rust, ready-to-depend Cargo crates (`Cargo.toml` + `src/lib.rs`), or WebAssembly C-ABI wrappers ONLY after both `monitor` and `verify` pass (no bypass flag), with optional `--compile-check` via `rustc`. `proved-rust` 2.0 borrows read-only arrays as zero-copy slices (`&[T]`) and supports `--nostd`.
- **Plugin Bus** (`registry.py`, `plugins.py`): opt-in checks that can only make a verdict stricter. Contract plugins find unlocked fields, ambiguous outcomes and disagreement with hand-written golden cases. Build plugins add runtime entry guards and a verification receipt. External plugins run as subprocesses. Without plugin options nothing changes, including the speed.
- **Contract Review by People Who Cannot Read Contracts** (`review.py`, `scenes.py`, `influence.py`, `edges.py`, `scales.py`, `instances.py`, `mutate.py`, `interp.py`, `review_page.*`): `zeta review ask` writes a self-contained page with concrete situations, including range-constrained array length `Span` questions, 2-wise condition pairing for code-returning functions, and `Case -> Choice` upgrade when a revised contract becomes non-deterministic.
- **From Two Contracts, or From Answers, to the Right One** (`contract_diff.py`, `repair.py`): `zeta review diff` finds the situations in which two independently written contracts disagree. `zeta review repair` proposes the small change that makes a contract agree with every answer.
- **Hardened Signed Chain** (`keys.py`, `chain.py`): Ed25519 signatures with optional passphrase-encrypted PKCS#8 private keys (`--passphrase-env`, `--sign-key-passphrase-env`) and key revocation list (`revoked` in `signers.json`). `zeta receipt verify` walks from an artifact back to the people, rejects revoked keys (`REVIEW_KEY_REVOKED`, `RECEIPT_KEY_REVOKED`), and detects rollback (`--after`).
- **No Single Point of Trust** (`cross_check.py`, `wp.py`, `smt2.py`, `translation_check.py`, `sampling.py`): Independent forward + backward WP VCs checked by Z3 and cvc5 (with Alethe proofs), plus differential testing of generated Python/Rust against an independent reference interpreter.
- **Speed From Proofs** (`proved_rust.py`): `--plugin proved-rust` appends `unsafe fn proved_*` with zero-copy `&[T]` slice borrowing and proof-elided checks (`binary_search` 15.3× faster, `payload_checksum` 1.8× faster under `rustc -O`).
- **Loop Invariants, Suggested & Agent-Integrated** (`suggest.py`, `agent.py`): `zeta suggest` discovers provable loop invariants and measures; `zeta run-agent --auto-suggest` embeds discovered invariants and concrete bug witnesses directly into agent repair feedback.
- **Model-Agnostic Agent Dispatch & Circuit Breaker** (`agent.py`): `zeta run-agent` orchestrates any external agent CLI with automatic trip conditions (`CHEAT_ATTEMPT_TRIP`, `REPEATED_FAILURE_SIGNATURE`, `NO_PROGRESS_DIFF`, `OSCILLATION_DETECTED`, `MAX_ITERS_EXCEEDED`, `CONTRACT_CHANGED`, `AGENT_TIMEOUT`, `AGENT_NONZERO_EXIT`, `AGENT_LAUNCH_FAILED`, `AGENT_CMD_INVALID`).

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

### Plugins

```bash
# Before locking: unlocked fields, ambiguous outcomes and golden cases
zeta audit examples/order_settlement.zeta.spec --profile deep --cases examples/order_settlement.zeta.cases.json

# Lock the contract together with the fingerprint of its golden cases
zeta lock my.zeta.spec --profile deep --cases my.zeta.cases.json

# Build with runtime entry guards (checked_<fn>) and a receipt
zeta build --spec examples/order_settlement.zeta.spec \
           --lock examples/order_settlement.zeta.lock.json \
           --impl examples/order_settlement.zeta \
           --target python -o build/order.py \
           --plugin boundary-guard --receipt build/order.receipt.json --receipt-md build/order.receipt.md

# Ask your own checker as well: JSON snapshot on stdin, JSON verdict on stdout, no shell
zeta audit my.zeta.spec --external-plugin 'python my_check.py'
```

| Plugin | Commands | Blocks when |
|---|---|---|
| `frame-check` | audit, lock, verify, build | A field of a `mut` parameter may end with two different values for the same input. Shows both |
| `ambiguity-check` | audit, lock, verify, build | One input has two legal outcomes. Shows both |
| `golden-cases` (`--cases`) | audit, lock, build | The contract disagrees with an example a person wrote down, for example because `<` and `>` were swapped |
| `boundary-guard` | build | A `requires` clause cannot be checked at run time. Otherwise adds `checked_<fn>`: `ValueError` in Python, `Err` in Rust |
| `receipt` (`--receipt`) | build | Never by itself. Records hashes, proof counts, plugin results and everything that was assumed rather than proved |

`--profile deep` enables `frame-check` and `ambiguity-check`. Each plugin has its own time limit (`--plugin-timeout-ms`, default `--timeout-ms`). A crash, timeout, malformed answer, Z3 `unknown` or changed input file fails the command, and a passing plugin never rescues a failed core check. The case-file format and the external plugin protocol are in section 13 of the [language cheat sheet](docs/zeta-lang.md).

Only `bank_transfer` and `order_settlement` pass `--profile deep`. The other three v0.1 examples leave real freedom in their contracts (for example, `binary_search` may return any of several equal elements), and the plugins report exactly where.

### Reviews, signatures and second opinions

```bash
# Names, units and codes in everyday language: fill in the empty list that this writes
zeta review words my.zeta.spec
# Ask a person. The page works offline and never shows the contract
zeta review ask my.zeta.spec --reviewer Ming --words my.zeta.words.json -o ming.html
zeta review check my.zeta.spec --review my.Ming.zeta.review.json

# Two contracts for one wish: a page with the situations in which they disagree
zeta review diff ming.zeta.spec lan.zeta.spec -o differences.html

# What would the contract have to say to agree with every answer?
zeta review repair my.zeta.spec --review my.Ming.zeta.review.json -o proposal.zeta.spec
# If nothing fits, or several versions do: a page with the questions that settle it
zeta review repair my.zeta.spec --review my.Ming.zeta.review.json --ask further.html --reviewer Ming

# Loop invariants for a program that does not verify yet
zeta suggest my.zeta -o my.new.zeta

# Everything: signed answers, two solvers, tested code, fast code, signed receipt
zeta build --spec my.zeta.spec --lock my.zeta.lock.json --impl my.zeta --target rust -o build/my.rs \
           --review my.Ming.zeta.review.json --signers signers.json \
           --plugin proved-rust --receipt build/my.receipt.json --sign-key ci.pem
zeta receipt verify build/my.receipt.json --artifact build/my.rs --signers signers.json --after last.receipt.json
```

| Plugin | Commands | Blocks when |
|---|---|---|
| `human-review` (`--review`) | audit, lock, build | An answer contradicts the contract, or a contract that is almost like it is not ruled out by the answers |
| `cross-check` | verify, build | cvc5 does not confirm a proof of Z3. Needs `pip install "verifyier-zeta[cvc5]"` |
| `wp-cross-check` | verify, build | Independent Backward WP VC generator + cvc5 (with Alethe proof checking) disagrees with forward Z3 |
| `translation-check` | build | The generated code does something else than the source, or a run breaks a rule that was proved |
| `proved-rust` | build | Its two solvers, its guard or its tests object. Always brings `cross-check`, `boundary-guard` and `translation-check` |

These four are slower (default time limit: ten minutes each) and, like all plugins, off by default. Signatures need `pip install "verifyier-zeta[sign]"`. Sections 14 to 17 of the [language cheat sheet](docs/zeta-lang.md) explain how each part works and what it cannot see. The measurements behind them, including what did not work, are in [PROGRESS_V03.md](PROGRESS_V03.md).

### The `--agent-cmd` template

The template is split into arguments first; each placeholder is then filled in inside its own argument. A path with spaces, quotes or braces therefore always stays one argument, with or without quotes around the placeholder.

- Placeholders: `{spec_file}`, `{lock_file}`, `{impl_file}`, `{feedback_json}`, `{feedback_md}`, `{iteration}`. Write literal braces as `{{` and `}}`. Anything else is `AGENT_CMD_INVALID`.
- Quotes group words on every platform. A backslash escapes the next character on Linux/macOS and is an ordinary path character on Windows.
- No shell is involved. If you start one yourself, pass paths as its arguments (`sh -c 'my-agent "$1"' _ {impl_file}`) and never inside the script text, which the shell would parse again.
- On Windows, a path containing any of `& | < > ^ % ! "` is refused when the command is a `.cmd`/`.bat` file, because `cmd.exe` would interpret it.
- The agent reads no standard input. It can report a contract it cannot satisfy by explaining it on standard error and exiting with a non-zero code.

## Included Verified Examples

| Example | Highlights |
|---|---|
| `examples/bank_transfer` | `i64` arithmetic, `struct`, `spec fn`, `old(...)`, conservation of funds, overflow & non-negativity proof |
| `examples/binary_search` | `Array<i64>`, `forall`, `invariant`, `decreases`, bounds safety, termination, soundness + completeness |
| `examples/rbac_state_machine` | Multi-function modular verification, `u32` + `bool` state transitions, struct field mutation, lockout & non-escalation |
| `examples/ring_buffer` | Nested struct array mutation (`rb.buf[rb.tail] = val`), wrap-around modulo invariants, `forall` + `exists`, modular call inside loop |
| `examples/order_settlement` | Order lifecycle (created → paid → shipped → settled / refunded), escrow and partial refunds, basis-point commission split that conserves every cent, first-match queue scan over `Array<Order>` |
| `examples/protocol_frame` | Binary frame parser with `enum FrameKind`, exhaustive `match`, `Array<u32>`, `struct FrameHeader`, and verified checksum loop (`#![no_std]` + `alloc` & zero-copy `&[u32]` slice compatible) |
| `examples/verified_ledger` | Multi-account ledger using `Map<u64, i64>` (`has_key`, `get_or`, `m[k] = v`), conservation of funds, overflow safety, and quantified frame preservation |
| `examples/recursive_math` | Direct (`triangular`) and mutual (`is_even_nat`/`is_odd_nat`) recursion with `fn ... decreases { ... }`, pure `#![no_std]` & `--target wasm` C-ABI compatible |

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
  registry.py    # Names of the built-in plugins (the only plugin code a plain run loads)
  plugins.py     # Plugin bus: isolation, time limits, external subprocess plugins
  contract_checks.py  # frame-check, ambiguity-check, golden-cases
  cases.py       # Golden case file loader and fingerprint
  boundary.py    # boundary-guard: runtime requires checks for Python & Rust
  receipt.py     # receipt: JSON and Markdown verification record
  pretty.py      # Prints contract clauses back as Zeta source
  interp.py      # Reference interpreter: a second, independent reading of the language
  mutate.py      # Contracts that are almost right
  scenes.py      # Situations that tell two contracts apart; questions and answers
  influence.py   # Which inputs can change what comes out
  edges.py       # Situations that only just pass, and how far each input can move from there
  scales.py      # Tables with small, medium and large numbers
  instances.py   # Replaces "for all" by a few obvious values, for proofs that Z3 finds only by luck
  review.py      # Review records, the verdict, who said what
  review_page.*  # The page people answer (one HTML file, no network)
  review_cli.py  # `zeta review`, `receipt`, `smt2`, `key`, `suggest`
  contract_diff.py  # zeta review diff
  repair.py      # zeta review repair
  keys.py, chain.py  # Ed25519 signatures, signers file, zeta receipt verify
  smt2.py, smt_worker.py, cross_check.py, wp.py  # SMT-LIB2, cvc5 Alethe proof check, independent Backward WP VC generator
  sampling.py, generated_runner.py, translation_check.py  # Generated code against the interpreter
  proved_rust.py # Zero-copy &[T] slice borrowing & proof-elided Rust (--nostd compatible)
  suggest.py     # Loop invariants and measures
  agent.py       # Model-agnostic repair orchestrator, --auto-suggest & loop circuit breaker
  cli.py         # `zeta` CLI entry point
docs/            # zeta-lang.md: language cheat sheet, executed by the tests
examples/        # 8 verified specs, lockfiles, and implementations; golden cases for order_settlement
benchmarks/      # Reproducible experiments: wrong contracts, attacks, random programs, broken tools, missing defences, speed
  unseen/, fresh/, sealed/, changing/  # Contracts from other fields. PROGRESS_V03.md has the first result with each, before anything was improved with it
prompts/         # Role prompts: spec interviewer, implementer, security auditor
tests/           # 1307 pytest tests (functional, bug-injection, rustc execution, red-team, plugins, v0.4)
```

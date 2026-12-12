**ID**: `034-repl-compat` · **Created**: 2026-12-12 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 001, spec 032, spec 033

# REPL compatibility

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Most AI provers drive Lean through the community REPL (leanprover-community/repl), a Lean program that reads JSON commands on stdin and writes JSON responses: commands run on an environment id, `sorry`s come back with their goals, tactics run on proof-state ids, and environments and proof states can be pickled to files. Harnesses keep pools of REPL processes (the Kimina Lean Server, DeepSeek-Prover's and Goedel-Prover's checkers), each holding its own imported Mathlib and checking one proof at a time. `slean repl` speaks the same protocol, implemented in Rust in slean, and is 100% API compatible with it: a harness switches by changing the binary it starts, with no change to its client. Beneath the protocol it can use what slean already has: imported environments shared by reference (spec 033), proof-state snapshots (spec 032) and process isolation (spec 033 FR6). Work on it starts after the all-Rust finish line (spec 002 DEC-9).

## Terms

- **Reference REPL**: leanprover-community/repl at the commit that builds on Lean v4.36.0, built with stock Lean v4.36.0 against the same Mathlib.

## Requirements

- **FR1 — Same protocol.** `slean repl` MUST accept every input the reference REPL accepts: commands (`cmd`, with or without `env`), file mode (`path`), tactic mode (`tactic` with `proofState`), environment and proof-state pickling and unpickling, and every option field. For every input it MUST write what the reference REPL writes, byte for byte: field names and order, message text and positions, `sorry`s and their goals, tactic results, ids, and the responses to malformed or invalid input.
- **FR2 — Same ids and states.** Environment and proof-state ids MUST be assigned as the reference REPL assigns them, and a command or tactic run on an id MUST see the state the reference REPL gives it on the same input sequence.
- **FR3 — Interchangeable pickles.** A file pickled by the reference REPL MUST unpickle in `slean repl` to the same state, and a file pickled by `slean repl` MUST unpickle in the reference REPL.
- **FR4 — Extensions only by opt-in.** Anything beyond the reference API (sessions sharing one imported environment, wall-clock timeouts, kernel replay, axiom reports, hidden-`sorry` detection) MUST be off by default and enabled only through flags or fields the reference REPL does not define, so that every reference input keeps its reference output.
- **FR5 — Differential testing.** Compatibility MUST be checked by running the same inputs through the reference REPL and `slean repl` and comparing their outputs byte for byte: the reference REPL's own test suite, recorded sessions from real harnesses, and generated inputs (malformed JSON, unknown fields, invalid or stale ids, empty and very large inputs). Any difference fails.
- **FR6 — Faster through the same API.** On the same protocol and inputs, `slean repl` SHOULD check each proof faster and with less memory than the reference REPL on stock Lean, as measured in lean-bench.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO | integration |
| FR2 | TODO | integration |
| FR3 | TODO | integration |
| FR4 | TODO | integration |
| FR5 | TODO | integration, corpus |
| FR6 | TODO | integration |

## Decision log

### DEC-1 — A Rust REPL in slean, 100% API compatible with the community REPL

vjeux, Dec 12, agreed to a REPL-compatible mode in slean for right after the all-Rust finish line ("Yes, this seems like something we should have") and asked: "Can you make sure we are 100% api compatible." Why: the REPL's own logic is a thin layer over the elaborator, which in slean is already Rust, so the gain is in what runs beneath the protocol (one shared imported environment instead of one Mathlib per process, proof-state snapshots, isolation), and harnesses adopt it only if it needs no client change. Rejected: a new protocol, which every harness would have to adopt; rewriting the thin layer for speed alone, which gains little. Dec 12, 2026.

**ID**: `023-elaborator` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: frontend · **Builds on**: spec 001, spec 002, spec 003

# The elaborator and command driver in Rust

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's elaborator (`src/Lean/Elab`, minus tactics and deriving), its info trees and snapshots, and the command driver (`src/Lean/Language`, the frontend) move to Rust in the `slean-elab` crate, line for line from the Lean source over lean-types, with every outcome a user sees unchanged: messages, info trees and the snapshot reporting order, declarations, `.olean` files.

## Terms

- **Command driver**: `Lean.Language.Lean.process` and its parts (header processing, command parsing, `doElab`), and `Lean.Elab.Frontend`.
- **Command frame**: the B2 incremental-build recording around one command's elaboration (lean-patches/0070 today).

## Requirements

- **FR1 — Same outcomes.** With the elaborator's ports switched on, Lean's tests and lean-bench MUST give the reference's outcomes (messages, verdicts, declarations, `.olean` bytes), in plain mode and in check mode (spec 004 FR2).
- **FR2 — Same info trees.** Info trees MUST equal the reference's (`#info_trees`, the server's hovers and go-to-definition), and the snapshot tree MUST report messages in the reference's order.
- **FR3 — Lean's algorithms, safe Rust.** *(review)* Each Lean file of the area MUST become one Rust file of the same name with one function per definition, in tier-3 Rust (spec 003 FR1) over lean-types and the monad handles; generic monad code becomes Rust generic over a trait per Lean monad class, implemented by the handles.
- **FR4 — Command frames in Rust.** *(review)* When the command driver is ported, the B2 command frames MUST move from lean-patches/0070 into its Rust, with the same recording.
- **FR5 — Heartbeats.** Heartbeats follow spec 001 FR5 (parity deferred): a Rust loop that allocates no Lean objects MUST charge per step; no allocation mirroring.
- **FR6 — Stack depth.** With the elaborator's ports switched on, an input the reference elaborates without a deep-recursion error, at Lean's default stack or at the `--tstack` its test gives, MUST elaborate without one; `--tstack`'s default stays Lean's (spec 001). The Rust frames that sit under each nested elaboration (the exported entry points, their check-mode wrapper, the ported dispatch) MUST keep cold paths out of line, so that a nesting level costs no more stack than the compiled code's.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests --landing-gate`; `oracle lean-bench`; `ordinals`; `oxford_lists`; `plurals` | integration, unit |
| FR2 | `oracle lean-tests --landing-gate` (tests using `#info_trees`); `review: snapshot order` | integration, review |
| FR3 | `cargo xtask unsafe-report --check` (slean-elab is on its forbid list); `review: slean-elab file and function mapping` | CI, review |
| FR4 | `review: lean-patches/0070 removed when Language.Lean is ported` | review |
| FR5 | `oracle heartbeats` (report-only until the heartbeat phase) | integration |
| FR6 | `oracle lean-tests --landing-gate` (`tests/elab_bench/simp_congr.lean`, run at `--tstack=16384`); `oracle slean-tests` (`tests/lean/elab/deep_term_recursion.lean`, a term nested 48,000 deep at the default stack) | integration |

## Decision log

### DEC-1 — Pilot: Lean.Elab.InfoTree.Main

Monad-generic Lean code becomes one Rust trait per Lean monad class (`InfoTreeM` for `MonadInfoTree`), implemented by the monad handles; combinators take the `&mut` handle and closures over it, `MonadFinally` is the action then the finalizer on its outcome, and monadic exports are checked with their state cells. InfoTree.Main is the pilot. Dec 8, 2026.

## Open questions

- **OQ1 — Order of porting.** Profile share first (spec 002): elaboration of applications and terms before commands; the command driver last, with the B2 frames.

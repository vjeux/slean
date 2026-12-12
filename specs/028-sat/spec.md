**ID**: `028-sat` · **Created**: 2026-12-11 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-sat · **Builds on**: spec 001, spec 002, spec 003

# `bv_decide`'s SAT pipeline

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`bv_decide` bit-blasts a goal to CNF, asks CaDiCaL for an LRAT proof of unsatisfiability, loads and trims the proof, and proves the goal by native evaluation of `Std.Tactic.BVDecide.Reflect.verifyBVExpr`, whose `LRAT.check` replays the proof. On Lean's `bv_decide` benchmarks the solver takes about half the time and loading and checking the proof most of the rest. The perf-sat track (spec 002 DEC-9) makes the Lean-side work fast without changing any outcome: the same goals succeed and fail with the same messages, and the same `.olean` files come out (spec 001 FR1–FR4). A faster solver that changes proofs is an opt-in mode (spec 001 FR8).

The checker lives in `slean-sat`, plain Rust with no Lean objects and no `unsafe` (spec 003 tier 3), so it is tested directly.

## Terms

- **Flat checker**: `slean_sat::lrat::check`, an LRAT checker over one `u32` buffer holding the formula and the proof, with one byte per atom for the assignment and an undo trail.

## Requirements

- **FR1 — Lean's verdicts.** The flat checker MUST return the verdict of Lean v4.36.0's `Std.Tactic.BVDecide.LRAT.check proof cnf` on every input it accepts, malformed proofs included (ids in steps ignored, id `0` naming clause `1`, deletions of missing ids ignored, literals read in order during unit propagation, RAT exhaustiveness by raw ids, steps after the first empty clause unread, no empty clause meaning invalid). An input with a number it cannot hold (an atom beyond 2^31 - 2, an input literal beyond 64 bits, 2^32 clauses or words) MUST be refused (`Unsupported`), and the caller then uses Lean's checker.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lrat_random_cases_match_the_model`; `lrat_random_cases_match_lean`; `lrat_unit_propagation_reads_literals_in_order`; `lrat_id_zero_names_clause_one`; `lrat_rat_groups`; `lrat_numbers_beyond_the_buffer` | unit, integration |

## Decision log

### DEC-1 — A model, then Lean itself, as the checker's oracle

The flat checker is compared with a reference model written line by line from Lean's source (`slean_sat::lrat::model`) on 30,000 random inputs in every `cargo test`, and with Lean's own compiled `LRAT.check` (a `lean --run` driver, `tests/LratDiff.lean`) on 200,000 random inputs on demand: valid refutations, near misses and malformed proofs. Lean's checker is the authority; the model makes the comparison cheap enough to run always. Dec 11, 2026.

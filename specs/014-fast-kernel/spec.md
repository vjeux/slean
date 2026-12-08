**ID**: `014-fast-kernel` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: kernel perf · **Builds on**: spec 001, spec 004, spec 005

# The fast kernel

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`slean check` type-checks lean4export exports and .olean closures with the evaluation-based kernel (`slean-kernel/src/nbe`, the default; `--kernel ref` selects the substitution port of Lean's kernel). It exists to be fast: the target is to beat every checker of the Lean kernel arena, in instructions and wall time, on the arena's Mathlib export and the lean-bench exports. Speed never buys a different verdict. Every speedup is measured, and none may change what is accepted or rejected.

## Terms

- **Verdict**: accept, reject (the kernel found an error), or decline (slean could not decide within a resource limit; never presented as accept or reject).
- **Arena**: leanprover/lean-kernel-arena's test corpus, run by `cargo xtask oracle arena`, with the outcome each test expects.
- **Export reader**: `slean-export`, which builds the term store a check runs on.

## Requirements

- **FR1 — Arena verdicts.** On every arena test, `slean check` MUST give the expected outcome or time out. It MUST NOT accept a test that expects rejection, or reject one that expects acceptance. Today 271 of 272 tests pass; the one timeout is `corner-cases/eta-struct-major-and-no-whnf` (OQ1).
- **FR2 — lean-bench accepted.** `slean check` MUST accept every lean-bench export (the oracle's `lean-bench` corpus, kernel mode).
- **FR3 — Mathlib accepted.** `slean check` MUST accept the whole Mathlib export and every Mathlib declaration from its .olean files (all 789,559 of the closure today).
- **FR4 — Parallel checking.** The verdict of `slean check -j N` MUST NOT depend on `N`. Workers share only immutable data: the frozen store, the environment and the support table.
- **FR5 — The reader's store does not depend on threads.** The export reader MUST build the same store (`slean check --digest`) at any thread count, and with or without a contiguous expression block.
- **FR6 — Declines are not verdicts.** When the evaluation-based kernel reaches a resource limit, it MUST decline. A decline MUST NOT be reported as acceptance or rejection.
- **FR7 — Speedups are measured.** *(review)* A performance change to the kernel or the export reader MUST cite same-machine before/after numbers from `cargo xtask kbench` (instructions and wall) in its commit message, together with FR1–FR3 runs. A change that makes one export slower MUST name it.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle arena` | corpus |
| FR2 | `oracle lean-bench` | integration |
| FR3 | `oracle mathlib` | corpus |
| FR4 | `nbe_verdict_does_not_depend_on_threads` | integration |
| FR5 | `chunk_boundaries_do_not_matter`; `reads_a_small_export`; `bulk_matches_interning_with_and_without_a_block` | unit |
| FR6 | `oracle arena`; `oracle mathlib` (both report declines in their own column, never as a pass or a failure) | corpus |
| FR7 | `xtask kbench`; `review: performance commits carry kbench before/after numbers and name any export that got slower` | review |

## Decision log

### DEC-1 — Evaluation-based kernel by default

The default kernel evaluates terms to hash-consed values (normalization by evaluation, after nano-lean's design) instead of substituting into terms as Lean's kernel does. On the arena Mathlib export it went from 1493 G instructions / 112.9 s (Dec 8 morning) to 843 G / 61 s (e15bce8), with FR1–FR3 holding at every step. The substitution port stays available as `--kernel ref`, and the evaluation-based kernel uses it for inductive types and quotients. Dec 8, 2026.

### DEC-2 — No structural comparison in `quick`

Lean's `quick_is_def_eq` compares terms structurally (with its equivalence manager). The evaluation-based kernel used to emulate it with a bounded structural comparison of values, including closures of different terms. Most of that work went into comparisons that failed (364 M of 496 M steps on mathlib-kernel-grh). Instead, lazy delta remembers the forms it unfolded through and meets the other side on a shared head (nano-lean's `met_past`). The arena's perf tests that needed the structural comparison (`loop-unfolded-once`, `ite-taken-branch`) stay fast. Measured in 410df9b: arena Mathlib export -3.3% instructions (843.1 G -> 815.6 G), with core-bv-decide +3.8% and core-wf-recursion +4.5%. Keeping the comparison for applications whose head does not unfold recovers those two exports but gives back most of the Mathlib gain (835.6 G). Dec 8, 2026.

## Open questions

- **OQ1 — `eta-struct-major-and-no-whnf`.** The one arena timeout: a structure-eta comparison whose major premise the kernel does not put in weak head normal form first. Decide whether to fix it or to keep it as a documented timeout.

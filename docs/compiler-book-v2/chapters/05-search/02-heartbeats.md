# Heartbeat charges in Rust code

*Chapter 5, deep dive 2. Status: on; exact parity with stock Lean's counts is not a goal of this change.*

A heartbeat is an allocation ([Chapter 1](../01-objects/index.md#heartbeat-accounting)), so a search's budget is counted in the Lean objects it allocates. Code that does the same work with fewer Lean objects is charged less, and a search that stock Lean abandons at its limit can run far past that point.

This article follows one such search, shows where Lean's own code is charged per step, and describes the charges slean adds to Rust code that does the same work without allocating.

## A doomed search that did not stop

A theorem file in a public Lean project elaborates the term `#0 == #2` at a type `BoolTerm`. That starts a type class search for a coercion, `CoeT Bool (#0 == #2) (BoolTerm ?m ?m)`, that can never succeed: each step wraps the target in one more layer of a `MinMax` instance, and each step's assignment checks walk a term one level deeper than the step before.

In stock Lean the per-step heartbeats grow with the term, and `synthInstance.maxHeartbeats` (20,000) stops the search after 2,405 goals. In slean's earlier Rust code the per-step charge stayed flat, so the same limit allowed 16,575 goals, each costlier than the last:

| Measure | Stock Lean v4.36.0 | slean, flat charges | slean, per-node charges |
|---|---|---|---|
| goals before the cutoff at `maxHeartbeats` 2,000 | 643 | 1,792 | 838 |
| goals at 8,000 | 1,440 | 6,727 | 1,777 |
| goals at 20,000 (the default) | 2,405 | 16,575 | 2,884 |
| type class inference for the failing coercion | 2.4 s | 226 s | 2.8 s |
| the whole file | 15.2 s | 14 min 19 s | 19.9 s |

*Same machine; messages identical to stock Lean's in both slean builds.*

**Figure 5.3 — Goals explored before the heartbeat cutoff**

Drag the limit and compare how far each implementation's search gets.

<!-- figure-spec
kind: interactive (control: one slider "synthInstance.maxHeartbeats": 2,000 / 8,000 / 20,000)
shows: three bars, stock Lean, slean with flat charges and slean with per-node charges, each the number of goals explored before the cutoff, on a shared axis; the flat-charge bar drawn in rust.
data: the three rows of goals from the table above.
check: at 20,000, the flat-charge bar is about 6.9 times stock's (16,575 / 2,405) and the per-node bar about 1.2 times (2,884 / 2,405).
-->

## Where Lean is charged per node

Lean's assignment checks run over sets and maps that are themselves Lean objects. `CheckAssignmentQuick` and `typeOccursCheck` record visited terms in a `PtrSet Expr`, `occursCheck` uses an `ExprSet`, `CheckAssignment` caches in an `ExprStructMap`, and the normalization of table keys runs in a state monad. Every node they record costs at least a list cell in a hash bucket and a result pair, so their heartbeat cost grows with the size of the term.

slean's versions of these walks keep their sets in Rust memory and allocate no Lean object per node. Their results were the same, but an assignment's checks were charged a constant, whatever the size of the term.

## Charging per node

slean now charges heartbeats per recorded node: 2 for each node an assignment check records, and 1 for each node with metavariables that key normalization visits. The charges are chosen to stay below Lean's own counts:

| Work, on a term n levels deep | Stock Lean | slean |
|---|---|---|
| one assignment | about 5n | 4n |
| the full assignment check | about 11n | 7n |
| a type class problem over the term | about 54n | 26n |

> **Core invariant:** on the walks this change touches, slean's charge stays below stock Lean's count for the same work, so these paths cannot make a search reach its limit sooner than in stock Lean. That is a bound on these paths, compared with a stable stock count, not a proof that every command's outcome matches.

The cost of that choice is the opposite failure: slean can still finish a search that stock Lean abandons, so a file can succeed in slean and time out in stock Lean. The charges make that window narrow, as the table above shows, without risking spurious failures.

## Rules for charging work

- **Charge per step where Lean allocates per step.** Work moved from Lean objects to Rust memory still has to be counted.
- **Stay below Lean's count.** Undercharging lets searches run longer; overcharging breaks proofs.
- **Measure the cutoff, not just the result.** The number of goals explored at each limit shows whether a search stops where stock Lean's does.

## Sources

- Lean 4 v4.36.0: [src/Lean/Meta/ExprDefEq.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/ExprDefEq.lean) (`CheckAssignmentQuick`, `CheckAssignment`, `typeOccursCheck`), [src/Lean/Util/OccursCheck.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/OccursCheck.lean) (`occursCheck`) and [src/Lean/Meta/SynthInstance.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean) (`MkTableKey`).
- slean: [crates/slean-meta/src/expr_def_eq.rs](https://github.com/vjeux/slean/blob/main/crates/slean-meta/src/expr_def_eq.rs) (the assignment checks).
- Measurements, as reported in commit [871b0d934](https://github.com/vjeux/slean/commit/871b0d934); the file is `Provenance.HavingQueryCounterexamples`, from a public Lean project.

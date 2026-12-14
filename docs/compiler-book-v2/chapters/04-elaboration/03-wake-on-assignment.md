# Skipping repeated type class problems

*Chapter 4, deep dive 3. Status: measured and not adopted.*

Some optimizations do not survive an exact measurement. This one looked large: a file whose profile, on an older Lean version, showed 292,000 identical type class queries taking 40 of its 73 seconds. The proposed remedy was to stop retrying postponed type class problems that nothing could have changed.

On Lean v4.36.0 the opportunity is small, and the skips that remain are not exact: each skipped retry would have changed the environment or the name generator. This article records the design, the measurement and why it was rejected, because the reasons apply to any "skip redundant work" idea in an elaborator.

## Postponed instance problems

An instance argument whose type contains metavariables is not necessarily stuck: a class's output parameters need not be known in advance. But a problem such as `Add ?α`, whose input `?α` is still unassigned, can have no useful answer until `?α` is known, and the elaborator postpones it as a synthetic metavariable ([the backbone](index.md#postponement)).

Each round of `synthesizeSyntheticMVars` retries the pending problems. A retry whose type has not changed fails again, and a file with many pending problems and many rounds pays for those failures repeatedly.

## Waking problems on assignment

The proposed rule skips a retry when nothing it depends on can have changed. A pending problem would be retried only if, since its last attempt, one of these has changed:

- its type, after instantiating the metavariables assigned so far;
- the assignment of any metavariable in that type's closure;
- the environment, the options, the configuration, the local instances, the metavariable depth or the postponement flags.

Under this rule, a skipped retry is one whose inputs are all identical to those of an attempt that failed. Every input matters: an unchanged type alone guarantees neither that the retry fails again nor that it has no observable effect.

**Figure 4.3 — Pending instance problems in one elaboration**

The share of instance resolutions the rule could skip, in the measured file.

<!-- figure-spec
kind: static
shows: four nested bars, each a subset of the one above it, aligned on the left: all instance resolutions (about 1,500; the measured range is 1,000 to 2,000), the stuck ones (about 730), the retries with the same type as before (96), and the retries the rule could skip (9); each bar labeled with its count, the last drawn as a sliver.
data: ~1–2k synthesizeInstMVarCore calls ⊃ ~730 stuck ⊃ 96 same-type retries ⊃ 9 skippable (stock profile of the file on Lean v4.36.0); the first bar uses 1,500 as a midpoint and says so. The counts are nested subsets, not slices that sum.
check: 9 of 96 same-type retries is under 10%, and under 1% of all calls.
-->

## What the measurement found

On Lean v4.36.0, the file made between 1,000 and 2,000 instance resolutions. About 730 got stuck and were postponed, 96 retries saw the same type as before, and only 9 retries met every condition of the rule. Skipping them gave no measurable gain.

The file is a theorem file from a number-theory project built on Mathlib, measured with stock Lean's profiler; in the benchmark version measured here, a `solve_by_elim` call of the original is replaced by an explicit term.

## A skipped retry is not a no-op

The 9 skippable retries were then compared with the attempts that a skip would have replayed. None of them was free of effects:

1. all 9 changed the environment, by adding entries to the extension that records which modules a declaration used;
2. 8 of the 9 drew a different number of fresh names from the name generator than the attempt a skip would reuse;
3. as a result, skipping them changed the `.olean`: two of the recorded module-use entries came out in a different order.

> **Core invariant:** a retry can be skipped exactly only if its effects are replayed too: the environment entries it adds, the caches it fills and the names it draws.

## Where the type class time goes

The file's type class time goes elsewhere: to failing top-level queries on concrete types, repeated many times. `DivisionSemiring (ZMod N)` was asked 180 times, `Group ℚ` 148 times and `AddGroup ℕ` 60 times.

A negative cache for such ground queries was measured next. With the profiler's threshold at 5 ms, 105 queries took 5 ms or more, 0.87 s of the 30.9 s of type class inference in that run. The most repeated failing queries total well under one second even at 1 ms each, under 3% of the time. Lean v4.36.0's own cache already keys its entries by the normalized local instances, and a cached failure would also have to replay the dependencies that the query recorded, as that cache does.

Neither change is worth its risk on this file. The criterion for revisiting either is a profile in which repeated failing queries take more than 5% of the time.

## Rules for skipping work in an elaborator

- **Measure on the exact version.** An opportunity found in one version's profile can be gone in the next.
- **Count effects before counting time.** Environment entries, cache fills and fresh names are output; a skip that drops them changes the `.olean`.
- **Require a threshold.** A rare case that is exact only with full replay is not worth the replay machinery.

## Sources

- Lean 4 v4.36.0: [src/Lean/Elab/SyntheticMVars.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/SyntheticMVars.lean) (retrying pending problems) and [src/Lean/Meta/SynthInstance.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean) (instance resolution and its cache).
- slean: the two measured opportunities, with their numbers, in [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md), recorded in commits [cbb81d6f2](https://github.com/vjeux/slean/commit/cbb81d6f2) (waking on assignment) and [6990819ed](https://github.com/vjeux/slean/commit/6990819ed) (the negative cache).

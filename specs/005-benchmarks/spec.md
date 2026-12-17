**ID**: `005-benchmarks` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001, spec 004

# Benchmark methodology

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Published numbers comparing slean with Lean must be reproducible and must not flatter slean. These rules come from the Dec 8 lean-bench runs, where disk reads inflated a Lean time, import snapshots silently missed, and a total added by hand was wrong.

## Requirements

- **FR1 — Interleaved, best of N.** Configurations MUST be run interleaved per program, at least 3 times each, and the best run is reported.
- **FR2 — Warm once, record faults.** Each toolchain's libraries MUST be read into memory once before timing starts. Major page faults MUST be recorded per run, and a run with major faults MUST NOT be reported as a program's time.
- **FR3 — Proven engagement.** A configuration that relies on a fast path (native code, import snapshots, the JIT) MUST show from its logs that the path engaged in every timed run. A program where it didn't MUST be reported as such, not counted.
- **FR4 — Outputs checked.** Every benchmarked configuration of slean MUST pass the oracle's item-by-item comparison on the same programs, with the same binary and environment.
- **FR5 — Totals from data.** Totals and ratios MUST be computed from the result files, never by hand.
- **FR6 — Exclusions named.** *(review)* A program left out MUST be named, with the reason, wherever the results appear.
- **FR7 — Results committed.** Results MUST be committed under `perf/` with the raw data (runner output, counts, logs), the binary's commit and the machine's description, without hostnames or home paths.
- **FR8 — Experimental modes labelled.** *(review)* A configuration whose fast modes haven't passed spec 001 FR8 MUST be labelled experimental.
- **FR9 — Alternating order.** A comparison of cycles or wall time between configurations MUST alternate their order from one round to the next (A, B, then B, A), and report the pairs of both orders: on a busy machine the later of two back-to-back runs tends to be the faster (an A/A comparison of one binary under two names, Dec 12, gave the second of each pair 1.3% fewer cycles in 4 of 5 pairs). Instruction counts are not affected.
- **FR10 — Module A/B.** `cargo xtask module-ab` MUST compare configurations (a compiler, its extra flags and environment variables) on a project's modules, each compiled on its own as Lake compiles it (`-R ./.`, the project's options, `-o`/`-i`, its built imports on `LEAN_PATH`): every configuration compiles every module; each compared pair MUST agree on every module's exit code, messages and output files byte for byte (exit codes and messages only for another toolchain, whose files may differ in form), the first difference named; the timed rounds follow FR1, FR2 and FR9 (best of N without major page faults, the order reversed every other round). Import images are off unless a configuration turns them on: the oracle's process runner kills each job's process group once it exits, the background image saver included, so a new toolchain never got images while an older one used images saved outside it (Trigonometric.Basic read +6.8% instructions, +24% wall, for that alone). A flag or setting that changes outputs is reported as such, whatever its speed: `SLEAN_TUNE=whnf-memo-limited=1` (a switch since deleted) changed `.olean.private` in 4 of 143 Mathlib modules (Dec 15), and an A/A control (one configuration under two names) bounds the noise of its timings.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask perf`; `rounds_interleave_the_sides_and_keep_the_best` | unit |
| FR2 | `runs_with_major_faults_are_not_selected`; `summary_totals_equal_the_sum_of_the_selected_runs` | unit |
| FR3 | `a_missing_engagement_log_marks_the_program_as_not_counting`; `xtask bench-summary` | unit |
| FR4 | `oracle lean-bench` | integration |
| FR5 | `summary_totals_equal_the_sum_of_the_selected_runs`; `xtask bench-summary` | unit |
| FR6 | `review: published tables and images name excluded programs` | review |
| FR7 | `perf_results_carry_raw_data_and_no_hostnames` | unit |
| FR8 | `review: published results label experimental configurations` | review |
| FR9 | `rounds_interleave_the_sides_and_keep_the_best`; `kbench_alternates_the_order_of_the_checkers` | unit |
| FR10 | `module_ab_parses_configurations`; `module_ab_rounds_alternate_the_order`; `module_ab_shows_the_first_difference` (xtask's module_ab.rs) | unit |

## Decision log

### DEC-1 — Best of N, faults excluded

Lean's first Mathlib startup run read 16,365 pages from disk and took 57 s against 3.6 s warm. Best-of-N on a warmed, quiet machine with faults recorded measures the software, not the disk. Dec 8, 2026.

### DEC-2 — What counts as a run with major faults

A run with more than 100 major faults (`MAJOR_FAULTS_LIMIT`, about 400 KiB read from disk) is never selected. A few faults on freshly written build outputs cost microseconds and occur in most runs of lake-parallel, while the warm-up runs this rule exists for had thousands. `cargo xtask bench-summary` computes each results directory's summary from its runner files, logs and manifest. Dec 8, 2026.

### DEC-3 — The Riemann programs are excluded

vjeux, Dec 8: "the goal is to get a benchmark going, not to do major upgrading work of the proof", then "just drop the riemmann from the benchmark if it's not working, the community will do the port eventually". lean-bench's two Riemann programs (kernel-grh, linter-grh) don't build on Lean v4.36.0. They are excluded from comparisons with slean, and named as excluded (FR6). Dec 8, 2026.

### DEC-4 — The published comparison

vjeux, Dec 8: "I want a horizontal bar for each with % overlaid. Only compare lean vs slean fast (and just call it slean)." Published images compare the reference with slean's fast configuration, labelled "slean", with one horizontal bar per program and the percentage change shown on it. Dec 8, 2026.

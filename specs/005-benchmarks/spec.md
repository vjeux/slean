**ID**: `005-benchmarks` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001, spec 004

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
- **FR6 — Exclusions named.** A program left out MUST be named, with the reason, wherever the results appear.
- **FR7 — Results committed.** Results MUST be committed under `perf/` with the raw data (runner output, counts, logs), the binary's commit and the machine's description, without hostnames or home paths.
- **FR8 — Experimental modes labelled.** A configuration whose fast modes haven't passed spec 001 FR8 MUST be labelled experimental.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask perf`; TODO: a test of the interleaving and best-of selection | unit |
| FR2 | TODO: a test that runs with major faults are not selected | unit |
| FR3 | TODO: a test that a missing engagement log marks the program as not counting | unit |
| FR4 | `oracle lean-bench` | integration |
| FR5 | TODO: a test that summary totals equal the sum of the selected runs | unit |
| FR6 | `review: published tables and images name excluded programs` | review |
| FR7 | `review: perf/ results carry raw data and no hostnames` | review |
| FR8 | `review: published results label experimental configurations` | review |

## Decision log

### DEC-1 — Best of N, faults excluded

Lean's first Mathlib startup run read 16,365 pages from disk and took 57 s against 3.6 s warm. Best-of-N on a warmed, quiet machine with faults recorded measures the software, not the disk. Dec 8, 2026.

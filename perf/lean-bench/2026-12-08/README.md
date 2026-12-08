# lean-bench on slean, Dec 8 2026

Measured on one quiet machine (AMD EPYC-Genoa, 40 logical CPUs, 98 GiB, CentOS Stream 9) with
lean-bench's own runner (lean-bench at 05164e8, `lean-bench run`): the configurations of a run
alternate program by program, each program's best of 3 runs counts, the toolchains' libraries and
Mathlib copies were read once before the timed runs (`--no-warm`), and every run's major page
faults are recorded (the best runs have at most 19: v4.36.0's typeclass-grh in run A; 14 for its lake-parallel in run B; every other best run 8 or fewer). `summary.json`, written by `cargo xtask bench-summary` from `manifest.json` and the raw files, has every number below plus
each run's times, faults and outcome; `raw/` has the runner's JSON files, the perf counts and the
fast configuration's JIT, AOT and image logs.

**Excluded:** mathlib/kernel-grh and mathlib/linter-grh, because the Riemann programs do not build
on Lean 4.36.

**Configurations**
- **v4.36.0**: Lean v4.36.0, the reference.
- **v4.37.0-rc2**: the latest Lean; core programs only (there is no Mathlib for it).
- **slean default**: slean at a92eef2 (slean-rt runtime, NbE kernel), import images off
  (`SLEAN_IMAGES=0`), no AOT library, no JIT; its AOT, JIT and image logs stayed empty.
- **slean fast (experimental: the JIT and AOT libraries have not passed outcome parity yet)**:
  `SLEAN_JIT=1`, `SLEAN_AOT=1` with a `slean build --aot` library in its own Mathlib copy, and
  import images saved in an untimed warm-up round. Core programs at a92eef2 (run B); Mathlib
  programs at b39e59c (run B2), after the image key and AOT-image fixes (26cb839, b39e59c).
  Engagement in the timed runs: an image hit on every run of the 12 single-process core programs
  and of the 4 Mathlib programs (lake-parallel: 6 hits, 120 misses, its build runs in a fresh
  copy each time), the AOT library loaded on every Mathlib run, JIT batches in interpreter (54),
  parser-macro (603), deriving (21), wf-recursion (18) and structural (3), no JIT error.

Runs A (v4.36.0, v4.37.0-rc2, slean default), B (v4.36.0, slean fast; core) and B2 (v4.36.0,
slean fast; Mathlib) each have their own v4.36.0 column. Instructions: `perf stat -e
instructions:u` around one run of the program per configuration (every process, user space,
including the runner's untimed steps such as core/compiled's build), slean fast at a92eef2.

**Outcomes:** every program succeeds in every configuration; `cargo xtask oracle lean-bench`
compares slean default's and slean fast's outputs with Lean's item by item: kernel 18/18, elab
20/20, declarations 18/18, .olean files 18/18 pass (v4.37.0-rc2 is checked by its exit status:
a newer Lean's messages can differ).

Wall seconds (best of 3) and billions of instructions:

| program | v4.36.0 (A) | v4.37.0-rc2 | slean default | v4.36.0 (B, B2) | slean fast | instr v4.36.0 | instr rc2 | instr default | instr fast |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| core/simp | 16.55 | 15.88 | 14.37 | 16.10 | 14.09 | 89.73 | 86.74 | 93.67 | 94.69 |
| core/grind | 10.06 | 7.04 | 9.33 | 9.84 | 9.20 | 42.65 | 26.45 | 41.17 | 40.92 |
| core/omega | 16.59 | 14.19 | 12.34 | 17.02 | 12.90 | 97.40 | 74.15 | 83.74 | 83.48 |
| core/decide | 18.10 | 16.57 | 14.49 | 18.12 | 14.17 | 87.24 | 69.08 | 81.57 | 81.30 |
| core/bv-decide | 15.57 | 20.90 | 15.02 | 15.00 | 14.63 | 99.32 | 139.39 | 100.59 | 102.01 |
| core/interpreter | 17.04 | 16.35 | 8.18 | 16.85 | 1.42 | 203.77 | 196.27 | 103.59 | 13.08 |
| core/compiled | 12.78 | 12.59 | 12.57 | 12.51 | 12.55 | 129.05 | 128.89 | 129.24 | 128.98 |
| core/codegen | 16.29 | 15.34 | 15.98 | 16.20 | 15.68 | 96.01 | 89.67 | 99.51 | 99.24 |
| core/wf-recursion | 10.93 | 9.02 | 9.32 | 10.89 | 9.06 | 71.16 | 52.38 | 63.31 | 66.45 |
| core/structural | 14.06 | 10.35 | 11.98 | 13.72 | 11.29 | 101.75 | 69.95 | 98.86 | 97.67 |
| core/deriving | 14.54 | 11.97 | 13.24 | 14.48 | 12.69 | 90.48 | 70.94 | 88.41 | 87.30 |
| core/parser-macro | 19.60 | 15.10 | 19.15 | 19.27 | 17.10 | 104.98 | 76.64 | 112.49 | 104.38 |
| core/structures | 12.17 | 11.31 | 12.13 | 11.94 | 11.93 | 80.43 | 70.73 | 88.81 | 88.54 |
| core/lake-parallel | 8.57 | 7.47 | 8.17 | 8.75 | 9.36 | 1039.32 | 813.50 | 963.21 | 1004.93 |
| mathlib/startup | 3.59 | — | 3.96 | 3.60 | 2.28 | 8.41 | — | 11.38 | 19.53 |
| mathlib/typeclass-grh | 55.16 | — | 50.85 | 56.52 | 48.83 | 368.17 | — | 355.97 | 362.90 |
| mathlib/aesop | 19.56 | — | 17.41 | 20.21 | 13.85 | 121.67 | — | 109.31 | 87.46 |
| mathlib/tactics | 10.62 | — | 9.05 | 11.47 | 6.75 | 55.23 | — | 46.95 | 35.04 |

Totals (the 13 programs of lean-bench's versions chart are the core programs but core/compiled):

| | v4.36.0 (A) | v4.37.0-rc2 | slean default | v4.36.0 (B, B2) | slean fast |
|---|--:|--:|--:|--:|--:|
| versions chart (13), s | 190.07 | 171.49 (0.902) | 163.70 (0.861) | 188.21 | 153.52 (0.816) |
| Mathlib (4), s | 88.93 | — | 81.27 (0.914) | 91.80 | 71.71 (0.781) |
| all 18, s | 291.78 | — | 257.55 (0.883) | 292.52 | 237.78 (0.813) |
| versions chart (13), G instructions | 2204.25 | 1835.90 (0.833) | 2018.94 (0.916) | | 1963.99 (0.891) |
| all 18, G instructions | 2886.79 | — | 2671.79 (0.926) | | 2597.90 (0.900) |

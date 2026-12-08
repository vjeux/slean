# Performance

slean against the reference Lean v4.36.0 on the oracle's items, measured with `cargo xtask perf`: retired user-space instructions (`perf stat -e instructions:u`, summed over all threads) and wall time, one process at a time, the two sides alternating round after round, best of N rounds, with the reference toolchain's `lib/lean` read into the page cache before every measured process. A side is measured on an item only if the oracle accepts its result there (slean passes the item, the reference meets the item's own expectation); a dash means it was not measured, for the reason in the notes. Ratios are slean / Lean: below 1 is faster.

## lean-core: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T10:44:44Z, slean commit `9f7fa1bb6ebb`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lean-core | 788.37 G | 252.51 G | 0.320 | 132.80 s | 16.04 s | 0.121 | 1174 MB | 1508 MB |
| lean-core/LeanChecker | 60.42 G | 19.69 G | 0.326 | 9.26 s | 1.10 s | 0.119 | 188 MB | 293 MB |
| lean-core/Leanc | 35.00 G | 11.22 G | 0.321 | 5.25 s | 0.66 s | 0.125 | 160 MB | 174 MB |
| lean-core/LeanExport | 62.46 G | 20.30 G | 0.325 | 9.58 s | 0.99 s | 0.103 | 190 MB | 317 MB |
| lean-core/LeanIR | 68.13 G | 22.39 G | 0.329 | 10.73 s | 1.16 s | 0.108 | 199 MB | 337 MB |
| olean/Init/j1 | 314.70 G | 100.41 G | 0.319 | 52.49 s | 22.20 s | 0.423 | 571 MB | 963 MB |
| olean/Lean | 619.43 G | 257.04 G | 0.415 | 109.54 s | 3.82 s | 0.035 | 1627 MB | 6106 MB |

Geometric mean of the ratios over the 7 items both sides were measured on: instructions 0.335, wall time 0.117.

<details><summary>Notes (2)</summary>

- olean/Init/j1: leanchecker's replay skips unsafe and partial constants, which slean checks
- olean/Lean: leanchecker's replay skips unsafe and partial constants, which slean checks

</details>

## arena: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T10:44:44Z, slean commit `9f7fa1bb6ebb`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| perf/app-lam | 29.17 G | 22.19 G | 0.761 | 3.72 s | 12.11 s | 3.257 | 1464 MB | 1551 MB |
| perf/args-before-unfold | 228.0 M | 31.6 M | 0.139 | 0.06 s | 0.02 s | 0.384 | 103 MB | 44 MB |
| perf/beta-ladder | 10.01 G | 6.36 G | 0.635 | 1.20 s | 2.98 s | 2.487 | 536 MB | 453 MB |
| perf/church-numerals | 294.3 M | 116.0 M | 0.394 | 0.07 s | 0.03 s | 0.454 | 115 MB | 44 MB |
| perf/discarded-argument | 1.00 G | 524.3 M | 0.524 | 0.13 s | 0.07 s | 0.508 | 102 MB | 44 MB |
| perf/discarded-argument-match | 862.6 M | 516.7 M | 0.599 | 0.12 s | 0.07 s | 0.576 | 104 MB | 44 MB |
| perf/folded-constant-first | 256.0 M | 48.1 M | 0.188 | 0.07 s | 0.03 s | 0.392 | 105 MB | 44 MB |
| perf/folded-constant-last | 255.9 M | 48.0 M | 0.187 | 0.07 s | 0.03 s | 0.385 | 105 MB | 44 MB |
| perf/fueled-chain | 777.7 M | 302.1 M | 0.388 | 0.13 s | 0.05 s | 0.410 | 112 MB | 44 MB |
| perf/gf3-matrix-product | 10.89 G | 16.92 G | 1.554 | 2.34 s | 3.35 s | 1.432 | 3643 MB | 3186 MB |
| perf/grind-field-kernel-cancel | 154.53 G | 65.62 G | 0.425 | 29.47 s | 10.67 s | 0.362 | 378 MB | 397 MB |
| perf/grind-ring-5 | 12.97 G | 6.04 G | 0.466 | 1.99 s | 0.92 s | 0.464 | 264 MB | 115 MB |
| perf/identical-nesting | 181.4 M | 3.9 M | 0.021 | 0.06 s | 0.02 s | 0.341 | 102 MB | 44 MB |
| perf/irrelevance-before-evaluation | 185.4 M | 4.9 M | 0.027 | 0.06 s | 0.02 s | 0.354 | 102 MB | 44 MB |
| perf/irrelevance-refutes | 183.5 M | 4.5 M | 0.025 | 0.06 s | 0.02 s | 0.353 | 102 MB | 44 MB |
| perf/ite-taken-branch | 116.83 G | 79.75 G | 0.683 | 20.12 s | 12.26 s | 0.609 | 1704 MB | 1037 MB |
| perf/ite-taken-branch-bad | 40.63 G | 27.14 G | 0.668 | 6.87 s | 5.84 s | 0.850 | 1700 MB | 526 MB |
| perf/let-fold | 358.7 M | 54.4 M | 0.152 | 0.08 s | 0.03 s | 0.317 | 104 MB | 44 MB |
| perf/let-ladder | 6.04 G | 3.50 G | 0.580 | 0.70 s | 1.33 s | 1.896 | 340 MB | 230 MB |
| perf/loop-unfolded-once | 3.08 G | 916.3 M | 0.298 | 0.42 s | 0.07 s | 0.157 | 112 MB | 44 MB |
| perf/loop-unfolded-once-bad | 85.36 G | 12.73 G | 0.149 | 10.25 s | 1.36 s | 0.133 | 112 MB | 44 MB |
| perf/magma-list-deep-n21 | 16.16 G | 11.00 G | 0.680 | 2.90 s | 2.44 s | 0.844 | 700 MB | 197 MB |
| perf/magma-list-deep-n36 | 212.06 G | 149.74 G | 0.706 | 47.53 s | 63.12 s | 1.328 | 7983 MB | 1934 MB |
| perf/magma-list-pair-n21 | 110.79 G | 84.14 G | 0.759 | 21.96 s | 32.01 s | 1.457 | 4070 MB | 3157 MB |
| perf/magma-list-pair-n7 | 10.27 G | 7.43 G | 0.724 | 1.87 s | 1.96 s | 1.050 | 464 MB | 272 MB |
| perf/magma-string-n4 | 21.29 G | 7.13 G | 0.335 | 3.14 s | 0.38 s | 0.121 | 158 MB | 118 MB |
| perf/magma-string-pair-n9 | 49.21 G | 28.32 G | 0.575 | 7.79 s | 5.55 s | 0.713 | 1018 MB | 410 MB |
| perf/proj-app-lazy-delta | 12.41 G | 9.65 G | 0.777 | 2.64 s | 2.68 s | 1.017 | 622 MB | 409 MB |
| perf/proj-applied-struct | 84.01 G | 66.61 G | 0.793 | 21.49 s | 9.50 s | 0.442 | 1462 MB | 1319 MB |
| perf/proj-applied-struct-arg-bad | 28.15 G | 45.07 G | 1.601 | 7.27 s | 5.14 s | 0.706 | 1463 MB | 1299 MB |
| perf/proj-applied-struct-bad | 29.33 G | 22.53 G | 0.768 | 7.71 s | 5.04 s | 0.653 | 1463 MB | 669 MB |
| perf/proj-cheap-struct | 219.5 M | 14.6 M | 0.066 | 0.06 s | 0.02 s | 0.356 | 102 MB | 44 MB |
| perf/proj-lazy-struct | 199.2 M | 9.0 M | 0.045 | 0.06 s | 0.02 s | 0.368 | 102 MB | 44 MB |
| perf/proj-stuck-struct | 202.1 M | 9.8 M | 0.048 | 0.06 s | 0.02 s | 0.382 | 102 MB | 44 MB |
| perf/prop-struct-projections | 605.7 M | 224.7 M | 0.371 | 0.10 s | 0.03 s | 0.316 | 108 MB | 44 MB |
| perf/refute-cheap-first | 234.0 M | 5.5 M | 0.023 | 0.07 s | 0.02 s | 0.350 | 104 MB | 44 MB |
| perf/refute-cheap-last | 1.07 G | 535.0 M | 0.501 | 0.14 s | 0.07 s | 0.491 | 104 MB | 44 MB |
| perf/repeated-subproblem | 183.6 M | 5.0 M | 0.027 | 0.06 s | 0.02 s | 0.353 | 102 MB | 44 MB |
| perf/shared-subterm | 359.1 M | 115.1 M | 0.321 | 0.08 s | 0.03 s | 0.426 | 109 MB | 44 MB |
| perf/shift-cascade | 287.5 M | 28.9 M | 0.100 | 0.07 s | 0.03 s | 0.359 | 104 MB | 44 MB |
| perf/short-circuit-and | 105.63 G | 71.52 G | 0.677 | 19.31 s | 15.98 s | 0.828 | 1563 MB | 482 MB |
| perf/short-circuit-and-bad | 37.06 G | 24.93 G | 0.673 | 6.92 s | 5.22 s | 0.755 | 1564 MB | 481 MB |
| perf/unfold-before-literal | 87.21 G | 65.72 G | 0.754 | 22.19 s | 14.28 s | 0.644 | 1462 MB | 669 MB |
| perf/unfold-before-literal-bad | 29.16 G | 22.54 G | 0.773 | 7.80 s | 5.07 s | 0.650 | 1463 MB | 669 MB |
| perf/unfold-before-literal-fallback | 87.37 G | 65.72 G | 0.752 | 22.12 s | 14.18 s | 0.641 | 1462 MB | 669 MB |
| perf/unroll-versus-evaluate | 198.3 M | 8.0 M | 0.041 | 0.06 s | 0.02 s | 0.341 | 103 MB | 44 MB |

Geometric mean of the ratios over the 46 items both sides were measured on: instructions 0.289, wall time 0.539.

## lean-bench: programs (`lean` against slean)

Run of 2026-12-08T10:44:44Z, slean commit `9f7fa1bb6ebb`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| core/simp | 89.38 G | — | — | 16.56 s | — | — | 795 MB | — |
| core/grind | 42.29 G | — | — | 9.98 s | — | — | 726 MB | — |
| core/omega | 97.04 G | — | — | 15.40 s | — | — | 1483 MB | — |
| core/decide | 86.85 G | — | — | 17.34 s | — | — | 1571 MB | — |
| core/bv-decide | 98.96 G | — | — | 15.48 s | — | — | 915 MB | — |
| core/interpreter | 203.41 G | — | — | 17.07 s | — | — | 1744 MB | — |
| core/compiled | 121.67 G | — | — | 12.57 s | — | — | 425 MB | — |
| core/codegen | 95.66 G | — | — | 16.21 s | — | — | 771 MB | — |
| core/wf-recursion | 70.78 G | — | — | 11.13 s | — | — | 1786 MB | — |
| core/structural | 101.41 G | — | — | 13.96 s | — | — | 1867 MB | — |
| core/deriving | 90.14 G | — | — | 14.72 s | — | — | 1863 MB | — |
| core/parser-macro | 104.63 G | — | — | 19.65 s | — | — | 1188 MB | — |
| core/structures | 80.09 G | — | — | 12.08 s | — | — | 528 MB | — |
| core/lake-parallel | 1038.93 G | — | — | 8.60 s | — | — | 625 MB | — |
| mathlib/startup | 8.03 G | — | — | 3.53 s | — | — | 6715 MB | — |
| mathlib/typeclass-grh | 367.83 G | — | — | 54.22 s | — | — | 6846 MB | — |
| mathlib/kernel-grh | — | — | — | — | — | — | — | — |
| mathlib/linter-grh | — | — | — | — | — | — | — | — |
| mathlib/aesop | 121.33 G | — | — | 18.99 s | — | — | 6935 MB | — |
| mathlib/tactics | 54.85 G | — | — | 10.43 s | — | — | 7042 MB | — |

<details><summary>Notes (22)</summary>

- core/simp: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/grind: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/omega: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/decide: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/bv-decide: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/interpreter: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/compiled: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/codegen: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/wf-recursion: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/structural: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/deriving: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/parser-macro: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/structures: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- core/lake-parallel: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/startup: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/typeclass-grh: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/kernel-grh: reference not measured: it does not meet the item's expectation: the reference fails (exit code 1): <dir>/bench/KernelCheck.lean:1:0: error: object file '<dir>/.lake/build/lib/lean/Lib/PadicComparison/Crystalline/CrystallineClasses.olean' of module Lib.PadicComparison.Crystalline.CrystallineClasses does not exist
- mathlib/kernel-grh: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/linter-grh: reference not measured: it does not meet the item's expectation: the reference fails (exit code 1): <dir>/bench/grh/EigenQuotient.lean:1:0: error: object file '<dir>/.lake/build/lib/lean/Lib/PadicHodge/Comparison/CrystallineLimit.olean' of module Lib.PadicHodge.Comparison.CrystallineLimit does not exist
- mathlib/linter-grh: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/aesop: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))
- mathlib/tactics: slean not measured: declined (this build of slean 0.0.0 does not link Lean's frontend; build it with `cargo xtask stdlib` and SLEAN_LINK_ARGS (see crates/slean-frontend/README.md))

</details>

## lean-bench: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T10:44:44Z, slean commit `9f7fa1bb6ebb`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| core/simp | 27.60 G | 6.50 G | 0.235 | 4.56 s | 0.47 s | 0.103 | 356 MB | 98 MB |
| core/grind | 27.97 G | 11.21 G | 0.401 | 4.33 s | 1.15 s | 0.266 | 275 MB | 154 MB |
| core/omega | 21.42 G | 10.51 G | 0.490 | 3.14 s | 1.50 s | 0.478 | 384 MB | 147 MB |
| core/decide | 71.40 G | 52.11 G | 0.730 | 14.53 s | 10.10 s | 0.696 | 1209 MB | 859 MB |
| core/bv-decide | 117.86 G | 42.27 G | 0.359 | 17.68 s | 2.50 s | 0.142 | 463 MB | 631 MB |
| core/interpreter | 3.84 G | 1.17 G | 0.305 | 0.50 s | 0.07 s | 0.143 | 114 MB | 44 MB |
| core/compiled | 29.86 G | 9.89 G | 0.331 | 4.42 s | 0.61 s | 0.137 | 152 MB | 150 MB |
| core/codegen | 21.47 G | 6.70 G | 0.312 | 3.09 s | 0.38 s | 0.123 | 141 MB | 114 MB |
| core/wf-recursion | 53.08 G | 19.79 G | 0.373 | 7.69 s | 1.14 s | 0.148 | 188 MB | 432 MB |
| core/structural | 37.50 G | 12.36 G | 0.330 | 5.60 s | 0.57 s | 0.102 | 160 MB | 225 MB |
| core/deriving | 77.79 G | 25.86 G | 0.332 | 11.11 s | 1.61 s | 0.145 | 229 MB | 525 MB |
| core/parser-macro | 4.14 G | 1.12 G | 0.270 | 0.45 s | 0.06 s | 0.130 | 116 MB | 44 MB |
| core/structures | 2.28 G | 710.9 M | 0.312 | 0.30 s | 0.05 s | 0.181 | 108 MB | 44 MB |
| core/lake-parallel | 453.93 G | 82.00 G | 0.181 | 99.48 s | 6.19 s | 0.062 | 158 MB | 762 MB |
| mathlib/startup | 49.74 G | 16.78 G | 0.337 | 7.19 s | 0.91 s | 0.126 | 201 MB | 323 MB |
| mathlib/typeclass-grh | 571.82 G | 211.61 G | 0.370 | 96.21 s | 13.15 s | 0.137 | 850 MB | 1255 MB |
| mathlib/aesop | 61.12 G | 21.17 G | 0.346 | 8.49 s | 1.22 s | 0.144 | 216 MB | 424 MB |
| mathlib/tactics | 68.79 G | 23.94 G | 0.348 | 9.77 s | 1.67 s | 0.170 | 270 MB | 362 MB |

Geometric mean of the ratios over the 18 items both sides were measured on: instructions 0.339, wall time 0.159.

## mathlib: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T12:43:37Z, slean commit `0d31c3e0f780`, best of 2 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| olean/Mathlib | 10704.65 G | 5085.60 G | 0.475 | 1919.76 s | 71.68 s | 0.037 | 9116 MB | 23669 MB |

Geometric mean of the ratios over the 1 items both sides were measured on: instructions 0.475, wall time 0.037.

<details><summary>Notes (1)</summary>

- olean/Mathlib: leanchecker's replay skips unsafe and partial constants, which slean checks

</details>

## Port progress

The share of Lean's Lean-written implementation (the lean4 sources at v4.36.0 outside `Init` and `Std`, weighted by code lines) that slean replaced with Rust, as `slean --slean-ported` reports it; each port is checked on its own with `cargo xtask oracle <corpus> --rust each`. At slean commit `0d31c3e0f780` (2026-12-08T12:43:37Z):

Lean's implementation replaced by Rust: 73 of 210446 code lines (0.03%), 2 of 1424 modules.

| area | modules | ported | code lines | ported lines | share |
|---|--:|--:|--:|--:|--:|
| Lake | 165 | 0 | 20692 | 0 | 0.00% |
| LakeMain | 1 | 0 | 7 | 0 | 0.00% |
| Lean | 51 | 1 | 11228 | 41 | 0.37% |
| Lean.Cadical | 3 | 0 | 281 | 0 | 0.00% |
| Lean.Compiler | 119 | 0 | 18527 | 0 | 0.00% |
| Lean.Data | 67 | 0 | 7388 | 0 | 0.00% |
| Lean.DocString | 11 | 0 | 4492 | 0 | 0.00% |
| Lean.Elab | 323 | 0 | 52131 | 0 | 0.00% |
| Lean.Language | 5 | 0 | 934 | 0 | 0.00% |
| Lean.LibrarySuggestions | 6 | 0 | 560 | 0 | 0.00% |
| Lean.Linter | 34 | 0 | 2434 | 0 | 0.00% |
| Lean.Meta | 494 | 1 | 68274 | 32 | 0.05% |
| Lean.Parser | 18 | 0 | 4774 | 0 | 0.00% |
| Lean.ParserCompiler | 2 | 0 | 166 | 0 | 0.00% |
| Lean.PostprocessTraces | 5 | 0 | 316 | 0 | 0.00% |
| Lean.PrettyPrinter | 14 | 0 | 3548 | 0 | 0.00% |
| Lean.Server | 45 | 0 | 9985 | 0 | 0.00% |
| Lean.Util | 45 | 0 | 2622 | 0 | 0.00% |
| Lean.Widget | 10 | 0 | 962 | 0 | 0.00% |
| LeanChecker | 1 | 0 | 114 | 0 | 0.00% |
| LeanExport | 3 | 0 | 835 | 0 | 0.00% |
| LeanIR | 1 | 0 | 130 | 0 | 0.00% |
| Leanc | 1 | 0 | 46 | 0 | 0.00% |

## History

| date | commit | corpora | items compared | instructions (geometric mean of ratios) | wall time (geometric mean of ratios) | ported |
|---|---|---|--:|--:|--:|--:|
| 2026-12-08T10:44:44Z | `9f7fa1bb6ebb` | lean-core, arena, lean-bench | 71 | 0.305 | 0.340 | — |
| 2026-12-08T12:43:37Z | `0d31c3e0f780` | mathlib | 1 | 0.475 | 0.037 | 0.03% |

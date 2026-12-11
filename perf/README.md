# Performance

slean against the reference Lean v4.36.0 on the oracle's items, measured with `cargo xtask perf`: retired user-space instructions (`perf stat -e instructions:u`, summed over all threads) and wall time, one process at a time, the two sides alternating round after round, best of N rounds, with the reference toolchain's `lib/lean` read into the page cache before every measured process. A side is measured on an item only if the oracle accepts its result there (slean passes the item, the reference meets the item's own expectation); a dash means it was not measured, for the reason in the notes. Ratios are slean / Lean: below 1 is faster.

## lean-core: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T15:10:45Z, slean commit `0edc24260e0d`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| lean-core | 788.17 G | 102.08 G | 0.130 | 129.20 s | 6.63 s | 0.051 | 1169 MB | 1816 MB |
| lean-core/LeanChecker | 60.44 G | 7.63 G | 0.126 | 9.10 s | 0.48 s | 0.053 | 188 MB | 550 MB |
| lean-core/Leanc | 35.00 G | 4.44 G | 0.127 | 5.25 s | 0.34 s | 0.064 | 160 MB | 454 MB |
| lean-core/LeanExport | 62.49 G | 7.89 G | 0.126 | 9.60 s | 0.45 s | 0.047 | 190 MB | 592 MB |
| lean-core/LeanIR | 68.09 G | 8.53 G | 0.125 | 10.36 s | 0.49 s | 0.047 | 199 MB | 623 MB |
| olean/Init/j1 | 314.83 G | 50.43 G | 0.160 | 50.89 s | 8.97 s | 0.176 | 571 MB | 1681 MB |
| olean/Lean | 619.32 G | 128.80 G | 0.208 | 106.94 s | 2.45 s | 0.023 | 1622 MB | 7375 MB |

Geometric mean of the ratios over the 7 items both sides were measured on: instructions 0.141, wall time 0.055.

<details><summary>Notes (2)</summary>

- olean/Init/j1: leanchecker's replay skips unsafe and partial constants, which slean checks
- olean/Lean: leanchecker's replay skips unsafe and partial constants, which slean checks

</details>

## arena: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T15:10:45Z, slean commit `0edc24260e0d`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bugs/closure-level-subst | 179.3 M | 12.8 M | 0.072 | 0.06 s | 0.03 s | 0.485 | 104 MB | 192 MB |
| bugs/const-level-arity | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.486 | 103 MB | 188 MB |
| bugs/constlevels | 184.7 M | 13.8 M | 0.075 | 0.06 s | 0.03 s | 0.455 | 103 MB | 202 MB |
| bugs/ctor-num-fields | 198.6 M | 14.9 M | 0.075 | 0.06 s | 0.03 s | 0.488 | 104 MB | 200 MB |
| bugs/eta-ctor-alias | 182.3 M | 13.3 M | 0.073 | 0.07 s | 0.03 s | 0.414 | 104 MB | 192 MB |
| bugs/inductive-forged-all | 178.2 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.478 | 103 MB | 182 MB |
| bugs/inductive-split-all | 179.4 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.458 | 103 MB | 186 MB |
| bugs/k-rec-conv | 184.5 M | 13.8 M | 0.075 | 0.06 s | 0.03 s | 0.480 | 104 MB | 194 MB |
| bugs/large-elim-param | 180.2 M | 13.1 M | 0.073 | 0.06 s | 0.03 s | 0.500 | 103 MB | 188 MB |
| bugs/large-elim-prop-bool | 185.6 M | 14.2 M | 0.076 | 0.06 s | 0.03 s | 0.481 | 103 MB | 198 MB |
| bugs/level-imax-leq | 180.7 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.465 | 103 MB | 176 MB |
| bugs/level-imax-normalization | 180.7 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.466 | 103 MB | 184 MB |
| bugs/loose-bvar-value | 178.4 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.474 | 103 MB | 180 MB |
| bugs/nat-log2-not-native | 198.5 M | 17.0 M | 0.085 | 0.06 s | 0.03 s | 0.508 | 102 MB | 200 MB |
| bugs/nat-log2-not-native-bad | 201.7 M | 17.4 M | 0.086 | 0.06 s | 0.03 s | 0.491 | 104 MB | 204 MB |
| bugs/nat-rec-k-lie | 181.3 M | 13.0 M | 0.072 | 0.07 s | 0.03 s | 0.425 | 104 MB | 196 MB |
| bugs/nat-rec-rules | 190.5 M | 13.0 M | 0.068 | 0.06 s | 0.03 s | 0.495 | 104 MB | 176 MB |
| bugs/nat-shift-huge | 358.2 M | 43.1 M | 0.120 | 0.08 s | 0.03 s | 0.417 | 104 MB | 238 MB |
| bugs/nested-name-capture | 190.8 M | 14.5 M | 0.076 | 0.06 s | 0.03 s | 0.487 | 104 MB | 188 MB |
| bugs/nested-rec-hijack | 183.7 M | 13.9 M | 0.075 | 0.06 s | 0.03 s | 0.479 | 103 MB | 190 MB |
| bugs/nested-rec-rule-nfields | 201.7 M | 16.0 M | 0.079 | 0.06 s | 0.04 s | 0.711 | 104 MB | 196 MB |
| bugs/nested-unused-param | 200.1 M | 15.6 M | 0.078 | 0.06 s | 0.03 s | 0.477 | 104 MB | 206 MB |
| bugs/open-term-cache-context | 180.0 M | 12.7 M | 0.070 | 0.07 s | 0.03 s | 0.390 | 104 MB | 194 MB |
| bugs/orphan-rec | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.487 | 103 MB | 180 MB |
| bugs/pi-closure-context | 178.6 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.496 | 104 MB | 188 MB |
| bugs/proj-non-structure | 179.8 M | 13.0 M | 0.072 | 0.06 s | 0.03 s | 0.457 | 104 MB | 185 MB |
| bugs/proj-of-imax-prop | 186.1 M | 14.1 M | 0.076 | 0.06 s | 0.03 s | 0.444 | 104 MB | 204 MB |
| bugs/proj-of-param-prop | 182.8 M | 13.5 M | 0.074 | 0.06 s | 0.03 s | 0.482 | 104 MB | 198 MB |
| bugs/proj-of-stuck-prop | 328.9 M | 32.9 M | 0.100 | 0.08 s | 0.03 s | 0.399 | 104 MB | 234 MB |
| bugs/proj-of-subst-prop | 319.2 M | 32.6 M | 0.102 | 0.08 s | 0.03 s | 0.394 | 104 MB | 234 MB |
| bugs/quot-bad-type | 180.2 M | 13.0 M | 0.072 | 0.06 s | 0.03 s | 0.477 | 104 MB | 186 MB |
| bugs/rec-k-lie | 180.1 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.479 | 104 MB | 188 MB |
| bugs/rec-missing-ih | 330.7 M | 35.8 M | 0.108 | 0.07 s | 0.03 s | 0.421 | 105 MB | 234 MB |
| bugs/rec-of-subst-prop | 327.3 M | 32.9 M | 0.101 | 0.08 s | 0.04 s | 0.566 | 104 MB | 236 MB |
| bugs/rec-rule-proof-irrel | 192.2 M | 14.5 M | 0.076 | 0.06 s | 0.03 s | 0.473 | 104 MB | 198 MB |
| bugs/rec-rule-proof-irrel-nested | 196.3 M | 14.9 M | 0.076 | 0.06 s | 0.03 s | 0.464 | 104 MB | 190 MB |
| bugs/rec-rule-wrong-arg | 190.2 M | 14.2 M | 0.075 | 0.06 s | 0.03 s | 0.489 | 104 MB | 194 MB |
| bugs/rec-type-proof-irrel | 195.6 M | 14.6 M | 0.075 | 0.06 s | 0.03 s | 0.455 | 104 MB | 198 MB |
| bugs/str-lit-utf8 | 507.4 M | 63.2 M | 0.125 | 0.10 s | 0.03 s | 0.337 | 106 MB | 240 MB |
| bugs/str-lit-utf8-bad | 591.1 M | 66.7 M | 0.113 | 0.11 s | 0.03 s | 0.320 | 108 MB | 242 MB |
| bugs/unit-rec-rule | 179.5 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.507 | 104 MB | 178 MB |
| corner-cases/alg-conv-trans-acc | — | — | — | — | — | — | — | — |
| corner-cases/alg-conv-trans-acc-left | 213.7 M | 18.8 M | 0.088 | 0.06 s | 0.03 s | 0.476 | 102 MB | 216 MB |
| corner-cases/alg-conv-trans-acc-right | 214.4 M | 18.9 M | 0.088 | 0.06 s | 0.03 s | 0.434 | 102 MB | 206 MB |
| corner-cases/alg-conv-trans-quot | — | — | — | — | — | — | — | — |
| corner-cases/alg-conv-trans-quot-left | — | — | — | — | — | — | — | — |
| corner-cases/alg-conv-trans-quot-left-def | 182.3 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.572 | 102 MB | 190 MB |
| corner-cases/alg-conv-trans-quot-right | 181.5 M | 13.0 M | 0.072 | 0.06 s | 0.03 s | 0.518 | 102 MB | 186 MB |
| corner-cases/eta-ctor | — | — | — | — | — | — | — | — |
| corner-cases/eta-rec-struct | — | — | — | — | — | — | — | — |
| corner-cases/eta-rule-k | — | — | — | — | — | — | — | — |
| corner-cases/eta-struct-major-and | — | — | — | — | — | — | — | — |
| corner-cases/eta-struct-major-and-no-whnf | — | — | — | — | — | — | — | — |
| corner-cases/eta-struct-major-no-whnf | — | 15.4 M | — | — | 0.03 s | — | — | 200 MB |
| corner-cases/eta-unit-like-nested | — | — | — | — | — | — | — | — |
| corner-cases/eta-unit-like-pi | — | — | — | — | — | — | — | — |
| corner-cases/eta-unit-like-proof-field | — | — | — | — | — | — | — | — |
| corner-cases/eta-unit-like-struct | — | — | — | — | — | — | — | — |
| corner-cases/imax-nested-absorption | — | — | — | — | — | — | — | — |
| corner-cases/imax-right-successor | — | — | — | — | — | — | — | — |
| corner-cases/large-elim-maybe-prop | — | — | — | — | — | — | — | — |
| corner-cases/let-value-type-mismatch | — | — | — | — | — | — | — | — |
| corner-cases/nested-nonuniform-param | — | — | — | — | — | — | — | — |
| corner-cases/nested-redex-aux | 201.5 M | 17.8 M | 0.089 | 0.06 s | 0.03 s | 0.478 | 102 MB | 188 MB |
| corner-cases/positivity-whnf | — | — | — | — | — | — | — | — |
| corner-cases/proj-maybe-prop | 181.1 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.461 | 102 MB | 190 MB |
| corner-cases/proj-maybe-prop-past | 181.1 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.489 | 102 MB | 196 MB |
| corner-cases/proof-param-ok | 178.6 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.465 | 102 MB | 184 MB |
| corner-cases/proof-param-swap | — | — | — | — | — | — | — | — |
| corner-cases/subject-reduction-redex | 214.1 M | 18.8 M | 0.088 | 0.06 s | 0.03 s | 0.442 | 102 MB | 214 MB |
| corner-cases/subject-reduction-reduct | — | — | — | — | — | — | — | — |
| corner-cases/vanishing-occurrence | 180.5 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.496 | 102 MB | 194 MB |
| init | 398.33 G | 48.85 G | 0.123 | 60.85 s | 2.96 s | 0.049 | 600 MB | 1364 MB |
| init-prelude | 2.22 G | 314.2 M | 0.142 | 0.30 s | 0.06 s | 0.212 | 110 MB | 290 MB |
| other/extra-rec | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.482 | 103 MB | 186 MB |
| other/inductive-undeclared-universe | 178.5 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.497 | 103 MB | 184 MB |
| other/level-index-out-of-order | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.481 | 102 MB | 186 MB |
| other/nat-lit-add | 189.7 M | 14.5 M | 0.077 | 0.06 s | 0.03 s | 0.482 | 102 MB | 194 MB |
| other/nat-lit-add-bad | 191.4 M | 14.8 M | 0.077 | 0.06 s | 0.03 s | 0.463 | 104 MB | 195 MB |
| other/nat-lit-ble | 191.0 M | 14.7 M | 0.077 | 0.06 s | 0.03 s | 0.496 | 102 MB | 202 MB |
| other/nat-lit-sub | 191.6 M | 14.8 M | 0.077 | 0.06 s | 0.03 s | 0.478 | 102 MB | 198 MB |
| other/orphan-ctor | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.473 | 103 MB | 184 MB |
| other/proj-of-prop | 180.1 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.461 | 104 MB | 190 MB |
| other/sparse-name-index | 177.4 M | 14.0 M | 0.079 | 0.06 s | 0.03 s | 0.449 | 102 MB | 186 MB |
| perf/app-lam | 29.18 G | 228.6 M | 0.008 | 3.62 s | 0.05 s | 0.013 | 1460 MB | 220 MB |
| perf/args-before-unfold | 228.0 M | 22.6 M | 0.099 | 0.06 s | 0.03 s | 0.465 | 103 MB | 196 MB |
| perf/beta-ladder | 10.02 G | 17.41 G | 1.738 | 1.19 s | 2.70 s | 2.272 | 536 MB | 2696 MB |
| perf/church-numerals | 294.3 M | 31.0 M | 0.105 | 0.07 s | 0.05 s | 0.660 | 115 MB | 192 MB |
| perf/discarded-argument | 1.00 G | 51.6 M | 0.051 | 0.13 s | 0.05 s | 0.365 | 102 MB | 194 MB |
| perf/discarded-argument-match | 862.6 M | 167.6 M | 0.194 | 0.12 s | 0.07 s | 0.566 | 104 MB | 204 MB |
| perf/folded-constant-first | 256.0 M | 23.7 M | 0.093 | 0.07 s | 0.05 s | 0.713 | 105 MB | 194 MB |
| perf/folded-constant-last | 256.0 M | 23.7 M | 0.093 | 0.07 s | 0.03 s | 0.455 | 105 MB | 189 MB |
| perf/fueled-chain | 777.7 M | 4.31 G | 5.542 | 0.12 s | 0.57 s | 4.655 | 112 MB | 278 MB |
| perf/gf3-matrix-product | 10.89 G | 16.60 G | 1.525 | 2.27 s | 2.66 s | 1.170 | 3643 MB | 3509 MB |
| perf/grind-field-kernel-cancel | 154.55 G | 4.80 G | 0.031 | 28.47 s | 0.57 s | 0.020 | 380 MB | 440 MB |
| perf/grind-ring-5 | 12.97 G | 2.05 G | 0.158 | 1.91 s | 0.25 s | 0.133 | 265 MB | 358 MB |
| perf/identical-nesting | 181.3 M | 13.1 M | 0.072 | 0.07 s | 0.03 s | 0.382 | 102 MB | 190 MB |
| perf/irrelevance-before-evaluation | 185.3 M | 13.7 M | 0.074 | 0.06 s | 0.03 s | 0.507 | 102 MB | 194 MB |
| perf/irrelevance-refutes | 183.5 M | 13.5 M | 0.073 | 0.06 s | 0.03 s | 0.462 | 102 MB | 193 MB |
| perf/ite-taken-branch | 116.92 G | 31.58 G | 0.270 | 19.96 s | 2.67 s | 0.134 | 1704 MB | 324 MB |
| perf/ite-taken-branch-bad | 40.61 G | 2.26 G | 0.056 | 6.89 s | 0.36 s | 0.052 | 1700 MB | 356 MB |
| perf/let-fold | 358.6 M | 2.29 G | 6.392 | 0.10 s | 0.41 s | 4.341 | 104 MB | 346 MB |
| perf/let-ladder | 6.04 G | 40.9 M | 0.007 | 0.72 s | 0.03 s | 0.044 | 340 MB | 202 MB |
| perf/loop-unfolded-once | 3.08 G | 442.8 M | 0.144 | 0.41 s | 0.06 s | 0.154 | 112 MB | 290 MB |
| perf/loop-unfolded-once-bad | 85.32 G | 499.4 M | 0.006 | 10.20 s | 0.06 s | 0.006 | 112 MB | 288 MB |
| perf/magma-list-deep-n21 | 16.12 G | 755.3 M | 0.047 | 2.80 s | 0.12 s | 0.044 | 701 MB | 268 MB |
| perf/magma-list-deep-n36 | 212.25 G | 10.20 G | 0.048 | 45.36 s | 1.75 s | 0.039 | 7986 MB | 378 MB |
| perf/magma-list-pair-n21 | 111.03 G | 13.34 G | 0.120 | 21.36 s | 2.91 s | 0.136 | 4073 MB | 803 MB |
| perf/magma-list-pair-n7 | 10.26 G | 1.09 G | 0.106 | 1.82 s | 0.20 s | 0.109 | 464 MB | 274 MB |
| perf/magma-string-n4 | 21.29 G | 2.68 G | 0.126 | 3.16 s | 0.18 s | 0.058 | 159 MB | 376 MB |
| perf/magma-string-pair-n9 | 49.21 G | 4.33 G | 0.088 | 7.77 s | 0.42 s | 0.055 | 1018 MB | 448 MB |
| perf/proj-app-lazy-delta | 12.45 G | 22.2 M | 0.002 | 2.71 s | 0.03 s | 0.011 | 622 MB | 228 MB |
| perf/proj-applied-struct | 83.93 G | 21.4 M | 0.000 | 21.03 s | 0.03 s | 0.001 | 1462 MB | 224 MB |
| perf/proj-applied-struct-arg-bad | 28.17 G | 13.89 G | 0.493 | 7.21 s | 1.46 s | 0.203 | 1463 MB | 1243 MB |
| perf/proj-applied-struct-bad | 29.28 G | 6.95 G | 0.237 | 7.47 s | 1.45 s | 0.194 | 1463 MB | 767 MB |
| perf/proj-cheap-struct | 219.4 M | 19.6 M | 0.089 | 0.06 s | 0.03 s | 0.489 | 102 MB | 224 MB |
| perf/proj-lazy-struct | 199.1 M | 18.7 M | 0.094 | 0.06 s | 0.03 s | 0.529 | 102 MB | 204 MB |
| perf/proj-stuck-struct | 202.0 M | 16.5 M | 0.082 | 0.06 s | 0.03 s | 0.482 | 102 MB | 212 MB |
| perf/prop-struct-projections | 605.6 M | 77.1 M | 0.127 | 0.10 s | 0.03 s | 0.343 | 108 MB | 232 MB |
| perf/refute-cheap-first | 233.9 M | 14.4 M | 0.061 | 0.07 s | 0.03 s | 0.456 | 104 MB | 194 MB |
| perf/refute-cheap-last | 1.07 G | 52.4 M | 0.049 | 0.14 s | 0.03 s | 0.239 | 104 MB | 190 MB |
| perf/repeated-subproblem | 183.5 M | 13.6 M | 0.074 | 0.06 s | 0.03 s | 0.484 | 102 MB | 194 MB |
| perf/shared-subterm | 358.5 M | 43.7 M | 0.122 | 0.08 s | 0.03 s | 0.446 | 109 MB | 194 MB |
| perf/shift-cascade | 287.4 M | 29.1 M | 0.101 | 0.07 s | 0.03 s | 0.460 | 104 MB | 200 MB |
| perf/short-circuit-and | 105.26 G | 15.79 G | 0.150 | 19.26 s | 3.16 s | 0.164 | 1563 MB | 574 MB |
| perf/short-circuit-and-bad | 37.03 G | 4.31 G | 0.116 | 6.67 s | 0.79 s | 0.119 | 1577 MB | 554 MB |
| perf/unfold-before-literal | 87.16 G | 20.11 G | 0.231 | 21.66 s | 4.10 s | 0.189 | 1462 MB | 757 MB |
| perf/unfold-before-literal-bad | 29.17 G | 6.96 G | 0.238 | 7.50 s | 1.32 s | 0.176 | 1463 MB | 806 MB |
| perf/unfold-before-literal-fallback | 87.17 G | 20.11 G | 0.231 | 21.77 s | 4.29 s | 0.197 | 1462 MB | 764 MB |
| perf/unroll-versus-evaluate | 198.2 M | 15.6 M | 0.079 | 0.06 s | 0.04 s | 0.762 | 102 MB | 192 MB |
| std | 660.35 G | 86.51 G | 0.131 | 106.61 s | 5.53 s | 0.052 | 948 MB | 1677 MB |
| tutorial/001_basicDef | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.502 | 102 MB | 186 MB |
| tutorial/002_badDef | 177.7 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.470 | 103 MB | 184 MB |
| tutorial/003_arrowType | 177.5 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.495 | 102 MB | 176 MB |
| tutorial/004_dependentType | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.490 | 102 MB | 182 MB |
| tutorial/005_constType | 177.6 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.454 | 102 MB | 184 MB |
| tutorial/006_betaReduction | 177.8 M | 12.3 M | 0.069 | 0.06 s | 0.04 s | 0.780 | 102 MB | 188 MB |
| tutorial/007_betaReduction2 | 177.8 M | 12.3 M | 0.069 | 0.06 s | 0.05 s | 0.829 | 102 MB | 188 MB |
| tutorial/008_forallSortWhnf | 177.7 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.498 | 102 MB | 182 MB |
| tutorial/009_forallSortBad | 178.1 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.489 | 103 MB | 184 MB |
| tutorial/010_nonTypeType | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.484 | 104 MB | 182 MB |
| tutorial/011_nonTypeAxiom | 178.0 M | 12.6 M | 0.071 | 0.05 s | 0.03 s | 0.509 | 104 MB | 184 MB |
| tutorial/012_nonPropThm | 177.7 M | 12.5 M | 0.071 | 0.06 s | 0.03 s | 0.487 | 103 MB | 184 MB |
| tutorial/013_thmProof | 177.9 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.492 | 102 MB | 194 MB |
| tutorial/014_selfProof | 177.7 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.493 | 103 MB | 188 MB |
| tutorial/015_levelComp1 | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.499 | 102 MB | 185 MB |
| tutorial/016_levelComp2 | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.482 | 102 MB | 184 MB |
| tutorial/017_levelComp3 | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.461 | 102 MB | 186 MB |
| tutorial/018_levelParams | 177.8 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.469 | 102 MB | 186 MB |
| tutorial/019_tut06_bad01 | 177.6 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.485 | 102 MB | 176 MB |
| tutorial/020_levelComp4 | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.433 | 102 MB | 180 MB |
| tutorial/021_levelComp5 | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.476 | 102 MB | 186 MB |
| tutorial/022_imax1 | 177.6 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.515 | 102 MB | 182 MB |
| tutorial/023_imax2 | 177.6 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.488 | 102 MB | 176 MB |
| tutorial/024_levelMaxComm | 177.5 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.484 | 102 MB | 186 MB |
| tutorial/025_levelMaxAssoc | 177.5 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.494 | 102 MB | 184 MB |
| tutorial/026_levelMaxIdem | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.481 | 102 MB | 180 MB |
| tutorial/027_levelMaxAbsorb | 177.5 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.469 | 102 MB | 182 MB |
| tutorial/028_inferVar | 177.5 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.483 | 102 MB | 189 MB |
| tutorial/029_defEqLambda | 177.8 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.478 | 102 MB | 192 MB |
| tutorial/030_peano1 | 178.9 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.523 | 102 MB | 200 MB |
| tutorial/031_peano2 | 179.5 M | 12.6 M | 0.070 | 0.06 s | 0.04 s | 0.747 | 102 MB | 198 MB |
| tutorial/032_peano3 | 179.8 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.466 | 102 MB | 198 MB |
| tutorial/033_letType | 177.4 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.483 | 102 MB | 188 MB |
| tutorial/034_letTypeDep | 177.7 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.515 | 102 MB | 184 MB |
| tutorial/035_letRed | 177.5 M | 12.2 M | 0.069 | 0.06 s | 0.03 s | 0.491 | 102 MB | 188 MB |
| tutorial/036_empty | 177.7 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.485 | 102 MB | 180 MB |
| tutorial/037_boolType | 178.2 M | 12.4 M | 0.070 | 0.06 s | 0.03 s | 0.491 | 102 MB | 188 MB |
| tutorial/038_twoBool | 179.1 M | 12.6 M | 0.070 | 0.06 s | 0.05 s | 0.817 | 102 MB | 186 MB |
| tutorial/039_andType | 178.8 M | 12.6 M | 0.070 | 0.06 s | 0.03 s | 0.484 | 102 MB | 196 MB |
| tutorial/040_prodType | 179.1 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.523 | 102 MB | 180 MB |
| tutorial/041_pprodType | 179.1 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.431 | 102 MB | 192 MB |
| tutorial/042_pUnitType | 178.0 M | 12.4 M | 0.070 | 0.06 s | 0.03 s | 0.528 | 102 MB | 184 MB |
| tutorial/043_eqType | 178.8 M | 12.6 M | 0.071 | 0.06 s | 0.05 s | 0.837 | 102 MB | 188 MB |
| tutorial/044_natDef | 178.7 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.547 | 102 MB | 180 MB |
| tutorial/045_rbTreeDef | 185.8 M | 14.3 M | 0.077 | 0.06 s | 0.03 s | 0.486 | 102 MB | 186 MB |
| tutorial/046_inductBadNonSort | 178.4 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.474 | 104 MB | 183 MB |
| tutorial/047_inductBadNonSort2 | 177.9 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.501 | 104 MB | 184 MB |
| tutorial/048_inductLevelParam | 177.7 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.472 | 102 MB | 176 MB |
| tutorial/049_inductTooFewParams | 177.7 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.505 | 103 MB | 184 MB |
| tutorial/050_inductWrongCtorParams | 178.0 M | 12.6 M | 0.071 | 0.07 s | 0.03 s | 0.418 | 103 MB | 186 MB |
| tutorial/051_inductWrongCtorResParams | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.532 | 102 MB | 180 MB |
| tutorial/052_inductWrongCtorResLevel | 178.1 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.556 | 102 MB | 192 MB |
| tutorial/053_inductInIndex | 177.9 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.496 | 103 MB | 184 MB |
| tutorial/054_indNeg | 177.9 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.473 | 103 MB | 184 MB |
| tutorial/055_reduceCtorParam.mk | 179.2 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.498 | 102 MB | 186 MB |
| tutorial/056_reduceCtorType.mk | 178.1 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.467 | 103 MB | 180 MB |
| tutorial/057_indNegReducible | 178.3 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.493 | 103 MB | 184 MB |
| tutorial/058_predWithTypeField | 178.1 M | 12.4 M | 0.070 | 0.06 s | 0.03 s | 0.462 | 102 MB | 176 MB |
| tutorial/059_typeWithTypeField | 178.1 M | 12.4 M | 0.070 | 0.06 s | 0.03 s | 0.504 | 102 MB | 186 MB |
| tutorial/060_typeWithTypeFieldPoly | 178.2 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.488 | 102 MB | 192 MB |
| tutorial/061_typeWithTooHighTypeField.mk | 177.9 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.470 | 103 MB | 184 MB |
| tutorial/062_emptyRec | 177.8 M | 12.3 M | 0.069 | 0.06 s | 0.03 s | 0.456 | 102 MB | 186 MB |
| tutorial/063_boolRec | 178.6 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.473 | 102 MB | 194 MB |
| tutorial/064_twoBoolRec | 179.4 M | 12.6 M | 0.070 | 0.06 s | 0.03 s | 0.495 | 102 MB | 194 MB |
| tutorial/065_andRec | 178.9 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.492 | 102 MB | 196 MB |
| tutorial/066_prodRec | 179.2 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.469 | 102 MB | 196 MB |
| tutorial/067_pprodRec | 179.2 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.452 | 102 MB | 196 MB |
| tutorial/068_punitRec | 178.2 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.497 | 102 MB | 194 MB |
| tutorial/069_eqRec | 178.9 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.566 | 102 MB | 192 MB |
| tutorial/070_nRec | 178.8 M | 12.6 M | 0.070 | 0.06 s | 0.03 s | 0.485 | 102 MB | 190 MB |
| tutorial/071_rbTreeRef | 186.4 M | 14.5 M | 0.078 | 0.06 s | 0.03 s | 0.522 | 102 MB | 190 MB |
| tutorial/072_boolPropRec | 178.2 M | 12.4 M | 0.070 | 0.06 s | 0.03 s | 0.500 | 102 MB | 192 MB |
| tutorial/073_BogusRecursor | 178.3 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.498 | 103 MB | 178 MB |
| tutorial/074_existsRec | 179.1 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.476 | 102 MB | 200 MB |
| tutorial/075_typeSingletonRecReduction | 180.8 M | 13.0 M | 0.072 | 0.06 s | 0.03 s | 0.486 | 102 MB | 192 MB |
| tutorial/076_sortElimPropRec | 180.0 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.496 | 102 MB | 190 MB |
| tutorial/077_sortElimProp2Rec | 180.5 M | 12.9 M | 0.072 | 0.06 s | 0.03 s | 0.462 | 102 MB | 192 MB |
| tutorial/078_boolRecEqns | 182.5 M | 13.2 M | 0.073 | 0.06 s | 0.03 s | 0.488 | 102 MB | 202 MB |
| tutorial/079_prodRecEqns | 182.3 M | 13.2 M | 0.072 | 0.06 s | 0.03 s | 0.493 | 102 MB | 190 MB |
| tutorial/080_nRecReduction | 183.5 M | 13.4 M | 0.073 | 0.06 s | 0.03 s | 0.481 | 102 MB | 190 MB |
| tutorial/081_listRecReduction | 186.5 M | 14.0 M | 0.075 | 0.06 s | 0.03 s | 0.458 | 102 MB | 188 MB |
| tutorial/082_RBTree.id_spec | 203.8 M | 17.4 M | 0.085 | 0.06 s | 0.03 s | 0.462 | 102 MB | 190 MB |
| tutorial/083_And.right | 179.3 M | 12.6 M | 0.070 | 0.06 s | 0.03 s | 0.488 | 102 MB | 198 MB |
| tutorial/084_Prod.snd | 179.4 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.501 | 102 MB | 194 MB |
| tutorial/085_PProd.snd | 179.4 M | 12.7 M | 0.071 | 0.06 s | 0.04 s | 0.731 | 102 MB | 192 MB |
| tutorial/086_PSigma.snd | 179.8 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.484 | 102 MB | 192 MB |
| tutorial/087_projOutOfRange | 179.5 M | 12.9 M | 0.072 | 0.06 s | 0.03 s | 0.495 | 103 MB | 200 MB |
| tutorial/088_projNotStruct | 179.2 M | 12.9 M | 0.072 | 0.06 s | 0.03 s | 0.495 | 103 MB | 182 MB |
| tutorial/089_projProp1 | 181.2 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.466 | 102 MB | 182 MB |
| tutorial/090_projProp2 | 181.6 M | 13.4 M | 0.074 | 0.06 s | 0.03 s | 0.488 | 104 MB | 183 MB |
| tutorial/091_projProp3 | 181.2 M | 13.1 M | 0.072 | 0.06 s | 0.03 s | 0.481 | 102 MB | 182 MB |
| tutorial/092_projProp4 | 181.6 M | 13.4 M | 0.074 | 0.06 s | 0.03 s | 0.498 | 104 MB | 182 MB |
| tutorial/093_projProp5 | 181.9 M | 13.5 M | 0.074 | 0.06 s | 0.03 s | 0.467 | 104 MB | 186 MB |
| tutorial/094_projProp6 | 181.6 M | 13.4 M | 0.074 | 0.06 s | 0.03 s | 0.446 | 104 MB | 180 MB |
| tutorial/095_projDataIndexRec | 180.3 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.486 | 102 MB | 194 MB |
| tutorial/096_projIndexData | 184.1 M | 13.9 M | 0.076 | 0.06 s | 0.03 s | 0.496 | 104 MB | 184 MB |
| tutorial/097_projIndexData2 | 184.2 M | 13.9 M | 0.076 | 0.06 s | 0.03 s | 0.492 | 104 MB | 184 MB |
| tutorial/098_projRed | 182.0 M | 13.2 M | 0.073 | 0.06 s | 0.03 s | 0.469 | 102 MB | 190 MB |
| tutorial/099_ruleK | 180.3 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.475 | 102 MB | 190 MB |
| tutorial/100_ruleKbad | 183.7 M | 13.2 M | 0.072 | 0.06 s | 0.03 s | 0.443 | 104 MB | 188 MB |
| tutorial/101_ruleKAcc | 189.5 M | 14.0 M | 0.074 | 0.06 s | 0.03 s | 0.511 | 104 MB | 202 MB |
| tutorial/102_aNatLit | 178.6 M | 12.5 M | 0.070 | 0.06 s | 0.03 s | 0.489 | 102 MB | 196 MB |
| tutorial/103_natLitEq | 180.2 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.501 | 102 MB | 186 MB |
| tutorial/104_proofIrrelevance | 179.6 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.468 | 102 MB | 196 MB |
| tutorial/105_proofIrrelevanceBad | 181.4 M | 13.1 M | 0.072 | 0.06 s | 0.05 s | 0.845 | 104 MB | 196 MB |
| tutorial/106_proofIrrelevanceWhnf | 179.8 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.476 | 102 MB | 193 MB |
| tutorial/107_proofIrrelevanceUnderBinder | 178.0 M | 12.4 M | 0.069 | 0.06 s | 0.03 s | 0.453 | 102 MB | 184 MB |
| tutorial/108_unitEta1 | 180.1 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.464 | 102 MB | 196 MB |
| tutorial/109_unitEta2 | 180.0 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.434 | 102 MB | 192 MB |
| tutorial/110_unitEta3 | 180.0 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.478 | 102 MB | 192 MB |
| tutorial/111_indexedUnitEta | 182.6 M | 13.3 M | 0.073 | 0.06 s | 0.03 s | 0.506 | 104 MB | 196 MB |
| tutorial/112_structEta | 183.4 M | 13.5 M | 0.074 | 0.06 s | 0.03 s | 0.469 | 102 MB | 196 MB |
| tutorial/113_indexedStructEta | 183.5 M | 13.4 M | 0.073 | 0.06 s | 0.03 s | 0.468 | 104 MB | 194 MB |
| tutorial/114_funEta | 179.8 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.528 | 102 MB | 198 MB |
| tutorial/115_funEtaDep | 179.9 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.486 | 102 MB | 196 MB |
| tutorial/116_funEtaBad | 183.1 M | 13.1 M | 0.071 | 0.06 s | 0.03 s | 0.463 | 104 MB | 196 MB |
| tutorial/117_reflOccLeft | 179.2 M | 12.9 M | 0.072 | 0.06 s | 0.03 s | 0.483 | 103 MB | 194 MB |
| tutorial/118_reflOccInIndex | 180.2 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.464 | 104 MB | 194 MB |
| tutorial/119_reduceCtorParamRefl.mk | 179.4 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.490 | 102 MB | 188 MB |
| tutorial/120_reduceCtorParamRefl2.mk | 179.4 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.507 | 102 MB | 185 MB |
| tutorial/121_rTreeRec | 179.7 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.466 | 102 MB | 196 MB |
| tutorial/122_rtreeRecReduction | 182.3 M | 13.2 M | 0.073 | 0.06 s | 0.03 s | 0.477 | 102 MB | 194 MB |
| tutorial/123_accRecType | 181.2 M | 13.2 M | 0.073 | 0.06 s | 0.03 s | 0.516 | 102 MB | 196 MB |
| tutorial/124_accRecReduction | 184.4 M | 13.8 M | 0.075 | 0.06 s | 0.04 s | 0.705 | 102 MB | 196 MB |
| tutorial/125_accRecNoEta | 189.5 M | 14.0 M | 0.074 | 0.06 s | 0.03 s | 0.463 | 104 MB | 202 MB |
| tutorial/126_quotMkType | 180.0 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.460 | 102 MB | 192 MB |
| tutorial/127_quotIndType | 180.1 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.486 | 102 MB | 196 MB |
| tutorial/128_quotLiftType | 180.1 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.492 | 102 MB | 194 MB |
| tutorial/129_quotSoundType | 180.5 M | 12.8 M | 0.071 | 0.06 s | 0.03 s | 0.483 | 102 MB | 196 MB |
| tutorial/130_quotLiftReduction | 181.1 M | 12.9 M | 0.071 | 0.06 s | 0.05 s | 0.760 | 102 MB | 196 MB |
| tutorial/131_quotIndReduction | 181.0 M | 12.9 M | 0.071 | 0.06 s | 0.03 s | 0.494 | 102 MB | 192 MB |
| tutorial/132_dup_defs | 176.0 M | 8.9 M | 0.051 | 0.06 s | 0.02 s | 0.440 | 102 MB | 44 MB |
| tutorial/133_dup_ind_def | 176.4 M | 9.0 M | 0.051 | 0.06 s | 0.02 s | 0.430 | 102 MB | 44 MB |
| tutorial/134_dup_ctor_def | 176.4 M | 9.0 M | 0.051 | 0.06 s | 0.02 s | 0.439 | 102 MB | 44 MB |
| tutorial/135_dup_rec_def | 176.4 M | 9.0 M | 0.051 | 0.06 s | 0.02 s | 0.438 | 102 MB | 44 MB |
| tutorial/136_misnamed_rec_user | 178.3 M | 12.7 M | 0.071 | 0.06 s | 0.03 s | 0.489 | 103 MB | 178 MB |
| tutorial/137_dup_rec_def2 | 178.2 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.462 | 103 MB | 180 MB |
| tutorial/138_dup_ctor_rec | 176.3 M | 9.0 M | 0.051 | 0.06 s | 0.02 s | 0.379 | 102 MB | 44 MB |
| tutorial/139_DupConCon | 176.5 M | 9.0 M | 0.051 | 0.06 s | 0.02 s | 0.424 | 102 MB | 44 MB |
| tutorial/140_falseFromUnsafe | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.481 | 103 MB | 186 MB |
| tutorial/141_falseFromPartial | 178.0 M | 12.6 M | 0.071 | 0.06 s | 0.03 s | 0.491 | 103 MB | 186 MB |

Geometric mean of the ratios over the 251 items both sides were measured on: instructions 0.077, wall time 0.404.

<details><summary>Notes (41)</summary>

- corner-cases/alg-conv-trans-acc: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-acc-reference-1.log
- corner-cases/alg-conv-trans-acc: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-acc-slean-1.log
- corner-cases/alg-conv-trans-quot: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-quot-reference-1.log
- corner-cases/alg-conv-trans-quot: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-quot-slean-1.log
- corner-cases/alg-conv-trans-quot-left: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-quot-left-reference-1.log
- corner-cases/alg-conv-trans-quot-left: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_alg-conv-trans-quot-left-slean-1.log
- corner-cases/eta-ctor: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-ctor-reference-1.log
- corner-cases/eta-ctor: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-ctor-slean-1.log
- corner-cases/eta-rec-struct: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-rec-struct-reference-1.log
- corner-cases/eta-rec-struct: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-rec-struct-slean-1.log
- corner-cases/eta-rule-k: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-rule-k-reference-1.log
- corner-cases/eta-rule-k: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-rule-k-slean-1.log
- corner-cases/eta-struct-major-and: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-struct-major-and-reference-1.log
- corner-cases/eta-struct-major-and: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-struct-major-and-slean-1.log
- corner-cases/eta-struct-major-and-no-whnf: reference not measured: it does not meet the item's expectation: the reference kernel: status timeout (timed out), correctness `error` in the arena's scoring; either verdict would be correct
- corner-cases/eta-struct-major-and-no-whnf: slean not measured: timeout
- corner-cases/eta-struct-major-no-whnf: reference not measured: it does not meet the item's expectation: the reference kernel: status timeout (timed out), correctness `error` in the arena's scoring; either verdict would be correct
- corner-cases/eta-unit-like-nested: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-nested-reference-1.log
- corner-cases/eta-unit-like-nested: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-nested-slean-1.log
- corner-cases/eta-unit-like-pi: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-pi-reference-1.log
- corner-cases/eta-unit-like-pi: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-pi-slean-1.log
- corner-cases/eta-unit-like-proof-field: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-proof-field-reference-1.log
- corner-cases/eta-unit-like-proof-field: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-proof-field-slean-1.log
- corner-cases/eta-unit-like-struct: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-struct-reference-1.log
- corner-cases/eta-unit-like-struct: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_eta-unit-like-struct-slean-1.log
- corner-cases/imax-nested-absorption: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_imax-nested-absorption-reference-1.log
- corner-cases/imax-nested-absorption: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_imax-nested-absorption-slean-1.log
- corner-cases/imax-right-successor: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_imax-right-successor-reference-1.log
- corner-cases/imax-right-successor: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_imax-right-successor-slean-1.log
- corner-cases/large-elim-maybe-prop: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_large-elim-maybe-prop-reference-1.log
- corner-cases/large-elim-maybe-prop: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_large-elim-maybe-prop-slean-1.log
- corner-cases/let-value-type-mismatch: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_let-value-type-mismatch-reference-1.log
- corner-cases/let-value-type-mismatch: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_let-value-type-mismatch-slean-1.log
- corner-cases/nested-nonuniform-param: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_nested-nonuniform-param-reference-1.log
- corner-cases/nested-nonuniform-param: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_nested-nonuniform-param-slean-1.log
- corner-cases/positivity-whnf: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_positivity-whnf-reference-1.log
- corner-cases/positivity-whnf: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_positivity-whnf-slean-1.log
- corner-cases/proof-param-swap: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_proof-param-swap-reference-1.log
- corner-cases/proof-param-swap: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_proof-param-swap-slean-1.log
- corner-cases/subject-reduction-reduct: reference run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_subject-reduction-reduct-reference-1.log
- corner-cases/subject-reduction-reduct: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/arena-corner-cases_subject-reduction-reduct-slean-1.log

</details>

## lean-bench: programs (`lean` against slean)

Run of 2026-12-08T15:10:45Z, slean commit `0edc24260e0d`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| core/simp | 89.37 G | 89.72 G | 1.004 | 16.29 s | 15.09 s | 0.926 | 794 MB | 673 MB |
| core/grind | 42.30 G | 39.14 G | 0.925 | 9.93 s | 9.11 s | 0.917 | 725 MB | 729 MB |
| core/omega | 97.04 G | 82.44 G | 0.850 | 15.59 s | 12.89 s | 0.827 | 1486 MB | 1284 MB |
| core/decide | 86.87 G | 78.14 G | 0.899 | 17.62 s | 14.21 s | 0.807 | 1571 MB | 1609 MB |
| core/bv-decide | 98.96 G | 98.41 G | 0.994 | 15.03 s | 14.74 s | 0.980 | 915 MB | 572 MB |
| core/interpreter | 203.41 G | 101.33 G | 0.498 | 16.78 s | 8.53 s | 0.508 | 1743 MB | 1537 MB |
| core/compiled | 121.67 G | 121.67 G | 1.000 | 12.58 s | 12.61 s | 1.003 | 428 MB | 432 MB |
| core/codegen | 95.66 G | 94.35 G | 0.986 | 15.69 s | 16.23 s | 1.034 | 771 MB | 562 MB |
| core/wf-recursion | 70.80 G | 59.40 G | 0.839 | 10.79 s | 9.39 s | 0.871 | 1784 MB | 999 MB |
| core/structural | 101.42 G | 91.75 G | 0.905 | 13.85 s | 12.28 s | 0.887 | 1866 MB | 1011 MB |
| core/deriving | 90.13 G | 83.19 G | 0.923 | 14.28 s | 13.29 s | 0.930 | 1863 MB | 1035 MB |
| core/parser-macro | 104.63 G | 106.08 G | 1.014 | 19.20 s | 19.94 s | 1.039 | 1186 MB | 966 MB |
| core/structures | 80.09 G | 83.00 G | 1.036 | 11.96 s | 12.14 s | 1.016 | 529 MB | 331 MB |
| core/lake-parallel | 1038.95 G | 950.57 G | 0.915 | 8.69 s | 8.70 s | 1.000 | 638 MB | 677 MB |
| mathlib/startup | 8.03 G | 4.49 G | 0.560 | 9.78 s | 2.21 s | 0.226 | 6713 MB | 2590 MB |
| mathlib/typeclass-grh | 367.83 G | 336.69 G | 0.915 | 55.99 s | 50.73 s | 0.906 | 6865 MB | 3053 MB |
| mathlib/kernel-grh | — | — | — | — | — | — | — | — |
| mathlib/linter-grh | — | — | — | — | — | — | — | — |
| mathlib/aesop | 121.32 G | 98.86 G | 0.815 | 19.02 s | 15.97 s | 0.840 | 6955 MB | 2937 MB |
| mathlib/tactics | 54.86 G | 39.70 G | 0.724 | 10.53 s | 7.61 s | 0.723 | 7054 MB | 2929 MB |

Geometric mean of the ratios over the 18 items both sides were measured on: instructions 0.863, wall time 0.819.

<details><summary>Notes (4)</summary>

- mathlib/kernel-grh: reference not measured: it does not meet the item's expectation: the reference fails (exit code 1): <dir>/bench/KernelCheck.lean:1:0: error: object file '<dir>/.lake/build/lib/lean/Lib/PadicComparison/Crystalline/CrystallineClasses.olean' of module Lib.PadicComparison.Crystalline.CrystallineClasses does not exist
- mathlib/kernel-grh: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/lean-bench-mathlib_kernel-grh-slean-1.log
- mathlib/linter-grh: reference not measured: it does not meet the item's expectation: the reference fails (exit code 1): <dir>/bench/grh/EigenQuotient.lean:1:0: error: object file '<dir>/.lake/build/lib/lean/Lib/PadicHodge/Comparison/CrystallineLimit.olean' of module Lib.PadicHodge.Comparison.CrystallineLimit does not exist
- mathlib/linter-grh: slean run 1 dropped: exit code 1 where the oracle saw exit code 0; log ~/.cache/slean-oracle/logs/perf/lean-bench-mathlib_linter-grh-slean-1.log

</details>

## lean-bench: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T15:10:45Z, slean commit `0edc24260e0d`, best of 3 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| core/simp | 27.62 G | 4.18 G | 0.151 | 4.58 s | 0.45 s | 0.099 | 356 MB | 466 MB |
| core/grind | 27.98 G | 3.92 G | 0.140 | 4.28 s | 0.36 s | 0.085 | 274 MB | 448 MB |
| core/omega | 21.43 G | 4.37 G | 0.204 | 3.26 s | 0.58 s | 0.179 | 384 MB | 378 MB |
| core/decide | 71.33 G | 13.74 G | 0.193 | 14.50 s | 1.81 s | 0.125 | 1209 MB | 660 MB |
| core/bv-decide | 117.85 G | 17.43 G | 0.148 | 17.85 s | 1.20 s | 0.067 | 459 MB | 890 MB |
| core/interpreter | 3.84 G | 560.6 M | 0.146 | 0.50 s | 0.08 s | 0.160 | 114 MB | 298 MB |
| core/compiled | 29.87 G | 3.88 G | 0.130 | 4.42 s | 0.29 s | 0.065 | 155 MB | 424 MB |
| core/codegen | 21.46 G | 2.74 G | 0.128 | 3.09 s | 0.19 s | 0.063 | 141 MB | 386 MB |
| core/wf-recursion | 53.07 G | 9.58 G | 0.181 | 7.47 s | 0.51 s | 0.069 | 187 MB | 714 MB |
| core/structural | 37.49 G | 5.06 G | 0.135 | 5.57 s | 0.29 s | 0.053 | 160 MB | 471 MB |
| core/deriving | 77.82 G | 10.57 G | 0.136 | 11.28 s | 0.68 s | 0.060 | 231 MB | 753 MB |
| core/parser-macro | 4.14 G | 622.1 M | 0.150 | 0.46 s | 0.09 s | 0.198 | 116 MB | 306 MB |
| core/structures | 2.28 G | 303.6 M | 0.133 | 0.31 s | 0.07 s | 0.214 | 108 MB | 280 MB |
| core/lake-parallel | 453.75 G | 6.50 G | 0.014 | 102.55 s | 0.40 s | 0.004 | 158 MB | 530 MB |
| mathlib/startup | 49.74 G | 6.29 G | 0.127 | 7.02 s | 0.41 s | 0.059 | 197 MB | 604 MB |
| mathlib/typeclass-grh | 571.84 G | 66.36 G | 0.116 | 97.03 s | 4.24 s | 0.044 | 850 MB | 1507 MB |
| mathlib/aesop | 61.11 G | 8.56 G | 0.140 | 8.74 s | 0.58 s | 0.066 | 216 MB | 666 MB |
| mathlib/tactics | 68.78 G | 10.59 G | 0.154 | 10.03 s | 0.97 s | 0.097 | 270 MB | 686 MB |

Geometric mean of the ratios over the 18 items both sides were measured on: instructions 0.128, wall time 0.074.

## mathlib: kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)

Run of 2026-12-08T16:15:01Z, slean commit `0edc24260e0d-dirty`, best of 2 rounds; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); machine: AMD EPYC-Genoa Processor, 40 logical CPUs, 98.1 GiB, CentOS Stream 9, Linux 6.16.1.

| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| olean/Mathlib | 10705.08 G | 1296.49 G | 0.121 | 1845.41 s | 17.02 s | 0.009 | 9102 MB | 24803 MB |

Geometric mean of the ratios over the 1 items both sides were measured on: instructions 0.121, wall time 0.009.

<details><summary>Notes (1)</summary>

- olean/Mathlib: leanchecker's replay skips unsafe and partial constants, which slean checks

</details>

## Port progress

The share of Lean's Lean-written implementation (the lean4 sources at v4.36.0 outside `Init` and `Std`, weighted by code lines) that slean replaced with Rust, as `slean --slean-ported` reports it; each port is checked on its own with `cargo xtask oracle <corpus> --rust each`. At slean commit `0edc24260e0d-dirty` (2026-12-08T16:15:01Z):

Lean's implementation replaced by Rust: 1079 of 210446 code lines (0.51%), 24 of 1424 modules.

| area | modules | ported | code lines | ported lines | share |
|---|--:|--:|--:|--:|--:|
| Lake | 165 | 3 | 20692 | 275 | 1.33% |
| LakeMain | 1 | 0 | 7 | 0 | 0.00% |
| Lean | 51 | 10 | 11228 | 385 | 3.43% |
| Lean.Cadical | 3 | 0 | 281 | 0 | 0.00% |
| Lean.Compiler | 119 | 0 | 18527 | 0 | 0.00% |
| Lean.Data | 67 | 0 | 7388 | 0 | 0.00% |
| Lean.DocString | 11 | 0 | 4492 | 0 | 0.00% |
| Lean.Elab | 323 | 1 | 52131 | 37 | 0.07% |
| Lean.Language | 5 | 0 | 934 | 0 | 0.00% |
| Lean.LibrarySuggestions | 6 | 0 | 560 | 0 | 0.00% |
| Lean.Linter | 34 | 0 | 2434 | 0 | 0.00% |
| Lean.Meta | 494 | 10 | 68274 | 382 | 0.56% |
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

Partial ports, counted above as not replaced: Lean.Environment (186 of 392 entry points)

Time per landed batch, as the porters report it in `porting/batches.tsv` (73 batches): writing, verifying (checks and gates), debugging the ported code, and debugging the infrastructure (harness, build, generated code, other tracks).

| agent | batches | Lean lines | writing | verifying | debugging (porting) | debugging (infrastructure) | hours | Lean lines per hour |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| IR | 2 | 82 | 0.2 h (24%) | 0.3 h (39%) | 0.0 h (0%) | 0.3 h (38%) | 0.8 | 102 |
| build | 10 | 2526 | 5.4 h (68%) | 2.3 h (29%) | 0.2 h (2%) | 0.2 h (2%) | 8.0 | 316 |
| elaborator-core | 8 | 7083 | 6.2 h (37%) | 5.3 h (32%) | 2.3 h (14%) | 2.7 h (16%) | 16.4 | 431 |
| frontend | 4 | 2603 | 8.3 h (57%) | 2.4 h (17%) | 0.3 h (2%) | 3.5 h (24%) | 14.6 | 178 |
| kernel | 15 | 6429 | 6.6 h (45%) | 5.8 h (40%) | 0.4 h (2%) | 1.8 h (13%) | 14.7 | 439 |
| kernel perf | 1 | 1450 | 1.1 h (56%) | 0.5 h (23%) | 0.1 h (3%) | 0.3 h (18%) | 2.0 | 744 |
| olean/db | 14 | 6673 | 7.0 h (49%) | 4.2 h (29%) | 1.0 h (7%) | 2.1 h (14%) | 14.3 | 467 |
| runtime | 12 | 8886 | 5.0 h (51%) | 3.4 h (34%) | 0.2 h (2%) | 1.3 h (13%) | 9.8 | 909 |
| tactics | 7 | 5813 | 5.4 h (49%) | 3.5 h (32%) | 0.6 h (6%) | 1.5 h (13%) | 11.0 | 527 |
| all | 73 | 41545 | 45.2 h (49%) | 27.6 h (30%) | 5.1 h (6%) | 13.7 h (15%) | 91.5 | 454 |

## History

| date | commit | corpora | items compared | instructions (geometric mean of ratios) | wall time (geometric mean of ratios) | ported |
|---|---|---|--:|--:|--:|--:|
| 2026-12-08T10:44:44Z | `9f7fa1bb6ebb` | lean-core, arena, lean-bench | 71 | 0.305 | 0.340 | — |
| 2026-12-08T12:43:37Z | `0d31c3e0f780` | mathlib | 1 | 0.475 | 0.037 | 0.03% |
| 2026-12-08T15:10:45Z | `0edc24260e0d` | lean-core, arena, lean-bench | 294 | 0.093 | 0.362 | 0.51% |
| 2026-12-08T16:15:01Z | `0edc24260e0d-dirty` | mathlib | 1 | 0.121 | 0.009 | 0.51% |

## Pilots

The pilots of PORT-DESIGN.md section 6 and spec 002 DEC-7, ported on the safe API (spec 003) before porting at scale (`porting/pilots.tsv`): the Rust files whose header names the Lean source, their `unsafe` count (0 on the safe API), and the rate from `porting/batches.tsv`.

| pilot | Lean module | owner | on main | Rust files | unsafe | Lean lines | hours | Lean lines per hour |
|---|---|---|---|---|--:|--:|--:|--:|
| type classes (riskiest semantics) | Lean.Meta.SynthInstance | elaborator core | yes | `crates/slean-meta/src/synth_instance.rs` | 0 | 2100 | 12.4 | 170 |
| monad-generic | Lean.Elab.InfoTree.Main | frontend | yes | `crates/slean-elab/src/info_tree/main.rs`, `crates/slean-elab/src/info_tree/types.rs` | 0 | 596 | 3.3 | 178 |
| monad-generic (tactics) | Lean.Meta.Tactic.Repeat | tactics | yes | `crates/slean-tactic/src/meta/tactic/repeat.rs` | 0 | 35 | 1.6 | 23 |
| monad-generic (tactics) | Lean.Meta.Tactic.Lets | tactics | yes | `crates/slean-tactic/src/meta/tactic/lets.rs` | 0 | 962 | 1.7 | 583 |
| extension table | Lean.ScopedEnvExtension | olean/db | yes | `crates/slean-env/src/scoped_env_extension.rs` | 0 | 362 | 2.1 | 174 |
| parser grammar (generated) | Lean.Parser.Level | runtime | yes | `crates/slean-grammar/src/level.rs` | 0 | 31 | 0.3 | 94 |
| grind solver | Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr | kernel | yes | `crates/slean-grind/src/arith/cutsat/dvd_cnstr.rs` | 0 | 1860 | 2.8 | 664 |

## Specs

`cargo xtask spec-check` (specs/README.md): requirements per spec, how many a test, command, corpus or CI step verifies, how many only a review covers, how many are still open, and the code's `spec NNN FR<n>` citations.

| spec | status | owner | requirements | verified | review only | open | citations |
|---|---|---|--:|--:|--:|--:|--:|
| 001-compatibility | Active | coordinator, oracle | 10 | 10 | 0 | 0 | 14 |
| 002-port-structure | Active | coordinator, frontend, IR | 15 | 13 | 2 | 0 | 46 |
| 003-memory-safety | Draft | frontend (core API), every crate owner | 12 | 8 | 0 | 4 | 43 |
| 004-gates | Active | oracle | 13 | 11 | 2 | 0 | 61 |
| 005-benchmarks | Active | oracle | 8 | 6 | 2 | 0 | 12 |
| 006-project-rules | Active | coordinator | 8 | 0 | 8 | 0 | 0 |
| 009-panics | Draft | frontend | 5 | 2 | 3 | 0 | 2 |
| 010-runtime | Active | runtime | 11 | 10 | 1 | 0 | 27 |
| 011-import-images | Active | runtime | 7 | 7 | 0 | 0 | 11 |
| 013-exact-kernel | Active | kernel | 8 | 7 | 1 | 0 | 5 |
| 014-fast-kernel | Active | kernel perf | 8 | 8 | 0 | 0 | 9 |
| 015-interpreter-jit-aot | Draft | IR | 6 | 3 | 0 | 3 | 0 |
| 016-generator-glue | Draft | IR | 25 | 23 | 1 | 1 | 80 |
| 017-olean-environment | Active | olean/db | 7 | 7 | 0 | 0 | 25 |
| 018-database | Active | olean/db | 7 | 7 | 0 | 0 | 8 |
| 019-compiler | Draft | IR | 4 | 1 | 0 | 3 | 7 |
| 020-type-classes | Draft | elaborator core | 9 | 8 | 0 | 1 | 0 |
| 021-monad-runtime | Active | elaborator core | 10 | 10 | 0 | 0 | 30 |
| 022-tactic-framework | Draft | tactics | 11 | 9 | 0 | 2 | 8 |
| 023-elaborator | Draft | frontend | 5 | 3 | 2 | 0 | 4 |
| 024-parser | Draft | runtime | 10 | 7 | 1 | 2 | 20 |
| 025-grind-sym | Draft | kernel | 10 | 8 | 1 | 1 | 11 |
| 026-views | Draft | frontend | 9 | 6 | 1 | 2 | 78 |
| 027-meta-core | Draft | elaborator core | 4 | 4 | 0 | 0 | 1 |
| 030-incremental-build | Draft | build | 10 | 8 | 0 | 2 | 28 |
| 031-lake | Active | build | 16 | 16 | 0 | 0 | 32 |
| 040-oracle-harness | Active | oracle | 19 | 19 | 0 | 0 | 19 |
| **all** | | | **267** | **221** | **25** | **21** | **581** |

## Unsafe code

`cargo xtask unsafe-report` per crate (SAFETY.md, spec 003): `unsafe` blocks against the crate's budget (the blocks it may hold), and its `unsafe fn`s. Tier 1 holds hand-written `unsafe` with a SAFETY comment on each block; a pending budget may only go down (to tier 1 once audited, or to `forbid` at zero); tier 3 is `#![forbid(unsafe_code)]`. `cargo xtask unsafe-report --check` enforces the budgets in CI and pre-push.

| crate | tier | unsafe blocks | unsafe fns | budget | under budget by |
|---|---|--:|--:|--:|--:|
| lean-abi | pending | 48750 | 30057 | 48751 | 1 |
| lean-abi-gen | pending | 17 | 2 | 26 | 9 |
| lean-calls | 2 (glue) | 0 | 0 | — | — |
| lean-containers | 3 (forbid) | 0 | 0 | 0 | 0 |
| lean-glue | 2 (glue) | 0 | 0 | — | — |
| lean-obj | 1 | 122 | 20 | 122 | 0 |
| lean-obj-macros | — | 21 | 5 | — | — |
| lean-types | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-build | pending | 1 | 0 | 1 | 0 |
| slean-cli | pending | 4 | 4 | 4 | 0 |
| slean-compiler | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-core | pending | 119 | 108 | 119 | 0 |
| slean-coverage | 1 | 7 | 3 | 7 | 0 |
| slean-data | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-db | pending | 5 | 0 | 5 | 0 |
| slean-elab | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-env | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-export | pending | 3 | 0 | 3 | 0 |
| slean-frontend | pending | 94 | 29 | 94 | 0 |
| slean-grammar | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-grind | pending | 0 | 0 | 3 | 3 |
| slean-hooks | pending | 46 | 33 | 46 | 0 |
| slean-image | pending | 12 | 11 | 12 | 0 |
| slean-ir | pending | 89 | 29 | 89 | 0 |
| slean-kernel | 1 | 11 | 4 | 11 | 0 |
| slean-kernel-lean | pending | 176 | 25 | 176 | 0 |
| slean-lake | pending | 1 | 0 | 362 | 361 |
| slean-lean-core | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-leanobj | pending | 262 | 153 | 262 | 0 |
| slean-linter | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-meta | pending | 0 | 0 | 324 | 324 |
| slean-olean | pending | 16 | 0 | 16 | 0 |
| slean-olean-abi | pending | 58 | 39 | 58 | 0 |
| slean-oracle | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-parser | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-pp | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-record | pending | 30 | 20 | 30 | 0 |
| slean-rt | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-rt-core | pending | 944 | 855 | 944 | 0 |
| slean-rt-std | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-server | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-simp | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-sym | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-tactic | 3 (forbid) | 0 | 0 | 0 | 0 |
| slean-term | 1 | 37 | 6 | 37 | 0 |
| **all** | | **50825** | **31403** | | |

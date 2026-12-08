# Plan

Target: Lean v4.36.0 (lean4 tag `v4.36.0`, Mathlib tag `v4.36.0`). Move to v4.37.0 when it is released.

Work is split into tracks. Each track owns its crates and has milestones. The reference Lean is the oracle for every milestone that claims compatibility.

## Wave 1 (from week 1)

### Kernel: `slean-term`, `slean-export`, `slean-kernel`, `slean check`
- **K1.** Correct verdicts on every Lean Kernel Arena test. Accepts all 20 lean-bench exports and the arena's Mathlib export.
- **K2.** Faster than every arena checker on the Mathlib export and the lean-bench exports, in both instructions and wall time. A 19-minute `decide`-heavy proof checks in under 20 s.
- **K3.** A kernel API for the frontend, sharing the term store with `slean-db`.

### Runtime: `slean-rt`
- **R1.** Object model, allocator, reference counting, closures, thunks, arrays, strings, Nat/Int bignums and basic IO, binary-compatible with Lean v4.36.0's `lean.h`. Small programs compiled by Lean link against slean-rt and run correctly.
- **R2.** Tasks, promises and threads; full IO; compacted regions (.olean data); share-common. Lean's whole standard library and frontend linked on slean-rt.
- **R3.** Heap images: snapshot an object graph, such as a fully imported environment, and map it back instantly.

### Frontend: `slean-frontend`, `slean-cli`
- **F1.** An inventory of every C/C++ function that Lean v4.36.0's Lean code relies on, with an owner for each. A Rust-driven build that compiles Lean's generated C against slean's `lean.h`.
- **F2.** `slean` elaborates lean-bench's core programs and Lean's own test suite with output identical to Lean v4.36.0.
- **F3.** `slean` builds Mathlib v4.36.0 with exports identical to Lean v4.36.0.

### IR: `slean-ir`
- **I1.** IR loader and interpreter, replacing Lean's C++ interpreter, passing Lean's interpreter tests.
- **I2.** Native compilation of IR (Cranelift), cached per platform, so Mathlib's tactics and initializers run natively.

### Olean and database: `slean-olean`, `slean-db`
- **O1.** Decode every .olean of Lean v4.36.0 and Mathlib v4.36.0 into `slean-term`, with declarations identical to `leanexport`'s output.
- **O2.** `slean check --olean` re-verifies all of Mathlib from its .olean files with `slean-kernel`, in parallel.
- **O3.** A knowledge database for Mathlib that opens in under 100 ms, with lazy lookups and prebuilt indexes; it becomes the frontend's import path.

### Oracle: `slean-oracle`, `xtask`, CI
- **Q1.** `cargo xtask oracle <corpus>` runs Lean v4.36.0 and slean on a corpus and diffs messages and per-declaration exports. The corpora are Lean's test suite, lean-bench, Mathlib, a GRH formalization and the kernel arena. Fast GitHub Actions CI.
- **Q2.** Per-commit performance tracking (instruction counts) against Lean v4.36.0, published in the repository.

## Wave 2 (from week 2–3)

### Build: `slean-build`
Lake-compatible builds on slean, plus:
- statements-first scheduling
- the shared proof cache
- the resident build server
- distribution across machines

### Elaborator core
Rust implementations of the elaborator's hot paths behind the same Lean API, using interned terms:
- whnf and definitional equality
- instantiating metavariables
- type class resolution
- discrimination trees
- simp rewriting

## Rough timeline

| Weeks | Milestones |
|---|---|
| 1 | K1, R1, F1, I1 started, O1, Q1 |
| 2 | K2, R2, O2, Q2; wave 2 starts |
| 3–4 | F2, O3, R3, I2 |
| 4–6 | F3; build server and proof cache; elaborator core; published speed comparison with Lean |

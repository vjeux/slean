**ID**: `039-parallel-elaboration` · **Created**: 2026-12-14 · **Status**: Active · **Decider**: vjeux · **Owner**: elaborator core · **Builds on**: spec 001, spec 010, spec 021

# Parallel elaboration within a file

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean elaborates a file's commands one after the other on one thread, and with `Elab.async` (on by default for `lean` on a file) it moves a single theorem's proof to a task: the main thread commits the theorem's statement and goes on to the next command while the proof is elaborated, kernel-checked and its messages and info trees reported when the task ends. How far a file's elaboration spreads over cores is bounded by what stays on the main thread. This spec records how a file's elaboration scales, what can and cannot move to proof tasks, and what was measured and not landed, so that a change keeps everything a user sees: the messages, their order, the fresh names later commands draw and the `.olean`'s meaning stay Lean's: the messages, their order, the fresh names later commands draw and the `.olean`'s meaning stay Lean's.

## Terms

- **Main thread**: the thread that runs a file's command loop.
- **Proof task**: a snapshot task (`wrapAsyncAsSnapshot`) that elaborates a declaration's body on another thread, its messages and info trees reported through the snapshot tree, in command order.

## Requirements

- **FR1 — Scaling is measured, not assumed.** *(review)* A change to what runs in proof tasks or how they share data MUST come with the wall time and the CPU time (instructions and cycles where wall time is noisy) of `lean -j1/4/8/16` on large single files (Mathlib's `Order/Filter/Basic`, `Analysis/SpecialFunctions/Trigonometric/Basic`, `Data/List/Basic`, `Order/Basic`, with `SLEAN_PROOF_CACHE=0`), on and off on the same binary, on one machine, and MUST NOT land without a measured gain.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: each change's commit message carries the FR1 measurements` | review |

## Decision log

### DEC-1 — Profiling and widening `Elab.async`

vjeux approved, Dec 14 2026 (relayed by the coordinator): profile intra-file scaling, eliminate atomic reference-count contention in proof tasks, and run more declarations asynchronously (Prop-typed `example`s, Prop-valued instances, `decreasing_by` obligations), keeping diagnostics, the oracle corpus and ide-smoke unchanged. The first profile (Mathlib v4.36, proof cache off, Dec 14) found the main thread bounding the files at 1.3x to 3.6x by `-j8` (`-j1`/`-j16` wall seconds: Order/Filter/Basic 3.68/1.77, Trigonometric/Basic 6.16/1.69, Data/List/Basic 3.99/1.36, Order/Basic 2.89/2.25; stock 4.09/1.84 and 7.95/2.49 on the first two): start-up, the time between commands, attributes that need the proof (Mathlib's `to_dual` translation, 341 ms of Order/Basic's main thread) and synchronous commands (instances, abbreviations, definitions). Atomic count updates (the `lock` instructions in `lean_dec_ref_cold`, the multi-threaded increments) were about 4% to 8% of the proof tasks' CPU.

### DEC-2 — Examples and Prop-valued instances stay synchronous

Running a Prop-typed `example`'s body in a proof task (implemented and measured Dec 14: the main thread's share of an `omega` example went from 37 ms to 16 ms) is not output-compatible with Lean, which elaborates examples synchronously: the body draws its fresh names in the task, so the command's name generator no longer advances as Lean's does, and every later fresh name moves (tests/lean/elab/meta_cache_env_reset.lean prints `ngen 813/844/871` where Lean prints `818/849/880`: spec 001 FR1, FR3); and its `reportDiag` ran in the task, printing a `[diag]` report Lean does not (tests/lean/meta/native_eval_diag.lean). The main thread cannot advance its generator by the names a body has not drawn yet, so no example and no Prop-valued instance (which Lean also elaborates synchronously) moves to a task. Lean's own theorems are asynchronous in Lean too, which is why their tasks match.

### DEC-3 — Freezing the proof task's environment: measured, not landed

Freezing (spec 010 FR17's sticky counts) the environment `elabAsync` captures, in a batch elaboration, before the proof task starts: on Mathlib v4.36 at `-j16` (main dddb88f9a, proof cache off, three runs each on and off on one binary, load 14 on 40 cores, Dec 15) the cycles were unchanged on Trigonometric/Basic (19.8 G against 19.7 G) and Order/Filter/Basic (10.9 G against 11.0 G) and 3% lower on Data/List/Basic (13.9 G against 14.3 G), wall times equal within noise. The imported environment is already persistent (`finalizeImport`'s `markPersistent` under `leakEnv`), so the counts the tasks contend on are the file's own objects; freezing them gains too little to keep the code (origin/wip/elab-async-freeze holds it).

### DEC-4 — Code generation stays a chain, and `Elab.async false` stays synchronous

With `Elab.async`, `compileDecls` already runs the compiler off the main thread: `promiseChecked` hands the main thread an environment to go on with, and the compiler runs in a task over the checked environment, each declaration's task after the previous one's. lean-bench's `core` files set `Elab.async false`; flipping that one line, measured at `-j16` (load 17 on 40 cores, Dec 15): Codegen.lean 25.7 s to 19.7 s (its 6.2 s of compiler work moving to one worker, the main thread left with 11.9 s), Deriving.lean 16.7 s to 12.7 s (3.2 s of compiler work; main thread 8.7 s). The chain of compiler tasks is shorter than the main thread on both, so compiling independent declarations concurrently (branching the checked environment per declaration and merging the compiler's extension entries in declaration order) would shorten the chain and not the file. And slean does not compile asynchronously under `Elab.async false`: the option asks for synchronous elaboration, and lean-bench sets it so that single-threaded elaboration is compared with Lean's (the coordinator, Dec 15). The main thread's own elaboration is the lever.

## Open questions

- **OQ1 — The main thread.** What a file's main thread spends between and inside commands (start-up, the command loop, attributes that need the proof, large definitions' elaboration) and which of it can shrink without changing what later commands see.

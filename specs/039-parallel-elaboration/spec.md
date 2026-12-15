**ID**: `039-parallel-elaboration` · **Created**: 2026-12-14 · **Status**: Active · **Decider**: vjeux · **Owner**: elaborator core · **Builds on**: spec 001, spec 010, spec 021

# Parallel elaboration within a file

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean elaborates a file's commands one after the other on one thread, and with `Elab.async` (on by default for `lean` on a file) it moves a single theorem's proof to a task: the main thread commits the theorem's statement and goes on to the next command while the proof is elaborated, kernel-checked and its messages and info trees reported when the task ends. How far a file's elaboration spreads over cores is bounded by what stays on the main thread. This spec widens what runs in tasks beyond Lean's single theorems, and makes the tasks cheaper, without changing anything a user sees: the messages, their order, the `.olean` and the info trees stay Lean's.

## Terms

- **Main thread**: the thread that runs a file's command loop.
- **Proof task**: a snapshot task (`wrapAsyncAsSnapshot`) that elaborates a declaration's body on another thread, its messages and info trees reported through the snapshot tree, in command order.

## Requirements

- **FR1 — A Prop-typed `example` is elaborated asynchronously.** *(DEC-1)* With `Elab.async`, a single `example` whose elaborated type is a proposition and has no metavariables MUST be elaborated as a theorem's proof is: its header on the main thread, its body, kernel check and diagnostics in a proof task whose info trees fill a hole of the main info tree. Nothing of it reaches the environment (an `example` adds nothing). Its messages, their order, what `#guard_msgs` reads of it, and the examples that stay synchronous (data-typed ones, a type with holes) MUST be Lean's. `SLEAN_OFF=async-examples` turns it off.
- **FR2 — A proof task's environment is frozen in a batch elaboration.** *(spec 010 FR17)* In a batch elaboration (`lean` on one file), the environment a proof task captures MUST be frozen (sticky counts) before the task starts, so that the main thread and the proof tasks taking and dropping references to it touch no count's cache line. A long-lived process (the language server and its file workers, a `--run` script) MUST NOT freeze, as it would keep every version. `SLEAN_OFF=async-freeze` turns it off.
- **FR3 — Scaling is measured, not assumed.** *(review)* A change to what runs in proof tasks or how they share data MUST come with the wall time and the CPU time (instructions and cycles where wall time is noisy) of `lean -j1/4/8/16` on large single files (Mathlib's `Order/Filter/Basic`, `Analysis/SpecialFunctions/Trigonometric/Basic`, `Data/List/Basic`, `Order/Basic`), on and off on the same binary, on one machine.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle slean-tests` on tests/lean/elab/async_examples.lean (passing, failing and `#guard_msgs`-wrapped Prop examples, theorems between them, a data-typed example, a type with a hole); `oracle lean-tests` (the corpus's examples) | integration |
| FR2 | review: the freeze runs only when `slean_rt::init::batch_elaboration` holds; the same binary with `SLEAN_OFF=async-freeze` gives the same output, and its cycles are compared on the FR3 files | review |
| FR3 | review: each change's commit message carries the FR3 measurements | review |

## Decision log

### DEC-1 — Widening `Elab.async` beyond Lean's single theorems

vjeux approved, Dec 14 2026 (relayed by the coordinator): profile intra-file scaling, eliminate atomic reference-count contention in proof tasks, and run more declarations asynchronously (Prop-typed `example`s, Prop-valued instances, `decreasing_by` obligations), keeping diagnostics, `.olean` parity, the oracle corpus and ide-smoke unchanged. The first profile (Mathlib v4.36, proof cache off, Dec 14) found the main thread bounding the files at 1.3x to 3.6x by `-j8`: start-up, the time between commands, attributes that need the proof (Mathlib's `to_dual` translation) and synchronous commands (instances, abbreviations, definitions); atomic count updates were about 8% of the proof tasks' CPU. Examples come first: nothing reads an example's proof, and the environment keeps nothing of it, so running its body in a task changes no other command.

## Open questions

- **OQ1 — Prop-valued instances.** An instance is a definition: running its body in a task needs `addConstAsync` with a definition's kind and a committed value byte-identical to the synchronous one.

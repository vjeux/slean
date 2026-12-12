**ID**: `034-repl-compat` · **Created**: 2026-12-12 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 001, spec 032, spec 033

# REPL compatibility

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Most AI provers drive Lean through the community REPL (leanprover-community/repl), a Lean program that reads JSON commands on stdin and writes JSON responses: commands run on an environment id, `sorry`s come back with their goals, tactics run on proof-state ids, and environments and proof states can be pickled to files. Harnesses keep pools of REPL processes (the Kimina Lean Server, DeepSeek-Prover's and Goedel-Prover's checkers), each holding its own imported Mathlib and checking one proof at a time. `slean repl` speaks the same protocol, implemented in Rust in slean, and is 100% API compatible with it: a harness switches by changing the binary it starts, with no change to its client. Beneath the protocol it can use what slean already has: imported environments shared by reference (spec 033), proof-state snapshots (spec 032) and process isolation (spec 033 FR6). Work on it starts after the all-Rust finish line (spec 002 DEC-9).

## Terms

- **Reference REPL**: leanprover-community/repl at the commit that builds on Lean v4.36.0, built with stock Lean v4.36.0 against the same Mathlib.

## Requirements

- **FR1 — Same protocol.** `slean repl` MUST accept every input the reference REPL accepts: commands (`cmd`, with or without `env`), file mode (`path`), tactic mode (`tactic` with `proofState`), environment and proof-state pickling and unpickling, and every option field. For every input it MUST write what the reference REPL writes, byte for byte: field names and order, message text and positions, `sorry`s and their goals, tactic results, ids, and the responses to malformed or invalid input.
- **FR2 — Same ids and states.** Environment and proof-state ids MUST be assigned as the reference REPL assigns them, and a command or tactic run on an id MUST see the state the reference REPL gives it on the same input sequence.
- **FR3 — Interchangeable pickles.** A file pickled by the reference REPL MUST unpickle in `slean repl` to the same state, and a file pickled by `slean repl` MUST unpickle in the reference REPL.
- **FR4 — Extensions only by opt-in.** Anything beyond the reference API (the extensions FR7–FR11) MUST be off by default and enabled only through fields the reference REPL does not define, all under one top-level key, `slean`, in requests and responses, so that every reference input keeps its reference output and no future reference field can collide with them.
- **FR5 — Differential testing.** Compatibility MUST be checked by running the same inputs through the reference REPL and `slean repl` and comparing their outputs byte for byte: the reference REPL's own test suite, recorded sessions from real harnesses, and generated inputs (malformed JSON, unknown fields, invalid or stale ids, empty and very large inputs). Any difference fails.
- **FR6 — Faster through the same API.** On the same protocol and inputs, `slean repl` SHOULD check each proof faster and with less memory than the reference REPL on stock Lean, as measured in lean-bench: through slean's elaboration and kernel, its import images (mapped files, so a pool of processes shares one copy of the imported modules), and, when a client sends several requests before reading the responses, by checking requests that do not depend on each other's results in parallel while writing the responses and assigning ids in input order, as sequential processing would.
- **FR7 — Tactic batches.** A request naming one proof state and a list of tactics MUST run each tactic from that same proof state, in parallel, and return one result per tactic in list order, each identical to the response a separate tactic-mode request for that tactic would get, with new proof-state ids assigned in list order.
- **FR8 — Command batches.** A request carrying a list of commands, each with its own `env`, MUST check them in parallel and return one result per command in list order, each identical to the response the command would get as its own request, with new environment ids assigned in list order.
- **FR9 — Time limits.** A request (or a batch item) given a wall-clock limit MUST, once it runs longer, be stopped and answered with a timeout error, and the session with its existing environments and proof states MUST stay usable.
- **FR10 — Cheat checks.** When asked, a response MUST add, for the declarations the request added: the axioms they depend on beyond `propext`, `Classical.choice` and `Quot.sound` (spec 033 FR8), the result of replaying them through the kernel (spec 033 FR9), and whether they depend on a `sorry` that drew no warning (spec 033 FR10).
- **FR11 — Crash isolation.** When enabled, a command or tactic that crashes the checker or goes over a memory limit MUST be answered with an error response for that request instead of ending the process, and the session's other environments and proof states MUST stay usable.

**Extension API.** The extensions' fields (FR4). A request's `slean` object holds them; a request without one, or with an empty one, is a reference request and gets the reference response. A field `slean repl` does not know, or one of the wrong type, gets `{"message": "slean: …"}`.

*Tactic batch (FR7):* `{"proofState": n, "slean": {"tactics": ["t₁", …, "tₖ"]}}` is answered with `{"slean": {"results": [r₁, …, rₖ]}}`, each `rᵢ` the response `{"tactic": "tᵢ", "proofState": n}` would get (an error response included), the new proof states numbered as if the k requests had come one after the other in list order. An unknown `n` gets the reference's `{"message": "Unknown proof state."}`.

*Command batch (FR8):* `{"slean": {"commands": [c₁, …, cₖ]}}`, each `cᵢ` a command request object (`cmd`, `env`, and the options), is answered with `{"slean": {"results": [r₁, …, rₖ]}}`, each `rᵢ` the response `cᵢ` would get as its own request, the new environments and proof states numbered as if the k requests had come one after the other in list order. The items run in parallel except one naming an environment that an earlier item of the batch makes, which runs once that item is recorded. An item that is not a command object gets the reference's decoding message as its result, and an item whose own request would end the session gets `{"message": "uncaught exception: …"}` instead.

*Time limit (FR9):* `"slean": {"timeoutMs": t}` on a command or tactic request, or on a batch for each of its items, stops an item still running after t milliseconds (a tactic through the cancellation token of its core context, a command through those of the language processor's snapshots; one that does not stop within a second, or a command still importing, is abandoned and keeps its thread) and answers it with `{"message": "slean: the request ran longer than its time limit of t ms and was stopped", "slean": {"timeout": true}}`; it records nothing, so later requests see the ids they would see without it.

*Cheat check (FR10):* `"slean": {"cheatCheck": true}` on a command request, or on a command batch for each of its commands, adds `"slean": {"declarations": […], "axioms": […], "kernel": k, "hiddenSorry": b}` to the response: the declarations the command added, sorted by name; the axioms they depend on beyond `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` is left to the `declaration uses 'sorry'` warning and to `hiddenSorry`); `k`, the kernel's verdict on replaying them into the environment the command ran on, `null` when it accepts them all and its error otherwise; and `b`, whether one of them depends on `sorryAx` although the command reported no error and no `sorry` warning, as a proof through a lemma that an earlier request proved with `sorry` does.

*Crash isolation (FR11):* a request carrying `"slean": {"isolate": true}`, or `"slean": {"memoryLimitMb": m}` (which implies it), that kills its checker (an abort, a stack overflow, a segmentation fault, a panic in ported code, an exit from `#eval`) or, with `memoryLimitMb`, whose checker's private memory goes over m MiB, is answered with `{"message": "slean: the request crashed its checker (…); the session goes on without it", "slean": {"crash": true}}` or `{"message": "slean: the request went over its memory limit of m MB; …", "slean": {"memoryLimit": true}}`, and the session goes on with the environments, proof states and ids it would have without the request. A request without them that kills its checker ends the session as it ends the reference REPL's (the same output, exit code or signal).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `repl_get_lines_reads_queries_as_the_reference`; `xtask repl diff --candidate "<slean>/bin/lean repl"` | unit, integration |
| FR2 | `xtask repl diff` (every reference test and generated session chains ids) | integration |
| FR3 | `xtask repl diff --suites pickles` (each side reads both sides' pickles) | integration |
| FR4 | `xtask repl diff` (no reference input carries `slean`; the extension requests in `--suites extensions`) | integration |
| FR5 | `repl_diff_generated_inputs_cover_the_edge_cases`, `repl_diff_reports_differing_outputs`; `xtask repl diff` | unit, integration, corpus |
| FR6 | TODO | integration |
| FR7 | `xtask repl diff --suites extensions` (each batch result against its tactic sent alone to the reference, and the ids after the batch) | integration |
| FR8 | `xtask repl diff --suites extensions` (each batch result against its command sent alone to the reference, an item on an environment of the batch, and the ids after the batch) | integration |
| FR9 | `xtask repl diff --suites extensions` (a tactic and a command of seconds given 300 ms, alone and in a batch, the ids after them, the session time) | integration |
| FR10 | `xtask repl diff --suites extensions` (a theorem, an axiom, a `sorry`, a proof through a `sorry` lemma, and a declaration added without the kernel: each response against the reference's without the check, and the expected report) | integration |
| FR11 | `xtask repl diff --suites extensions` (an isolated exit from `#eval`, stack overflow and allocation over its memory limit, and the ids after each); `--suites generated` (`process-exit`: an exit from `#eval` without isolation ends the session as the reference's) | integration |

## Decision log

### DEC-1 — A Rust REPL in slean, 100% API compatible with the community REPL

vjeux, Dec 12, agreed to a REPL-compatible mode in slean for right after the all-Rust finish line ("Yes, this seems like something we should have") and asked: "Can you make sure we are 100% api compatible." Why: the REPL's own logic is a thin layer over the elaborator, which in slean is already Rust, so the gain is in what runs beneath the protocol (one shared imported environment instead of one Mathlib per process, proof-state snapshots, isolation), and harnesses adopt it only if it needs no client change. Rejected: a new protocol, which every harness would have to adopt; rewriting the thin layer for speed alone, which gains little. Dec 12, 2026.

### DEC-2 — Five opt-in extensions

The coordinator, Dec 12, answering whether the API needs changes to get slean's full benefit: the speed and memory gains (FR6) come through the unchanged protocol, and the rest needs optional additions, off by default (FR4): tactic batches from one proof state (FR7), command batches (FR8), per-request time limits (FR9), cheat checks (FR10) and crash isolation (FR11). vjeux, Dec 12: "Yes, list them in the REPL spec". Why: a harness gets the speed and memory gains by switching binaries, and the parallel and tree-search gains with small client changes, without giving up byte-for-byte compatibility on reference inputs. Rejected: changing the reference requests' behavior (breaks FR1); returning errors instead of crashing by default (the reference REPL's process ends, so it would differ). Dec 12, 2026.

### DEC-3 — Every request through a worker process, isolation per request

perf-snapshot, Dec 12, implementing FR11: `slean repl` checks requests in a worker process (`slean repl --worker`) behind one that runs no Lean code and only reads requests as `getLines` does, forwards them and copies the responses. An isolated request (FR11) that kills the worker is answered with an error, and a new worker replays the session's earlier requests (those not stopped at a time limit) to rebuild its environments and proof states with the same ids. Why: a process cannot outlive its own crash, so the session's state must live, from the first request on, in a process that a crash can take down without taking down the session; replaying is the only way to rebuild Lean state in a new process without pickling every environment. It keeps FR4: the opt-in is a request field, and a request without it that kills the worker ends the session exactly as the reference's (same output, exit code or signal). Cost, same machine: 0.018 G instructions (0.7% of a one-command session) and a 29 MB front process whose pages are mostly the shared executable's. Rejected: `--isolate` on the command line (outside the `slean` key, against FR4); isolating in-process with `catch_unwind` (aborts and stack overflows cannot be caught, and a panic in ported code aborts at the export boundary); pickling the state after each request (every request pays for the rare crash). Dec 12, 2026.

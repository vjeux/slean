**ID**: `032-proof-state-snapshots` · **Created**: 2026-12-11 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 001, spec 002, spec 003

# Proof-state snapshots for parallel tactic search

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

An AI prover that tries N candidate tactics on a `sorry` today re-elaborates the whole file N times, each run reloading the imports (gigabytes with Mathlib) and replaying the file's prefix. slean's language server already holds the elaborated file. The file worker can capture the proof state at a tactic position once, then evaluate many candidates on it in parallel inside the same process: every branch shares the immutable environment by reference and builds only the small states a candidate changes. A candidate that leaves goals yields a child snapshot, so a client can drive recursive tree search or MCTS. Lean's own methods are unchanged; the snapshot methods live under `$/slean/` and are additions (spec 001). The idea and the measurements that motivated it come from "Keep the Proof State Live" (arXiv:2605.25556) and `A2DR1/Lean_Snapshot`. The code is slean-lean's `server::snapshot_rpc` (server) and `engines/slean-db/src/snapshot_client` (`slean snapshot`, `cargo xtask snapshot`).

## Terms

- **Snapshot**: a captured proof state. It holds Lean's monad states for a tactic block: `Core`, `Meta` and `Term` contexts and states, plus the goal list.
- **Candidate**: a tactic text evaluated on a snapshot.
- **Closed**: a candidate proved every goal of its snapshot (FR8).
- **Hole**: a `sorry` token of a file.

## Requirements

- **FR1 — Methods.** The file worker MUST answer the JSON-RPC requests `$/slean/snapshotPing`, `$/slean/snapshotCapture`, `$/slean/snapshotBranch` and `$/slean/snapshotRelease` with the parameters and results of FR2-FR4. The watchdog's `initialize` result MUST advertise them as `capabilities.experimental.sleanSnapshotRpc: true`, beside Lean's own experimental capabilities. Every other method MUST behave as in Lean v4.36.0. `snapshotPing` reports `protocol` (1), `server`, `methods`, `workerThreads` and, from a worker, its table (FR5).
- **FR2 — Capture.** `snapshotCapture {textDocument|uri, line, character | position, timeoutMs?}` MUST reuse the worker's elaboration of the document: its command snapshots and info trees, with no re-elaboration. It takes the smallest term-mode `sorry` written at the LSP position (`InfoTree.smallestInfo?` over canonical `sorry` terms: `:= sorry`, or `exact f sorry` inside a tactic block), with one goal: a fresh synthetic opaque metavariable of the `sorry`'s expected type, or of its own type when it has none, in its local context. Otherwise it takes the tactic goals `findGoalsAt?` shows at the position: at the start of a tactic, the goals before it. It stores them as a snapshot under a fresh id and returns `{snapshotId, goals, holeKind, version, envBeforeDeclaration, elapsedMs}`, where `holeKind` is `tactic` or `term`. A position with neither MUST be an invalid-params error. `timeoutMs` bounds the wait for the elaboration to reach the position.
- **FR3 — Branch.** `snapshotBranch {textDocument|uri, snapshotId, candidates, parallel?, maxParallel?, timeoutMs?, maxHeartbeats?, kernelCheck?, keepChildren?, goalIndex?}` MUST evaluate each candidate as follows. The candidate is parsed in the snapshot's environment: a candidate of one line as a tactic (category `tactic`, else as the parenthesized sequence `(…)`), a candidate of several lines as a tactic block (the body of `by`, so a line at the block's column, a `·` bullet included, starts a new tactic) and run with `Tactic.run` on the snapshot's goals (with `goalIndex`, on that goal alone, 0-based, an index past the goals being an invalid-params error), through `TermElabM.toIO` over the snapshot's states. A candidate MUST NOT change the snapshot, nor leave another candidate a fact it derived (`realizeConst`'s: each has a table of its own, slean-lean's `own_realizations`), so its result is independent of the other candidates, their order and `parallel`. With `parallel` (the default), the candidates MUST run on up to `maxParallel` (default: the machine's parallelism) tasks of the worker process's thread pool, at its highest priority, sharing the snapshot's environment by reference. Each candidate's result is `{candidate, ok, closed, remainingGoals, childSnapshotId?, messages, error?, kernelChecked?, elapsedMs}`, where `ok` means the candidate parsed, threw nothing and logged no error.
- **FR4 — Release.** `snapshotRelease {textDocument|uri, snapshotIds | all}` MUST free the listed snapshots (or every one) and report `{released, remaining}`. A released id MUST then be unknown (an invalid-params error).
- **FR5 — Bounded table.** Snapshot ids MUST be opaque, distinct between worker processes and never reused. A worker MUST hold at most `SLEAN_TUNE=snapshot-capacity` snapshots (default 1024), evicting the least recently used one first; a capture or branch counts as a use.
- **FR6 — Routing.** The watchdog MUST forward the methods to the file worker of `textDocument.uri` (or `uri`). It answers a `snapshotPing` that names no document itself. Any other request without a document MUST be an invalid-params error.
- **FR7 — Child snapshots.** A candidate that is `ok` and leaves goals MUST yield a child snapshot (unless `keepChildren` is false), returned as `childSnapshotId`. The child holds the candidate's final states: environment, name generator, metavariable context and pending elaboration problems. Branches on it continue as the next tactic of the block would. With `goalIndex`, the child holds that goal's remaining subgoals alone (the snapshot's other goals stay with the snapshot), the step of a search that works one goal at a time.
- **FR8 — Closed means proved.** A candidate MUST count as closed only if all of the following hold: it is `ok`, no goal remains, and the instantiated proof of every goal it worked on has no metavariable, uses no `sorryAx`, does not call the declaration's own auxiliary local (recursion, which is checked for termination only when the whole declaration elaborates), and does not mention the declaration being proved. The info tree's context is saved after the declaration is added to the environment (DEC-4). So a snapshot MUST run on the environment from just before the command whenever its goals mention only constants that environment has. Otherwise it runs on the info tree's environment with the declaration guarded.
- **FR9 — Kernel check.** With `kernelCheck` (the default), the constants a candidate added to the environment (a metaprogram's `addDecl`, perhaps under `debug.skipKernelTC`) MUST first be replayed through the kernel from the snapshot's environment (`Lean.Kernel.Environment.replay`), a failure making the candidate not closed ("kernel replay: …"), so that no proof rests on a declaration the kernel never checked; then the proof of each goal of a closed candidate MUST be abstracted over the goal's local context and type-checked by the kernel as a theorem (`addDeclCore`). A goal whose type is not a proposition (a data hole) MUST be checked as an opaque definition instead. A kernel rejection makes the candidate not closed, and its `error` MUST be what Lean says of the exception (`Kernel.Exception.toMessageData`). A proof the kernel cannot check in isolation (universe metavariables) reports `kernelChecked: false`. A proof that uses `sorryAx` through a declaration the candidate added (a metaprogram's `addDecl` of a `sorry` proof) MUST NOT count as closed either. A closed candidate's result MUST list in `axioms` the axioms its proof rests on beyond `propext`, `Classical.choice` and `Quot.sound` (`native_decide`'s, an axiom of the file).
- **FR10 — Limits.** Each candidate MUST run under its own heartbeat limit: `maxHeartbeats` thousands, default the snapshot's `maxHeartbeats` option, counted from the candidate's start. With `timeoutMs`, a candidate MUST be interrupted through `Core.Context.cancelTk?` once it has run that long. A candidate that exceeds a limit fails (`error`) and leaves the others unaffected. A candidate that does not stop within a second of its cancel token (pure code that never checks it, such as a `run_tac` loop) MUST be abandoned: the response reports it ("timeout: the candidate did not stop"), and a dedicated task takes over its worker's queue; the abandoned task keeps its thread and a core until it ends, which the process cannot force. Past a cap of such stuck candidates (half the machine's threads, `SLEAN_TUNE=snapshot-max-stuck` overrides it), the worker MUST be degraded: the candidates of the request not started yet are not run, and later branch requests are refused with an error telling the client to restart the file worker. Every capture, branch and ping response MUST carry `stuckCandidates` and `degraded`. Untrusted candidates (an RL policy's, which may spin forever) belong in `slean verify-batch` (spec 033), whose worker processes are killed on a wall-clock limit; the snapshot server shares one process across candidates and cannot kill one.
- **FR11 — Client.** `slean snapshot holes|search|repl` and the `slean-snapshot` crate MUST provide the protocol to programs. That covers LSP framing, a session with one open document, `sorry` holes with their LSP positions (outside comments and strings), and splicing a candidate into a hole with its later lines indented to the hole's column, as `(by …)` at a term-mode hole.
- **FR12 — Agreement with full-file elaboration.** For every candidate of `tests/snapshot/e2e.lean` and of the Mathlib benchmark, `closed` MUST equal the reference Lean's verdict on the file with the candidate spliced into the hole. That verdict is: no error in the hole's declaration, no `sorry` in the candidate, and no "declaration uses `sorry`" warning unless another hole of the declaration remains. The winners spliced together MUST elaborate without errors.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `snapshot_protocol_methods`; `xtask snapshot` | unit, integration |
| FR2 | `snapshot_protocol_capture_params`; `xtask snapshot` | unit, integration |
| FR3 | `a_candidate_sees_nothing_another_derived`; `snapshot_protocol_branch_params`; `snapshot_protocol_branch_threads`; `snapshot_protocol_candidate_json`; `xtask snapshot` | unit, integration |
| FR4 | `snapshot_protocol_release_params`; `snapshot_store_release_and_clear`; `xtask snapshot` | unit, integration |
| FR5 | `snapshot_store_ids_are_fresh_and_never_reused`; `snapshot_ids_of_two_sessions_differ`; `snapshot_store_evicts_least_recently_used`; `snapshot_store_stays_bounded`; `snapshot_store_capacity_from_env`; `xtask snapshot` | unit, integration |
| FR6 | `snapshot_protocol_uri`; `xtask snapshot` | unit, integration |
| FR7 | `xtask snapshot` | integration |
| FR8 | `xtask snapshot` | integration |
| FR9 | `xtask snapshot` | integration |
| FR10 | `xtask snapshot` | integration |
| FR11 | `snapshot_client_framing_round_trip`; `snapshot_client_finds_sorries`; `snapshot_client_utf16_columns`; `snapshot_client_splice_indents`; `snapshot_client_term_hole_text`; `snapshot_cli_args`; `xtask snapshot` | unit, integration |
| FR12 | `snapshot_bench_parses_lean_output`; `snapshot_bench_full_file_verdict`; `xtask snapshot` | unit, integration, corpus |

## Decision log

### DEC-1 — The perf-snapshot track

vjeux, Dec 11, approved ten port-independent optimization tracks, among them `perf-snapshot` for `FileWorker` proof-state snapshotting: "Yeah all of these look good, can you distribute it to either the agents working in the space or spinning up new agents" (spec 002 DEC-9, spec 006 DEC-4). Dec 11, 2026.

### DEC-2 — In the file worker, over LSP

The snapshots live in the file worker that already holds the elaborated document. Methods under `$/slean/` are additions that Lean's protocol leaves unused, routed by the watchdog like Lean's own document requests. A capture waits only for the snapshots up to its position. Rejected: a separate REPL process, which re-elaborates the file and duplicates the imports; and registering the methods as Lean request handlers, which is startup code owned by the port. Dec 11, 2026.

### DEC-3 — Lean's own monad stack, not a re-implementation

A snapshot is the state Lean elaborates a tactic block on, the model of the community REPL's `ProofSnapshot`. Candidates run through the same entry points the elaborator uses (`TermElabM.toIO`, `Tactic.run`, `evalTactic`), so every tactic, Mathlib's included, behaves as in a file. Error recovery stays on, as in a file; any logged error makes the candidate fail (FR3), so no candidate counts as closed by an error-recovery `sorry`. Dec 11, 2026.

### DEC-4 — The environment from before the command

`withSavedPartialInfoContext` (Lean/Elab/InfoTree/Main.lean) evaluates the context in a `finally` after the command's body. So the `ContextInfo` of every tactic in a theorem holds the environment with the theorem itself added, and with its attributes (`@[simp]`) applied. Elaborating candidates in that environment proves the theorem by itself (`exact foo`, `simp`, `exact?`), which a file never accepts. Snapshots therefore run on the environment the command started from, found by walking the document's command snapshots, when the goals need nothing the command added. Otherwise they keep the info tree's environment and reject proofs that mention the declaration (FR8). Dec 11, 2026.

### DEC-5 — Fresh heartbeats per candidate

Each candidate runs in its own `TermElabM.toIO`, which starts a heartbeat count. In a file, all of a declaration's tactics share one count from the declaration's start. A candidate that fits its own budget can therefore exceed the declaration's in a file when earlier steps used most of it. The per-candidate budget is what a search needs to compare candidates; `maxHeartbeats` lowers it. Dec 11, 2026.

### DEC-6 — Term-mode holes get a goal, candidates go back as `(by …)`

A term-mode `sorry` (`:= sorry`, `f sorry`) has no tactic information. Its info tree node, a `TermInfo`, carries the expected type and the local context. The capture makes the goal a tactic block would get there: a fresh synthetic opaque metavariable of that type in that context, the community REPL's treatment of such holes. A candidate tactic goes back into the file as `(by …)`, which is a term in any position, so the agreement with full-file elaboration (FR12) holds for term holes too. The capture reports `holeKind` so clients splice correctly. A term `sorry` wins over the tactic around it (`exact f sorry`): the hole is the token, and only a term fits there; the tactic `sorry` itself expands to a `sorry` term with synthetic positions, which the search skips. Rejected: answering term holes with an error (`:= sorry` sketches are common in proof-search datasets). Dec 12, 2026.

### DEC-7 — Advertised in `initialize`

Clients find the methods in the `initialize` result (`capabilities.experimental.sleanSnapshotRpc`), the place LSP gives extensions, without a round trip to `snapshotPing`; lean-bench's proof-search benchmarks check it. Lean's `ServerCapabilities.experimental?` is a fixed structure, so the watchdog adds the field to the result's JSON. Dec 12, 2026.

## Open questions

- **OQ2 — Recursive proofs.** Proofs by a recursive call are rejected (FR8) because termination is checked only for the whole declaration. Should a branch run that check for structural recursion?
- **OQ3 — Snapshots across processes.** Snapshots live and die with their file worker; pickling them would let a search survive a worker restart.
- **OQ4 — Sandboxing.** A candidate runs code with the server's privileges (`run_tac`, metaprograms), and one that never checks for cancellation keeps a thread until the worker restarts (FR10). Untrusted candidates belong in `slean verify-batch` (spec 033) inside a sandbox; the snapshot server is for trusted search over trusted tactics.

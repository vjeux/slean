# The REPL and proof-state snapshots

*Chapter 9, deep dive 4. Status: `slean repl` is a separate command that implements the community REPL's protocol, with the reference's responses as its target; its extensions are opt-in, under a top-level `slean` key in requests. slean's language server adds snapshot methods under `$/slean/`, which only clients that call them use.*

## Prover harnesses as clients

Machine provers do not edit files; they ask questions. A typical prover generates candidate proofs or tactics for a goal, sends each to a checker, and keeps the ones that work. Most such provers talk to Lean through the community REPL, and their harnesses keep pools of REPL processes. Each process holds its own elaboration state for the imported Mathlib, although processes can share the pages of mapped module files, and each checks one attempt at a time.

slean addresses this workload twice. `slean repl` implements the community REPL's protocol, so a harness switches by changing the binary it starts; beneath the protocol it can check independent requests in parallel. And slean's language server can capture a proof state once and try many tactics on it in one process.

## Compatibility with the reference REPL

The reference is the community REPL at the commit that builds on Lean v4.36.0, built with stock Lean against the same Mathlib. The target is that for every input the reference accepts, `slean repl` writes what the reference writes, byte for byte: field names and order, message text and positions, `sorry`s with their goals, tactic results, ids, and the responses to malformed or invalid input.

Three parts of the protocol need more than equal messages:

1. **Ids.** Environment and proof-state ids are assigned as the reference assigns them, in input order, and a command or tactic run on an id sees the state the reference gives it on the same input sequence. A proof-state id names a saved context, which can hold several goals.
2. **Pickles.** A file the reference pickled unpickles in `slean repl` to the same state. `slean repl` pickles in the reference's `.olean` format to a path ending in `.olean`, or to any path when `SLEAN_OLEAN=1` is set, and otherwise as a `.slean` file; it reads either format, as the file's first bytes name it, whatever the file's name.
3. **Extensions.** Anything beyond the reference protocol is off unless a request carries it under the `slean` key, a field the reference does not define.

## Pipelined requests

A client that waits for each response gets each request run as it comes. A client that sends several requests before reading the responses gives `slean repl` room to work ahead: a command on no environment or on an environment already recorded, or a tactic on a proof state already recorded, depends on no earlier pending request. Such requests are checked in parallel on the task pool, while the responses are written, and the ids assigned, in input order, as sequential processing would.

The dispatcher treats some requests as potentially effectful: those using `#eval`, `run_cmd` or `IO`, among other forms it recognizes, and pickles and batches. Each of these waits for every earlier request to be answered and runs alone, and nothing after it starts before it is done. The classification is a conservative scheduling rule over the forms it recognizes; it does not discover every effect of arbitrary Lean code, and it is not an isolation mechanism.

Two limits govern the parallel part:

```rust
// slean (Rust): crates/slean-driver/src/repl/pipeline.rs, the two limits, comments omitted
    let max_running = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(4);
    …
    let max_ahead = max_running * 128;
```

Both limits count the jobs started ahead on the task pool. At most one per core runs at once, and a job that is done but waits for its turn to be answered does not count; at most 128 per core are started and not yet answered. A request at the front of the queue that was not started ahead runs on the session's own thread.

The second limit decides how long one slow request at the head of the queue can idle the machine, since every response behind it waits for its answer.

> **Figure 9.10 — A slow request at the head of the queue** *(interactive)*
>
> - **Concept:** responses leave in input order, so the number of checks allowed to start ahead of the answers decides whether one slow request idles the cores.
> - **Initial state:** an illustrative timeline of 30 cores. Request 1 runs for 15 s; behind it, short requests of 0.26 s each start while a window of 8 per core, 240 checks, lasts. They finish in about 2 s, and 29 cores then sit idle until request 1 answers.
> - **Control:** one toggle, "window of 128 per core". On, the short requests keep starting until request 1 answers, and the 29 cores stay busy.
> - **Caption:** A window wide enough to cover the slowest request keeps the cores busy behind it.
> - **By hand:** 8 × 30 = 240 checks fit in the narrow window, and 240 × 0.26 s / 29 cores ≈ 2.2 s of work. In 15 s, 29 cores can run 15 × 29 / 0.26 ≈ 1,673 short checks, within the wide window of 128 × 30 = 3,840.

## Measurements on PutnamBench

PutnamBench's 672 problems, each tried with 8 tactics, make 5,376 attempts after one import. Over the whole workload, a build with the window of 8 per core kept 5.1 of 30 cores busy on average and took 276.84 s; a later build, with the window of 128 and also a change to heartbeat accounting, kept 18.4 busy and answered in 69.65 s, using 1,332 s of CPU. The reference REPL took 1,568.96 s, 22.5 times as long.

Of the 5,377 responses, the import's included, 5,363 were identical to the reference's. The other 14 are attempts at the 200,000-heartbeat limit: the reference reaches the limit in all 14, while slean reaches it at another point in 7 and, in the other 7, finishes the failing search within the limit. slean's heartbeat counts are not yet at parity with Lean's.

A single pipelined session is not a pool. In a separate run, 16 clients of one `slean repl --serve` took 151.50 s, 1,596 s of CPU and 13.11 GB of peak proportional memory, against 122.09 s, 1,085 s and 10.57 GB for 16 reference processes, with 5,380 of 5,392 responses identical.

*Measured on one machine, best of 2 alternating rounds, time after the import, as recorded in slean's change record for the window.*

## Extensions

The extensions, all requested under the `slean` key, cover what harnesses otherwise build around the REPL:

- **Tactic batches:** one proof state and a list of tactics, each run from that same state, in parallel, with one result per tactic in list order, each what a separate request would get.
- **Command batches:** a list of commands, each with its own environment, checked in parallel and answered in list order.
- **Time limits:** a request that runs past its wall-clock limit is cancelled through its cancellation tokens and answered with a timeout error. One that does not stop within a second, or a command still importing, is abandoned and keeps its thread; the session's environments and proof states stay usable.
- **Cheat checks:** for the declarations a request added, the axioms they depend on beyond the standard three, the result of replaying them through the kernel, and whether they depend on a `sorry` that drew no warning.
- **Crash isolation:** a separate opt-in mode. A request in it that kills its checker, or goes over a memory limit, is answered with an error, and the session goes on with the environments, proof states and ids it would have had without the request. Without the mode, such a crash ends the session as it ends the reference REPL's.

> **Core invariant:** responses leave in input order with the ids sequential processing assigns, and an extension changes only the requests that carry it.

## Proof-state snapshots

A prover that tries N candidate tactics on a `sorry` through files re-elaborates the whole file N times, each run reloading the imports and replaying the file's prefix. slean's language server already holds the elaborated file, so its file worker can capture the proof state at a position once and evaluate many candidates on it, in parallel, inside the same process. The idea, and the measurements that motivated it, come from work on snapshotting for tactic search in Lean 4.

Four methods carry it. `$/slean/snapshotCapture` takes the smallest term-mode `sorry` at a position, or the tactic goals at a position, from the worker's existing elaboration, with no re-elaboration, and stores them under a fresh id. `$/slean/snapshotBranch` runs a list of candidate tactics on a snapshot; `$/slean/snapshotRelease` frees snapshots; `$/slean/snapshotPing` reports the protocol and the worker's table. A worker keeps at most 1,024 snapshots by default, evicting the least recently used.

Candidates start from the snapshot's persistent states and never modify them, so for tactics whose effects stay inside Lean's state, a candidate's result does not depend on the other candidates, their order or the parallelism. A candidate that succeeds and leaves goals yields a child snapshot, unless the request turns that off.

Each candidate runs under its own heartbeat limit and optional time limit. One that does not stop within a second of being cancelled is abandoned, and past a cap of such stuck candidates the worker refuses further branching and asks the client to restart it.

> **Figure 9.11 — Branching from a captured proof state** *(static)*
>
> - **Concept:** candidates run in parallel on one captured state; a candidate that leaves goals becomes a snapshot of its own, so a client can search a tree.
> - **Content:** a root snapshot holding one goal, with four candidate edges below it: two drawn "closed" and marked `kernelChecked: true`, one "failed" with its error, and one "ok, goals remain" leading to a child snapshot with two goals, from which two more candidates branch.
> - **Caption:** Every branch starts from the same persistent states and builds only the states its candidate changes.
> - **By hand:** 4 candidates on the root plus 2 on the child are 6 tactic runs, against 6 elaborations of the whole file through files; the root and the child are 2 snapshots in the table of 1,024.

## Closed candidates and kernel checks

A candidate is *closed* only if it parsed, threw nothing, logged no error and left no goal, and the proof of every goal it worked on has no expression metavariable, uses no `sorry`, does not call the declaration's own recursive reference, and does not mention the declaration being proved. Candidates run on the environment from just before the command whenever the goals mention only constants that environment has; otherwise they run on the environment Lean's info tree saved, with proofs that mention the declaration rejected.

A kernel check, on by default, is reported separately, as `kernelChecked`. Constants the candidate added to the environment, through a metaprogram's `addDecl`, are first replayed through the kernel from the snapshot's environment, and a failure makes the candidate not closed. Then each goal's proof, abstracted over the goal's local context, is type-checked as a theorem, or as an opaque definition for a goal that is not a proposition, and a rejection makes the candidate not closed.

A proof that the kernel cannot check in isolation, such as one left with universe-level metavariables, gets no positive receipt: its result reports `kernelChecked: false`. A client that needs the kernel's assurance therefore requires `kernelChecked: true`, not only `closed`.

The result's `axioms` is a filtered report: the axioms the proof rests on beyond the standard three, with `sorryAx` handled separately. It is not an inventory or a certification of the imported environment, whose modules and axioms remain the client's own choice to trust.

## Limits

- **Heartbeat counts are not at parity.** Attempts near the heartbeat limit can end differently from the reference, as 14 of PutnamBench's 5,377 responses did.
- **Effects serialize the pipeline.** A request recognized as potentially effectful runs alone, and nothing after it starts early.
- **One session is not a pool.** In the measured 16-client run, one served process was slower than 16 reference processes.
- **Snapshots live in one worker.** They are not shared across processes, and a worker restarted after too many stuck candidates loses its table.
- **Untrusted candidates need process isolation.** A tactic that spins in pure code cannot be stopped inside the worker; batch verification in worker processes that are killed on a wall-clock limit is the place for them.

## Sources

- slean:
  - [specs/034-repl-compat/spec.md](https://github.com/vjeux/slean/blob/main/specs/034-repl-compat/spec.md): the protocol, ids, pickles, extensions under the `slean` key, time limits, crash isolation, pipelining, and the PutnamBench differences at the heartbeat limit.
  - [crates/slean-driver/src/repl/pipeline.rs](https://github.com/vjeux/slean/blob/main/crates/slean-driver/src/repl/pipeline.rs): pipelined requests and the two limits.
  - Change record: [31906653c](https://github.com/vjeux/slean/commit/31906653c) (the window of 128 checks per core, with the PutnamBench and 16-client measurements).
  - [specs/032-proof-state-snapshots/spec.md](https://github.com/vjeux/slean/blob/main/specs/032-proof-state-snapshots/spec.md): the snapshot methods, branching, child snapshots, closed candidates, the environment before the command, kernel checks and limits.
  - [crates/slean-server/src/snapshot_rpc/proof_state.rs](https://github.com/vjeux/slean/blob/main/crates/slean-server/src/snapshot_rpc/proof_state.rs): branching, closed candidates, kernel replay and `kernelChecked`.
- Lean community:
  - [leanprover-community/repl, README.md](https://github.com/leanprover-community/repl/blob/1b9fdf8ab81e52ba8651207c07e405129de2ffbe/README.md), at the commit tagged v4.36.0: the reference protocol.
- Papers:
  - [*Keep the Proof State Live: Snapshotting for Efficient Tactic Search in Lean 4*](https://arxiv.org/abs/2605.25556), arXiv 2605.25556.

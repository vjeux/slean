**ID**: `033-batch-verification` · **Created**: 2026-12-12 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 001, spec 032

# Batch verification

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Reinforcement learning on proofs checks thousands of independent small files: the same header, usually `import Mathlib`, and one theorem with a candidate proof. Checking each file with its own `lean` process imports the header every time (gigabytes with Mathlib) and keeps one multi-GB process per parallel job. The Kimina Lean Server (arXiv:2504.21230) keeps REPL processes whose imports match a request's header. `slean verify-batch` goes further: one process per header imports it once and elaborates every file's commands on the imported environment in parallel, all files sharing it by reference. A file's verdict is the one `lean <file>` gives. The code is `engines/slean-driver/src/verify_batch.rs` (with `engines/slean-db/src/snapshot_client/batch.rs`) and `cargo xtask verify-batch`.

## Requirements

- **FR1 — Command.** `slean verify-batch [IN | -] [--out OUT] [--jobs N] [--timeout-ms T] [--forbid-axioms] [--kernel-replay] [--strict] [--memory-limit-mb M]` MUST read one JSON object per line, `{id, code}` or `{id, path}`, and write one JSON line per input, in input order: `{id, ok, errors, sorry, axioms, messages, elapsedMs}`. `messages` are `{severity, line, column, text}`, lines counted in the whole file. A summary goes to stderr.
- **FR2 — Header groups.** Files MUST be grouped by their header: the leading `module`, `prelude` and `import` lines, comments and blank lines skipped. One worker process (a child `slean verify-batch --worker`, FR6) MUST check the groups, one after another, importing each group's header once (`Lean.Elab.processHeaderCore`, as `lean` does) through the environment loader (spec 011 FR32: kept imports, and the extension in memory of a header importing more modules after another's); each environment MUST see only what its own imports registered (environment extensions, spec 011 FR30; the registries initializers fill, spec 011 FR32), as a process importing only that header does. A group whose header's imports lack a module whose initializers left process-wide state in the worker (spec 011 FR32) (an earlier group's, whose process-wide state, such as a package's `IO.Ref`, no environment scopes; spec 011 FR32's covering rule) MUST NOT be checked there: the worker stops, and a new worker checks the files it did not start, from that group on.
- **FR3 — Elaboration.** Each file's commands MUST be elaborated on its group's imported environment by `Lean.Elab.process`, the command loop `lean` runs after the header, with the options `lean` runs a file with (`internal.cmdlineSnapshots` and `Elab.async` on), on up to `--jobs` (default: the machine's parallelism) tasks of Lean's thread pool. Files are independent: a declaration of one file is not visible in another.
- **FR4 — Verdict.** `errors` MUST count the file's error messages, `sorry` MUST say whether a "declaration uses `sorry`" warning was logged, and `ok` MUST mean neither. A header that fails to import MUST fail every file of its group with the import's error.
- **FR5 — Agreement.** For every file of the end-to-end batch and of the Mathlib benchmark, the verdict (an error, a `sorry`, `ok`) MUST equal the reference Lean's on the file.
- **FR6 — Crash isolation.** A file that brings its checking process down (a stack overflow, an abort) MUST NOT take any other file with it. Workers report each file as it starts and as it finishes; when one dies, the files it had not started MUST run in a new worker, and the files it was running MUST run one at a time in another worker, where the file running when that worker dies fails with "the checker crashed on this file" (and the worker's exit status): one worker start per crash, not one per file the crashed worker was running. Workers write no core files. A worker's reports carry a nonce its parent gives it on its first input line, and the parent MUST ignore every other line, so that a checked file writing to the worker's stdout (around `#eval`'s stream isolation) cannot forge a verdict; a file that calls `IO.Process.exit` (in `#eval`) fails as a crash ("the checker crashed on this file", with the exit status), where `lean <file>` would report no error: it ends only its own session (each file runs in a session of its own, spec 044 FR10), and the worker goes on with its other files.
- **FR7 — Wall-clock limit.** With `--timeout-ms T`, a file still running T ms after it started MUST fail with a `timeout` error, interrupted in place: the worker interrupts the file's own session (spec 044 FR9: `IO.checkCanceled` and `Core.checkInterrupted` true from then on in its elaboration and the tasks it started), the file stops at its next check, and the worker goes on with its other files, its import kept (stopping the worker for every timeout imported Mathlib again for the files beside it and ran them again, one at a time as suspects: a batch with timeouts ran as tens of processes, each importing Mathlib). A file still running a grace period after the limit (a quarter of T, at least 2 s: an elaboration that checks for no interrupt), or whose tasks do not end within it, stops its worker, and the worker's other unfinished files run again as in FR6 (a stopped worker's files are not crash suspects). Without it, files are limited by heartbeats (the `maxHeartbeats` option), as in `lean`.
- **FR8 — Axioms.** Each result MUST list in `axioms` the axioms the file's declarations depend on beyond `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` being the `sorry` verdict): an `axiom` the file declares, the axiom `native_decide` adds for its result (`<decl>._native.native_decide.ax_…`). `lean <file>` accepts such files, and so does `ok` by default (FR5); with `--forbid-axioms`, a file with any is not `ok`.
- **FR9 — Kernel replay.** With `--kernel-replay`, the constants a file added MUST be replayed through the kernel from the imported environment (`Lean.Kernel.Environment.replay`, what `leanchecker` runs), whatever options or metaprograms added them, and a file whose replay fails is not `ok`: `set_option debug.skipKernelTC true` with a metaprogram's `addDecl` proves `False` with no error, no `sorry` and no axiom, which `lean <file>` accepts. `--strict` is `--forbid-axioms` and `--kernel-replay`.
- **FR10 — Hidden `sorry`.** A file without errors whose declarations depend on `sorryAx` with no `declaration uses sorry` warning MUST be reported with `sorry` and an error, and so not `ok`: `#guard_msgs (drop all) in` around a failed proof drops its error (the elaborator adds the declaration with `sorry`), and a later theorem using it draws no warning, so `lean <file>` reports nothing. A dependency on a `sorry` in an imported module counts too.
- **FR11 — Memory limit.** With `--memory-limit-mb M`, a worker whose private memory, resident or swapped out (`RssAnon` plus `VmSwap`, spec 044 FR35: a worker whose cold pages were swapped out would pass the limit holding more), goes over M MB beyond what it held once it imported its header MUST be stopped (the import left out, as the imported modules' mapped `.olean` files are: a pack's modules are built in the worker's own memory, about 4.5 GB for Mathlib, which the limit counted as its files' own), and the file that took it there found and failed as for a crash (FR6), with "the checker went over the memory limit on this file"; the files it was running beside it run again. The limit is per worker, so files that went over it together pass when run one at a time. Without it, a file may use all of the machine's memory, as with `lean`.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask verify-batch` | integration |
| FR2 | `verify_batch_header_keys`; `xtask verify-batch` (its inits check: after a group importing Decl, whose initialize pushes to the IO.Ref Base's makes, a file importing only Base finds it empty, in a second worker) | unit, integration |
| FR3 | `xtask verify-batch` | integration |
| FR4 | `xtask verify-batch` | integration |
| FR5 | `xtask verify-batch` | integration, corpus |
| FR6 | `xtask verify-batch` | integration |
| FR7 | `xtask verify-batch` | integration |
| FR8 | `xtask verify-batch` | integration |
| FR9 | `xtask verify-batch` | integration |
| FR10 | `xtask verify-batch` | integration |
| FR11 | `xtask verify-batch` | integration |

## Decision log

### DEC-1 — The Kimina row of perf/OPPORTUNITIES.md

The coordinator gave the perf-snapshot track the import-header pooling row (spec 002 DEC-9 lists the optimization tracks) on Dec 12, 2026. perf-daemon's `slean daemon` (spec 031) already reuses an imported header across consecutive checks; it serves one request at a time and records what incremental builds need, so batch verification is a separate command, agreed with perf-daemon. Dec 12, 2026.

### DEC-2 — In process, on the pool, one process for every header

A file's commands run on tasks of one process sharing the imported environment, instead of a pool of REPL processes each holding its own copy: the environment is the memory and the import is the time. Files run on Lean's thread pool, whose threads live on, as the snapshot RPC's candidates do (spec 032 FR3). Dec 12, 2026.

Until Dec 17, 2026, two different import sets never shared a process: an import's initializers registered environment extensions and registry entries that the other import set's environments then saw. With them scoped by import closure (spec 011 FR30, FR32), one worker checks every group (spec 011 FR32's unified environment loader: a header importing more modules after another's extends that import in memory instead of a new process importing it from scratch). Dec 17, 2026.

## Open questions

- **OQ2 — Message order.** Messages come from the snapshots in the order Lean's language processor collects them, which can differ from `lean`'s printed order (the verdict does not depend on it).
- **OQ3 — Sandboxing.** A checked file runs code with the caller's privileges (`#eval`, `run_cmd`, metaprograms: files, processes, the network), as with `lean <file>`; the limits here (crash isolation, `--timeout-ms`, `--memory-limit-mb`, the nonce, `--strict`) keep one file from hiding or forging a verdict or taking the batch down, not from acting on the machine. Untrusted batches (an RL policy's proofs) belong in a sandbox: a container, or seccomp and namespaces around the workers. Should verify-batch set one up itself?

**ID**: `033-batch-verification` · **Created**: 2026-12-12 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 001, spec 032

# Batch verification

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Reinforcement learning on proofs checks thousands of independent small files: the same header, usually `import Mathlib`, and one theorem with a candidate proof. Checking each file with its own `lean` process imports the header every time (gigabytes with Mathlib) and keeps one multi-GB process per parallel job. The Kimina Lean Server (arXiv:2504.21230) keeps REPL processes whose imports match a request's header. `slean verify-batch` goes further: one process per header imports it once and elaborates every file's commands on the imported environment in parallel, all files sharing it by reference. A file's verdict is the one `lean <file>` gives. The code is `engines/slean-driver/src/verify_batch.rs` (with `engines/slean-db/src/snapshot_client/batch.rs`) and `cargo xtask verify-batch`.

## Requirements

- **FR1 — Command.** `slean verify-batch [IN | -] [--out OUT] [--jobs N] [--timeout-ms T] [--forbid-axioms] [--kernel-replay] [--strict] [--memory-limit-mb M]` MUST read one JSON object per line, `{id, code}` or `{id, path}`, and write one JSON line per input, in input order: `{id, ok, errors, sorry, declarations, axioms, messages, elapsedMs}`, `declarations` the names of what the file declared (FR12). `messages` are `{severity, line, column, text}`, lines counted in the whole file. A summary goes to stderr.
- **FR2 — A process a file.** Each file MUST be checked in a worker process of its own (a child `slean verify-batch --worker`, FR6), which imports the file's header, read by Lean's parser, as `lean` does (`Lean.Elab.processHeaderCore`) and ends with the file, the only one it is ever given: its answer MUST be the one it gets alone, whatever the batch's other files do, in any order and with any number of jobs (DEC-3). Up to `--jobs` workers (default: the machine's parallelism) run at a time, and no more than fit in the memory that was free at the start: a file is taken to need what the import of its header took when a worker first measured it, half of that again and 512 MiB (with `--memory-limit-mb`, that limit in place of those two), and the first file of a header starts alone (Mathlib's import from a pack is about 4.5 GB of a process's own memory).
- **FR3 — Elaboration.** Each file's commands MUST be elaborated on its header's environment by `Lean.Elab.process`, the command loop `lean` runs after the header, with the options `lean` runs a file with (`internal.cmdlineSnapshots` and `Elab.async` on).
- **FR4 — Verdict.** `errors` MUST count the file's error messages, `sorry` MUST say whether a "declaration uses `sorry`" warning was logged, and `ok` MUST mean neither. A header that fails to import MUST fail its file with the import's error.
- **FR5 — Agreement.** For every file of the end-to-end batch and of the Mathlib benchmark, the verdict (an error, a `sorry`, `ok`) MUST equal the reference Lean's on the file.
- **FR6 — Crash isolation.** A file that brings its worker down (a stack overflow, an abort) MUST fail with "the checker crashed on this file" (and the worker's exit status) once it did so a second time, in a new worker, and take no other file with it. Workers report the file as it starts and as it finishes, and write no core files. A worker's reports carry a nonce its parent gives it on its first input line, and the parent MUST ignore every other line, so that a checked file writing to the worker's stdout (around `#eval`'s stream isolation) cannot forge a verdict; a file that calls `IO.Process.exit` (in `#eval`) fails as a crash ("the checker crashed on this file", with the exit status), where `lean <file>` would report no error.
- **FR7 — Wall-clock limit.** With `--timeout-ms T`, a file still running T ms after it started MUST fail with a `timeout` error, interrupted in place: the worker interrupts the file's own session (spec 044 FR9: `IO.checkCanceled` and `Core.checkInterrupted` true from then on in its elaboration and the tasks it started), the file stops at its next check. A file still running a grace period after the limit (a quarter of T, at least 2 s: an elaboration that checks for no interrupt), or whose tasks do not end within it, has its worker stopped. Without it, files are limited by heartbeats (the `maxHeartbeats` option), as in `lean`.
- **FR8 — Axioms.** Each result MUST list in `axioms` the axioms the file's declarations depend on beyond `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` being the `sorry` verdict): an `axiom` the file declares, the axiom `native_decide` adds for its result (`<decl>._native.native_decide.ax_…`). `lean <file>` accepts such files, and so does `ok` by default (FR5); with `--forbid-axioms`, a file with any is not `ok`.
- **FR9 — Kernel replay.** With `--kernel-replay`, the constants a file added MUST be replayed through the kernel from the imported environment (`Lean.Kernel.Environment.replay`, what `leanchecker` runs), whatever options or metaprograms added them, and a file whose replay fails is not `ok`: `set_option debug.skipKernelTC true` with a metaprogram's `addDecl` proves `False` with no error, no `sorry` and no axiom, which `lean <file>` accepts. `--strict` is `--forbid-axioms` and `--kernel-replay`.
- **FR10 — Hidden `sorry`.** A file without errors whose declarations depend on `sorryAx` with no `declaration uses sorry` warning MUST be reported with `sorry` and an error, and so not `ok`: `#guard_msgs (drop all) in` around a failed proof drops its error (the elaborator adds the declaration with `sorry`), and a later theorem using it draws no warning, so `lean <file>` reports nothing. A dependency on a `sorry` in an imported module counts too.
- **FR11 — Memory limit.** With `--memory-limit-mb M`, a worker whose private memory, resident or swapped out (`RssAnon` plus `VmSwap`, spec 044 FR35: a worker whose cold pages were swapped out would pass the limit holding more), goes over M MB beyond what it held once it imported its header MUST be stopped (the import left out, as the imported modules' mapped `.olean` files are: a pack's modules are built in the worker's own memory, about 4.5 GB for Mathlib, which the limit counted as its files' own), and its file failed as for a crash (FR6), with "the checker went over the memory limit on this file". Without it, a file may use all of the machine's memory, as with `lean`.
- **FR12 — Everything declared is judged.** FR8, FR9 and FR10 MUST cover every declaration the file makes, not only those its last environment holds: an `example` (Lean puts the environment before it back), a theorem declared in `withoutModifyingEnv` or in a command that fails, one a later command took out with `setEnv`. Each declaration is noted as it is added, with the kernel's environment that holds it (slean-lean's `env::claims`), and judged from the header's environment alone: its axioms are looked up in that environment and in the constants the file added, an imported one's as its module recorded them; its kernel replay adds whatever its own environment holds beyond the import. A declaration the last environment still holds is judged there only if every constant its statement and value reach is the same there too: a definition replaced later makes the same theorem say something else. What only a tactic's search declared, in a branch it gave up, MUST NOT fail the file (an auxiliary name that no command declared), nor an axiom that was taken out and that nothing declared rests on.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask verify-batch` | integration |
| FR2 | slean-driver `files_that_import_the_same_have_one_key`; `a_file_of_a_batch_answers_as_it_does_alone`; `xtask verify-batch` (its headers check: a comment on the line of a header's first word; its inits check: after a file importing Decl, whose initialize pushes to the IO.Ref Base's makes, a file importing only Base finds it empty) | unit, integration |
| FR3 | `xtask verify-batch` | integration |
| FR4 | `xtask verify-batch` | integration |
| FR5 | `xtask verify-batch` | integration, corpus |
| FR6 | `xtask verify-batch`; `a_file_cannot_read_how_answers_are_marked` | integration |
| FR7 | `xtask verify-batch`; `a_file_stopped_halfway_changes_no_other` | integration |
| FR8 | `xtask verify-batch` | integration |
| FR9 | `xtask verify-batch` | integration |
| FR10 | `xtask verify-batch` | integration |
| FR11 | `xtask verify-batch` | integration |
| FR12 | `everything_a_file_declares_is_judged` | integration |

## Decision log

### DEC-1 — The Kimina row of perf/OPPORTUNITIES.md

The coordinator gave the perf-snapshot track the import-header pooling row (spec 002 DEC-9 lists the optimization tracks) on Dec 12, 2026. perf-daemon's `slean daemon` (spec 031) already reuses an imported header across consecutive checks; it serves one request at a time and records what incremental builds need, so batch verification is a separate command, agreed with perf-daemon. Dec 12, 2026.

### DEC-2 — In process, on the pool, one process for every header (replaced by DEC-3)

A file's commands run on tasks of one process sharing the imported environment, instead of a pool of REPL processes each holding its own copy: the environment is the memory and the import is the time. Files run on Lean's thread pool, whose threads live on, as the snapshot RPC's candidates do (spec 032 FR3). Dec 12, 2026.

Until Dec 17, 2026, two different import sets never shared a process: an import's initializers registered environment extensions and registry entries that the other import set's environments then saw. With them scoped by import closure (spec 011 FR30, FR32), one worker checks every group (spec 011 FR32's unified environment loader: a header importing more modules after another's extends that import in memory instead of a new process importing it from scratch). Dec 17, 2026.

### DEC-3 — A process a file, and everything it declares judged

Until Dec 22, 2026 the files of a batch were tasks of one process and shared its environment (DEC-2). With it they shared what Lean's code writes there: the table of facts derived from an imported constant (`realizeConst`'s, one per import) and the tables of linters, attributes, elaborators, parsers and exceptions. A file whose metaprogram derived a false axiom as `Lean.Name.isPrefixOf.eq_1` made the next file's `example : 1 = 2 := Lean.Name.isPrefixOf.eq_1.elim` pass `--strict`, with no axiom listed, and an honest `simp [Name.isPrefixOf]` fail; one that emptied Lean's list of linters took the others' warnings. Files with ordinary commands alone changed nothing (41 files, 60 orders, 1 and 6 jobs, on 1.7.0 and 1.8.0: every verdict as alone).

The `example` passed for a second reason, which needs no other file: `--strict` read the last environment only, which holds no `example`. `set_option debug.skipKernelTC true in example : 1 = 2 := …` passed on its own (FR12).

The coordinator, Dec 22, 2026: "each file of a batch must be on its own. […] land the simple form first: one process per file, however slow", and "note every declaration when it's added to the environment, with its axioms and whether the kernel checked it, and judge that list". Rejected: refusing derived facts that are axioms, while the table stays shared (the other tables would still be); treating `example` alone (a theorem taken out by `setEnv` would pass). A session a file, as `lake build` runs its modules (spec 044), would share the import again without the tables; it can replace the process once it passes the same tests.

## Open questions

- **OQ2 — Message order.** Messages come from the snapshots in the order Lean's language processor collects them, which can differ from `lean`'s printed order (the verdict does not depend on it).
- **OQ3 — Sandboxing.** A checked file runs code with the caller's privileges (`#eval`, `run_cmd`, metaprograms: files, processes, the network), as with `lean <file>`; the limits here (crash isolation, `--timeout-ms`, `--memory-limit-mb`, the nonce, `--strict`) keep one file from hiding a wrong proof, changing another file's verdict or taking the batch down, not from acting on the machine: a program that sets out to can read its own worker's memory, where the nonce is, or start a process that rewrites the results later. `--strict` checks proofs; it does not contain a hostile program (its help says so). Untrusted batches (an RL policy's proofs) belong in a sandbox: a container, or seccomp and namespaces around the workers. Should verify-batch set one up itself?

**ID**: `042-server-workers` · **Created**: 2026-12-15 · **Status**: Active · **Decider**: vjeux · **Owner**: frontend · **Builds on**: spec 001, spec 010, spec 034

# Language server workers forked from a zygote

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's language server (`lean --server`, the watchdog) runs one process per open file, a file worker (`lean --worker … <uri>`), and each worker imports its file's header itself: five open Mathlib files hold five imported Mathlibs, tens of gigabytes. slean starts its workers from a single-threaded zygote process instead, with the same `fork()` its REPL server uses (spec 034 FR13, spec 010 FR26/FR27), so that the workers share what the zygote holds copy-on-write: its runtime from the start, and the imported headers it has frozen. The editor sees no difference: the watchdog's protocol with its workers is unchanged, and a worker that crashes or is killed ends alone.

## Terms

- **Zygote**: `lean --slean-worker-zygote <socket>`, which the watchdog starts with its first worker; single-threaded, it forks the workers.
- **Shim**: the `lean --worker` process the watchdog spawns when it gave it the zygote's socket (`SLEAN_INTERNAL_WORKER_ZYGOTE`); it asks the zygote for the worker and relays the worker's standard streams.

## Requirements

- **FR1 — Workers forked from a zygote.** On Linux with slean's runtime, the language server's file workers MUST run in processes forked from the zygote (spec 010 FR27), each running `lean <args>` as the spawned worker would: the watchdog still spawns `lean --worker … <uri>` with pipes, kills and waits for it, and that process (the shim) relays its standard streams to the forked worker and exits with its exit code (128 plus its signal when it was killed). A shim that dies takes its worker with it, and the zygote ends within a second of the watchdog, its workers with it. When the zygote cannot start (another runtime, another system) or declines a request (`fork_runtime` refused), the worker MUST run in the spawned process as before.
- **FR2 — Shared headers.** A worker forked from the zygote MUST take an import the zygote froze when its arguments (imports, options, trust level, plugins, import level and artifacts) and the search path are the same and none of its modules' files changed since, instead of importing; a worker that imports itself MUST have the zygote make the same import and freeze it (spec 010 FR26) for the workers forked afterwards, unless the import's modules lack one whose initializers ran in the zygote (spec 011 FR32's covering rule: the zygote keeps one line of imports, each holding the modules of every one before). A forked worker whose header's modules lack a module whose initializers left process-wide state in the zygote (spec 011 FR32) MUST NOT elaborate its file there: it ends at once (exit code 75), and its shim runs the worker as a process of its own on the input the first one read, then its own; a worker whose header is covered tells its shim, which then keeps no input for a restart. The zygote MUST keep at most three such imports (the oldest goes first) and MUST stay single-threaded between them.
- **FR3 — Modules built ahead from packs.** Before it forks the worker of a file, the zygote MUST build the parts of every module of the file's import closure (its header read from the file on disk, `Init` included) that a pack holds (spec 017 FR54) and keep them persistent, without making an environment or running any initializer, so that the worker and every worker forked afterwards read those parts instead of building them; a file whose header cannot be read is forked without them (`SLEAN_LOG=zygote` reports each).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask ide-smoke` (its editor session's workers forked from the zygote: diagnostics, edits, hover, definition, completion, cancellation, the worker's memory, didClose ending it); `xtask ide-mem` (K open files importing one header, the Pss and Rss of the server and every process under it, against stock Lean's, given as its lean); `worker_zygote_shim_needs_a_zygote` | integration, unit |
| FR2 | `xtask ide-mem` (with --stagger: the workers opened after the first take its header from the zygote); `frozen_imports_are_keyed_by_the_arguments_values`; `xtask ide-smoke` (its env step "a smaller closure in the language server": a file importing only RefBase, opened after one importing RefDecl whose initialize pushes to RefBase's IO.Ref, finds it empty) | integration, unit |
| FR3 | `xtask pack-bench` (scenario 6 on module packs: five files importing Mathlib, every module built once in the zygote, the workers forked after it sharing them) | integration |

## Decision log

### DEC-1 — A zygote and a shim, the watchdog's protocol unchanged

The watchdog cannot fork its workers itself: it is multi-threaded (its forwarding tasks, the request mutex), and `fork_runtime` refuses a process with threads it does not know to be idle. A zygote started single-threaded forks them instead. The watchdog keeps spawning `lean --worker` with pipes, so its `Process.Child`, its pipes, `kill` and `wait` stay as they are; the spawned process only relays. The relay is plain reads and writes over two Unix socket connections the forked worker makes to the shim (its stdin and stdout on the first, its stderr on the second), not descriptors passed with `SCM_RIGHTS`, which would need `unsafe` to take ownership of the received descriptors outside the tier-1 core (spec 003). Approved by vjeux, relayed by the coordinator, Dec 15 2026; the spec number by the coordinator.

### DEC-2 — Headers frozen in the zygote after a worker imports them

The zygote cannot know a file's imports before a worker reads the file, so the first worker of a header imports it itself and sends the zygote its import's arguments (as a compacted region file, the format of a module's data, so that the zygote makes the same import from the same values: the key, a hash of the arguments' values and the search path, then matches). The zygote imports it as the worker did, freezes the environment and keeps it; a worker forked afterwards with the same arguments takes it, with a fresh map of realized constants (spec 034 FR6's header cache does the same per process), unless a module's file changed since (its modification time), and a stale import is dropped. The lazily imported states are not computed in the zygote: computing Mathlib's took 6 GB that no worker reads. The zygote keeps itself single-threaded: an import there validates region files on its own thread (slean-olean's prevalidation workers would outlive it and refuse every later fork), and re-enables initializers after each import (`withImporting` turns them off). Three imports at most, the coordinator's cap. Dec 15 2026.

### DEC-3 — One process per file stays; the environment is the loader's (pending vjeux)

Spec 011 DEC-3 (Dec 16) listed `worker_zygote.rs` among the process-isolation workarounds to delete once one environment loader serves every import (spec 011 FR32). The loading part is done: the zygote makes a worker's import through the loader (`import_modules_with_image`) and freezes it as the loader's in-memory tier, so the zygote is no environment loader of its own; what is left of it is the fork server and the shim's relay. The workers stay processes, one per open file, as stock Lean's are: a stack overflow in a deep tactic, a Rust panic (slean's hook aborts the process, spec 010) or an out-of-memory kill ends that file's worker alone, which the watchdog reports as a crashed worker and restarts, where workers in the watchdog's process would take every open file with them; the watchdog's kill on `didClose` or on a changed header stops a worker at once, where a thread can only be asked to stop at its next cancellation check (a kernel `decide` or a long Rust port would run on); and a closed file's memory goes back to the system with its process. The memory the workers would otherwise each hold is shared by `fork`'s copy-on-write (`xtask ide-mem`). `SLEAN_OFF=server-fork`, the A/B switch of FR1, is deleted (spec 006 DEC-8). Recommended by frontend, Dec 17 2026; vjeux's word pending (relayed by the coordinator).

**ID**: `042-server-workers` · **Created**: 2026-12-15 · **Status**: Active · **Decider**: vjeux · **Owner**: frontend · **Builds on**: spec 001, spec 010, spec 034

# The language server's workers

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's language server (`lean --server`, the watchdog) runs one process per open file, a file worker (`lean --worker … <uri>`), and each worker imports its file's header itself: five open Mathlib files hold five imported Mathlibs, tens of gigabytes. slean's workers run as sessions of one session server the watchdog starts (spec 044 FR23), so that they share the server's runtime and the parts their imports build, as spec 042's zygote once shared them by forking (DEC-4). What is left here is the watchdog's own work.

## Terms

- **Session server**: `lean --slean-session-server <socket>`, which the watchdog starts with its first worker and gives its workers in `SLEAN_INTERNAL_SESSION_SERVER` (spec 044 FR23).

## Requirements

- **FR5 — The language server's references load looks each source up once.** The watchdog's load of the `.ilean` files of the search path (each one's module and direct imports mapped to their sources' URIs, `Lean.Server.documentUriFromModule?`) MUST look each module's source up once for the whole load, the source search path entry of each root package once, and each directory's real path once, with the answers `findLean` and `IO.FS.realPath` give (the first entry holding the module's root package; symlinks resolved, a linked file's whole path again); a lookup outside the load looks again. Mathlib's 9,117 `.ilean` files asked about 100,000 times, each probing every package's directory for the root and resolving every component of the path: a million file-system calls.
- **FR6 — No transparent huge pages in the language server's workers.** On Linux, the language server (`lean --server`, the watchdog) MUST ask the kernel for no transparent huge page (`PR_SET_THP_DISABLE`) when it starts, so that it, its session server (spec 044 FR23: the workers are its sessions) and the workers' shims (the flag is inherited) fault 4 KiB pages: with 2 MiB pages, the pages around the blocks a worker uses, never touched or given back (spec 010 FR18), are resident too (DEC-5). The session server of `lean FILE.lean` runs keeps the system's setting.
- **FR7 — The language server's references load builds each `.ilean` without JSON text.** The watchdog's load of an `.ilean` (`Lean.Server.Ilean.load`) MUST build its `Ilean` from the `.ilean`'s tree: the tree the pack holding it keeps (spec 017 FR62), or an `.ilean` file's text parsed into the same tree by slean-pack's parser, giving the objects `Json.parse` then `fromJson? : Ilean` give (the maps filled in the same order). Only a shape that path would refuse or read otherwise goes through Lean's JSON. The load MUST also take each path once: a search path naming a directory twice lists its `.ilean` files twice, and a second load replaces the first with the same data. On a CDN-installed Mathlib workspace, Lean's `Json.parse` and `fromJson?` were 8.9 s of the 11.2 s until `$/lean/waitForILeans` answered.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR5 | slean-lean tests/unit `a_run_looks_up_each_module_s_source_once` (a run's sources: the first entry holding the root, linked directories and files resolved, none for a missing module; found once a run, looked up again by the next; nothing outside a run) | unit |
| FR6 | `xtask ide-smoke` (its editor session's step "lsp: worker memory": the session server's and the shims' THP_enabled is 0) | integration |
| FR7 | slean-lean tests/unit `a_held_ilean_loads_from_its_tree` (an .ilean its pack holds and the same .ilean as a file, each loaded without Lean's JSON: version, module, imports, references and declarations); slean-pack `ileans_are_read_from_the_pack_holding_their_module` (a held .ilean's tree) | unit |

## Decision log

### DEC-1 — A zygote and a shim, the watchdog's protocol unchanged

The watchdog cannot fork its workers itself: it is multi-threaded (its forwarding tasks, the request mutex), and `fork_runtime` refuses a process with threads it does not know to be idle. A zygote started single-threaded forks them instead. The watchdog keeps spawning `lean --worker` with pipes, so its `Process.Child`, its pipes, `kill` and `wait` stay as they are; the spawned process only relays. The relay is plain reads and writes over two Unix socket connections the forked worker makes to the shim (its stdin and stdout on the first, its stderr on the second), not descriptors passed with `SCM_RIGHTS`, which would need `unsafe` to take ownership of the received descriptors outside the tier-1 core (spec 003). Approved by vjeux, relayed by the coordinator, Dec 15 2026; the spec number by the coordinator.

### DEC-2 — Headers frozen in the zygote after a worker imports them

The zygote cannot know a file's imports before a worker reads the file, so the first worker of a header imports it itself and sends the zygote its import's arguments (as a compacted region file, the format of a module's data, so that the zygote makes the same import from the same values: the key, a hash of the arguments' values and the search path, then matches). The zygote imports it as the worker did, freezes the environment and keeps it; a worker forked afterwards with the same arguments takes it, with a fresh map of realized constants (spec 034 FR6's header cache does the same per process), unless a module's file changed since (its modification time), and a stale import is dropped. The lazily imported states are not computed in the zygote: computing Mathlib's took 6 GB that no worker reads. The zygote keeps itself single-threaded: an import there validates region files on its own thread (slean-olean's prevalidation workers would outlive it and refuse every later fork), and re-enables initializers after each import (`withImporting` turns them off). Three imports at most, the coordinator's cap. Dec 15 2026.

### DEC-3 — One process per file stays; the environment is the loader's (pending vjeux)

Spec 011 DEC-3 (Dec 16) listed `worker_zygote.rs` among the process-isolation workarounds to delete once one environment loader serves every import (spec 011 FR32). The loading part is done: the zygote makes a worker's import through the loader (`import_modules_with_image`) and freezes it as the loader's in-memory tier, so the zygote is no environment loader of its own; what is left of it is the fork server and the shim's relay. The workers stay processes, one per open file, as stock Lean's are: a stack overflow in a deep tactic, a Rust panic (slean's hook aborts the process, spec 010) or an out-of-memory kill ends that file's worker alone, which the watchdog reports as a crashed worker and restarts, where workers in the watchdog's process would take every open file with them; the watchdog's kill on `didClose` or on a changed header stops a worker at once, where a thread can only be asked to stop at its next cancellation check (a kernel `decide` or a long Rust port would run on); and a closed file's memory goes back to the system with its process. The memory the workers would otherwise each hold is shared by `fork`'s copy-on-write (`xtask ide-mem`). `SLEAN_OFF=server-fork`, the A/B switch of FR1, is deleted (spec 006 DEC-8). Recommended by frontend, Dec 17 2026; vjeux's word pending (relayed by the coordinator).


### DEC-4 — The zygote imports a header when it is opened again

The zygote made each import a worker sent it at once (DEC-2), so a header opened in one file held two imports: the worker's own and the zygote's, which no worker took. lean-bench's `lsp-open-mathlib` and `mathlib-edit-field-lsp` open one file, as an editor's first file is opened: on a file importing Mathlib, the zygote held 446 MiB of anonymous memory (Pss_Anon), 300 MiB of it that import, beside the worker's 611 MiB (stock Lean's whole server: 336 MiB). The zygote now keeps the import's arguments and makes the import when a worker of the same header is asked for again (the header read from the file, as FR3 reads it, `Init` aside; the worker still matches its import's key, FR2), before forking it: that worker and the ones after it share the import, and a header opened once costs nothing. The second file of a header then waits for the zygote's import before its worker starts, where it found the import made; its import is shared as before. Dec 19 2026 (frontend, the coordinator's LSP memory item).

### DEC-5 — No transparent huge pages in the language server's workers

The kernel these were measured on runs transparent huge pages "always": a forked worker of a file importing Mathlib held 438 MiB of huge pages among its 620 MiB of anonymous memory, the slean-rt segments' untouched and purged pages inside each touched 2 MiB range resident with the rest. Without them (`PR_SET_THP_DISABLE` in the zygote, inherited by its forks), the server's processes (Pss_Anon) on that file opened and edited 3 times: 701 / 697 -> 572 / 566 MiB, its opening 2.31 / 2.24 -> 2.34 / 2.27 s; on Mathlib/Algebra/Field/Basic.lean opened and edited 16 times: 579 / 590 -> 511 / 527 MiB at the end, its opening 1.26 / 1.27 -> 1.30 / 1.30 s (4 KiB page faults) and its edits unchanged. The watchdog asks first since (its zygote, forks and shims inherit the flag): its own anonymous memory on the file importing Mathlib went 65 -> 45 MiB (stock Lean's: 47), on Field/Basic after 16 edits 40 -> 24 MiB. The language server only: whether `lean FILE.lean` and Lake builds keep huge pages is runtime's call (their TLB misses against their memory). Dec 19 2026 (frontend with runtime).

### DEC-6 — The zygote and the fork server replaced by sessions

vjeux, Dec 18, 2026 (22:32), on deleting `fork_server.rs`, `worker_zygote.rs` and `replicas.rs`: "Let's do it! No half assed migrations". The workers and `lean FILE` runs are sessions of spec 044's session server (FR23): each keeps its own process state without a fork (spec 044 FR3 to FR9), and no slean process forks to run Lean code (spec 044 DEC-8, DEC-9). FR1 to FR4 (the zygote, its frozen headers, its build-ahead of packs' parts and the fork server) are deleted with the code; DEC-1 to DEC-4 record why they were made.

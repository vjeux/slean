**ID**: `044-session-isolated-refs` · **Created**: 2026-12-18 · **Status**: Draft · **Decider**: vjeux · **Owner**: perf-snapshot · **Builds on**: spec 003, spec 006, spec 010, spec 011, spec 031, spec 042

# Session-isolated process state: many modules in one multithreaded process

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Today `lake build` runs each module in a child that a worker forks (spec 031 FR66, spec 042): the fork is what keeps one module's process state (an `initialize`d `IO.Ref` its imports or its elaboration write, Aesop's declared rule sets, Mathlib's `inLibraryRootMutex`) from leaking into the next module. On Mathlib that isolation costs 7,357 s of system CPU and 40.9 GiB of anonymous memory, and Windows, which has no `fork`, gets no shared-memory build at all.

This spec replaces the fork with a **session**. Every module's run is a session inside one long-lived, multithreaded process, and every piece of process state a module can observe or change is either immutable, or kept per session, or makes the module run in a subprocess. A module then sees exactly what a fresh `lean` would show it: the state after the builtin initialization, its own imports' initializers' effects, and its own elaboration's effects, and nothing of any other module, whichever modules ran before it or run beside it. Exhaustiveness is checked by machines, not by lists (DEC-3): a gate classifies every global of the code base (FR13), another every operating-system primitive the runtime calls (FR14), and a third runs Lean's test suite and Mathlib in shuffled orders in one process and compares every output byte with fresh processes' (FR15).

## Terms

- **Pristine phase**: the process's setup up to the end of the builtin initialization (`lean_io_mark_end_initialization`): the builtin modules' initializers (Init, Std, Lean, Lake), run once. What it builds every session shares.
- **Session** (`ModuleSession`): the state of one module's run, everything this spec makes per session. A thread runs with at most one session bound (a thread-local `Option<Arc<ModuleSession>>`); with none bound, a thread sees the process's own state, as today.
- **Global cell**: a reference cell (`IO.Ref`, `ST.Ref`) created during the pristine phase. A cell created later is a **local cell**.
- **Global lock**: a `Std.Mutex`, `Std.RecursiveMutex`, `Std.SharedMutex`, `Std.Condvar` or `IO.BaseMutex` created during the pristine phase.
- **User module**: an imported module whose code slean's executable does not have compiled in (a package's: Batteries, Aesop, Mathlib, the project's own).
- **Subprocess-only**: state that cannot be kept per session (a native plugin's C `static` globals, the thread stack size, signal dispositions); a module that needs it runs in a process of its own.

## Requirements

- **FR1 — Modules run as sessions, not forks.** A `lake build` worker MUST run each module it is sent as a session on a thread of its own process, several sessions at once, and MUST NOT fork or spawn a process for it, except for a module FR12 sends to a subprocess. The answer (exit code, standard output and error, `.olean`/`.ilean` files, diagnostics) MUST be the one the module's fresh `lean` gives (FR15).
- **FR2 — Only global cells pay.** Every global cell MUST carry an identity (`RefId`) and its pristine value, the value it holds when the pristine phase ends. A local cell carries none, and its `get`, `set`, `swap`, `take`, `modify` and `ptrEq` MUST take today's code path, at the cost of at most one more test of the cell's header.
- **FR3 — A session reads and writes its own copy of each global cell.** While a session is bound, every read or write of a global cell (`ST.Ref.get`, `set`, `swap`, `take`, `modify`, from compiled, native, interpreted or Rust code alike, `lean-obj`'s own access paths included) MUST use the session's entry for the cell's `RefId`, made on first use from the pristine value, and MUST NOT change the cell itself. Ending the session MUST drop all its entries. With no session bound, the cell itself is read and written, as today.
- **FR4 — Tasks inherit their session.** A task MUST run with the session of the thread that created it bound (`Task.spawn`, `IO.asTask`, `IO.mapTask`, `IO.bindTask`, `BaseIO.asTask`, dedicated threads, the elaborator's asynchronous snapshot tasks, a promise's continuations), and a pool thread MUST unbind it when the task ends, before running another session's task. A task created with no session bound runs with none.
- **FR5 — A user module's initializers run per session.** The initializers of user modules (`initialize`, `builtin_initialize` of a package, `[init]` declarations) MUST run in the session that imports them, at most once per session and module, and the values they compute MUST be stored per session wherever compiled, native, JIT-compiled or interpreted code reads them (the interpreter's `init_globals`, the native slots of `run_init`, the JIT's slots): a session whose import closure lacks a module MUST NOT see its initializers' effects. An import served without running them (a kept import of spec 011 FR32, an image of spec 011 FR19) MUST restore their recorded effects into the session, not into the process. The builtin modules' initializers run once, in the pristine phase.
- **FR6 — Global locks are per session.** A session that locks, unlocks, waits on or notifies a global lock MUST use its own instance of it, made on first use, so that no session waits for another; a lock created during a session is that session's already.
- **FR7 — Standard streams are per session.** A session's standard output and error (`IO.getStdout`, `IO.println`, `IO.eprintln`, `IO.setStdout` and `setStderr`, `dbg_trace`, `dbgTraceIfShared`, a `panic!`'s message, the runtime's own warnings, and every write a port or engine makes to the process's streams on the session's behalf) MUST go to the session's own buffers, which the worker returns in its answer, with no byte of another session in between. A session's standard input MUST be its own (the request's, empty when the request has none).
- **FR8 — The current directory and the environment are per session.** A session MUST have its own current directory and environment variables (the request's `cwd` and `env`). `IO.currentDir`, `IO.Process.setCurrentDir`, every file-system primitive given a relative path, `IO.appPath`'s users that resolve against the current directory, `IO.getEnv`, and the directory and environment of a process the session spawns (`IO.Process.spawn`, `output`, `run`) MUST read them. While sessions run, the process MUST NOT call `chdir`, `setenv` or `unsetenv`.
- **FR9 — Heartbeats, cancellation and interrupts are per session.** A session's heartbeat readings (`IO.getNumHeartbeats`, `IO.addHeartbeats`, the `maxHeartbeats` checks), its cancellation checks (`IO.checkCanceled`, `IO.CancelToken`, `IO.cancel`) and its interrupt flag (the kernel's and the elaborator's interruption checks) MUST depend on its own work and requests only, in its tasks as in its own thread, never on another session's.
- **FR10 — Exits and panics end only their session.** `IO.Process.exit n` called by a session (in its thread or one of its tasks) MUST end that session only, its tasks cancelled and its run unwound, with `n` as the module's exit code. A Rust panic or an internal error raised while a session is bound MUST end that session only, with a nonzero exit code and the message in its standard error. The process MUST go on serving the other sessions.
- **FR11 — Random generators are per session.** A session MUST start from a generator seeded as a fresh `lean` seeds it (`IO.stdGenRef`'s initializer, from `IO.getRandomBytes`), never from another session's generator or state, and every other generator the runtime keeps MUST be per session the same way.
- **FR12 — Subprocesses only for what cannot be a session.** A module MUST run in a subprocess exactly when it needs subprocess-only state: a request that loads native code (`--load-dynlib`, `--plugin`, a `--setup` file naming plugins or dynamic libraries, a user module's native initializer that writes C globals, spec 011 FR32's foreign initializers), or that sets an option changing the process rather than the run (spec 031 FR66's declines). The conditions MUST be exactly FR13's and FR14's `subprocess-only` entries: no other request falls back.
- **FR13 — Every global is classified, mechanically.** `cargo xtask global-state` MUST scan every Rust source file of `engines/` and `ports/` for every `static`, `static mut`, `OnceLock`, `LazyLock`, `OnceCell`, `thread_local!`, and global `Mutex`, `RwLock`, `Condvar`, `Atomic*` and `Cell`, and fail unless each one matches an entry of `specs/044-session-isolated-refs/global-state.tsv` classing it `immutable` (its value never changes after the pristine phase, or it is a cache whose every observable result is the same whatever ran before), `session-scoped` (it lives in the session: a `session_local!` item, or a Lean global cell under FR3) or `subprocess-only`, with a reason. An entry may class a family through one exact pattern (the IR-generated closed-term constants of a crate's `lean_globals.rs`), and an entry that matches nothing MUST fail too. `cargo xtask submit` MUST run it.
- **FR14 — Every operating-system primitive is routed, mechanically.** The same gate MUST find every use of `std::env`, `std::io::{stdin, stdout, stderr}`, `std::process`, `std::fs` with a relative path, `libc::*`, `nix::*` and every non-Lean `extern "C"` declaration in `slean-rt-core`, `slean-rt` and `slean-init` (and any crate a session's run calls into for process state), and fail unless `specs/044-session-isolated-refs/os-surface.tsv` lists it as routed through the session (naming the session field it reads) or `subprocess-only`.
- **FR15 — Shuffled sessions are byte-identical to fresh processes.** A gate MUST run Lean's test suite (`oracle lean-tests`, 4,557 tests) and Mathlib (8,713 modules) as sessions of one persistent multithreaded process, in at least two seeded shuffled orders with many sessions at once, and MUST find every output (standard output and error, diagnostics, `.olean`, `.ilean` and other build artifacts, exit codes) byte-identical to the same runs in fresh processes. The artifacts compared are the ones a build writes reproducibly: with `SLEAN_OLEAN=1`, `.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig`, `.ilean` and `.c` (a `.slean` file differs between two fresh runs of one module), and each run gets an empty cache directory of its own (the proof-term cache a first run fills changes what a second one writes). Its focused tests MUST include two sessions writing one global cell and one global lock concurrently, each seeing only its own writes (Mathlib's `inLibraryRootMutex`, Aesop's `declaredRuleSetsRef`).
- **FR17 — Sessions share their imports.** A session's import of at least `SLEAN_TUNE=session-base-min-modules` modules (default 500; its key: the imports, options, trust level, plugins, level, artifacts and search path of spec 011 FR32) MUST be kept as a **base** that a later session making the same import takes instead of importing again, while no module file it read changed: the base's constant maps, module data, extension states and computed lazy states (spec 017 FR23: instances, simp lemmas) shared by every session that takes it, with no copy of them. A base is multi-threaded and reference counted: a process keeps at most `SLEAN_TUNE=session-bases` of them, the least recently made or taken going first, freed once no session holds it. By default a process keeps none: a cold build's sessions each import another header, so a Lake worker almost never takes a base whole, and extending and declining bases cost it more than they saved (a cold Mathlib cone: 136 s with none against 215 s with 8). A server whose sessions import the same headers again (the language server's file workers, the command line's runs) asks for some (`session_base::keep_bases`). An import a base holds nine tenths of is not kept (extending that base again costs less).
- **FR18 — A taking session runs the initializers itself.** A session taking a base MUST run the base's modules' initializers in its own session, while importing (`withImporting`: options and extensions register only then), as FR5 asks of an import, and MUST import cold when its registries are not then the base maker's, index for index: every environment extension's name and every persistent extension's name and index. The extension states a base holds are indexed so.
- **FR19 — Mutable state stays each session's.** A base MUST NOT hand a session mutable state another session made. When a session first takes a base, its extension states are walked (their objects in mapped module files excluded) for a reference cell that is not a global cell (FR2), a promise or an unfinished task; a slot whose state is such a cell (a cache an extension keeps per environment) MUST get, in each taking session, the initial state its extension makes (`mkInitial`), as a fresh process starts with. An environment a state captured (an interpreted closure's) is not walked through a base's own slot cells or constant maps: code reads an extension's state from the environment it is given. A base any other state of which reaches such an object, or whose persistent extension's state does, MUST be dropped, and its import made cold.
- **FR20 — Outputs are the cold import's.** A module elaborated in a session that took or extended a base MUST give the answer it gives importing cold (FR15's artifacts, byte for byte).
- **FR21 — A session extends a base.** A session whose import's first modules a base holds (in its order, imported as it imports them, from the same regions) MUST extend the base with its other modules (spec 011 FR31: the base's constant maps' bucket arrays copied, every entry shared) after running the base's modules' initializers (FR18), and refresh FR19's slots in the result.
- **FR22 — An import reads its files' facts once.** While an import runs, the facts it reads of the files of its modules (whether a module's loose parts or its own pack exist, a pack's identity, header and mapping, the package packs of a search-path directory) MUST be read from the file system at most once and shared by the threads of its session; the next import (of the session, or of the process outside sessions) MUST check them again, at a cost of one `statx` per directory it reads and none per file while the directory is unchanged (a pack is renamed into place, never changed in place), and a directory under a search-path directory that its parent's listing lacks MUST NOT be asked of the file system at all (spec 017 DEC-12: one listing of an installed package's `lib/lean` answers for every module). A pack's mapping MUST outlive the packs that hold it in a process running sessions. Every session of a lake worker read its whole closure's headers, listings and metadata again, on each thread its import ran on (about 16,000 `statx` and 7,700 `open`s a Mathlib module, Dec 19), which in a worker running many sessions made its system time.
- **FR16 — The win is measured end to end.** *(review)* The change that makes sessions the default MUST give before and after numbers from the same quiet machine for `lake build` of Batteries (`-j 16` and `-j 64`) and of Mathlib from source (`-j 64`): wall time, user CPU, system CPU, the whole process tree's `Pss_Anon`, and the number of live processes.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO: `sessions_run_modules_without_forking`; `oracle lean-tests`; `oracle mathlib` | unit, corpus |
| FR2 | `local_cells_take_the_plain_path`; `global_cells_carry_their_pristine_value` | unit |
| FR3 | `two_sessions_write_one_global_cell`; `session_locals_are_per_session` | unit |
| FR4 | TODO: `tasks_inherit_their_session`; `pool_threads_unbind_after_a_task` | unit |
| FR5 | TODO: `an_initializer_runs_once_per_session`; `a_session_without_the_module_sees_no_initializer_effect`; `kept_imports_restore_initializer_effects_per_session` | unit, integration |
| FR6 | TODO: `two_sessions_lock_one_global_mutex` | unit |
| FR7 | `xtask lake-slean-check` (its step 87: a module's messages, a kernel error's included, as a session of a lake worker, are the build's); TODO: `concurrent_sessions_streams_do_not_interleave` | unit, integration |
| FR8 | TODO: `sessions_resolve_relative_paths_in_their_own_directory`; `sessions_read_their_own_environment` | unit |
| FR9 | TODO: `heartbeats_and_cancellation_stay_in_their_session` | unit |
| FR10 | `a_panic_ends_only_its_session`; TODO: `an_exit_ends_only_its_session` | unit |
| FR11 | TODO: `sessions_seed_their_own_generator` | unit |
| FR12 | TODO: `native_plugins_run_in_a_subprocess`; `xtask global-state` | unit, CI |
| FR13 | `xtask global-state`; `an_unclassified_static_fails_the_gate`; `a_stale_entry_fails_the_gate` | unit, CI |
| FR14 | `xtask global-state`; `an_unrouted_os_call_fails_the_gate` | unit, CI |
| FR15 | `xtask sessions-shuffled`; `a_trace_command_line_is_parsed`; `seeded_shuffles_are_permutations_and_repeat`; `answers_are_read_by_id`; `artifacts_differing_in_a_byte_are_differences` | unit, integration, corpus |
| FR16 | `review: before and after numbers in the commit that makes sessions the default` | review |
| FR17 | `review: a cold Mathlib.Data.Matrix.Basic cone (936 modules, 8 sessions a worker) took 135.7 s with no base kept and 215 s with 8; with SLEAN_TUNE=session-bases=8, SLEAN_LOG=env-loader shows "base 2802" then "base taken 2802" for the later sessions of one import (Data/Matrix/Basic's header: 290 ms and 75 MB of heap a session cold, 60 ms and none taken; the module 5.1 s cold, 4.3 s on a base, 8 sessions at once as fast on a multi-threaded base as on a persistent one)` | unit, review |
| FR18 | `review: a taking session's initializers run under withImporting (register_option succeeds); a differing registry declines the base ("base declined")` | review |
| FR19 | `review: the walk finds the global cells of the builtin attributes' impls shared and Mathlib's LibraryRewrite cache (registerEnvExtension (IO.mkRef none)) each session's; a delaborator's captured environment reaches that cell and is left as it is` | review |
| FR20 | `xtask sessions-shuffled` (98 Mathlib/Order modules, bases on: byte-identical); `review: Mathlib.Data.Matrix.Basic as four sessions of one worker, two at a time (two cold, two taking a base): every artifact byte-identical to a fresh lean's` | corpus, review |
| FR21 | `xtask sessions-shuffled` (its sessions extending bases: "extend 2472 2473 memory" and others, byte-identical) | corpus |
| FR22 | `an_import_reads_a_directory_once`; `a_directory_a_root_lacks_is_not_there`; `a_replaced_pack_is_read_again`; `an_own_pack_overrides_the_package_pack` (spec 017 DEC-12) | unit |

## Decision log

### DEC-1 — One process with a session per module, instead of a fork per module

vjeux, Dec 18, 2026, 13:10 PT (relayed by the coordinator): approved building it, "Start right now". The fork per module (spec 031 FR66, spec 042 FR2) is what isolates modules today. It costs system CPU and copied pages (7,357 s of system CPU and 40.9 GiB of anonymous memory on Mathlib), and it cannot exist on Windows. Rejected alternatives:
- A fresh process per module imports cold every time.
- Reusing a process in place with a reset list (3ff30bba7 resets LibrarySuggestions' three references between runs) is never exhaustive. Aesop's `declaredRuleSetsRef` leaked across runs that way (Dec 17), and so did a parser an earlier module's elaboration added (Dec 18, `lazy_parser`).

### DEC-2 — Copy global cells on use, not at a session's start

A session copies a global cell when it first reads or writes it (FR3). It does not copy every global cell when it starts, because there are thousands of them and a module touches few. Only cells created during the pristine phase are global (FR2): the cells a run creates are reachable only from its own objects, so they stay on today's path at no cost. That keeps `MetaM`'s and `CoreM`'s state references, which every elaboration step reads, as fast as they are.

### DEC-3 — Exhaustiveness is proven by gates, not by lists

vjeux, Dec 18, 2026, 13:13 PT (relayed by the coordinator): "How do we know it's exhaustive?" Three gates make it mechanical, and they are requirements before any implementation:
- FR13: every global of the code base is classified.
- FR14: every operating-system primitive the runtime calls is routed.
- FR15: shuffled concurrent sessions must produce byte-identical outputs to fresh processes.

A hand-written list of known globals would miss the next one someone adds.

### DEC-4 — The process-global effects a session covers

vjeux, Dec 18, 2026, 13:11 PT (relayed by the coordinator) listed what belongs in a session besides references, locks and initializers:
- standard streams (FR7);
- the current directory and environment (FR8);
- heartbeats and cancellation (FR9);
- the Rust globals, the interpreter's and JIT's slots, and spec 011's registries included (FR5, FR13);
- exits and panics (FR10);
- the random generator (FR11);
- a subprocess only for native plugins (FR12).

### DEC-5 — What the fork hid

The first prototype, which ran a worker's modules as sessions one after another (Dec 18), found each of these by a failing module of Mathlib's `Mathlib.Order` cone and fixed it:
- the builtin keyed-declaration tables' parked entries, flushed into one session's copy only;
- another session's kept import (spec 011 FR32), which holds that session's initializer registrations;
- extension-index-keyed process bitsets (lazy and parallel import's marks), an extension index being each session's own;
- threads a port spawns (parallel import's workers) running outside the session;
- spec 011 FR30's registration positions (`DEFINED_BY`), which made a later session's own extensions "outside its closure", with empty states.

Each was invisible while every module ran in a child forked from a process that had imported nothing. Then the cone's 2,162 modules built as sessions are byte-identical to fresh processes' (FR15's artifacts), with 298 s of system CPU against 1,085 s. The gates of FR13 to FR15 exist because a list of such state is never known to be complete.

### DEC-6 — Sessions are `lake build`'s only worker mode

vjeux, Dec 18 19:42 PT (relayed by the coordinator): "Please ship the two things with the small leak regressions. Do we really need to hold?", with sessions to be made the default, the switch deleted, once full `oracle lean-tests` and full Mathlib pass in session mode. Both ran on Dec 18 with 8 sessions per worker:
- Mathlib v4.36.0 built from source: 18,249 jobs, 9,228 sessions, none declined or failed (26 minutes on 48 slots; the memory budget recycled workers 111 times, OQ2).
- `oracle lean-tests`: 4,552 of 4,563 pass and 7 are declined. The one failure, `tests/pkg/stateful_linter`, was the linter registries' process-wide tags written by sessions running at once (fixed: a session's registries are its own). The three `incr_header_*` timeouts spin in the olean writer outside any session and pass on main elsewhere.

The fork-mode worker (spec 031 FR66's forked children, probes, frozen imports and covering rule) is deleted with the switch. A request a session cannot run (native plugins or dynamic libraries, FR12; another directory; `--no-proof-cache`) is declined, and Lake runs it in a `lean` of its own, forked by spec 042's fork server on Linux. The memory budget stays the guard against what sessions leave behind (OQ2). Sessions don't load the packages' ahead-of-time native code (spec 015 FR4), for the reason the JIT stays off (OQ1): its `[init]` values and module initialization flags are process-wide globals. A worker that loaded Mathlib's library once its first build had linked it gave later sessions none of Mathlib's attributes or options ("Unknown attribute `[to_dual]`"); `xtask sessions-shuffled` over a tree with its libraries caught it. A package's tactics run interpreted in sessions until OQ1 gives native code per-session slots; the Mathlib build above ran that way, its libraries not yet linked.

### DEC-7 — A session takes a base by running its initializers again, not by replaying them

runtime and perf-snapshot, Dec 18, 2026 (the coordinator's split: shared bases, so that sessions stop importing the same modules again). Replaying an import's recorded initializer writes into a session (spec 011 FR19's way for images) would hand the session the values another session's initializers made: an `IO.Ref` an `initialize` made (Aesop's `declaredRuleSetsRef`) would become two sessions' cell. Running the initializers again is FR5's own rule and the `--incr-load` path's already, and costs 25 ms for Data/Matrix/Basic's 2,802 imported modules against the cold import's 290 ms. A base is multi-threaded and reference counted rather than persistent: Data/Matrix/Basic's elaboration as 17 sessions, 8 at once, took 19.5 s on a multi-threaded base and 19.7 s on a persistent one, and a reference counted base can be dropped (the least recently used past FR17's bound), so a worker keeps the bases its recent modules made, which the next modules' imports extend (a module importing the one built before it first). Its walk (FR19, 0.7 s for 2,802 modules) waits for the first session that takes it: most imports are never taken. The constant maps stay Lean's `Std.HashMap`s: code compiled against Std inlines their bucket indexing, so an overlay map would hide constants from code that folds `map₁` directly, and `map₂` keeps only the module's own constants (`mkModuleData` exports it).

## Open questions

- **OQ1 — Code that reads `[init]` values by address.** Native code (slean's own image, ahead-of-time package libraries, the JIT) reads an `[init]` declaration's value from a C global. FR5 needs a per-session indirection for user modules' slots. The open choices are a session lookup the JIT emits, or making ahead-of-time libraries with such globals subprocess-only.
- **OQ2 — Memory a session leaves behind (resolved Dec 18).** A forked child's memory goes away at its exit. A session allocates environments and values that a process keeps until it ends (`leakEnv`, closed terms, `[init]` values, `Runtime.forget`); without reclaiming them at the session's end, the process grows with every module (17.6 MiB a session for an empty module). Each retainer, found by a census of the blocks one session left live after the next, is fixed in its primitive:
  1. `Runtime.forget` (`run_frontend` forgets its snapshot tree, which holds the environment; the import forgets its state) hands the reference to the bound session, which releases it at its end.
  2. A session's import builds neither its constant maps nor its environment persistent (`finalize_import`).
  3. `[init]` values are the session's (FR5).
  4. A Lean thread runs its finalizers when it ends, as Lean's `thread_main` does.
  5. A session is no batch elaboration, whose speculative checks would freeze its declarations.
  6. Idle workers release their per-thread caches over a session's objects (spec 010 FR24): slean-ir's cached interpreter, name resolution's, the LCNF imported entries' and the name unresolver's.

  After: 0.1 MiB a session over 30 empty modules and 0.3 MiB over 240 small ones. What stays is bounded: slean-ir's answers for up to 8 import sets, and the kernel's and the speculation engine's pools until the next session's checks. The memory budget (spec 031 FR66) stays as the guard. Tests: `runtime_forget_in_a_session_is_released_when_it_ends`, `a_lean_threads_finalizers_run_when_it_ends` (slean-rt), `a_session_is_no_batch_elaboration` (slean-rt-core), `releasing_the_threads_interpreter_drops_its_environment` (slean-ir).
- **OQ3 — Where the sessions run.** The candidates are inside the `lake` process itself or in one `lean --lake-worker` process serving many requests at once (the protocol already numbers them). In both, Lake's own state must be kept apart from the modules' sessions.
- **OQ4 — Shared imports.** Resolved (FR17 to FR21, DEC-7). Open: forcing ahead the lazy states every taking session reads, rather than in the first session that needs one; validating a base's files once per Lake build instead of `stat`ing them for each session; and which bases a worker keeps when Lake knows its build plan (the imports its next modules make).

### DEC-8 — One single multithreaded process for `lake build`; delete all `fork()` server code

vjeux, Dec 19, 2026: "We should kill the fork thingy and only have one process with threads".

**Target architecture.**
1. **Delete all `fork()` infrastructure completely** (`fork_server.rs`, `worker_zygote.rs`, `replicas.rs`, `fork_runtime`) once sessions beat the pre-flip cold Mathlib bar (`503 s` / `3:26` Order cone).
2. **Collapse multi-process `lean --lake-worker` pools (`6 x 8`) into ONE single multithreaded process** (running Lake scheduling and Lean elaboration sessions in shared address space — halving peak RAM `65 GB -> 33 GB`, enabling direct RAM handoff of compiled modules per spec 017 DEC-13, and eliminating cross-process Avenue 2 pre-import routing).
3. **Prerequisites before collapsing from `ceil(slots / 8)` workers to `1` process:** eliminate the measured `1 x 48` single-process contention walls — (a) `SessionLocal KNOWNS` (landed, `61a1923cb`), (b) `fs_view` + `(dev, ino)` pack-open cache + DEC-12 sparse `readdir` eliminating the `2.04M` `statx` / `202k` `openat` fd-table storm (`perf-snapshot` + `perf-corpus-lake`), (c) `plan_extend` shared bases (`runtime`), and (d) sharding the remaining process-wide task-manager queue and allocator locks so `1 x N` scales cleanly in wall time AND keeps half the RAM. Dec 19, 2026.

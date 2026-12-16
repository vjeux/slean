//! spec 007 FR3–FR8: the environment variables slean reads, all of them listed here.
//!
//! A user sets one of [`USER_VARS`]: eight knobs, and four lists that hold everything else:
//!
//! - `SLEAN_LOG=<area>[=<file>][,…]` ([`log`]): diagnostics of an area ([`LOG_AREAS`]), on
//!   stderr or appended to a file; `all` is every area.
//! - `SLEAN_OFF=<feature>[,…]` ([`off`]): subsystems that are on by default, turned off
//!   ([`OFF_FEATURES`]).
//! - `SLEAN_TUNE=<key>=<value>[,…]` ([`tune`]): numbers (thresholds, sizes, thread counts,
//!   timeouts: [`TUNE_KEYS`]).
//! - `SLEAN_DEBUG=<flag>[,…]` ([`debug`]): developers' checks and traces ([`DEBUG_FLAGS`]).
//!
//! The lists are read at each call, as the variables they replace were (tests set them in their
//! own process); a caller on a hot path keeps the answer. What slean passes to its own processes is
//! named `SLEAN_INTERNAL_*` ([`INTERNAL_VARS`]).
//! `cargo xtask env-check` refuses a `SLEAN_*` name in the source that is none of these (and not
//! yet migrated: [`LEGACY_VARS`], which only shrinks), and an area, feature, key or flag that is
//! not listed.

use std::ffi::OsString;
use std::path::PathBuf;

/// A documented name: what it is called and what it does.
#[derive(Debug, Clone, Copy)]
pub struct Entry {
    pub name: &'static str,
    pub doc: &'static str,
}

const fn e(name: &'static str, doc: &'static str) -> Entry {
    Entry { name, doc }
}

/// spec 007 FR3: the variables a user may set, each documented.
pub const USER_VARS: &[Entry] = &[
    e(
        "SLEAN_KERNEL",
        "The kernel that checks declarations: `nbe` (the fast kernel, the default for the Lean versions whose kernel rules it implements, up to v4.36) or `ref` (the reference port, the default from v4.37).",
    ),
    e(
        "SLEAN_PROOF_CACHE",
        "The proof-term cache of batch elaboration: `0` keeps none, a directory moves it.",
    ),
    e(
        "SLEAN_CDN",
        "Prebuilt dependencies from slean's CDN: a channel, or `0` for none.",
    ),
    e(
        "SLEAN_OLEAN",
        "`1`: read and write `.olean` files as Lean does, rather than slean's native stores.",
    ),
    e(
        "SLEAN_IMAGES",
        "Import images: `0` uses none, `load` reads them but writes none, `always` writes one on the first miss; a compile Lake drives uses none unless `lake` or `always` (spec 011 FR28).",
    ),
    e(
        "SLEAN_JIT",
        "`0`: interpreted code is never compiled to native code just in time.",
    ),
    e(
        "SLEAN_DAEMON",
        "`1`: `lean` is served by a build daemon (spec 030 FR11).",
    ),
    e(
        "SLEAN_REPL_SERVER",
        "A socket: `slean repl` sends its session to the shared REPL server there.",
    ),
    e(
        "SLEAN_LOG",
        "`<area>[=<file>][,…]`: an area's diagnostics on stderr, or appended to the file; `all` is every area.",
    ),
    e(
        "SLEAN_OFF",
        "`<feature>[,…]`: turns off subsystems that are on by default.",
    ),
    e(
        "SLEAN_TUNE",
        "`<key>=<value>[,…]`: tuning numbers (thresholds, sizes, thread counts, timeouts).",
    ),
    e(
        "SLEAN_DEBUG",
        "`<flag>[,…]`: developers' checks and traces.",
    ),
];

/// spec 007 FR7: what slean passes to its own processes and tests (not knobs).
pub const INTERNAL_VARS: &[Entry] = &[
    e(
        "SLEAN_INTERNAL_WORKER_ZYGOTE",
        "The language server's worker zygote's socket, which the watchdog gives the workers it spawns: such a `lean --worker` asks the zygote for a forked worker (spec 042 FR1).",
    ),
    e(
        "SLEAN_INTERNAL_B0_IR",
        "Directories of IR (a path list) that B0's resolver alone reads after its search path, never imports (spec 002 FR30): a measuring run of the stage0-free bootstrap points it at a release's `lib/lean`.",
    ),
    e(
        "SLEAN_INTERNAL_FORK_SERVER_AGAIN",
        "Set in the image a native build's fork-server runs itself again in after a cold walk, whose pools it cannot fork with (spec 030 FR29).",
    ),
    e(
        "SLEAN_INTERNAL_PRINT_PREFIX_PROBE",
        "Set in the `lean --print-prefix` slean-ir runs to find the toolchain, which then runs none in turn.",
    ),
    e(
        "SLEAN_INTERNAL_IR_COMMIT",
        "slean-ir's source hash, which its build script gives the compiler (AOT libraries record it).",
    ),
    e(
        "SLEAN_INTERNAL_LLVM_NATIVES_CHILD",
        "Marks the child process of slean-compiler-ir's LLVM natives test.",
    ),
    e(
        "SLEAN_INTERNAL_EPOCH_ROLE",
        "Marks the child processes of slean-image's build-epoch test.",
    ),
    e(
        "SLEAN_INTERNAL_EPOCH_DIR",
        "The directory of slean-image's build-epoch test's links (`lake`, and the wrappers `perf` and `lean`).",
    ),
    e(
        "SLEAN_INTERNAL_MEMCHECK_CHILD",
        "Marks the child processes of slean-rt-core's memory-check tests.",
    ),
    e(
        "SLEAN_INTERNAL_NATIVE_IMPORTS",
        "A file of the modules slean-build compiled natively, which a child `lean` must not interpret.",
    ),
    e(
        "SLEAN_INTERNAL_TERM_TABLE_PROBE",
        "Set by slean-term's chunk-table memory test for the child process it measures alone.",
    ),
    e(
        "SLEAN_INTERNAL_TRACE",
        "A file every slean invocation appends its arguments to: the oracle's record of what ran.",
    ),
    e(
        "SLEAN_INTERNAL_COVERAGE_DIR",
        "Where a coverage build writes the functions it reached, at exit (the oracle's coverage).",
    ),
    e(
        "SLEAN_INTERNAL_LINK_ARGS",
        "The link line `cargo xtask stdlib` gives the build scripts of slean's binaries.",
    ),
];

/// spec 007 FR4: the areas of `SLEAN_LOG`.
pub const LOG_AREAS: &[Entry] = &[
    e(
        "import-census",
        "When an import finishes: the resident memory by kind of mapping (module regions, images, stores, code, heap) and the heap bytes the environment reaches, by constant map, extension state and header; when a module's elaboration finishes (before its files are written): the heap its results reach (the environment, info trees, messages, traces, the rest of the snapshot tree) and the heap they do not.",
    ),
    e(
        "jit",
        "Each batch slean-ir compiles just in time: its name, time, size and functions, or why it failed.",
    ),
    e(
        "aot",
        "Each ahead-of-time library: loaded, or why not; `slean build --aot`'s decisions.",
    ),
    e(
        "probe",
        "The all-Rust binary's gaps: a native of Lean's own modules this process lacks (`native-miss`, once per symbol; spec 015 FR17).",
    ),
    e(
        "image",
        "Each import-image lookup and save: hit, miss, reject (with its reason), marker, save, save-failed.",
    ),
    e(
        "image-stats",
        "What each import image saved or loaded holds and costs (sizes and times).",
    ),
    e(
        "image-key",
        "Every part of each import key computed, to find what differs between two keys.",
    ),
    e(
        "simp-arena",
        "Under SLEAN_TUNE=simp-arena=shadow: each candidate simp theorem the rigid-mismatch test rejected that `isDefEq` accepted, or whose `isDefEq` minted a name or changed the metavariable context (a wrong rejection; spec 022 FR16).",
    ),
    e(
        "slots",
        "Each generated import slot's outcome: the Rust entry, none, or a signature that differs.",
    ),
    e(
        "originals",
        "Each compiled original (`slean_lean_<symbol>`) looked up at run time (link-check --discover).",
    ),
    e(
        "nbe-stats",
        "The fast kernel's operation counts for the run (non-zero in `nbe-stats` feature builds).",
    ),
    e(
        "nbe-heavy-kinds",
        "With `SLEAN_LOG=nbe-heavy`, the kinds of values each declaration it reports left its worker most of: neutral applications by head constant and arity, projections by field.",
    ),
    e(
        "nbe-heavy",
        "Each declaration after whose check a fast-kernel worker holds 256 MiB or more (`SLEAN_TUNE=nbe-heavy-mib`): its name, the worker's bytes, values and overlay terms. And each declaration deferred by the run's heavy budget (spec 014 FR28).",
    ),
    e(
        "nbe-stats-decl",
        "The fast kernel's operation counts per declaration, and for the run.",
    ),
    e(
        "read-times",
        "The phases of reading an export (parse, build, index) and their times.",
    ),
    e(
        "leanchecker",
        "What leanchecker's fast path did: declarations accepted, modules read, or why it replayed.",
    ),
    e(
        "sat-inprocess",
        "In-process CaDiCaL's identity evidence: the binary run too, and whether its answers match (JSON lines).",
    ),
    e(
        "sat-bitblast",
        "The flat bitblaster against Std's compiled one, per tactic call (JSON lines).",
    ),
    e(
        "daemon",
        "One JSON line per check routed to the build daemon: the request, its exit code, times, reuse.",
    ),
    e(
        "record",
        "One JSON line per command recorded (its reads and writes); also turns recording on.",
    ),
    e(
        "lake-archive",
        "A dependency's downloaded build archive (spec 031 FR18): whether Lake's own `Package.fetchBuildArchive` ran, and whether the archive it unpacked was stripped of native code and marked.",
    ),
    e(
        "lake-native",
        "Each `lake` invocation: run natively (`native: …`) or handed to Lean's Lake (`delegated: …`).",
    ),
    e(
        "import-order",
        "Each import's module order (`importModulesCore`'s, the toolchain's modules included): one line per import, its file and the modules (spec 030 FR28).",
    ),
    e(
        "part-memo",
        "Each module part read while the part memo records (a fork-server and its children, spec 030 FR29): what a child could not take from its parent.",
    ),
    e(
        "fork-server",
        "A native `lake build`'s fork-server: whether it started, how many modules it preloaded, and why jobs run in fresh processes (spec 030 FR29).",
    ),
    e(
        "import-bases",
        "A native `lake build`'s plan: each root module's dependency import prefix and the fork-server bases that would serve them (spec 030 FR28).",
    ),
    e(
        "b0-resolve",
        "Each symbol B0 (a slean linked without Init/Std C, spec 002 FR30) resolves from the IR, once per process: symbol, CLOCK_REALTIME ns, pid, `-`; each process first writes `#pid argv` (the cold-tail trace's format).",
    ),
    e(
        "cold-tail-trace",
        "Each function of the IR archive (`xtask slean --cold-tail-trace`) at its first run: symbol, CLOCK_REALTIME ns, pid, the archive initializer running (or -); each process first writes `#pid argv`.",
    ),
    e(
        "cdn",
        "What the CDN installed, or why not: into the file only (never stdout or stderr; spec 037 FR5).",
    ),
    e(
        "server-fast",
        "The language server's fast reports: each version's decision and why (spec 030 FR26).",
    ),
    e(
        "exact-index",
        "Each library-search index lookup (hit, miss, refused) and save (saved, skipped, removed).",
    ),
    e(
        "proof-cache",
        "Each theorem's outcome in the proof-term cache: hit, miss, stored, skipped (spec 038 FR6).",
    ),
    e(
        "whnf-memo",
        "Each thread's counts of the replay memo of `whnf` on terms with free variables, every 10 s: lookups, hits, stores, calls not recorded (spec 027 FR12).",
    ),
    e(
        "fast-kernel",
        "The fast kernel's disagreements with the reference kernel (spec 014 FR15): `slean-kernel disagreement: <decl> reference=<…> fast=<…>`, on standard error when this area is off.",
    ),
    e(
        "rc-census",
        "At exit, the reference-count census (spec 010 FR35): releases of thread-shared objects (atomic) against single-threaded last references, their objects' shapes and callers, and what lean_mark_mt marks and for whom.",
    ),
    e(
        "fast-kernel-all",
        "A line for every declaration the fast kernel checked beside the reference (`SLEAN_DEBUG=fast-kernel-check`): both verdicts and times, and what the fast kernel loaded.",
    ),
    e(
        "par-kernel",
        "Each kernel check's speculative check (spec 013 FR9): used, or why not.",
    ),
    e(
        "region-stats",
        "What the run read of regions, as it exits: `regions <mapped> <resident>` bytes of the region cache's mappings (where `/proc` is), then `region-reads <read> <relocated> <walked>` (spec 038 FR4).",
    ),
];

/// spec 007 FR5: the features of `SLEAN_OFF`.
pub const OFF_FEATURES: &[Entry] = &[
    e(
        "regions",
        "The region cache (spec 038 DEC-2): each import decodes the stores it reads.",
    ),
    e(
        "module-summaries",
        "The logs of module files' summaries (imports, module system; spec 017 FR27): an import reads each file's objects.",
    ),
    e(
        "olean-validated",
        "The record of validated region files (spec 017 FR22): every region is walked.",
    ),
    e(
        "aot",
        "Ahead-of-time libraries: neither built by `slean build` nor loaded (spec 015 FR4).",
    ),
    e(
        "aot-charge",
        "Ahead-of-time code charging the heartbeats the interpreter would spend.",
    ),
    e(
        "sat-inprocess",
        "`External.satQuery` with CaDiCaL in process; the `cadical` binary runs instead (spec 028 FR5).",
    ),
    e(
        "sat-bitblast",
        "slean-sat's flat bitblaster; Std's compiled code runs instead (spec 028 FR9).",
    ),
    e(
        "daemon-fast",
        "The build daemon's fast path for edits inside one command (spec 030 FR18).",
    ),
    e(
        "lake-native",
        "slean's Rust Lake: every `lake` command goes to Lean's Lake.",
    ),
    e(
        "aot-inline",
        "Inlining small callees of the module (object code) or batch (just in time) slean compiles (spec 015 FR23).",
    ),
    e(
        "aot-scalar-replace",
        "Scalar replacement of the constructors inlining leaves unescaped (spec 015 FR23).",
    ),
    e(
        "aot-stack-alloc",
        "Constructors passed only to parameters that never let them escape, kept in their caller's stack frame (spec 015 FR25).",
    ),
    e(
        "apply-n-direct",
        "Compiled code calling a closure with up to 16 arguments through `lean_apply_<n>` (spec 015 FR26); `lean_apply_n` with an array instead.",
    ),
    e(
        "int-inline",
        "Compiled code adding, subtracting and comparing small `Int`s inline, as `lean.h` does (spec 015 FR27).",
    ),
    e(
        "native-slean",
        "Builds keep modules as `.slean` files; `.olean` files instead (spec 038 FR2).",
    ),
    e(
        "server-fast",
        "The language server's fast reports of edits inside one command (spec 006 FR9).",
    ),
    e(
        "server-collect",
        "The language server's file worker giving memory back after each reported version (spec 030 FR30).",
    ),
    e(
        "repl-header-cache",
        "The REPL's cache of imported headers: every request imports again.",
    ),
    e(
        "server-proof-cache",
        "The language server's reads of the proof-term cache: every theorem is elaborated (spec 038 FR6).",
    ),
    e(
        "repl-proof-cache",
        "The REPL's reads of the proof-term cache: every theorem is elaborated (spec 038 FR6).",
    ),
    e(
        "repl-fork",
        "`slean repl --serve`'s sessions in forked children (spec 034 FR13): each on a task of the server instead.",
    ),
    e(
        "server-fork",
        "The language server's file workers forked from a zygote (spec 042 FR1): each spawned and importing alone.",
    ),
    e(
        "exact-index",
        "The library-search index: neither read nor saved (spec 027 FR6).",
    ),
    e(
        "lazy-import",
        "Pure extensions' imported states computed on first use; computed at import instead (spec 017 FR25).",
    ),
    e(
        "parallel-import",
        "Pure extensions' imported states computed on workers (spec 017 FR10).",
    ),
    e(
        "proof-cache-precheck",
        "The proof-term cache's check of a hit before it is used (for measurements: spec 038 FR6).",
    ),
    e(
        "whnf-memo",
        "The replay memo of `whnf` on terms with free variables and no metavariables, without a heartbeat limit (spec 027 FR12).",
    ),
    e(
        "par-kernel",
        "Speculative kernel checks: a declaration's check run ahead, on its own thread, while the elaborator goes on (spec 013 FR9).",
    ),
    e(
        "spec-freeze",
        "Freezing the declarations speculative checks share across threads, in a batch elaboration (spec 010 FR17).",
    ),
    e(
        "region-archives",
        "Region archives on the import path: each region is read from its own file (spec 038 DEC-2).",
    ),
    e(
        "db-cache",
        "The cache of unpacked compact databases (spec 018 FR11): each is unpacked into memory.",
    ),
];

/// spec 007 FR6: the keys of `SLEAN_TUNE`.
pub const TUNE_KEYS: &[Entry] = &[
    e(
        "fork-server-start",
        "The root package's module job that starts a native build's fork-server (spec 030 FR29, `SLEAN_DEBUG=fork-server`; default 2, so a one-module rebuild starts none): the jobs before it, and those that start while it preloads, run in fresh processes. `wait`: the first job starts it and every job waits until it is ready (deterministic, for tests).",
    ),
    e(
        "omega-pruning",
        "`on`: in a theorem's value, omega skips a case split's other branch when one branch proves `False` without its hypothesis, so its proofs can differ from Lean's (spec 001 DEC-7); `off` (the default): Lean's proofs.",
    ),
    e(
        "omega-fresh-big-literals",
        "`1`: an omega proof holding a natural number literal past the boxed range is built afresh at each use, as Lean's omega builds it, so that a module's `.olean` holds Lean's copies of its big numbers and is byte-identical to Lean's (spec 017 FR1: the core library built from source keeps the release's bytes); unset (the default): such proofs are shared like any other (spec 001 DEC-8: an equivalent file, much faster on omega proofs over big numbers).",
    ),
    e(
        "jit-threshold",
        "Runs of an interpreted function before it is compiled just in time (default 1536).",
    ),
    e(
        "jit-tier2",
        "Further runs before a quickly compiled batch is compiled again thoroughly (default 16384; 0: one thorough tier).",
    ),
    e(
        "jit-rc-inline-max",
        "The largest JIT batch (IR instructions) that counts references inline rather than through helpers (default 64; 0: always helpers).",
    ),
    e(
        "image-max-bytes",
        "The size the import-image directory is kept under (default 20 GiB).",
    ),
    e(
        "image-build-savers",
        "How many import images one Lake build saves at once (default a quarter of the machine's threads, from 1 to 4; spec 011 FR24).",
    ),
    e(
        "image-evicted-days",
        "How long, in days, a key whose import image was evicted before any load is not saved again (spec 011 FR20; default 7, 0 saves again at once).",
    ),
    e(
        "image-threads",
        "The threads that authenticate and validate an import image (default: the cores, up to 8).",
    ),
    e(
        "memcheck-quarantine-mib",
        "The MiB of newer frees before a freed block leaves memcheck's quarantine (default 256).",
    ),
    e(
        "purge-delay-ms",
        "How long free memory stays unused before the allocator gives it back (default 5000).",
    ),
    e(
        "burst-mib",
        "How many MiB a declaration must grow its thread's heap by for its end to give memory back (default 16).",
    ),
    e(
        "pool-reserve-mib",
        "The MiB of empty segments kept for reuse when a burst's memory goes back (default 64).",
    ),
    e(
        "glibc-arena-max",
        "slean's processes: glibc's maximum number of malloc arenas (default 2; 0: glibc's default), unless MALLOC_ARENA_MAX is set (spec 010 FR38).",
    ),
    e(
        "glibc-mmap-threshold-kib",
        "slean's processes: glibc's fixed mmap threshold in KiB (default 256; 0: glibc's growing default), unless MALLOC_MMAP_THRESHOLD_ is set (spec 010 FR38).",
    ),
    e(
        "glibc-trim-threshold-kib",
        "slean's processes: glibc's trim threshold in KiB (default 128; 0: glibc's default), unless MALLOC_TRIM_THRESHOLD_ is set (spec 010 FR38).",
    ),
    e(
        "nbe-session-log2",
        "log2 of the values a fast-kernel session keeps before it is reset (default 18).",
    ),
    e(
        "nbe-heavy-mib",
        "The worker size in MiB from which `SLEAN_LOG=nbe-heavy` reports a declaration (default 256).",
    ),
    e(
        "nbe-region-min",
        "The values a fast-kernel region must have made to be rolled back when it ends (spec 014 FR30; default 8).",
    ),
    e(
        "nbe-region-from",
        "The values a fast-kernel session holds before the weak head normal forms of closed values are regions, rolled back when they end (spec 014 FR30; by default none; 0: every one, as the tests that check rollbacks run).",
    ),
    e(
        "nbe-heavy-budget-mib",
        "The MiB a fast-kernel run's heavy workers (128 MiB or more each) hold together before the next one's declaration is deferred (spec 014 FR28; default three quarters of the memory available to the process when the run starts).",
    ),
    e(
        "kcheck-cold-proofs",
        "`on`: `slean-kcheck` runs as with `--cold-proofs` (spec 014 FR26): the term store leaves out the expressions only theorems' values use, decoded for the checks that need them.",
    ),
    e(
        "check-order",
        "`file`: `slean check` checks declarations in file order rather than by dependencies.",
    ),
    e(
        "check-show",
        "The failures `slean check --olean` lists (default 50).",
    ),
    e(
        "sat-portfolio",
        "CaDiCaL instances raced per query, at most 64 (default 1: no portfolio; spec 028 FR6).",
    ),
    e(
        "sat-cache",
        "A directory: solver answers are kept there and reused (opt-in; spec 028 FR8).",
    ),
    e(
        "daemon-fast",
        "`full`: each fast answer's full run before the next check (FR18); `deferred` (default): later.",
    ),
    e(
        "daemon-dir",
        "The directory of the build daemons' sockets, locks and logs (default: XDG_RUNTIME_DIR's).",
    ),
    e(
        "daemon-idle-secs",
        "Seconds without a request before a build daemon exits (default 900).",
    ),
    e(
        "daemon-imports",
        "Imports a daemon process serves before a new one takes over (default 3).",
    ),
    e(
        "daemon-max",
        "Build daemons of one binary and environment at once (default 3).",
    ),
    e(
        "daemon-max-rss-mb",
        "The resident memory (MiB) past which a daemon exits after a check (default: a sixth of RAM).",
    ),
    e(
        "daemon-files",
        "Files a daemon keeps elaborated (default 8).",
    ),
    e(
        "daemon-start-timeout-secs",
        "How long a client waits for a daemon to start (default 120).",
    ),
    e(
        "daemon-env",
        "`all`: every environment variable keys the daemon, not only Lean's (spec 030 FR14).",
    ),
    e(
        "daemon-env-key",
        "`A:B:…`: variables that join the daemon's key.",
    ),
    e(
        "precompile",
        "`clang`: Lake's precompiled libraries are built with clang as stock Lake does (spec 031 DEC-6).",
    ),
    e(
        "record-trace-ext",
        "An extension name: where each recorded whole read of it comes from (with `record-names`).",
    ),
    e(
        "snapshot-capacity",
        "Proof-state snapshots a file worker keeps (spec 032 FR5).",
    ),
    e(
        "snapshot-max-stuck",
        "Stuck snapshot candidates before a worker refuses branch requests (default: half the threads).",
    ),
    e(
        "exact-index-dir",
        "A directory of library-search indexes, read and saved from every process (20 GiB budget).",
    ),
    e(
        "exact-index-save",
        "`all`: every process saves to the cache's index directory, not only long-lived ones (20 GiB budget).",
    ),
    e(
        "exact-index-max-bytes",
        "The library-search index directory's budget (default 5 GiB, 20 GiB when every process saves).",
    ),
    e(
        "exact-index-min-build-ms",
        "The tree build time below which an index is not saved (default 2000).",
    ),
    e(
        "proof-cache-max-gb",
        "The proof-term cache directory's bound in GiB, a decimal (default 8; 0: none).",
    ),
    e(
        "proof-cache-min-ms",
        "The elaboration time (ms, a decimal) below which a body is not stored (default 5; 0: every body).",
    ),
    e(
        "whnf-memo-min-work",
        "The fewest `whnf` and `isDefEq` entries a call on terms with free variables must make (its own included) for the replay memos to record it (default 8; spec 027 FR12, FR13).",
    ),
    e(
        "aux-def-memo",
        "0: no per-thread memo of `isAuxDef` for imported constants, which whnfCore asks of every definition at an application's head (default 1: the memo; spec 027 FR14).",
    ),
    e(
        "simp-arena",
        "shadow: simp's exact rigid-mismatch test of a candidate theorem runs beside `isDefEq`, logging wrong rejections to SLEAN_LOG=simp-arena; on: rejected candidates skip `isDefEq` (default off; spec 022 FR16).",
    ),
    e(
        "whnf-memo-limited",
        "0: the whnf and isDefEq replay memos run only without a heartbeat limit (default 1: under a limit too, while an eighth of it is left; spec 027 FR12).",
    ),
    e(
        "cache-max-gb",
        "The caches' total budget in GiB (default 25), shared as slean-config's lru::SHARES say (spec 007 FR9).",
    ),
    e(
        "cdn-max-bytes",
        "The CDN cache's budget, its hydrated objects under half of it (default: its share, 0.5 GiB; spec 007 FR9).",
    ),
    e(
        "plugin-shims-max-bytes",
        "The plugin shims' cache budget (default: its share, 0.5 GiB; spec 007 FR9).",
    ),
    e(
        "module-summaries-max-bytes",
        "The module summaries' cache budget (default: its share less the `lean --version` answers', about 0.25 GiB; spec 007 FR9).",
    ),
    e(
        "lean-version-max-bytes",
        "The budget of the `lean --version` answers Lake keeps (default: a 256th of the module summaries' share, 1 MiB; spec 007 FR9).",
    ),
    e(
        "par-kernel-workers",
        "The most threads that run speculative kernel checks (spec 013 FR9; default: half the CPUs, at most 8; 0: none).",
    ),
    e(
        "region-cache-days",
        "Days a region cache entry is kept unused (default 30; 0 keeps every entry; spec 038 FR7).",
    ),
    e(
        "region-cache-max-gb",
        "The GiB of archives the region cache keeps (default: its share of `cache-max-gb`; spec 038 FR7).",
    ),
    e(
        "region-archives",
        "`build`: builds archive their directories' regions too, not only the region cache (spec 038 DEC-2).",
    ),
    e(
        "decode-threads",
        "The segments of a store decoded at once (default: the cores, at most 16; spec 018 FR12).",
    ),
    e(
        "fill-threads",
        "The modules whose files a store fills the region cache with at once (default: the cores, at most 8; spec 038 FR7).",
    ),
    e(
        "db-cache-dir",
        "Where unpacked compact databases are kept (default: the cache's `unpacked-db`; spec 018 FR11).",
    ),
    e(
        "db-proof-cache-mb",
        "The MiB of decompressed proof blocks a database keeps (default 256; spec 018 FR8).",
    ),
];

/// spec 007 FR6: the flags of `SLEAN_DEBUG`.
pub const DEBUG_FLAGS: &[Entry] = &[
    e(
        "fork-server",
        "A native `lake build` runs its modules' `lean` in a fork-server whose parent read the dependency modules once (spec 030 FR29).",
    ),
    e(
        "whnf-core-shadow",
        "Step 3 Phase 3.1.a: each outermost `whnfCore` of a term without metavariables is redone on the reference checker's reductions under Meta's context and compared, the real result returned (spec 027 FR15); counts and times on standard error.",
    ),
    e(
        "defeq-shadow",
        "Step 3 Phase 3.1.d: each outermost `isDefEq` of terms without metavariables is redone on the reference checker's `is_def_eq` under Meta's context and its verdict compared, the real one returned (spec 027 FR15); counts and times on standard error.",
    ),
    e(
        "whnf-shadow-samples",
        "The `whnfCore` and `whnf` shadows' reports add a few differing terms per head (spec 027 FR15).",
    ),
    e(
        "whnf-shadow",
        "Step 3 Phase 3.1.a: each outermost `whnf` of a term without metavariables is redone on the reference checker's reductions under Meta's context and compared, the real result returned (spec 027 FR15); counts and times on standard error.",
    ),
    e(
        "omega-check",
        "Each `omega` proof is built a second time without shared parts, and the two must be the same term (spec 001 FR2).",
    ),
    e(
        "cranelift-verify",
        "Runs Cranelift's IR verifier on every function compiled (always on in debug builds).",
    ),
    e(
        "image-sync",
        "Saves import images in the importing process rather than a forked child.",
    ),
    e(
        "memcheck-sites",
        "Memcheck also records where each block was allocated and freed.",
    ),
    e(
        "decl",
        "The fast kernel prints each declaration's type and value.",
    ),
    e(
        "unfold",
        "The fast kernel counts unfoldings and derived rules, and prints the values it brings to whnf.",
    ),
    e(
        "panic",
        "The fast kernel panics at its first failed definitional-equality check (a debug stop).",
    ),
    e("trace-delta", "The kernel traces each lazy delta step."),
    e(
        "trace-pp",
        "The fast kernel prints the terms of each lazy delta step it traces.",
    ),
    e(
        "daemon-fast",
        "Prints what the fast path's conflict check found changed, per command.",
    ),
    e(
        "record-names",
        "Keeps names for fingerprints, shown in the record log.",
    ),
    e(
        "record-frameless",
        "Prints the extension writes made outside command frames.",
    ),
    e(
        "pp-unresolve-check",
        "Checks each name unresolve answer against the one MetaM computes (a panic on a difference).",
    ),
    e(
        "lazy-import-check",
        "Each lazily imported state also computed at import and compared (a report on stderr).",
    ),
    e(
        "parallel-import-check",
        "Each state a worker computed also computed in the loop and compared (a report on stderr).",
    ),
    e(
        "import-rescan-check",
        "Each later import pass also rescans every module, compared structurally (spec 017 FR25).",
    ),
    e(
        "fast-kernel-check",
        "The reference kernel decides each declaration a batch elaboration adds, and the fast kernel checks it beside it (spec 014 FR15): a different verdict goes to `SLEAN_LOG`'s `fast-kernel`.",
    ),
    e(
        "compact",
        "A native value an `.olean` cannot hold is named by its class's finalizer (spec 017 FR1).",
    ),
    e(
        "stack-sentinel",
        "The constructors spec 015 FR25 would keep on the stack are heap-allocated and checked exclusive where they die: a retained one aborts (FR24's escape analysis checked).",
    ),
];

/// spec 007 FR8: the variables read before the consolidation, not yet moved under the lists
/// above. `cargo xtask env-check` allows them, and only them; each migration removes some, and
/// none is ever added.
pub const LEGACY_VARS: &[&str] = &[];

/// Whether `name` is a variable slean may read: a user's, an internal one, or not yet migrated.
pub fn is_known_var(name: &str) -> bool {
    USER_VARS
        .iter()
        .chain(INTERNAL_VARS)
        .any(|v| v.name == name)
        || LEGACY_VARS.contains(&name)
}

fn listed(list: &[Entry], name: &str) -> bool {
    list.iter().any(|x| x.name == name)
}

/// A comma-separated list variable, read now: its items, trimmed, empty ones left out.
fn items(var: &str) -> Vec<String> {
    parse_items(std::env::var_os(var))
}

fn parse_items(v: Option<OsString>) -> Vec<String> {
    v.map(|v| {
        v.to_string_lossy()
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    })
    .unwrap_or_default()
}

/// Where an area's diagnostics go ([`log`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogTarget {
    Stderr,
    File(PathBuf),
}

impl LogTarget {
    /// Writes `text` (one or more whole lines) to stderr, or appends it to the file in one write
    /// (so that lines of processes logging to one file do not interleave); errors are dropped.
    pub fn write(&self, text: &str) {
        use std::io::Write;
        match self {
            LogTarget::Stderr => {
                let _ = std::io::stderr().write_all(text.as_bytes());
            }
            LogTarget::File(p) => {
                if let Ok(mut f) = std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(p)
                {
                    let _ = f.write_all(text.as_bytes());
                }
            }
        }
    }
}

/// `SLEAN_LOG`'s target for `area` among `items`: its last `area` or `area=<file>`, else the last
/// `all` (a child's items appended to its parent's win, as `SLEAN_TUNE`'s do).
fn log_target(items: &[String], area: &str) -> Option<LogTarget> {
    let (mut named, mut all) = (None, None);
    for it in items {
        let (name, file) = match it.split_once('=') {
            Some((n, f)) => (n.trim(), Some(f.trim())),
            None => (it.as_str(), None),
        };
        let target = match file {
            Some(f) if !f.is_empty() => LogTarget::File(PathBuf::from(f)),
            _ => LogTarget::Stderr,
        };
        if name == area {
            named = Some(target);
        } else if name == "all" {
            all = Some(target);
        }
    }
    named.or(all)
}

/// spec 007 FR4: where `SLEAN_LOG` sends the diagnostics of `area` (one of [`LOG_AREAS`]), if
/// anywhere.
pub fn log(area: &str) -> Option<LogTarget> {
    debug_assert!(
        listed(LOG_AREAS, area),
        "SLEAN_LOG area `{area}` is not listed"
    );
    log_target(&items("SLEAN_LOG"), area)
}

/// spec 007 FR4: writes one line to `$area`'s log ([`log`]) when it is on:
/// `slean_config::logln!("jit", "compiled {name}")`.
#[macro_export]
macro_rules! logln {
    ($area:expr, $($arg:tt)*) => {
        if let Some(t) = $crate::log($area) {
            t.write(&format!("{}\n", format_args!($($arg)*)));
        }
    };
}

/// spec 007 FR5: whether `SLEAN_OFF` turns `feature` (one of [`OFF_FEATURES`]) off.
pub fn off(feature: &str) -> bool {
    debug_assert!(
        listed(OFF_FEATURES, feature),
        "SLEAN_OFF feature `{feature}` is not listed"
    );
    items("SLEAN_OFF").iter().any(|f| f == feature)
}

/// Whether a value of `SLEAN_OFF` names `feature` ([`off`] on a given value, for tests).
pub fn off_in(value: Option<&std::ffi::OsStr>, feature: &str) -> bool {
    parse_items(value.map(OsString::from))
        .iter()
        .any(|f| f == feature)
}

/// `key`'s value among `SLEAN_TUNE`'s `items`, the last one given.
fn tune_value<'a>(items: &'a [String], key: &str) -> Option<&'a str> {
    items
        .iter()
        .rev()
        .filter_map(|it| it.split_once('='))
        .find(|(k, _)| k.trim() == key)
        .map(|(_, v)| v.trim())
}

/// spec 007 FR6: `SLEAN_TUNE`'s value of `key` (one of [`TUNE_KEYS`]), parsed; `None` when unset
/// or unparsable (the caller's default then applies).
pub fn tune<T: std::str::FromStr>(key: &str) -> Option<T> {
    debug_assert!(
        listed(TUNE_KEYS, key),
        "SLEAN_TUNE key `{key}` is not listed"
    );
    tune_value(&items("SLEAN_TUNE"), key)?.parse().ok()
}

/// [`tune`] on a given value of `SLEAN_TUNE` (another process's environment, or a test's).
pub fn tune_in<T: std::str::FromStr>(value: Option<&std::ffi::OsStr>, key: &str) -> Option<T> {
    tune_value(&parse_items(value.map(OsString::from)), key)?
        .parse()
        .ok()
}

/// [`log`] on a given value of `SLEAN_LOG` (another process's environment, or a test's).
pub fn log_in(value: Option<&std::ffi::OsStr>, area: &str) -> Option<LogTarget> {
    log_target(&parse_items(value.map(OsString::from)), area)
}

/// [`debug`] on a given value of `SLEAN_DEBUG` (another process's environment, or a test's).
pub fn debug_in(value: Option<&std::ffi::OsStr>, flag: &str) -> bool {
    parse_items(value.map(OsString::from))
        .iter()
        .any(|f| f == flag)
}

/// A list variable's `value` with only the items whose name (before any `=`) `keep` accepts, in
/// order; `None` when none is left. The build daemon's key leaves out its own knobs this way.
pub fn retain_items(value: &std::ffi::OsStr, keep: impl Fn(&str) -> bool) -> Option<String> {
    let kept: Vec<String> = parse_items(Some(value.to_os_string()))
        .into_iter()
        .filter(|it| keep(it.split_once('=').map_or(it.as_str(), |(n, _)| n.trim())))
        .collect();
    (!kept.is_empty()).then(|| kept.join(","))
}

/// spec 007 FR6: whether `SLEAN_DEBUG` sets `flag` (one of [`DEBUG_FLAGS`]).
pub fn debug(flag: &str) -> bool {
    debug_assert!(
        listed(DEBUG_FLAGS, flag),
        "SLEAN_DEBUG flag `{flag}` is not listed"
    );
    items("SLEAN_DEBUG").iter().any(|f| f == flag)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(s: &str) -> Vec<String> {
        parse_items(Some(OsString::from(s)))
    }

    /// spec 007 FR4: `SLEAN_LOG` names areas, each on stderr or into a file; `all` covers the
    /// areas not named; spaces and empty items are ignored.
    #[test]
    fn log_areas_go_to_stderr_or_their_file() {
        let l = list(" jit , image=/tmp/i.log,,probe=");
        assert_eq!(log_target(&l, "jit"), Some(LogTarget::Stderr));
        assert_eq!(
            log_target(&l, "image"),
            Some(LogTarget::File(PathBuf::from("/tmp/i.log")))
        );
        assert_eq!(log_target(&l, "probe"), Some(LogTarget::Stderr));
        assert_eq!(log_target(&l, "cdn"), None);
        let all = list("all=/tmp/a,jit");
        assert_eq!(
            log_target(&all, "cdn"),
            Some(LogTarget::File(PathBuf::from("/tmp/a")))
        );
        assert_eq!(log_target(&all, "jit"), Some(LogTarget::Stderr));
        assert_eq!(
            log_target(&list("jit=/a,jit=/b"), "jit"),
            Some(LogTarget::File(PathBuf::from("/b")))
        );
        assert!(parse_items(None).is_empty());
    }

    /// spec 007 FR4-FR6: the `_in` forms read a given value (a daemon client's environment), and
    /// `retain_items` keeps the items by name.
    #[test]
    fn given_values_read_like_the_environment() {
        use std::ffi::OsStr;
        let v = Some(OsStr::new("daemon-idle-secs=5, jit-threshold=2"));
        assert_eq!(tune_in::<u32>(v, "jit-threshold"), Some(2));
        assert_eq!(tune_in::<u32>(v, "jit-tier2"), None);
        assert_eq!(
            log_in(Some(OsStr::new("jit=/tmp/j")), "jit"),
            Some(LogTarget::File(PathBuf::from("/tmp/j")))
        );
        assert!(debug_in(Some(OsStr::new("a,b")), "b") && !debug_in(None, "b"));
        assert_eq!(
            retain_items(
                OsStr::new("daemon-idle-secs=5,jit-threshold=2,daemon-fast=full"),
                |n| { !n.starts_with("daemon-") || n == "daemon-fast" }
            ),
            Some("jit-threshold=2,daemon-fast=full".to_string())
        );
        assert_eq!(
            retain_items(OsStr::new("daemon-idle-secs=5"), |n| !n
                .starts_with("daemon-")),
            None
        );
    }

    /// spec 007 FR6: `SLEAN_TUNE` gives `key=value` pairs, the last one of a key winning.
    #[test]
    fn tune_reads_the_last_value_of_a_key() {
        let l = list("jit-threshold=10, other=x,jit-threshold = 20");
        assert_eq!(tune_value(&l, "jit-threshold"), Some("20"));
        assert_eq!(tune_value(&l, "other"), Some("x"));
        assert_eq!(tune_value(&l, "missing"), None);
    }

    /// spec 007 FR3, FR7, FR8: every name is listed once, user variables and internal ones are
    /// documented, and none of them is also a legacy variable.
    #[test]
    fn the_registry_names_each_variable_once() {
        let mut names: Vec<&str> = USER_VARS
            .iter()
            .chain(INTERNAL_VARS)
            .map(|v| v.name)
            .chain(LEGACY_VARS.iter().copied())
            .collect();
        let n = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), n, "a name is listed twice");
        for v in USER_VARS.iter().chain(INTERNAL_VARS) {
            assert!(v.name.starts_with("SLEAN_") && !v.doc.is_empty(), "{v:?}");
        }
        for v in INTERNAL_VARS {
            assert!(v.name.starts_with("SLEAN_INTERNAL_"), "{v:?}");
        }
        for list in [LOG_AREAS, OFF_FEATURES, TUNE_KEYS, DEBUG_FLAGS] {
            let mut ns: Vec<&str> = list.iter().map(|x| x.name).collect();
            let n = ns.len();
            ns.sort();
            ns.dedup();
            assert_eq!(ns.len(), n);
            for x in list {
                assert!(!x.doc.is_empty() && !x.name.contains([',', '=']), "{x:?}");
            }
        }
    }
}

/// spec 007 FR10: the variables the consolidation renamed or removed, which nothing reads any more:
/// `cargo xtask env-check` refuses them anywhere in crates/ (tests included), xtask/src and tests/,
/// so that a check or a test setting one does not silently stop doing what it says. Each one's
/// setting, if it has one, is now a SLEAN_LOG area, SLEAN_OFF feature, SLEAN_TUNE key, SLEAN_DEBUG
/// flag or SLEAN_INTERNAL_* variable above. (The port switches SLEAN_RUST* and
/// SLEAN_BUILTIN_CHECK went with the hybrid build; xtask corpus still names them in its history.)
pub const RETIRED: &[&str] = &[
    // olean/db's (bb602d9a1: the store and region cache's variables into the lists).
    "SLEAN_COMPACT_DEBUG",
    "SLEAN_DB",
    "SLEAN_DB_BASE",
    "SLEAN_DB_CACHE",
    "SLEAN_DB_HYDRATE",
    "SLEAN_DB_PROOF_CACHE_MB",
    "SLEAN_DB_STATS",
    "SLEAN_DECODE_THREADS",
    "SLEAN_FILL_THREADS",
    "SLEAN_HYDRATED_CACHE",
    "SLEAN_OLEAN_VALIDATED",
    "SLEAN_REGION_ARCHIVES",
    "SLEAN_REGION_CACHE",
    "SLEAN_REGION_CACHE_DAYS",
    "SLEAN_REGION_CACHE_MAX_GB",
    "SLEAN_REGION_STATS",
    // kernel-perf's (8a603e8dc: slean-kernel-lean's switches into the lists).
    "SLEAN_FAST_KERNEL_CHECK",
    "SLEAN_FAST_KERNEL_LOG",
    "SLEAN_FAST_KERNEL_LOG_ALL",
    "SLEAN_PAR_KERNEL",
    "SLEAN_PAR_KERNEL_LOG",
    "SLEAN_SPEC_FREEZE",
    "SLEAN_AOT",
    "SLEAN_AOT_CHARGE",
    "SLEAN_AOT_LOG",
    "SLEAN_AOT_VERBOSE",
    "SLEAN_CDN_LOG",
    "SLEAN_CHECK_SHOW",
    "SLEAN_COVERAGE_DIR",
    "SLEAN_CRANELIFT_VERIFY",
    "SLEAN_DAEMON_DIR",
    "SLEAN_DAEMON_ENV",
    "SLEAN_DAEMON_ENV_KEY",
    "SLEAN_DAEMON_FAST",
    "SLEAN_DAEMON_FAST_DEBUG",
    "SLEAN_DAEMON_FILES",
    "SLEAN_DAEMON_IDLE",
    "SLEAN_DAEMON_IMPORTS",
    "SLEAN_DAEMON_LOG",
    "SLEAN_DAEMON_MAX",
    "SLEAN_DAEMON_MAX_RSS",
    "SLEAN_DAEMON_START_TIMEOUT",
    "SLEAN_DEBUG_DECL",
    "SLEAN_DEBUG_PANIC",
    "SLEAN_DEBUG_UNFOLD",
    "SLEAN_DIV_CASE",
    "SLEAN_EPOCH_ROLE",
    "SLEAN_EXACT_INDEX",
    "SLEAN_EXACT_INDEX_LOG",
    "SLEAN_EXACT_INDEX_MAX_BYTES",
    "SLEAN_EXACT_INDEX_MIN_BUILD_MS",
    "SLEAN_IMAGE_DIR",
    "SLEAN_IMAGE_KEY_FILE",
    "SLEAN_IMAGE_KEY_LOG",
    "SLEAN_IMAGE_LOG",
    "SLEAN_IMAGE_MAX_BYTES",
    "SLEAN_IMAGE_STATS",
    "SLEAN_IMAGE_SYNC",
    "SLEAN_IMAGE_THREADS",
    "SLEAN_IMPORT_RESCAN_CHECK",
    "SLEAN_IR_COMMIT",
    "SLEAN_JIT_LOG",
    "SLEAN_JIT_RC",
    "SLEAN_JIT_RC_INLINE_MAX",
    "SLEAN_JIT_THRESHOLD",
    "SLEAN_JIT_TIER2",
    "SLEAN_JIT_VERBOSE",
    "SLEAN_LAKE_NATIVE",
    "SLEAN_LAKE_NATIVE_LOG",
    "SLEAN_LAZY_IMPORT",
    "SLEAN_LEANCHECKER_STATS",
    "SLEAN_LINK_ARGS",
    "SLEAN_LLVM_NATIVES_CHILD",
    "SLEAN_LOG_ORIGINALS",
    "SLEAN_MEMCHECK_CHILD",
    "SLEAN_MEMCHECK_QUARANTINE",
    "SLEAN_MEMCHECK_SITES",
    "SLEAN_NATIVE_IMPORTS",
    "SLEAN_NATIVE_SLEAN",
    "SLEAN_NBE_SESSION",
    "SLEAN_NBE_STATS",
    "SLEAN_ORDER",
    "SLEAN_PARALLEL_IMPORT",
    "SLEAN_PLUGIN_SHIMS",
    "SLEAN_PP_UNRESOLVE_CHECK",
    "SLEAN_PRECOMPILE_CLANG",
    "SLEAN_PROBE_LOG",
    "SLEAN_PROOF_CACHE_LOG",
    "SLEAN_PROOF_CACHE_MAX_GB",
    "SLEAN_PROOF_CACHE_MIN_MS",
    "SLEAN_PROOF_CACHE_PRECHECK",
    "SLEAN_PURGE_DELAY_MS",
    "SLEAN_READ_TIMES",
    "SLEAN_RECORD_FRAMELESS_DEBUG",
    "SLEAN_RECORD_LOG",
    "SLEAN_RECORD_NAMES",
    "SLEAN_RECORD_REPORT_VERBOSE",
    "SLEAN_RECORD_TRACE_EXT",
    "SLEAN_REPL_HEADER_CACHE",
    "SLEAN_SAT_BITBLAST",
    "SLEAN_SAT_BITBLAST_LOG",
    "SLEAN_SAT_CACHE",
    "SLEAN_SAT_INPROCESS",
    "SLEAN_SAT_INPROCESS_LOG",
    "SLEAN_SAT_PORTFOLIO",
    "SLEAN_SEAL_KEY",
    "SLEAN_SERVER_FAST",
    "SLEAN_SERVER_FAST_LOG",
    "SLEAN_SLOTS_LOG",
    "SLEAN_SNAPSHOT_CAPACITY",
    "SLEAN_SNAPSHOT_MAX_STUCK",
    "SLEAN_TRACE",
    "SLEAN_TRACE_DELTA",
    "SLEAN_TRACE_PP",
];

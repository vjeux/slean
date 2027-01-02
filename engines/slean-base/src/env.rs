//! spec 007: the variables of the environment that slean reads, each said once, here.
//!
//! What a variable says is asked of its constant, called as it is: `env::LEAN_PATH.get()`. A program's own question
//! (`IO.getEnv`) is [`any`]'s. Nothing else reads the environment (`cargo xtask one-answer`, spec 006 FR18), so
//! that each is asked for what the run was given ([`Of`]), and a variable that isn't in a list here can't be read.
//!
//! A user sets one of [`USER_VARS`]: five knobs, and four lists that hold everything else:
//!
//! - `SLEAN_LOG=<area>[=<file>][,…]` ([`log`]): diagnostics of an area ([`LOG_AREAS`]), on
//!   stderr or appended to a file; `all` is every area.
//! - `SLEAN_OFF=<feature>[,…]` ([`off`]): subsystems that are on by default, turned off
//!   ([`OFF_FEATURES`]).
//! - `SLEAN_TUNE=<key>=<value>[,…]` ([`tune`]): numbers (thresholds, sizes, thread counts,
//!   timeouts: [`TUNE_KEYS`]).
//! - `SLEAN_DEBUG=<flag>[,…]` ([`debug`]): developers' checks and traces ([`DEBUG_FLAGS`]).
//!
//! Each list is read once: it's the process's ([`Of::Process`]), and whoever asks may be passed at every step of every pass of every
//! definition. (So a test that sets one does it before anything asks, in a process of its own.) What slean passes to its own processes is
//! named `SLEAN_INTERNAL_*` ([`INTERNAL_VARS`]). `cargo xtask env-check` refuses an area, feature, key or flag that is
//! not listed, and a `SLEAN_*` name in a string that is no variable of these.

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

/// Whose a variable is: who may have a value of its own for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Of {
    /// The process's: what it says is settled once for all that runs there. A module's run that was given
    /// another value gets a process of its own ([`settled_otherwise`]).
    Process,
    /// The run's: a module that `lake build` runs in its own process may have been given another value than
    /// the process has (spec 044 FR8).
    Run,
    /// What slean tells a run of its own, and nobody else: the run's programs don't find it, and no process that they start has it. (Each would do what that run was told to.)
    Told,
}

/// spec 007 FR12: a variable that slean reads, said once: its name, whose it is, and what it says.
#[derive(Debug, Clone, Copy)]
pub struct Var {
    pub name: &'static str,
    c_name: &'static std::ffi::CStr,
    pub of: Of,
    pub doc: &'static str,
}

impl Var {
    /// What it's set to for what runs here.
    pub fn get(self) -> Option<OsString> {
        match self.of {
            Of::Process => self.in_the_process(),
            Of::Run => any(self.name.as_ref()),
            Of::Told => {
                let run = OF_THE_RUN.get().and_then(|of| (of.told)(self.name));
                run.map(OsString::from).or_else(|| {
                    let all = AT_THE_START.get()?;
                    all.iter()
                        .find(|(v, _)| v.name == self.name)
                        .map(|(_, value)| value.clone())
                })
            }
        }
    }

    pub fn is_set(self) -> bool {
        self.get().is_some()
    }

    /// Its text; none either where it isn't UTF-8.
    pub fn text(self) -> Option<String> {
        self.get()?.into_string().ok()
    }

    /// What the process has it set to, whatever the run was given ([`of_the_process`]).
    pub fn in_the_process(self) -> Option<OsString> {
        of_the_process(self.name.as_ref())
    }

    /// Whether the process has it set, asked by one that may have no memory left.
    pub fn is_set_without_memory(self) -> bool {
        slean_os::has_variable(self.c_name)
    }
}

const fn c_name(name: &'static str) -> &'static std::ffi::CStr {
    match std::ffi::CStr::from_bytes_with_nul(name.as_bytes()) {
        Ok(name) => name,
        Err(_) => panic!("a variable's name ends with its only NUL"),
    }
}

/// What the run bound to a thread was given for a variable.
pub struct OfTheRun {
    /// `Some(None)`: that it isn't set; `None`: nothing.
    pub variable: fn(&str) -> Option<Option<String>>,
    /// The same of one that it alone is told ([`Of::Told`]).
    pub told: fn(&str) -> Option<String>,
}

/// (slean-rt-core sets it with a process's first session: before, no run has a value of its own.)
static OF_THE_RUN: crate::sync::OnceLock<OfTheRun> = crate::sync::OnceLock::new();

/// Runs have values of their own from now on, which `of` knows.
pub fn runs_have_their_own(of: OfTheRun) {
    let _ = OF_THE_RUN.set(of);
}

/// What the process was told when it was started, whose environment doesn't have it any more.
static AT_THE_START: crate::sync::OnceLock<Vec<(Var, OsString)>> = crate::sync::OnceLock::new();

/// The process was told `all`, and nobody finds these in its environment from now on: first thing in `main`.
pub fn is_told(all: Vec<(Var, OsString)>) {
    let _ = AT_THE_START.set(all);
}

/// Whether `name` is a variable by which slean tells a run something ([`Of::Told`]).
pub fn is_one_of_slean_s_to_a_run(name: &str) -> bool {
    INTERNAL_VARS
        .iter()
        .any(|v| v.of == Of::Told && v.name == name)
}

/// The process's directory for temporary files, as the system says it: `TMPDIR` or `/tmp`, and on Windows what
/// `GetTempPath2` answers. (What a run's own code makes there, as `IO.FS.createTempFile`, goes by the run's `TMPDIR`.)
pub fn temp_dir() -> PathBuf {
    std::env::temp_dir()
}

/// A variable that a program names (`IO.getEnv`), or a file of slean's: what the run was given, else what the process
/// has. One of slean's own is a [`Var`].
pub fn any(name: &std::ffi::OsStr) -> Option<OsString> {
    if let Some((_, value)) = TOLD.with_borrow(|t| t.filter(|(told, _)| name == *told)) {
        return Some(value.into());
    }
    let own = name
        .to_str()
        .and_then(|n| OF_THE_RUN.get().and_then(|of| (of.variable)(n)));
    match own {
        Some(value) => value.map(OsString::from),
        None => of_the_process(name),
    }
}

thread_local! {
    /// What this thread's code finds one variable set to, whatever the run has ([`telling`]).
    static TOLD: std::cell::RefCell<Option<(&'static str, &'static str)>> = const { std::cell::RefCell::new(None) };
}

/// Runs `f`, a program's code, which finds the variable `name` set to `value` where it asks by [`any`]. Nobody else does: no other thread, and no program that
/// it starts.
pub fn telling<R>(name: &'static str, value: &'static str, f: impl FnOnce() -> R) -> R {
    let _told = crate::scoped::replace(&TOLD, Some((name, value)));
    f()
}

/// What the process has the variable `name` set to, whatever the run was given: for what the system or another program
/// goes by, which know no runs.
pub fn of_the_process(name: &std::ffi::OsStr) -> Option<OsString> {
    std::env::var_os(name)
}

/// Every variable that the process has set.
pub fn all() -> std::env::VarsOs {
    std::env::vars_os()
}

/// The first variable of `given`, what a run is to have, that is settled for the process ([`Of::Process`]) and has
/// another value there: the run can't be one of its own.
pub fn settled_otherwise(given: &[(String, String)]) -> Option<&str> {
    let otherwise = |(name, value): &&(String, String)| {
        let var = known(name);
        let settled = var.map_or(name.starts_with("SLEAN_"), |v| v.of == Of::Process);
        settled && of_the_process(name.as_ref()).as_deref() != Some(value.as_ref())
    };
    given.iter().find(otherwise).map(|(name, _)| name.as_str())
}

/// The variable of slean's lists called `name`.
pub fn known(name: &str) -> Option<&'static Var> {
    let mut all = USER_VARS.iter().chain(INTERNAL_VARS).chain(OTHER_VARS);
    all.find(|v| v.name == name)
}

/// Each variable once: a constant called as it is, and its place in a list.
macro_rules! vars {
    ($(#[$about:meta])* $list:ident: $($name:ident, $of:ident, $says:literal;)*) => {
        $(
            #[doc = $says]
            pub const $name: Var = Var {
                name: stringify!($name),
                c_name: c_name(concat!(stringify!($name), "\0")),
                of: Of::$of,
                doc: $says,
            };
        )*
        $(#[$about])*
        pub const $list: &[Var] = &[$($name),*];
    };
}

vars! {
    /// spec 007 FR3: the variables a user may set, each documented.
    USER_VARS:
    SLEAN_PROOF_CACHE, Process, "The proof-term cache of batch elaboration, off unless asked for: `1` keeps it in slean's cache directory, a directory keeps it there.";
    SLEAN_CDN, Process, "Prebuilt dependencies from slean's CDN: a channel, or `0` for none.";
    SLEAN_PACK, Process, "`0` (or `off`, `false`): read and write Lean's and Lake's loose files (`.olean`, `.ilean`, `.c`, traces) as stock Lean does, rather than slean's packs.";
    SLEAN_JIT, Process, "`0`: interpreted code is never compiled to native code just in time.";
    SLEAN_REPL_SERVER, Process, "A socket: `slean repl` sends its session to the shared REPL server there.";
    SLEAN_LOG, Process, "`<area>[=<file>][,…]`: an area's diagnostics on stderr, or appended to the file; `all` is every area.";
    SLEAN_OFF, Process, "`<feature>[,…]`: turns off subsystems that are on by default.";
    SLEAN_TUNE, Process, "`<key>=<value>[,…]`: tuning numbers (thresholds, sizes, thread counts, timeouts).";
    SLEAN_DEBUG, Process, "`<flag>[,…]`: developers' checks and traces.";
}

vars! {
    /// spec 007 FR7: what slean passes to its own processes and tests (not knobs).
    INTERNAL_VARS:
    SLEAN_INTERNAL_STARTED_OVER, Process, "`<name>:<times>`: the shared memory with the runs of the process whose `lake build` this one goes on with, and how often that build has started over (spec 044 FR51).";
    SLEAN_INTERNAL_STARTER, Process, "`<name>:<name>`, set on Windows by the small `lake.exe` for the `lean.exe` that it starts: the memory in which this one asks for a next one to go on with its build, and the one that it leaves to that (spec 044 FR51).";
    SLEAN_INTERNAL_RUNS, Process, "`<name>[:<entry>]`: the shared memory in which Lake keeps what its modules' runs changed outside, for a worker and a module's `lean` to note it there: each gets the memory's file from Lake, or on Windows finds it by that name (spec 044 FR41).";
    SLEAN_INTERNAL_C_IN_SLEAN, Told, "Set by Lake for a module's `lean -o M.slean -c M.c`: the C goes into the `.slean`, and no `.c` file is written until a target asks for one (spec 017 FR69).";
    SLEAN_INTERNAL_MADE_AT, Told, "Set by Lake for a module's `lean -o M.slean`: the name beside it under which the file is written, for Lake to put it in place once it has the module's trace (spec 017 FR88).";
    SLEAN_INTERNAL_COMMANDS, Told, "Set by Lake for the `lean` of a module that somebody has edited since it was built last: the module's file of then. The run gives back what its commands left, where they'd do the same again, and keeps its own in the new file (spec 043 FR39). `cargo xtask commands-check` gives a file for them alone, named `*.commands`.";
    SLEAN_INTERNAL_IMPORTED, Process, "Set by Lake for a module's `lean` that is a process of its own: the file in which it says, once its imports are there, what it holds and how many modules these are (spec 031 FR147); and how far it has come with what its commands had left at the last build (spec 043 FR39).";
    SLEAN_INTERNAL_LLVM_NATIVES_CHILD, Process, "Marks the child process of slean-compiler-ir's LLVM natives test.";
    SLEAN_INTERNAL_TEST_ALONE, Process, "Marks the process of its own in which a test runs that is about what a process shares: the panic hook, the waiting threads, the task manager (spec 003 FR9, spec 044 FR38, spec 010 FR107).";
    SLEAN_INTERNAL_NATIVE_OBJECT_CHILD, Process, "Marks the child process of slean-ir's test of the symbols of an opened object (spec 015 FR65).";
    SLEAN_INTERNAL_MEMCHECK_CHILD, Process, "Marks the child processes of slean-rt-core's memory-check tests.";
    SLEAN_INTERNAL_TERM_TABLE_PROBE, Process, "Set by slean-term's chunk-table memory test for the child process it measures alone.";
    SLEAN_INTERNAL_TRACE, Process, "A file every slean invocation appends its arguments to: the oracle's record of what ran.";
    SLEAN_INTERNAL_CRASHES, Process, "A file in which every process of slean's that crashes leaves a line: `cargo xtask full-check`'s (spec 004 FR86).";
    SLEAN_INTERNAL_OBJECTS_FOR, Process, "Set by `cargo xtask slean --every-platform`: the target of another platform that object files are for, in a build of slean that knows it (spec 035 FR42).";
    SLEAN_INTERNAL_LIBRARY_FOR_PROGRAMS, Process, "Set by `cargo xtask slean` where it makes `libInit.a` and `libStd.a`: the object files are the library's that programs are linked with, together with slean's runtime (spec 015 FR120).";
    SLEAN_INTERNAL_LINK_ARGS, Process, "The link line `cargo xtask stdlib` gives the build scripts of slean's binaries.";
    SLEAN_INTERNAL_CADICAL_SRC, Process, "CaDiCaL's sources for slean-cadical's build script, which compiles them for Windows, where it can't find or fetch them itself (spec 028 DEC-3).";
}

vars! {
    /// spec 007 FR12: the variables that slean reads and didn't make up: Lean's, Lake's, elan's, the system's. (Lake's
    /// `Env` reads its own as Lake does, through [`any`].)
    OTHER_VARS:
    LEAN_SYSROOT, Run, "The directory of Lean's toolchain.";
    LEAN_PATH, Run, "The directories that hold modules.";
    LEAN_AR, Run, "The program that makes static libraries.";
    AR, Run, "The same, where neither `LEAN_AR` nor the toolchain has one.";
    LEAN_NUM_THREADS, Process, "How many threads Lean's runtime has for tasks, and Lake for jobs.";
    LEAN_STACK_SIZE_KB, Process, "The stack of the threads that Lean's runtime starts.";
    LEAN_MAIN_USE_THREAD, Process, "`0`: `main` runs on the process's first thread, with its stack.";
    LEAN_ABORT_ON_PANIC, Process, "A panic ends the process. (Asked when there is no memory left, too: so of the process alone.)";
    LEAN_ABORT_ON_NONLINEAR, Process, "A copy of what is marked linear ends the process. (Code compiled just in time, which all runs share, goes by it, too.)";
    LEAN_BACKTRACE, Run, "`0`: a panic's message has no stack.";
    LEAN_BACKTRACE_RAW, Run, "A panic's stack has the names as the C library gives them.";
    LEAN_TRACE_TASK_GET_BLOCKED, Process, "Each wait for a task under the profiler is written down.";
    LEAN_NAT_MAX_SIZE, Process, "The most bytes of a number that the kernel calculates.";
    LEAN_MANUAL_ROOT, Process, "Where the manual is that Lean's messages link to.";
    LAKE_CHECK_EXPORT, Process, "Set by `lake check` for the half of it that runs in a sandbox.";
    HOME, Process, "The user's directory, which holds slean's caches and its secret.";
    XDG_CACHE_HOME, Process, "The directory of the user's caches.";
    XDG_CONFIG_HOME, Process, "The directory of the user's configuration.";
    USERPROFILE, Process, "`HOME`, on Windows.";
    LOCALAPPDATA, Process, "`XDG_CACHE_HOME`, on Windows.";
    APPDATA, Process, "`XDG_CONFIG_HOME`, on Windows.";
    TMPDIR, Run, "Where temporary files go ([`temp_dir`]).";
    PATH, Run, "Where programs are.";
    MAKE, Run, "The `make` that `leanmake` runs.";
    USERNAME, Run, "The user's name, on Windows.";
    MACOSX_DEPLOYMENT_TARGET, Run, "The oldest macOS that what the C compiler makes is for.";
    ELAN_HOME, Run, "elan's directory.";
    GIT_CONFIG_GLOBAL, Run, "The user's git configuration.";
    GIT_CONFIG_SYSTEM, Run, "The machine's git configuration.";
    GLIBC_TUNABLES, Process, "The C library's settings, its heap's among them.";
    MALLOC_ARENA_MAX, Process, "How many arenas the C library's heap has.";
    MALLOC_MMAP_THRESHOLD_, Process, "From how many bytes on the C library's heap maps a block by itself.";
    MALLOC_TRIM_THRESHOLD_, Process, "How much free memory the C library's heap keeps.";
}

/// spec 007 FR4: the areas of `SLEAN_LOG`.
pub const LOG_AREAS: &[Entry] = &[
    e(
        "deferred-entries",
        "Each time a pack-held module's deferred entries of an extension (spec 017 FR59) are built whole, not one entry alone: how many, and their row of the pack.",
    ),
    e(
        "write-pieces",
        "Each round in which elements of an array of a module's file are written in pieces, on several threads (spec 017 FR85): how many, what the pieces held together of what they may, and whether they stopped.",
    ),
    e(
        "incr",
        "A run with `--incr-load`: the edit's commands, whether the commands after them were spliced from the snapshot or why not, and how each extension the edited commands changed was written in either run (spec 043 FR1).",
    ),
    e(
        "held-parts",
        "Each module part file a pack holds that was read in its place (spec 017 FR57: a compiled program reading a pack-only build): the pack that gave it, or why none did.",
    ),
    e(
        "import-census",
        "When an import finishes: the resident memory by kind of mapping (module regions, stores, code, heap) and the heap bytes the environment reaches, by constant map, extension state and header; when a module's elaboration finishes (before its files are written): the heap its results reach (the environment, info trees, messages, traces, the rest of the snapshot tree) and the heap they do not.",
    ),
    e(
        "heap-survivors",
        "With each census of the object allocator's heaps (`import-census`'s): for each other thread's heap whose live blocks are under a quarter of its resident memory, its live blocks by object kind and block size, and the first of its strings (spec 010 FR34).",
    ),
    e(
        "ir-dump",
        "Each function slean-ir compiles, on one line: its final IR, the annotations its lowering follows and its callees' signatures, for the ownership checker (spec 048 FR1); then a line with what slean's own checker says of it (FR4).",
    ),
    e(
        "lcnf-dump",
        "Each step of the compiler's passes on pure code: the code before and after, with the bodies that it put in, for a comparison of the two (spec 048 FR17).",
    ),
    e(
        "code",
        "Each function slean-ir makes code of, on one line: its name and a hash of the code as the code generator gets it, the addresses of this process numbered as they come (spec 046 FR8, for `cargo xtask lowering-diff`).",
    ),
    e(
        "ir-inline",
        "Each function in which slean-ir puts other functions' code in the place of calls, before and after, with those functions, and copies damaged on purpose, with what slean's check says of each and why, for the proved one to say the same (spec 048 FR10).",
    ),
    e(
        "ir-unmade",
        "Each function in which slean-ir leaves out closures that needn't be made, before and after, and copies of both damaged on purpose, with what slean's check says of each and why, for the proved one to say the same (spec 048 FR25).",
    ),
    e(
        "ir-take",
        "Each function in which slean-ir takes fields out of objects that it never reads again, before and after, and copies of both damaged on purpose, with what slean's check says of each and why, for the proved one to say the same (spec 048 FR22).",
    ),
    e(
        "ir-damage",
        "Each function of an executable that slean made to count less, whose loop keeps its state in variables, or that writes new objects into cells it frees, before and after, and copies of it damaged on purpose, with what slean's checks say of each, for the proved ones to say the same (spec 048 FR4, FR8).",
    ),
    e(
        "registers",
        "Each function slean-ir compiles, as Cranelift's register allocator left it, and copies of it with a fault planted there: whether a path taken at random reads a wrong value, what slean's check of registers says, and the function in numbers for the proved check (spec 048 FR12, `cargo xtask oracle registers`).",
    ),
    e(
        "moves",
        "Each function slean-ir compiles in which it leaves out a move of the register allocator's, with what becomes of each move, and copies of that with a fault planted: whether a path taken at random goes wrong in it, what slean's check of moves says, and the function, before and after, in numbers for the proved check (spec 048 FR16, `cargo xtask oracle registers`).",
    ),
    e(
        "frame-slots",
        "Each function slean-ir compiles in which it puts the values of the register allocator's slots into fewer ones, before and as it is compiled, with what is needed where each block begins and where that is, and copies of that with a fault planted: whether a path taken at random reads a wrong value in it, what slean's check says, and all of it as numbers for the proved check (`cargo xtask oracle registers`; spec 048 FR24).",
    ),
    e(
        "choices",
        "Each function slean-ir compiles in which it writes a choice without a branch, before and after, and copies of it with a fault planted there: whether a run with values made up does something else, what slean's check of choices says, and both functions in numbers for the proved check (spec 048 FR14, `cargo xtask oracle registers`).",
    ),
    e(
        "known",
        "Each function slean-ir compiles in which it leaves out a test of a number whose answer is known, before and after, with what is known at each block, and copies of all that with a fault planted: whether a run with numbers made up does something else, what slean's check says, and everything in numbers for the proved check (spec 048 FR20, `cargo xtask oracle registers`).",
    ),
    e(
        "places",
        "Each function that slean-ir puts into an object for x86-64, on one line: its name, where it has to begin, how long it is, and hashes of its code and of what the linker writes into that, as Cranelift made both, for `cargo xtask oracle registers` to find them in the object (spec 015 FR113).",
    ),
    e(
        "ir-promises",
        "Each function slean-ir compiles, as `ir-dump` writes it, with promises put in on purpose, right ones and wrong ones: that it takes or returns something held once, or that a function that it calls does; with what slean's own checker says of each, for the proved one to say the same (spec 048 FR4).",
    ),
    e(
        "jit",
        "Each batch slean-ir compiles just in time: its name, time, size and functions, or why it failed.",
    ),
    e(
        "interp-env",
        "When compiled code's call back or a stub closure finds no environment holding the declaration it runs and raises `unknown declaration` (spec 044 FR33): the site, the declaration, the bound session, the thread's active interpreter's and the session's recorded environment (whether each holds it), and how many recorded, stub-closure and registered environments there were and how many held it.",
    ),
    e(
        "native-names",
        "Which names that imported modules export are something else's too, so that their libraries' code is not used (spec 003 FR25): for every function, or for those that call one of the names.",
    ),
    e(
        "library",
        "The precompiled libraries a run loads in memory (spec 015 FR77): how many modules were opened, and each list of them as its plugins' initializers ran, with their times.",
    ),
    e(
        "lake-plan",
        "`lake build`'s plan cache (spec 031 FR106): whether the workspace's plan was taken, or the first observation that no longer holds; whether a run was saved as the plan, or why not.",
    ),
    e(
        "probe",
        "The all-Rust binary's gaps: a native of Lean's own modules this process lacks (`native-miss`, once per symbol; spec 015 FR17).",
    ),
    e(
        "simp-arena",
        "Each model error of simp's rigid-mismatch test of candidate theorems: an `isDefEqProofIrrel` call a rejection deferred that decided (spec 023).",
    ),
    e(
        "slots",
        "Each generated import slot's outcome: the Rust entry, none, or a signature that differs.",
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
        "record",
        "One JSON line per command recorded (its reads and writes); also turns recording on.",
    ),
    e(
        "lake-ahead",
        "Each time that `lake build` makes modules' jobs ahead of Lake's walk (spec 031 FR146): how many, and how many it left to that.",
    ),
    e(
        "lake-load",
        "How `lake` loaded its workspace (spec 031 FR113): `native: <n> packages` and what it read (`input file|absent|dir|git <path>`), or `fell back: <why>` to Lake's own load; under `SLEAN_DEBUG=lake-catalog-check`, the native workspace's catalog (`catalog <line>`, spec 031 FR105).",
    ),
    e(
        "lake-init",
        "`lake`'s startup (spec 031 FR85): how many module initializers it deferred (`deferred <n>`), and Lean's frontend initialized after all on its first use (`frontend initialized`).",
    ),
    e(
        "cdn",
        "What the CDN installed, or why not: into the file only (never stdout or stderr; spec 035 FR17).",
    ),
    e(
        "server-fast",
        "The language server's fast reports: each version's decision and why (spec 031 FR100).",
    ),
    e(
        "proof-cache",
        "Each theorem's outcome in the proof-term cache: hit, miss, stored, skipped (spec 017 FR48).",
    ),
    e(
        "whnf-memo",
        "Each thread's counts of the replay memo of `whnf` on terms with free variables, every 10 s: lookups, hits, stores, calls not recorded (spec 027 FR12).",
    ),
    e(
        "fast-kernel",
        "slean-kernel's disagreements and panics (spec 014 FR15): `slean-kernel disagreement: <decl> port=<…> fast=<…>` (its port accepting what its evaluation-based kernel rejected), on standard error when this area is off.",
    ),
    e(
        "rc-census",
        "At exit, the reference-count census (spec 010 FR35): releases of thread-shared objects (atomic) against single-threaded last references, their objects' shapes and callers, and what lean_mark_mt marks and for whom.",
    ),
    e(
        "heap-sites",
        "The live heap by allocation site (spec 010 FR56): Rust's allocations (slean's heap and the C library's) sampled about once per 16 KiB, and the bytes still live reported by call site at each task collection and at exit, on standard error or in the file `heap-sites=<file>` names.",
    ),
    e(
        "fast-kernel-all",
        "A line for every declaration slean-kernel decides (its verdict, times and what it loaded), and before it one for each theorem whose check was made ahead of its turn (spec 014 FR107), and the census of what it could not decide as Lean does (spec 014 FR15).",
    ),
    e(
        "asked",
        "Each module: what its run asked its imports, and how much; and in `lake build`, whether it stays though one below it changed, or why it runs again (spec 043 FR34).",
    ),
    e(
        "grind-start",
        "What each `grind` did with its hypotheses (spec 027 FR75): `taken over`, `made and kept`, or why neither: a start that nothing is kept of, one that isn't the last one's, a step that did something else beside.",
    ),
    e(
        "codes-for-all",
        "In `slean check`, each function of an import whose code a file found for all files that begin with it, once (spec 015 FR36): `found for all files: <function>`. What was found before the first file isn't here",
    ),
    e(
        "env-loader",
        "How the environment loader served each persistent import (spec 011 FR32): `kept <modules>` (the process's kept import), `extend <base modules> <modules> memory` (a kept import of its first modules, extended), or `cold <modules> <why>`; before a cold one, `declined <reason>` for a base it could not extend. And where something that an import may evaluate can't be read ahead of it (spec 015 FR128).",
    ),
    e(
        "lake-worker",
        "How `lake build`'s process and `lean --lake-worker` took each module (spec 031 FR66): `session <module file>` with a count of the sessions so far and the memory held, or `decline <module file> <why>`.",
    ),
    e(
        "own-process",
        "Each module `lake build` runs in a `lean` of its own instead of its own process, and what for (spec 044 FR48): `<module file>: <what>`. A build of modules that load nothing and ask nothing of their process logs no line.",
    ),
    e(
        "region-stats",
        "What the run read of regions, as it exits: `region-reads <read> <relocated> <walked> <shared>` (spec 017 FR47; the reads a region an earlier read loaded served, spec 011 FR32).",
    ),
];

/// The variables that Lean goes by itself in a module's run, whatever its programs ask: where its packages are, the manual that messages link to, how large a number the kernel
/// works out, how deep the stack is, and what a panic says and does.
pub const LEANS_OWN: [Var; 9] = [
    LEAN_PATH,
    LEAN_MANUAL_ROOT,
    LEAN_NAT_MAX_SIZE,
    LEAN_STACK_SIZE_KB,
    LEAN_MAIN_USE_THREAD,
    LEAN_BACKTRACE,
    LEAN_BACKTRACE_RAW,
    LEAN_ABORT_ON_PANIC,
    LEAN_ABORT_ON_NONLINEAR,
];

/// spec 007 FR5: the features of `SLEAN_OFF`.
pub const OFF_FEATURES: &[Entry] = &[];

/// spec 007 FR6: the keys of `SLEAN_TUNE`.
pub const TUNE_KEYS: &[Entry] = &[
    e(
        "jit-threshold",
        "Runs of an interpreted function before it is compiled just in time (default 1536).",
    ),
    e(
        "jit-tier2",
        "Further runs before a quickly compiled batch is compiled again thoroughly (default 16384; 0: one thorough tier).",
    ),
    e(
        "session-bases",
        "How many imports a `lake build` worker running sessions keeps frozen as bases that later sessions take or extend instead of importing again (default none; Lake's own process: 8, of the imports two of its modules made; spec 044 FR17).",
    ),
    e(
        "session-base-min-modules",
        "The fewest modules an import needs to be kept as such a base (default 500; spec 044 FR17).",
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
        "mappings-allowed",
        "As if the system allowed a process so many mappings of memory and files (default: what it does, `vm.max_map_count` on Linux; spec 010 FR93), for tests.",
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
        "slean's processes: glibc's fixed mmap threshold in KiB (default 2048; 0: glibc's growing default), unless MALLOC_MMAP_THRESHOLD_ is set (spec 010 FR38).",
    ),
    e(
        "glibc-trim-threshold-kib",
        "slean's processes: glibc's trim threshold in KiB (default 4096, twice the mmap threshold; 0: glibc's default), unless MALLOC_TRIM_THRESHOLD_ is set (spec 010 FR38).",
    ),
    e(
        "nbe-session-log2",
        "log2 of the values a fast-kernel session keeps before it is reset (default 18).",
    ),
    e(
        "theorems-ahead",
        "How many theorems of a file are checked ahead of their turn at once at most, beside the one whose turn it is, whatever else the machine does (spec 014 FR107; default 16, and no more than there are processors that have nothing to do; 0: none).",
    ),
    e(
        "nbe-heavy-mib",
        "The worker size in MiB from which `SLEAN_LOG=nbe-heavy` reports a declaration (default 256).",
    ),
    e(
        "nbe-heavy-budget-mib",
        "The MiB a fast-kernel run's heavy workers (128 MiB or more each) hold together before a later one's declaration is put off (spec 014 FR28; default three quarters of the memory available to the process when the run starts).",
    ),
    e(
        "check-show",
        "The failures `slean-kcheck --olean` lists (default 50).",
    ),
    e(
        "lake-worker-rss-mib",
        "The anonymous memory (MiB) past which a `lake build` worker retires after its answer (spec 031 FR66; default 1024, or half the machine's memory shared among the workers when less).",
    ),
    e(
        "precompile",
        "`clang`: Lake's precompiled libraries are built with clang as stock Lake does (spec 015 FR21).",
    ),
    e(
        "record-trace-ext",
        "An extension name: where each recorded whole read of it comes from (with `record-names`).",
    ),
    e(
        "proof-cache-max-gb",
        "The proof-term cache directory's bound in GiB, a decimal (default: its share, 3; 0: none; spec 007 FR9).",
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
        "cache-max-gb",
        "The caches' total budget in GiB (default 3.5), shared as slean-base's `Cache` says (spec 007 FR9).",
    ),
    e(
        "cdn-max-bytes",
        "The CDN cache's budget (default: its share, 0.5 GiB; spec 007 FR9).",
    ),
];

/// spec 007 FR6: the flags of `SLEAN_DEBUG`.
pub const DEBUG_FLAGS: &[Entry] = &[
    e(
        "terms-now",
        "Constants' types and values are made at the import, as in a program whose C code handles signals: what spec 017 FR83 is compared with.",
    ),
    e(
        "terms-together",
        "The pages of constants' types and values are made 256 at a time from the first one on, as in a process that's near the system's limit of mappings.",
    ),
    e(
        "lake-catalog-check",
        "`lake` loads its workspace both natively (spec 031 FR113) and with Lake's own load, returns Lake's, and prints one line on standard error: `slean lake-catalog-check: matched: <n> packages, <m> modules`, `differs: …` (the first line of the two catalogs that differs, or the two logs) or `fell back (<kind>): <why>` (spec 031 FR114).",
    ),
    e(
        "defeq-native-stats",
        "Counts and times of the native `isDefEq`'s answers on standard error (spec 027 FR20), and of the other questions to its engine (`whnf`, `inferType`, `synthInstance?`, …).",
    ),
    e(
        "drop-native-caches",
        "Every native question of Meta's starts on a fresh overlay, its kept caches dropped, as after another thread's kernel check thawed the store: the test of spec 023 FR83 and spec 027 FR43.",
    ),
    e(
        "grind-goal-fields",
        "Every call in `grind`'s monads counts as one of Lean's code: the goals' Lean fields are filled, and the native store is made again from them and compared with the one that filled them (spec 003 FR27).",
    ),
    e(
        "grind-starts",
        "A `grind` goes on from where the last one with the same hypotheses stood (spec 027 FR75) also where finding out whether it may takes longer than that would save: for tests, whose hypotheses are short.",
    ),
    e(
        "simp-native-stats",
        "Counts of the native simp engine's answers, declines and their reasons on standard error (spec 027 FR27).",
    ),
    e(
        "held-more",
        "Code compiled ahead of time holds some of its objects once more than it has to while it calls others: a program that's compiled so must print what it prints otherwise (spec 048 FR22).",
    ),
    e(
        "cranelift-verify",
        "Runs Cranelift's IR verifier on every function compiled (always on in debug builds).",
    ),
    e(
        "registers",
        "Holds the registers and stack slots that Cranelift gave each function's variables against what the function means, by a check that is proved, and refuses a function whose are wrong (spec 048 FR11; always on in debug builds).",
    ),
    e(
        "perf-map",
        "Lists each function compiled just in time in `/tmp/perf-<pid>.map`, Linux perf's map of JIT code, under its Lean name and tier, so that profiles attribute the samples in it (spec 015 FR35).",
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
        "journal",
        "What each command of a file did to the environment is done again without it, on the environment that it began with, and what comes of that is compared with what the command left; `SLEAN_LOG=incr` says for each what came of it (spec 043 FR41).",
    ),
    e(
        "journal-file",
        "A module's file is written of the environment that all of its commands' steps make, done again without the commands, beginning with what the import left (spec 043 FR41).",
    ),
    e(
        "recheck",
        "Each declaration the kernel decides on `addDecl` (its caches and its stores in play) is checked again on a store, buffers and session of its own, closed values off, and a different verdict panics (spec 014 FR81). So is each reduction and type that Meta's engine knows from an earlier question, when it is used (spec 027 FR43). And an import makes each extension's state again that it has from another thread, another file's table or a kept import (spec 017 FR10, FR25, spec 012 FR5, spec 044 FR18).",
    ),
    e(
        "rules-first",
        "The kernel leaves a closed `Bool` that it compares with `true` at a step drawn by chance, not once it has done much for it, and the machine that computes such ones (spec 014 FR111) answers it if it can: the test of what the kernel goes on with.",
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
        "record-names",
        "Keeps names for fingerprints, shown in the record log.",
    ),
    e(
        "record-frameless",
        "Prints the extension writes made outside command frames.",
    ),
    e(
        "asked",
        "A `lean` that no Lake runs writes down what it asked its imports, too, beside the module's file, as `X.asked` (spec 043 FR34).",
    ),
    e(
        "all-again",
        "Each module that `lake build` would leave as it is, though one below it changed, is built all the same, and has to come out as it was; else everything that stayed is built once more (spec 043 FR34). Without it some are, by chance.",
    ),
    e(
        "none-again",
        "None of them is: for whoever counts which modules a build made.",
    ),
    e(
        "freed-gone",
        "Every read of a module's file has a region of its own, and one that the program frees can't be read any more from then on (spec 003 FR17), as if its file were empty: whoever still goes there ends by a signal, at once and each time.",
    ),
    e(
        "write-in-pieces",
        "Each array of a module's file is written in five pieces from its second element on, on several threads: the test of spec 017 FR85, for whole suites.",
    ),
    e(
        "compact",
        "A native value an `.olean` cannot hold is named by its class's finalizer (spec 017 FR1).",
    ),
];

fn listed(list: &[Entry], name: &str) -> bool {
    list.iter().any(|x| x.name == name)
}

/// spec 007 FR13: one of the four lists, as the process has it, read once.
struct List {
    var: Var,
    items: crate::sync::OnceLock<Vec<String>>,
}

static LOG: List = List::new(SLEAN_LOG);
static OFF: List = List::new(SLEAN_OFF);
static TUNE: List = List::new(SLEAN_TUNE);
static DEBUG: List = List::new(SLEAN_DEBUG);

impl List {
    const fn new(var: Var) -> List {
        List {
            var,
            items: crate::sync::OnceLock::new(),
        }
    }

    /// Its items, trimmed, empty ones left out.
    fn items(&self) -> &[String] {
        if self.items.get().is_none() {
            // (worked out before it's put there, so that nobody waits for it: to work it out takes memory, and whoever gives that asks here for
            // numbers of its own)
            let items = parse_items(self.var.get());
            let _ = self.items.set(items);
        }
        self.items.get().expect("it was put there")
    }
}

/// The items of a comma-separated list, trimmed, empty ones left out.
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
    log_target(LOG.items(), area)
}

/// spec 007 FR4: writes one line to `$area`'s log ([`log`]) when it is on:
/// `slean_base::logln!("jit", "compiled {name}")`.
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
    OFF.items().iter().any(|f| f == feature)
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
    tune_value(TUNE.items(), key)?.parse().ok()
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
/// order; `None` when none is left (a child's environment without one of the parent's areas).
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
    DEBUG.items().iter().any(|f| f == flag)
}

/// Whether what slean knows or answers a quicker way is found again, or looked at once more:
/// `SLEAN_DEBUG=recheck` (spec 014 FR81, spec 027 FR43 and FR57; spec 003 FR33: what's about to become read-only).
pub fn rechecking() -> bool {
    static ON: crate::sync::OnceLock<bool> = crate::sync::OnceLock::new();
    *ON.get_or_init(|| debug("recheck"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(s: &str) -> Vec<String> {
        parse_items(Some(OsString::from(s)))
    }

    thread_local! {
        /// What the run that this thread works for was given.
        static GIVEN: std::cell::RefCell<Vec<(&'static str, Option<&'static str>)>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }

    fn given(name: &str) -> Option<Option<String>> {
        GIVEN.with_borrow(|g| {
            let of = g.iter().find(|(n, _)| *n == name)?;
            Some(of.1.map(String::from))
        })
    }

    thread_local! {
        /// What slean has told that run.
        static IS_TOLD: std::cell::RefCell<Vec<(&'static str, &'static str)>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }

    fn told(name: &str) -> Option<String> {
        IS_TOLD.with_borrow(|all| Some(all.iter().find(|(n, _)| *n == name)?.1.into()))
    }

    const OF_A_RUN: OfTheRun = OfTheRun {
        variable: given,
        told,
    };

    /// spec 007 FR12, spec 044 FR8: a variable that a run may have a value of its own for is asked for that one,
    /// which may be none, and then for the process's. One that is settled for the process is the process's,
    /// whatever the run was given.
    #[test]
    fn a_variable_says_what_the_run_was_given_where_it_may_differ() {
        runs_have_their_own(OF_A_RUN);
        let path = std::env::var_os("PATH");
        assert!(path.is_some() && std::env::var_os("LEAN_NUM_THREADS").is_none());
        assert_eq!(PATH.get(), path);
        GIVEN.set(vec![
            ("PATH", None),
            ("LEAN_PATH", Some("/lib")),
            ("LEAN_NUM_THREADS", Some("3")),
        ]);
        assert_eq!(PATH.get(), None);
        assert_eq!(any("PATH".as_ref()), None);
        assert_eq!(PATH.in_the_process(), path);
        assert_eq!(LEAN_PATH.text().as_deref(), Some("/lib"));
        assert_eq!(any("LEAN_PATH".as_ref()), Some("/lib".into()));
        assert!(!LEAN_NUM_THREADS.is_set());
    }

    /// spec 007 FR12: what slean tells a run is that run's alone, or the process's that was told it when it was started; whoever asks for it by its name, as a program does, finds nothing.
    #[test]
    fn what_slean_tells_a_run_is_found_by_nobody_else() {
        runs_have_their_own(OF_A_RUN);
        let [c, at] = [SLEAN_INTERNAL_C_IN_SLEAN, SLEAN_INTERNAL_MADE_AT];
        assert!(!c.is_set() && !at.is_set());
        is_told(vec![(at, "M.slean.new".into())]);
        assert_eq!([c, at].map(Var::get), [None, Some("M.slean.new".into())]);
        IS_TOLD.set(vec![(c.name, "1"), (at.name, "N.slean.new")]);
        let its = ["1", "N.slean.new"].map(|value| Some(OsString::from(value)));
        assert_eq!([c, at].map(Var::get), its);
        for v in [c, at, SLEAN_INTERNAL_COMMANDS] {
            assert!(is_one_of_slean_s_to_a_run(v.name));
            assert_eq!((any(v.name.as_ref()), v.in_the_process()), (None, None));
        }
        assert!(!is_one_of_slean_s_to_a_run(LEAN_PATH.name));
    }

    /// spec 035 FR53: code that's told of a variable finds what it's told, whatever the run or the process has, as long as it runs and on its own thread
    /// alone; a program that's started meanwhile isn't told.
    #[test]
    fn code_that_is_told_of_a_variable_finds_that() {
        let ask = |name: &str| any(name.as_ref());
        let before = ask("PATH");
        assert!(before.is_some() && ask("OF_NOBODY").is_none());
        telling("OF_NOBODY", "1", || {
            assert_eq!(
                (ask("OF_NOBODY"), ask("PATH")),
                (Some("1".into()), before.clone())
            );
            let asks = || any("OF_NOBODY".as_ref());
            assert_eq!(crate::sync::scope(|s| s.spawn(asks).join().unwrap()), None);
            assert_eq!(of_the_process("OF_NOBODY".as_ref()), None);
            telling("PATH", "2", || assert_eq!(ask("PATH"), Some("2".into())));
            assert_eq!(
                (ask("OF_NOBODY"), ask("PATH")),
                (Some("1".into()), before.clone())
            );
        });
        assert_eq!((ask("OF_NOBODY"), ask("PATH")), (None, before));
    }

    /// spec 044 FR12: a run that is given another value for what is settled for the process can't be one of its own:
    /// any variable of slean's, listed or not, but the one that Lake gives to each module.
    #[test]
    fn a_run_with_another_value_for_what_is_settled_needs_a_process() {
        let ask = |name: &str, value: &str| {
            let given = [(name.to_string(), value.to_string())];
            settled_otherwise(&given).map(str::to_string)
        };
        for name in [
            "LEAN_NUM_THREADS",
            "LEAN_ABORT_ON_NONLINEAR",
            "HOME",
            "SLEAN_TUNE",
            "SLEAN_NOT_LISTED",
        ] {
            assert_eq!(ask(name, "/another"), Some(name.to_string()));
        }
        for name in [
            "LEAN_PATH",
            "LEAN_BACKTRACE",
            "SLEAN_INTERNAL_C_IN_SLEAN",
            "OF_THE_USER",
        ] {
            assert_eq!(ask(name, "/another"), None);
        }
        // (Windows has none by itself)
        if let Ok(home) = std::env::var("HOME") {
            assert_eq!(ask("HOME", &home), None);
        }
    }

    /// spec 007 FR4: `SLEAN_LOG` names areas, each on stderr or into a file; `all` covers the
    /// areas not named; spaces and empty items are ignored.
    #[test]
    fn log_areas_go_to_stderr_or_their_file() {
        let l = list(" jit , region-stats=/tmp/s.log,,probe=");
        assert_eq!(log_target(&l, "jit"), Some(LogTarget::Stderr));
        assert_eq!(
            log_target(&l, "region-stats"),
            Some(LogTarget::File(PathBuf::from("/tmp/s.log")))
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

    /// spec 007 FR4-FR6: the `_in` forms read a given value (another process's environment), and
    /// `retain_items` keeps the items by name.
    #[test]
    fn given_values_read_like_the_environment() {
        use std::ffi::OsStr;
        let v = Some(OsStr::new("cache-idle-secs=5, jit-threshold=2"));
        assert_eq!(tune_in::<u32>(v, "jit-threshold"), Some(2));
        assert_eq!(tune_in::<u32>(v, "jit-tier2"), None);
        assert_eq!(
            log_in(Some(OsStr::new("jit=/tmp/j")), "jit"),
            Some(LogTarget::File(PathBuf::from("/tmp/j")))
        );
        assert!(debug_in(Some(OsStr::new("a,b")), "b") && !debug_in(None, "b"));
        assert_eq!(
            retain_items(
                OsStr::new("cache-idle-secs=5,jit-threshold=2,cache-fast=full"),
                |n| { !n.starts_with("cache-") || n == "cache-fast" }
            ),
            Some("jit-threshold=2,cache-fast=full".to_string())
        );
        assert_eq!(
            retain_items(OsStr::new("cache-idle-secs=5"), |n| !n
                .starts_with("cache-")),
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

    /// spec 007 FR3, FR7, FR12: every name is listed once, and user variables and internal ones are documented.
    #[test]
    fn the_registry_names_each_variable_once() {
        let mut names: Vec<&str> = USER_VARS
            .iter()
            .chain(INTERNAL_VARS)
            .map(|v| v.name)
            .chain(OTHER_VARS.iter().map(|v| v.name))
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
/// flag or SLEAN_INTERNAL_* variable above.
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
    "SLEAN_DAEMON",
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
    // The port switches and cross-checks, which nothing reads since the hybrid build went (PLAN
    // Phase 1 #4), and the perf runs' log tag of the port bisection that went with them.
    "SLEAN_BUILTIN_CHECK",
    "SLEAN_CROSSCHECK",
    "SLEAN_PERF_LOG_TAG",
    "SLEAN_RUST",
    "SLEAN_RUST_CHECK",
];

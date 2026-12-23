//! Port of Lake's `LakeMain` (`src/lake/LakeMain.lean`, Copyright Microsoft Corporation; Apache
//! 2.0, authors Gabriel Ebner, Sebastian Ullrich, Mac Malone): `lake`'s `main`, which slean's
//! `lake` binary (`src/main.rs`) runs as Lean's generated C `main` does
//! (`lean_obj::lean_main::run_lean_main_with_args`: the module initializers, the end of
//! initialization, the task manager, `lean_run_main`'s thread). The module initializer is Rust too
//! (spec 002 FR30): `LakeMain`'s imports', in order; nothing of the `LakeMain` module's compiled
//! code (C or `.ir`) is linked.
#![forbid(unsafe_code)]

use lean_obj::Obj;

lean_obj::import! {
    /// `Lake.cli args` (`BaseIO ExitCode`).
    fn lake_cli(args: Obj) -> u32 = "l_Lake_cli";
    /// `runtime_initialize_Init_System_IO builtin`.
    fn runtime_initialize_init_system_io(builtin: u8) -> Obj = "runtime_initialize_Init_System_IO";
    /// `runtime_initialize_Lake_DSL builtin` (`Lake.DSL` registers Lake's builtins).
    fn runtime_initialize_lake_dsl(builtin: u8) -> Obj = "runtime_initialize_Lake_DSL";
    /// `runtime_initialize_Lake_CLI_Main builtin`.
    fn runtime_initialize_lake_cli_main(builtin: u8) -> Obj = "runtime_initialize_Lake_CLI_Main";
    /// `initialize_Lean builtin`: the `Lean` package, its builtin elaborators and attributes
    /// included (`lean_initialize`).
    fn initialize_lean(builtin: u8) -> Obj = "initialize_Lean";
    /// `initialize_Lake_CLI_Main builtin`: the combined initializer (its imports', then its runtime
    /// and meta phases).
    fn initialize_lake_cli_main(builtin: u8) -> Obj = "initialize_Lake_CLI_Main";
    /// `initialize_Lake_DSL builtin`.
    fn initialize_lake_dsl(builtin: u8) -> Obj = "initialize_Lake_DSL";
    /// `initialize_Lake_CLI_Actions builtin`.
    fn initialize_lake_cli_actions(builtin: u8) -> Obj = "initialize_Lake_CLI_Actions";
    /// `initialize_Lake_Version builtin`.
    fn initialize_lake_version(builtin: u8) -> Obj = "initialize_Lake_Version";
}

/// spec 044 DEC-8: `(prepare, init_lean, freeze)` lifecycle hooks installed by `slean-driver` so
/// `lake build` runs module compilations directly as in-process sessions inside `lake`.
static IN_PROCESS_HOOKS: slean_base::sync::OnceLock<(fn(), fn(), fn())> =
    slean_base::sync::OnceLock::new();
static IN_PROCESS_ACTIVE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Registers the in-process session lifecycle hooks (`prepare` before builtin init, `init_lean` to
/// initialize Lean's runtime & search path for `run_shell`, `freeze` before Lake's CLI session).
pub fn set_in_process_hooks(prepare: fn(), init_lean: fn(), freeze: fn()) {
    let _ = IN_PROCESS_HOOKS.set((prepare, init_lean, freeze));
}

/// Returns `true` when `args` invokes a Lake build command that compiles Lean modules (preserving
/// deferred 38 ms startup for `--version`, `--help`, `clean`, `update`, etc.).
fn is_build_command(args: &[std::ffi::CString]) -> bool {
    let mut skip_next = false;
    for a in args.iter().skip(1) {
        let Ok(s) = a.to_str() else {
            continue;
        };
        if skip_next {
            skip_next = false;
            continue;
        }
        if matches!(
            s,
            "-d" | "--dir" | "-f" | "--file" | "-K" | "--packages" | "--cache"
        ) {
            skip_next = true;
            continue;
        }
        if s.starts_with('-') {
            continue;
        }
        return matches!(s, "build" | "test" | "check-build" | "check-test");
    }
    false
}

/// `main args : IO UInt32`: `Lake.cli args`, its exit code (a boxed `UInt32`).
pub fn main(args: Obj) -> Result<Obj, Obj> {
    if IN_PROCESS_ACTIVE.load(std::sync::atomic::Ordering::Acquire) {
        // Freeze the minimal/Lake cells initialized before `main` so Lake's own CLI session stays
        // isolated from the pristine state copied by module sessions, while keeping Lean's full
        // frontend deferred (spec 031 FR85) until `lakefile.lean` or the first in-process module
        // compile needs it.
        let _ = slean_rt::session::freeze();
        // spec 044 FR3 / DEC-8: run Lake's own CLI and lakefile elaboration inside a dedicated
        // session whose `IO.Process.exit` passes through cleanly (e.g. `lake --no-build` exit 3)
        // instead of unwinding across `l_Lake_cli`'s `extern "C"` boundary.
        let lake_session = slean_rt::session::Session::new();
        lake_session.set_pass_through_exit();
        let _ = LAKE_SESSION.set(lake_session.clone());
        let code = match lake_session.run(|| {
            crate::plan::lakes_session();
            lake_cli(args)
        }) {
            Ok(c) => c,
            Err(slean_rt::session::Ended::Exit(c)) => c as u32,
            // (Lake's own command ends with its process, never alone)
            Err(slean_rt::session::Ended::Stopped(how)) => how.code() as u32,
            Err(slean_rt::session::Ended::Left) => unreachable!("Lake's own code runs here only"),
            Err(slean_rt::session::Ended::Panic(msg)) => {
                eprintln!("{msg}");
                1
            }
        };
        // spec 044 FR39: as the end of a program whose `main` returns waits for its tasks
        lake_session.wait_idle(None);
        return Ok(Obj::boxed(code as usize));
    }
    Ok(Obj::boxed(lake_cli(args) as usize))
}

/// spec 031 FR85: the modules whose initialization waits for Lean's frontend to be needed
/// ([`ensure_frontend`]): the builtin parsers of Lean's syntax, its elaborators, tactics, simprocs,
/// delaborators, linters, server, the new code generator's passes, and Lake's DSL, which
/// registers into them. Initializing them is most of a `lake` startup (38 ms of initializers for
/// `lake --version`, 17 of them Lean's parsers), and a `lakefile.toml` workspace never needs them.
/// Kept: what Lake's own code reads (parser primitives for TOML, `Lean.Compiler.Options`'s
/// options, the import parser Lake's headers go through).
fn lake_defers(module: &str) -> bool {
    const DEFERRED: &[&str] = &[
        "Lean.Parser.Command",
        "Lean.Parser.Term",
        "Lean.Parser.Do",
        "Lean.Parser.Syntax",
        "Lean.Parser.Tactic",
        "Lean.Parser.Attr",
        "Lean.Parser.Level",
        "Lean.Parser.Module",
        "Lean.Meta.Tactic",
        "Lean.Elab",
        "Lean.PrettyPrinter.Delaborator",
        "Lean.Linter",
        "Lean.Server",
        "Lean.Widget",
        "Lean.DocString",
        "Lean.LibrarySuggestions",
        "Lean.Compiler.LCNF",
        "Lake.DSL",
        // Lake's own syntax, built from Lean's term parsers.
        "Lake.Util.Binder",
    ];
    const KEPT: &[&str] = &["Lean.Elab.ParseImportsFast", "Lean.Elab.Import"];
    let under = |p: &str| {
        module == p
            || module
                .strip_prefix(p)
                .is_some_and(|rest| rest.starts_with('.'))
    };
    !KEPT.contains(&module) && DEFERRED.iter().any(|p| under(p))
}

/// spec 031 FR85: the modules initialized even when one of their imports waits: Lake's own
/// (but its DSL), whose initializers build constants of Lake's.
fn lake_independent(module: &str) -> bool {
    module.starts_with("Lake.") && !lake_defers(module)
}

/// Whether initializers were deferred at startup, which [`ensure_frontend`] then runs.
static DEFERRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// A part of the deferred initializers, run once, on the first use of what it initializes.
struct Part {
    done: std::sync::atomic::AtomicBool,
    lock: slean_base::sync::Mutex<()>,
}

thread_local! {
    /// Whether this thread runs a [`Part`]: an initializer that needs the frontend gets it as it
    /// stands.
    static INITIALIZING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl Part {
    const fn new() -> Part {
        Part {
            done: std::sync::atomic::AtomicBool::new(false),
            lock: slean_base::sync::Mutex::new(()),
        }
    }

    /// Runs `init`, unless it ran, nothing was deferred, or this thread runs a part already; a
    /// caller on another thread waits for its end.
    fn once(&self, init: impl FnOnce()) {
        use std::sync::atomic::Ordering;
        if !DEFERRED.load(Ordering::SeqCst)
            || self.done.load(Ordering::SeqCst)
            || INITIALIZING.with(std::cell::Cell::get)
        {
            return;
        }
        let _one = self.lock.lock().unwrap_or_else(|e| e.into_inner());
        if self.done.load(Ordering::SeqCst) {
            return;
        }
        INITIALIZING.with(|i| i.set(true));
        init();
        INITIALIZING.with(|i| i.set(false));
        self.done.store(true, Ordering::SeqCst);
    }
}

/// Runs module initializers, each with its `builtin`, as at startup: their registrations among
/// Lean's builtins, which `IO.initializing` guards, succeed.
fn run_initializers(initializers: &[(fn(u8) -> Obj, u8)]) {
    slean_rt::io::slean_io_set_initializing(1);
    for (init, builtin) in initializers {
        // not a Lean exception: an initializer's `IO` error.
        if lean_obj::closure::decode_est_out(init(*builtin)).is_err() {
            eprintln!("lake: initializing Lean's frontend or Lake's modules failed");
        }
    }
    slean_rt::io::slean_io_set_initializing(0);
}

/// spec 044 DEC-8: Lean's deferred frontend, initialized before the first module of a `lake build`
/// runs in this process, or before Lake's own first use of it. In such a build it runs with no
/// session bound, its cells global ones: each module's session starts from a copy of them, as a
/// `lean` process starts.
pub fn ensure_in_process_frontend() {
    static LEAN: Part = Part::new();
    LEAN.once(|| {
        let in_process = IN_PROCESS_ACTIVE.load(std::sync::atomic::Ordering::Acquire);
        let hooks = IN_PROCESS_HOOKS.get().filter(|_| in_process);
        let Some(&(_, init_lean, freeze)) = hooks else {
            return run_initializers(&[(initialize_lean, 1)]);
        };
        slean_rt::session::run_pristine_tracking(|| {
            run_initializers(&[(initialize_lean, 1)]);
            // (it runs while `IO.initializing`, as in `lean`)
            slean_rt::io::slean_io_set_initializing(1);
            init_lean();
            slean_rt::io::slean_io_set_initializing(0);
            freeze();
        });
        slean_base::logln!("lake-init", "in-process frontend initialized");
    });
}

/// Lake's own session, in a build that runs modules in this process ([`main`]).
static LAKE_SESSION: slean_base::sync::OnceLock<std::sync::Arc<slean_rt::session::Session>> =
    slean_base::sync::OnceLock::new();

/// spec 031 FR85: Lean's frontend and Lake's DSL, initialized on their first use (Lake elaborating a
/// `lakefile.lean`, or pretty-printing Lean syntax): the deferred initializers run, initialization
/// marked as running again meanwhile, so that their builtin registrations succeed as at startup.
/// The `Lean` package's initializer reaches its deferred modules (and its builtins' leaf modules),
/// Lake's DSL and CLI initializers the rest.
///
/// spec 044 FR45: what Lake's modules register (attributes, commands, elaborators, extensions) is
/// Lake's, whose session they are initialized in: `lean`, whose place a module's session has, has
/// none of them.
pub fn ensure_frontend() {
    static LAKE: Part = Part::new();
    ensure_in_process_frontend();
    // (what a module's run imports needs Lean's frontend only)
    if slean_rt::session::shares_process() {
        return;
    }
    LAKE.once(|| {
        let _lake = LAKE_SESSION.get().cloned().map(slean_rt::session::bind);
        run_initializers(&[
            (runtime_initialize_lake_dsl, 1),
            (runtime_initialize_lake_cli_main, 1),
            // The meta phases of the modules `import Lake` brings in, as its `runModInit` runs them
            // (`builtin = 0`): their constants, Lake's DSL syntax among them
            // (`Lake.DSL.leanExeCommand`). lake's startup runs its imports' runtime phases only, as
            // Lean's `LakeMain` does: run here, before any import, they belong to the process
            // whatever its imports.
            (initialize_lake_cli_main, 0),
            (initialize_lake_dsl, 0),
            (initialize_lake_cli_actions, 0),
            (initialize_lake_version, 0),
        ]);
        slean_base::logln!("lake-init", "frontend initialized");
    });
}

/// `runtime_initialize_LakeMain builtin` as Lean's compiler generates it (`LakeMain` is a
/// `module`), but for spec 031 FR85: `lean_initialize_minimal()` (the runtime, `Init`, `Std`, and
/// the modules of `Lean` the runtime calls into), then the imports' runtime initializers,
/// `Init.System.IO`, `Lake.DSL` and `Lake.CLI.Main`, Lean's frontend deferred ([`lake_defers`],
/// [`ensure_frontend`]); `LakeMain`'s own `main` is [`main`].
fn initialize(builtin: u8) -> Obj {
    lean_obj::lean_main::lean_initialize(true);
    slean_leanobj::port::begin_deferral(lake_defers, lake_independent);
    let r = lean_obj::lean_main::initialize_imports(
        builtin,
        &[
            runtime_initialize_init_system_io,
            runtime_initialize_lake_dsl,
            runtime_initialize_lake_cli_main,
        ],
    );
    let deferred = slean_leanobj::port::end_deferral();
    slean_base::logln!(
        "lake-init",
        "deferred {}",
        slean_leanobj::port::deferred_count()
    );
    DEFERRED.store(deferred, std::sync::atomic::Ordering::SeqCst);
    // Whatever makes an environment (an import, `lake lint`'s linters, `lake shake`) needs it.
    slean_leanobj::port::set_frontend_hook(ensure_frontend);
    r
}

/// `lake` on the command line `args` (the program name first): `main`'s exit code, or 1 with the
/// `IO` error shown, as the generated C `main` returns it.
pub fn run(args: Vec<std::ffi::CString>) -> i32 {
    // spec 031 FR106: a `lake build` whose plan still holds prints what it printed, Lean's runtime
    // never started.
    if let Some(code) = crate::plan::try_replay(&args) {
        return code;
    }
    crate::plan::begin(&args);
    if let Some(&(prepare, _, _)) = IN_PROCESS_HOOKS.get()
        && is_build_command(&args)
    {
        IN_PROCESS_ACTIVE.store(true, std::sync::atomic::Ordering::Release);
        prepare();
    }
    // spec 031 FR66 & spec 017 DEC-13: workers stop and in-memory packs flush on exit and error, and
    // (spec 031 FR125) at a signal.
    #[cfg(unix)]
    crate::build::local_pack::end_at_signals(crate::build::lake_workers::abandon);
    slean_rt::io::at_exit(crate::build::local_pack::flush_on_exit);
    slean_rt::io::at_exit(crate::build::lake_workers::shutdown);
    let code = lean_obj::lean_main::run_lean_main_with_args(args, initialize, main);
    crate::build::lake_workers::shutdown();
    crate::build::local_pack::flush_on_exit();
    crate::plan::finish(code);
    code
}

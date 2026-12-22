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
        let code = match lake_session.run(|| lake_cli(args)) {
            Ok(c) => c,
            Err(slean_rt::session::Ended::Exit(c)) => c as u32,
            // (Lake's own command ends with its process, never alone)
            Err(slean_rt::session::Ended::Stopped(how)) => how.code() as u32,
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

/// Runs the deferred Lean frontend + Lake meta initializers once. When `IN_PROCESS_ACTIVE` is set,
/// runs unbound with session global-cell tracking re-enabled and seals the newly created frontend
/// cells with `freeze()` so every subsequent in-process module session sees a pristine copy.
fn ensure_frontend_core(log_lakefile: bool) {
    use std::sync::atomic::Ordering;
    static DONE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    static LOCK: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
    thread_local! {
        static INITIALIZING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    if !DEFERRED.load(Ordering::SeqCst) || DONE.load(Ordering::SeqCst) {
        return;
    }
    // (An initializer that needs the frontend, on the initializing thread, gets it as it stands.)
    if INITIALIZING.with(std::cell::Cell::get) {
        return;
    }
    let _guard = LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if DONE.load(Ordering::SeqCst) {
        return;
    }
    INITIALIZING.with(|i| i.set(true));
    let run_inits = || {
        slean_rt::io::slean_io_set_initializing(1);
        for init in [
            initialize_lean,
            runtime_initialize_lake_dsl,
            runtime_initialize_lake_cli_main,
        ] {
            // not a Lean exception: an initializer's `IO` error.
            if lean_obj::closure::decode_est_out(init(1)).is_err() {
                eprintln!("lake: initializing Lean's frontend failed");
            }
        }
        // The meta phases of the modules `import Lake` brings in, as its `runModInit` runs them
        // (`builtin = 0`): their constants, Lake's DSL syntax among them (`Lake.DSL.leanExeCommand`).
        // lake's startup runs its imports' runtime phases only, as Lean's `LakeMain` does: run here,
        // before any import, they belong to the process whatever its imports.
        for init in [
            initialize_lake_cli_main,
            initialize_lake_dsl,
            initialize_lake_cli_actions,
            initialize_lake_version,
        ] {
            // not a Lean exception: an initializer's `IO` error.
            if lean_obj::closure::decode_est_out(init(0)).is_err() {
                eprintln!("lake: initializing Lake's modules failed");
            }
        }
        if IN_PROCESS_ACTIVE.load(Ordering::Acquire)
            && let Some(&(_, init_lean, _)) = IN_PROCESS_HOOKS.get()
        {
            init_lean();
        }
        slean_rt::io::slean_io_set_initializing(0);
    };
    if IN_PROCESS_ACTIVE.load(Ordering::Acquire) {
        slean_rt::session::run_pristine_tracking(|| {
            run_inits();
            if let Some(&(_, _, freeze)) = IN_PROCESS_HOOKS.get() {
                freeze();
            }
        });
    } else {
        run_inits();
    }
    INITIALIZING.with(|i| i.set(false));
    DONE.store(true, Ordering::SeqCst);
    if log_lakefile {
        slean_base::logln!("lake-init", "frontend initialized");
    } else {
        slean_base::logln!("lake-init", "in-process frontend initialized");
    }
}

/// spec 031 FR85: Lean's frontend, initialized on its first use (Lake elaborating a
/// `lakefile.lean`, or pretty-printing Lean syntax): the deferred initializers run, initialization
/// marked as running again meanwhile, so that their builtin registrations succeed as at startup.
/// The `Lean` package's initializer reaches its deferred modules (and its builtins' leaf modules),
/// Lake's DSL and CLI initializers the rest.
pub fn ensure_frontend() {
    ensure_frontend_core(true);
}

/// spec 044 DEC-8: ensures Lean's deferred frontend and frozen pristine cells are initialized
/// before the first in-process module session compiles inside `lake build`.
pub fn ensure_in_process_frontend() {
    ensure_frontend_core(false);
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
    if let Some(signal) = slean_rt::restart::replaced() {
        eprintln!(
            "slean: a module's run ended this build's process (signal {signal}): it goes on in a new one, where each module left runs in a process of its own"
        );
    } else if let Some(&(prepare, _, _)) = IN_PROCESS_HOOKS.get()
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

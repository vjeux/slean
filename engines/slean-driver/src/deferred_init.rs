//! spec 031 FR85, FR124, spec 035 FR33: processes that start with part of the `Lean` package's module
//! initializers deferred until first needed: the language server's watchdog (`lean --server`), and
//! programs linked against slean's `libleanshared` (spec 035 FR10), whose own imports' initializers
//! run as Lean's generated `main` runs them while the rest of `Lean` waits.
//!
//! The watchdog answers `initialize`, takes `initialized`, and on `shutdown` and `exit` ends,
//! with nothing of the frontend (the parsers, elaborators, tactics, simprocs and linters, whose
//! initializers are most of a start-up: 46 of `lean --version`'s 50 ms, Dec 20). Its start reads
//! the LSP types, their JSON instances and its own capabilities: those modules are initialized at
//! start-up ([`ROOTS`]), the watchdog's own initializer too ([`independent`]); every other module
//! of the `Lean` package is deferred, its initializers run on the first message past the handshake
//! (the watchdog calls `frontend_needed` before handling it) or the first read of a global one of
//! them sets (`lean_obj::ffi::set_unset_hook`), whichever comes first.

use lean_obj::Obj;
use std::sync::atomic::{AtomicBool, Ordering};

lean_obj::import! {
    /// `initialize_Lean builtin`: the `Lean` package's modules, those already initialized skipped.
    fn initialize_lean(builtin: u8) -> Obj = "initialize_Lean";
    /// `initialize_Lean_Data_Lsp_InitShutdown builtin`: `initialize`'s and `initialized`'s types.
    fn initialize_lsp_init_shutdown(builtin: u8) -> Obj = "initialize_Lean_Data_Lsp_InitShutdown";
    /// `initialize_Lean_Data_Lsp_Workspace builtin`: the file watchers the watchdog registers.
    fn initialize_lsp_workspace(builtin: u8) -> Obj = "initialize_Lean_Data_Lsp_Workspace";
    /// `initialize_Lean_Data_Lsp_Client builtin`: `client/registerCapability`'s parameters.
    fn initialize_lsp_client(builtin: u8) -> Obj = "initialize_Lean_Data_Lsp_Client";
    /// `initialize_Lean_Data_Lsp_Communication builtin`: reading and writing LSP messages.
    fn initialize_lsp_communication(builtin: u8) -> Obj = "initialize_Lean_Data_Lsp_Communication";
    /// `initialize_Lean_Server_ServerTask builtin`: the watchdog's tasks.
    fn initialize_server_task(builtin: u8) -> Obj = "initialize_Lean_Server_ServerTask";
    /// `initialize_Std_Sync_Channel builtin`: the log channel.
    fn initialize_std_sync_channel(builtin: u8) -> Obj = "initialize_Std_Sync_Channel";
    /// `initialize_Std_Sync_Mutex builtin`: the watchdog's shared state.
    fn initialize_std_sync_mutex(builtin: u8) -> Obj = "initialize_Std_Sync_Mutex";
    /// `initialize_Lean_Shell builtin`: the shell's options (`maxMemory`, `timeout`), and through its
    /// imports the watchdog's own constants (its capabilities).
    fn initialize_shell(builtin: u8) -> Obj = "initialize_Lean_Shell";
}

/// The modules the watchdog's start reads, initialized at start-up with their imports.
const ROOTS: [fn(u8) -> Obj; 7] = [
    initialize_lsp_init_shutdown,
    initialize_lsp_workspace,
    initialize_lsp_client,
    initialize_lsp_communication,
    initialize_server_task,
    initialize_std_sync_channel,
    initialize_std_sync_mutex,
];

/// Whether `args` (the program's name first) start the language server's watchdog.
pub fn is_watchdog(args: &[std::ffi::OsString]) -> bool {
    args.get(1).is_some_and(|a| a == "--server")
}

/// The modules initialized at start-up even though some of their imports are deferred: their
/// initializers read nothing a deferred module sets (the watchdog's capabilities are LSP values;
/// its log configuration's).
fn independent(module: &str) -> bool {
    matches!(
        module,
        "Lean.Shell" | "Lean.Server.Watchdog" | "Lean.Server.Logging"
    )
}

/// Whether initializers were deferred at start-up, which [`ensure_frontend`] then runs.
static DEFERRED: AtomicBool = AtomicBool::new(false);

/// spec 035 FR33: a program linked against slean's `libleanshared` (from its library setup, which
/// `lean_initialize` runs first): `lean_initialize` initializes the runtime, `Init`, `Std` and the
/// core the runtime calls, and the program's own initializer then its imports, as stock Lean's
/// generated `main` does; the rest of `Lean` (the builtin parsers, elaborators, tactics and
/// attributes of modules the program does not import) initializes when the program first makes an
/// environment, reads the options' declarations, or reads a global one of those modules sets.
pub fn defer_for_program() {
    DEFERRED.store(true, Ordering::SeqCst);
    slean_rt::startup::defer_lean_package();
    slean_leanobj::port::set_frontend_hook(ensure_frontend);
    lean_obj::ffi::set_unset_hook(ensure_frontend);
    slean_leanobj::port::set_environment_hook(ensure_frontend);
}

/// The packages initialized for the watchdog (`slean_rt::startup::set_initializer`): the runtime,
/// `Init`, `Std` and the core the runtime calls, [`ROOTS`], the shell's and the watchdog's own
/// modules; the rest of `Lean` deferred ([`ensure_frontend`]).
pub fn initialize() {
    lean_obj::lean_main::lean_initialize(true);
    let ok = |r: Obj, what: &str| {
        // not a Lean exception: an initializer's `IO` error.
        if lean_obj::closure::decode_est_out(r).is_err() {
            eprintln!("lean --server: initializing {what} failed");
        }
    };
    for init in ROOTS {
        ok(init(1), "the language server's modules");
    }
    slean_leanobj::port::begin_deferral(|m| !independent(m), independent);
    ok(initialize_shell(1), "the shell and the watchdog");
    DEFERRED.store(slean_leanobj::port::end_deferral(), Ordering::SeqCst);
    slean_base::logln!(
        "server-init",
        "deferred {}",
        slean_leanobj::port::deferred_count()
    );
    slean_leanobj::port::set_frontend_hook(ensure_frontend);
    // A global of a deferred module read before its initializer ran runs them too (not `lake`'s:
    // its in-process module sessions initialize its frontend at their own point, spec 044 DEC-8).
    lean_obj::ffi::set_unset_hook(ensure_frontend);
}

/// The deferred modules' initializers, once, `IO.initializing` set meanwhile so that their builtin
/// registrations succeed as at start-up. A caller on another thread waits for them; an initializer
/// that reads a deferred global on the initializing thread gets it as it stands.
pub fn ensure_frontend() {
    static DONE: AtomicBool = AtomicBool::new(false);
    static LOCK: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
    thread_local! {
        static INITIALIZING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    if !DEFERRED.load(Ordering::SeqCst) || DONE.load(Ordering::SeqCst) {
        return;
    }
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
    let start = std::time::Instant::now();
    // (`IO.initializing` as it was after: a read during a program's own initializers leaves it on.)
    let was = lean_types::externs::init::system::io::initializing();
    slean_rt::io::slean_io_set_initializing(1);
    if lean_obj::closure::decode_est_out(initialize_lean(1)).is_err() {
        eprintln!("slean: initializing Lean's frontend failed");
    }
    slean_rt::io::slean_io_set_initializing(u8::from(was));
    INITIALIZING.with(|i| i.set(false));
    DONE.store(true, Ordering::SeqCst);
    slean_base::logln!(
        "server-init",
        "frontend initialized in {:?}",
        start.elapsed()
    );
}

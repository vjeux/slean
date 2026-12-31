//! spec 044 FR1: a process whose runs are sessions, on every system: `lake build` and its workers, and `slean check`'s workers (spec 033 FR2).

/// spec 044 FR47: something that a session left is freed, with an `id` all that it had itself: what others keep for it goes, too.
/// In this order: what the interpreter has of it, its environment too; what the kernel knows of environments that nobody else has,
/// for it keeps their maps of constants; and the maps of imports that nobody has (spec 012 FR18).
pub(crate) fn forget_session(id: Option<u64>) {
    if let Some(id) = id {
        slean_ir::interp::forget_session(id);
    }
    slean_lean::session::let_go_of_the_ended();
    slean_olean_abi::import::let_go_of_maps();
}

/// spec 044 FR1: sets up a process whose runs are sessions, Lake's worker's modules, which write down what they ask.
/// Returns how many cells are global.
pub(crate) fn set_up() -> Result<usize, String> {
    set_up_as(write_down_what_runs_ask, || {})
}

/// The same for sessions that begin with what `make` made, and write down nothing: `slean check`'s files.
pub(crate) fn set_up_with(make: impl FnOnce()) -> Result<usize, String> {
    set_up_as(|| {}, make)
}

/// Lean's runtime as `lean` sets it up, the builtin initialization once, then its reference cells frozen as the global cells
/// every session copies on first use (FR2, FR3). `begins` runs before any code is compiled, `make` with all that set up.
fn set_up_as(begins: fn(), make: impl FnOnce()) -> Result<usize, String> {
    // spec 044 FR2: cells created from here to `freeze` are global ones
    slean_rt::session::enable();
    slean_rt::own_pid::set_idle(idle_process);
    slean_rt::session::on_session_end(forget_session);
    // spec 044 FR5, FR27: before anything is interpreted or compiled, so that compiled code reads
    // each session's constants
    interpreter_knows_sessions();
    // spec 011 FR32: the requests' imports share the regions of the files they read
    slean_olean_abi::reader::share_regions();
    // What `lean` sets up before its shell (the kernel's heartbeat reset among it).
    slean_frontend::set_up();
    begins();
    // Each run returns its exit code here instead of ending the process (`lean` ends at the end of
    // its shell without collecting its garbage).
    slean_lean::meta_match::shell::return_at_the_end();
    slean_rt::startup::init_runtime()?;
    // spec 044 FR2: the builtin initialization done before its cells become global: the builtin
    // tables' parked entries (spec 017 FR24), which their first reader would otherwise insert into
    // one session's copy only
    slean_lean::env::keyed_decls_attribute::flush_all_pending();
    slean_lean::env::parallel_import::keep_pristine();
    // (it stays as long as the process: spec 010 FR120)
    slean_base::mem::for_the_process(make);
    // (what it registered as slean's own waits in no list for whoever comes first)
    slean_lean::env::keyed_decls_attribute::flush_all_pending();
    // spec 044 FR3: a worker thread drops its caches when it moves to another session's tasks
    threads_change_sessions();
    // (whether an import runs initializers is as it is in a `lean`: until the first one was made, which may be here)
    Ok(slean_rt::session::freeze())
}

/// spec 044: runs `f` as the session `session` on a thread of its own, then ends the session, as
/// `lean` ends by its process's exit: nobody waits for its tasks (FR39); the session's `[init]`
/// values go with it once no task of it is left (OQ2). The tasks of a session whose Lean code exited
/// (`IO.Process.exit`, `forceExit`: `session::end_by_exit`) or panicked are canceled (FR9, FR10).
/// One that exited, `Ended::Exit`, or was stopped by what ends a process (a panic, a stack overflow, out of memory), `Ended::Stopped`,
/// returns at once, whatever its thread still does (FR10). `Err` when its thread could not start.
pub(crate) fn run_session<R: Send + 'static>(
    session: &std::sync::Arc<slean_rt::session::Session>,
    f: impl FnOnce() -> R + Send + 'static,
) -> Result<Result<R, slean_rt::session::Ended>, String> {
    slean_rt::stop::run_apart(session, f).map_err(|e| format!("the session's thread: {e}"))
}

/// spec 044 FR5, FR27: before anything is interpreted or compiled, so that compiled code reads each session's constants.
pub(crate) fn interpreter_knows_sessions() {
    slean_ir::abi::set_session_hooks(slean_ir::abi::SessionHooks {
        id: slean_rt::session::bound_session_id,
        hold: slean_rt::session::hold,
        hold_init: slean_rt::session::hold_init,
        own_process: slean_rt::runs::own_process,
        free_elsewhere: slean_rt::session::free_elsewhere,
    });
}

/// spec 044 FR3: a thread drops its caches when it moves to another session's tasks.
pub(crate) fn threads_change_sessions() {
    slean_rt::session::on_session_switch(vec![
        slean_lean::session::reset_thread,
        slean_rt::task::run_idle_hooks,
    ]);
    slean_rt::session::on_sleep_after_a_session(vec![
        slean_lean::data::names::release_thread_names,
        slean_lean::session::release_kernel_tables,
    ]);
}

/// spec 044 FR49: this program as a process that does nothing, whose id is a run's.
pub(crate) fn idle_process() -> std::process::Command {
    let mut idle = std::process::Command::new(slean_os::start::this_program());
    idle.arg(slean_rt::own_pid::IDLE_FLAG);
    idle
}

/// spec 043 FR34: this process runs modules for Lake, which wants to know what each asked its imports. (Where it keeps `.olean` files, it's stock Lake's
/// build, and has no place for that.)
pub(crate) fn write_down_what_runs_ask() {
    if !slean_base::olean_only() {
        slean_lean::env::raw_fields::watch_asked();
    }
}

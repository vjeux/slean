//! How a process of slean's ends (spec 010 FR41, FR79), in the one place that ends it: a command gives its exit code
//! back and `main` ends the process with it ([`process_exit`]); a process that can't go on ends at once
//! ([`force_exit`]).

/// Functions run before the process exits ([`at_exit`]), the newest first: background work that must finish before the
/// process ends (Lake's workers, spec 031 FR66). Lean's shell ends with `IO.Process.exit`,
/// so a dedicated task is otherwise cut off with the process.
#[cfg(feature = "runtime")]
static EXIT_HOOKS: slean_base::sync::Mutex<Vec<fn()>> = slean_base::sync::Mutex::new(Vec::new());

/// Runs `f` before the process ends through [`process_exit`], which `IO.Process.exit` is too (not
/// `IO.Process.forceExit`).
#[cfg(feature = "runtime")]
pub fn at_exit(f: fn()) {
    EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()).push(f);
}

/// Ends the process with `code` after running what [`at_exit`] noted and writing what its streams hold (spec 010 FR41,
/// spec 035 FR11).
#[cfg(feature = "runtime")]
pub fn process_exit(code: i32) -> ! {
    crate::reporting::before_the_end();
    work_is_done();
    let hooks = std::mem::take(&mut *EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()));
    for f in hooks.into_iter().rev() {
        f();
    }
    after_streams(code)
}

/// The exit code of this process where it can't go on: 1, as a program that Lean compiled ends, or what its program says that it is ([`gives_up_with`]).
static GIVES_UP: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(1);

/// spec 014 FR115: a process of this program that can't go on ends with `code` from now on: out of memory, or where something of slean's own is wrong. For one whose exit codes say what
/// it has found out, and 1 is one of them. (That is asked with no memory left, and so it's a number, not a function that the program has.)
pub fn gives_up_with(code: i32) {
    GIVES_UP.store(code, std::sync::atomic::Ordering::Relaxed);
}

/// The exit code of a process that can't go on ([`gives_up_with`]).
pub(crate) fn gives_up() -> i32 {
    GIVES_UP.load(std::sync::atomic::Ordering::Relaxed)
}

/// Whether the process has nothing to do any more but to exit ([`work_is_done`]).
#[cfg(feature = "runtime")]
static DONE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 044 FR53: the process's program has returned, and the process exits once its tasks and what [`at_exit`] noted have run.
/// What its threads hold goes with it, as a `lean` process's: nobody waits until they have freed it.
#[cfg(feature = "runtime")]
pub fn work_is_done() {
    DONE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Whether nobody waits for a thread that only frees: [`work_is_done`] was called, and there's no code in the process but slean's
/// and Lean's. (Another library's functions that run at the exit may not run beside a thread that frees an object of its.)
#[cfg(feature = "runtime")]
pub fn is_work_done() -> bool {
    DONE.load(std::sync::atomic::Ordering::Relaxed) && !slean_base::natives::foreign_code()
}

/// Ends the run with the exit code `code`, after `message` on standard error: the process, or in one that runs sessions the session of
/// the calling thread alone (spec 044 FR10), whose Lean code can't go on.
#[cold]
pub fn run_exit(code: u8, message: &[u8]) -> ! {
    #[cfg(feature = "runtime")]
    {
        crate::stop::stop(crate::stop::Stop::Exit(code), message);
        // (it returned: the thread runs no session that can end alone)
        if first_to_say() && !crate::session::write_stderr(message) {
            slean_base::panic::write_stderr(message);
        }
        process_exit(i32::from(code))
    }
    #[cfg(not(feature = "runtime"))]
    {
        slean_base::panic::write_stderr(message);
        after_streams(i32::from(code))
    }
}

/// spec 017 FR74: ends the run as a command that failed, after `message` on standard error: exit code 1, no panic and no signal, since nothing of slean's is wrong. As
/// [`run_exit`], but nothing runs that [`at_exit`] noted: the calling thread may hold what that would wait for. What's only tried is given up, and the run goes on.
#[cold]
pub fn run_fails(message: &[u8]) -> ! {
    #[cfg(feature = "runtime")]
    {
        crate::second_stack::gives_up_a_try();
        crate::stop::stop(crate::stop::Stop::Exit(1), message);
        if first_to_say() {
            crate::object::cerr(message);
        }
    }
    #[cfg(not(feature = "runtime"))]
    slean_base::panic::write_stderr(message);
    after_streams(1)
}

/// spec 010 FR112: ends the run as the `catch` of Lean's shell does, for an error that came so far: `what` it is and a line break on
/// standard error, behind all that was printed, and exit code 1. In a session it ends the session (spec 044 FR10). It doesn't wait for the
/// tasks that still run, as stock Lean does (DIFFERENCES.md).
#[cfg(feature = "runtime")]
#[cold]
pub fn by_the_shell(what: &str) -> ! {
    let message = format!("{what}\n");
    crate::stop::stop(crate::stop::Stop::Exit(1), message.as_bytes());
    if first_to_say() {
        crate::object::cerr(message.as_bytes());
    }
    process_exit(1)
}

/// Whether the calling thread is the first of the process to say why it ends, and ends it: threads that fail at the same
/// time said it twice. A later one waits here for that end first, and then ends the process itself: the first may
/// wait for a lock that this one holds. (What the commands above have to say comes first, spec 010 FR101.)
pub(crate) fn first_to_say() -> bool {
    #[cfg(feature = "runtime")]
    crate::reporting::before_the_end();
    static SAID: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    let first = !SAID.swap(true, std::sync::atomic::Ordering::AcqRel);
    if !first {
        std::thread::sleep(std::time::Duration::from_secs(2));
    }
    first
}

/// Ends the process with `code` after writing what its streams hold, those of Rust and those of the C library: the
/// runtime's own end, after its message.
///
/// On Windows, `exit` and `_exit` are `ExitProcess`, which suspends live threads before it runs the libraries' last
/// functions and those of thread-local storage (such as `abandon_at_exit_win`), and waits for ever when a suspended
/// thread holds the allocator's or the C library's lock. `TerminateProcess` runs none of them.
pub(crate) fn after_streams(code: i32) -> ! {
    #[cfg(feature = "runtime")]
    if crate::stop::any() {
        // spec 044 FR10: `exit` could wait for a thread that never runs again
        crate::stop::exit(code)
    }
    use std::io::Write as _;
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    #[cfg(windows)]
    {
        // SAFETY: with no stream named, all that are open.
        unsafe { libc::fflush(core::ptr::null_mut()) };
        force_exit(code)
    }
    // (whose handlers write the C library's streams)
    #[cfg(not(windows))]
    std::process::exit(code)
}

/// Ends the process with `code` at once: nothing that [`at_exit`] noted, no stream written, no exit handler of the C
/// library, no lock taken (Lean's `IO.Process.forceExit`): for a process whose other threads may hold any, for a signal
/// handler and for a forked child.
pub fn force_exit(code: i32) -> ! {
    // SAFETY: neither runs anything of this process.
    unsafe {
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::Threading::{GetCurrentProcess, TerminateProcess};
            // (the same bits: Windows' codes have no sign)
            TerminateProcess(GetCurrentProcess(), code as u32);
            slean_os::abort()
        }
        #[cfg(not(windows))]
        libc::_exit(code)
    }
}

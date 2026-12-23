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
    let hooks = std::mem::take(&mut *EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()));
    for f in hooks.into_iter().rev() {
        f();
    }
    after_streams(code)
}

/// Whether the calling thread is the first of the process to say why it ends, and ends it: threads that fail at the same
/// time said it twice. A later one waits here for that end first, and then ends the process itself: the first may
/// wait for a lock that this one holds.
pub(crate) fn first_to_say() -> bool {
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
            std::process::abort()
        }
        #[cfg(not(windows))]
        libc::_exit(code)
    }
}

//! spec 017 DEC-13, spec 031 FR125: what a `lake` writes when it ends, by itself or by a signal: the
//! modules buffered in memory. A build leaves each module it builds in a file of its own, whatever
//! their number (spec 017 FR61).

#![forbid(unsafe_code)]

use slean_base::sync::Mutex;
use slean_pack::mem_store;
use std::sync::atomic::{AtomicBool, Ordering};

static FLUSHED: AtomicBool = AtomicBool::new(false);
static FLUSHING: Mutex<()> = Mutex::new(());
#[cfg(unix)]
static SIGNALS_INSTALLED: AtomicBool = AtomicBool::new(false);

/// Flushes any in-memory buffered build modules in [`mem_store::global()`] once on normal exit,
/// error or `IO.Process.exit` (`at_exit`) (spec 017 DEC-13). Safe to call multiple times:
/// subsequent calls are no-ops once flushed.
pub fn flush_on_exit() {
    if !FLUSHED.swap(true, Ordering::AcqRel) {
        flush_in_memory();
    }
}

/// Writes the modules buffered in [`mem_store::global()`]; while another thread does, waits for it.
fn flush_in_memory() {
    let _one = FLUSHING.lock().unwrap_or_else(|e| e.into_inner());
    if let Err(e) = mem_store::global().flush_all() {
        eprintln!("slean: warning: flushing in-memory package packs failed: {e}");
    }
}

/// spec 044 FR40: the build's process is about to be replaced by one that goes on with it: after
/// `abandon` (it starts nothing more, its modules' processes killed), the modules compiled in memory
/// are written, so that they are not built again.
#[cfg(unix)]
pub fn before_replacement(abandon: fn()) {
    abandon();
    flush_in_memory();
    abandon();
}

/// spec 031 FR125: at `SIGINT` or `SIGTERM`, ends the process as that signal ends stock Lake: after
/// `abandon` (the build starts nothing more, its modules' processes killed) and once the modules
/// compiled in memory are written, so that a cold build's progress is never lost (spec 017 DEC-13).
/// A second signal ends the process at once.
#[cfg(unix)]
pub fn end_at_signals(abandon: fn()) {
    use signal_hook::consts::{SIGINT, SIGTERM};
    if SIGNALS_INSTALLED.swap(true, Ordering::AcqRel) {
        return;
    }
    let ending = std::sync::Arc::new(AtomicBool::new(false));
    for sig in [SIGINT, SIGTERM] {
        // Not a Lean exception: without it a second signal waits for the first.
        let _ = signal_hook::flag::register_conditional_default(sig, ending.clone());
    }
    let mut signals = match signal_hook::iterator::Signals::new([SIGINT, SIGTERM]) {
        Ok(s) => s,
        Err(_) => return, // not a Lean exception
    };
    let _ = std::thread::Builder::new()
        .name("slean-lake-signals".into())
        .spawn(move || {
            if let Some(sig) = signals.forever().next() {
                ending.store(true, Ordering::Release);
                abandon();
                flush_in_memory();
                abandon();
                // Its parent sees the signal end it, as it ends stock Lake: a shell running
                // several builds stops there, where it goes on after an exit code.
                let _ = signal_hook::low_level::emulate_default_handler(sig);
                std::process::exit(128 + sig);
            }
        });
}

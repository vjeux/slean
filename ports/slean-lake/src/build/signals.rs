//! spec 031 FR125: how a `lake` ends at a signal.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicBool, Ordering};

static SIGNALS_INSTALLED: AtomicBool = AtomicBool::new(false);

/// spec 031 FR125: at `SIGINT` or `SIGTERM`, ends the process as that signal ends stock Lake, after
/// `abandon` (the build starts nothing more, its modules' processes killed). A second signal ends the
/// process at once.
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
                // Once more, for a process that was starting.
                abandon();
                // Its parent sees the signal end it, as it ends stock Lake: a shell running
                // several builds stops there, where it goes on after an exit code.
                let _ = signal_hook::low_level::emulate_default_handler(sig);
                std::process::exit(128 + sig);
            }
        });
}

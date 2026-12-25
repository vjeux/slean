//! spec 031 FR125: how a `lake` ends at a signal.

#![forbid(unsafe_code)]

/// spec 031 FR125: at `SIGINT` or `SIGTERM`, ends the process as that signal ends stock Lake, after
/// `abandon` (the build starts nothing more, its modules' processes killed). A second signal ends the
/// process at once.
#[cfg(unix)]
pub fn end_at_signals(abandon: fn()) {
    use signal_hook::consts::{SIGINT, SIGTERM};
    use std::sync::atomic::{AtomicBool, Ordering};
    static INSTALLED: AtomicBool = AtomicBool::new(false);
    if INSTALLED.swap(true, Ordering::AcqRel) {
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
    let _ = slean_base::thread::Builder::new()
        .name("slean-lake-signals".into())
        .spawn(move || {
            if let Some(sig) = signals.forever().next() {
                ending.store(true, Ordering::Release);
                abandon();
                // Its parent sees the signal end it, as it ends stock Lake: a shell running
                // several builds stops there, where it goes on after an exit code.
                let _ = signal_hook::low_level::emulate_default_handler(sig);
                slean_rt::ending::force_exit(slean_base::exit_code::of_signal(sig));
            }
        });
}

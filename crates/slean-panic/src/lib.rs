//! Rust panics in slean are never silent: the hook writes the message, the location and a
//! backtrace (captured at the panic, before any unwinding) to stderr, then aborts. Unwinding could
//! not cross Lean's C frames anyway (`failed to initiate panic, error 5`, the message lost), so
//! the hook makes every panic a deliberate, reported abort. Code that catches panics on purpose
//! (a compiler worker reporting a failed module) runs inside [`catching`], where the hook reports
//! and lets the panic unwind to its `catch_unwind`.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::io::Write;

thread_local! {
    static CATCHING: Cell<u32> = const { Cell::new(0) };
    /// Tests capture the report here instead of stderr.
    static SINK: std::cell::RefCell<Option<Vec<u8>>> = const { std::cell::RefCell::new(None) };
}

/// Installs the hook (slean's and slean's lake's `main`, first thing).
pub fn install_hook() {
    std::panic::set_hook(Box::new(|info| {
        let backtrace = std::backtrace::Backtrace::force_capture();
        let thread = std::thread::current();
        let report = format!(
            "slean: Rust panic in thread '{}': {info}\nbacktrace:\n{backtrace}\n",
            thread.name().unwrap_or("<unnamed>")
        );
        let captured = SINK.with(|s| {
            s.borrow_mut()
                .as_mut()
                .map(|v| v.extend_from_slice(report.as_bytes()))
                .is_some()
        });
        if !captured {
            let mut err = std::io::stderr().lock();
            let _ = err.write_all(report.as_bytes());
            let _ = err.flush();
        }
        if CATCHING.with(|c| c.get()) == 0 {
            std::process::abort();
        }
    }));
}

/// `std::panic::catch_unwind(f)`, for code that catches panics on purpose: inside, the hook
/// reports the panic and lets it unwind instead of aborting.
pub fn catching<R>(f: impl FnOnce() -> R) -> std::thread::Result<R> {
    CATCHING.with(|c| c.set(c.get() + 1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    CATCHING.with(|c| c.set(c.get() - 1));
    r
}

#[cfg(test)]
mod tests {
    /// spec 009 FR3: a deliberate catch unwinds instead of aborting.
    #[test]
    fn catching_lets_the_panic_unwind() {
        super::install_hook();
        let r = super::catching(|| panic!("expected in this test"));
        assert!(r.is_err());
        assert_eq!(super::catching(|| 1).unwrap(), 1);
    }
}

#[cfg(test)]
mod report_tests {
    /// spec 009 FR1: the report names the thread, the message and the location, with a backtrace.
    #[test]
    fn the_hook_reports_message_location_and_backtrace() {
        super::install_hook();
        super::SINK.with(|s| *s.borrow_mut() = Some(Vec::new()));
        let r = super::catching(|| panic!("boom from the test"));
        let report = super::SINK.with(|s| s.borrow_mut().take()).unwrap();
        let report = String::from_utf8(report).unwrap();
        assert!(r.is_err());
        assert!(
            report.starts_with("slean: Rust panic in thread"),
            "{report}"
        );
        assert!(report.contains("boom from the test"), "{report}");
        assert!(report.contains("src/lib.rs:"), "{report}");
        assert!(report.contains("backtrace:"), "{report}");
    }
}

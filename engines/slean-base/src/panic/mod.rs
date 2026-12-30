//! Rust panics in slean are never silent: the hook writes the message, the location and a
//! backtrace (captured at the panic, before any unwinding) to stderr, then aborts. Unwinding could
//! not cross Lean's C frames anyway (`failed to initiate panic, error 5`, the message lost), so
//! the hook makes every panic a deliberate, reported abort. Code that catches panics on purpose
//! (a compiler worker reporting a failed module) runs inside [`catching`], where the hook reports
//! and lets the panic unwind to its `catch_unwind`; in a build that cannot unwind, a release, it ends as
//! any other: in a process that runs sessions, with the session of its thread (spec 044 FR10).

#![forbid(unsafe_code)]

use crate::sync::OnceLock;
use std::cell::Cell;
use std::io::Write;

thread_local! {
    static CATCHING: Cell<u32> = const { Cell::new(0) };
    /// What takes an error that nothing else took, on the thread that runs Lean's shell ([`in_shell`]).
    static SHELL: Cell<Option<Takes>> = const { Cell::new(None) };
    /// Tests capture the report here instead of stderr.
    static SINK: std::cell::RefCell<Option<Vec<u8>>> = const { std::cell::RefCell::new(None) };
}

crate::noted! {
    pub(crate) fn note { catching: cell(CATCHING) }
}

/// spec 044 FR10: how a process that runs sessions ends only the session of a thread that fails.
#[derive(Clone, Copy)]
pub struct SessionEnd {
    /// Writes a report to the standard error of the session the thread runs (`false`: it runs none),
    /// given the source file a panic names, or none.
    pub report: fn(&[u8], &str) -> bool,
    /// Ends the session the thread runs as an abort ends a process, and never returns; returns when
    /// it runs none that can end alone.
    pub aborts: fn(),
}

static SESSION_END: OnceLock<SessionEnd> = OnceLock::new();

/// Sets [`SessionEnd`] (once; later calls do nothing).
pub fn set_session_end(end: SessionEnd) {
    let _ = SESSION_END.set(end);
}

/// Writes `report` to the session's standard error, or to the process's.
fn write_report(report: &[u8], file: &str) {
    if SESSION_END.get().is_some_and(|s| (s.report)(report, file)) {
        return;
    }
    write_stderr(report);
}

/// Writes `text` to the process's standard error, whose lock a thread that stops for good may not
/// keep ([`crate::sync::unseen`]).
pub fn write_stderr(text: &[u8]) {
    let _held = crate::sync::unseen();
    let mut err = std::io::stderr().lock();
    let _ = err.write_all(text);
    let _ = err.flush();
}

/// The calling thread's backtrace, as text. Std makes one at a time, behind a lock that a thread
/// which stops for good may not keep: the last kilobytes of a stack don't suffice for one.
pub fn backtrace() -> String {
    let _held = crate::sync::unseen();
    std::backtrace::Backtrace::force_capture().to_string()
}

/// `std::process::abort()`, for a check of slean's own that failed: in a process that runs sessions
/// it ends only the session of the calling thread (spec 044 FR10).
pub fn abort() -> ! {
    crate::crash::note("a check of slean's own failed", b"");
    end()
}

fn end() -> ! {
    if let Some(s) = SESSION_END.get() {
        (s.aborts)();
    }
    std::process::abort()
}

/// The run that the calling thread works for was ended by another thread of it, which stays where it is: this one does, too, without a word (spec 044 FR10). (Where
/// there's no such run, in a test, it's a panic.)
pub fn ends_with_its_run(why: &str) -> ! {
    if let Some(s) = SESSION_END.get() {
        (s.aborts)();
    }
    panic!("{why}")
}

/// [`abort`], after `message` and a line break on standard error.
#[cold]
pub fn abort_with(message: &str) -> ! {
    write_report(format!("{message}\n").as_bytes(), "");
    crate::crash::note("a check of slean's own failed", message.as_bytes());
    end()
}

/// How the run ends for an error that Lean's shell takes: `what` it is said, exit code 1.
pub type Takes = fn(&str) -> !;

/// spec 010 FR112: runs `f`, the work of Lean's shell. Stock Lean has it in a `catch`, which takes every error of its C++ code that
/// comes so far on this thread; `takes` stands for that `catch` ([`uncaught`]).
pub fn in_shell<R>(takes: Takes, f: impl FnOnce() -> R) -> R {
    let before = SHELL.replace(Some(takes));
    let r = f();
    SHELL.set(before);
    r
}

/// Whether the calling thread runs Lean's shell ([`in_shell`]). For a signal handler too.
pub fn runs_shell() -> bool {
    SHELL.try_with(|s| s.get().is_some()).unwrap_or(false)
}

/// spec 010 FR112: ends the run as an exception that nothing on its way catches ends stock Lean's. On the thread of Lean's shell its `catch`
/// takes it ([`in_shell`]). On any other the process is aborted: [`uncaught_says`], then `SIGABRT`.
#[cold]
pub fn uncaught(class: &str, what: &str) -> ! {
    if let Some(takes) = SHELL.get() {
        takes(what)
    }
    abort_with(&uncaught_says(class, what))
}

/// What the C++ runtime of Lean's releases (libc++abi) says of an exception that nothing catches: `what` it is, of the C++
/// `class`.
pub fn uncaught_says(class: &str, what: &str) -> String {
    format!("libc++abi: terminating due to uncaught exception of type {class}: {what}")
}

/// Installs the hook (slean's and slean's lake's `main`, first thing).
pub fn install_hook() {
    crate::crash::look();
    std::panic::set_hook(Box::new(|info| {
        crate::crash::note("Rust panic", info.to_string().as_bytes());
        let backtrace = backtrace();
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
            write_report(report.as_bytes(), info.location().map_or("", |l| l.file()));
        }
        if cfg!(panic = "abort") || CATCHING.with(|c| c.get()) == 0 {
            end();
        }
    }));
}

/// `std::panic::catch_unwind(f)`, for code that catches panics on purpose: inside, the hook
/// reports the panic and lets it unwind instead of aborting, where the build can unwind.
pub fn catching<R>(f: impl FnOnce() -> R) -> std::thread::Result<R> {
    CATCHING.with(|c| c.set(c.get() + 1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    CATCHING.with(|c| c.set(c.get() - 1));
    r
}

#[cfg(test)]
mod tests {
    /// spec 010 FR45: a deliberate catch unwinds instead of aborting.
    #[test]
    fn catching_lets_the_panic_unwind() {
        if !crate::goes_on_alone("panic::tests::catching_lets_the_panic_unwind") {
            return;
        }
        super::install_hook();
        let r = super::catching(|| panic!("expected in this test"));
        assert!(r.is_err());
        assert_eq!(super::catching(|| 1).unwrap(), 1);
    }
}

#[cfg(test)]
mod report_tests {
    /// Where this file's panics say that they were: as the system on which it was compiled writes it.
    pub(super) fn its_place() -> String {
        let file = file!().rfind("src").map_or("", |at| &file!()[at..]);
        assert_eq!(file.len(), "src/panic/mod.rs".len());
        format!("{file}:")
    }

    /// spec 010 FR43: the report names the thread, the message and the location, with a backtrace.
    #[test]
    fn the_hook_reports_message_location_and_backtrace() {
        let test = "panic::report_tests::the_hook_reports_message_location_and_backtrace";
        if !crate::goes_on_alone(test) {
            return;
        }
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
        assert!(report.contains(&its_place()), "{report}");
        assert!(report.contains("backtrace:"), "{report}");
    }
}

#[cfg(test)]
mod export_tests {
    /// An exported function as the generated glue makes one: `extern "C"`, called from C (here
    /// through a function pointer, as compiled Lean calls an export), its Rust body panicking.
    extern "C" fn an_export(x: u8) -> u8 {
        if x > 0 {
            panic!("the export's panic");
        }
        x
    }

    /// spec 003 FR9: a panic in an exported function never unwinds into C: the process aborts,
    /// having reported the panic's message, its location and a backtrace. The test's own process calls
    /// the export with the hook a binary installs.
    #[test]
    fn a_panic_in_an_export_aborts_with_its_message() {
        let test = "panic::export_tests::a_panic_in_an_export_aborts_with_its_message";
        let Some(out) = crate::alone(test) else {
            super::install_hook();
            let f: extern "C" fn(u8) -> u8 = an_export;
            std::hint::black_box(f)(std::hint::black_box(1));
            unreachable!("the export returned");
        };
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "the child returned: {err}");
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(out.status.signal(), Some(6), "aborted (SIGABRT): {err}");
        }
        assert!(err.contains("slean: Rust panic in thread"), "{err}");
        assert!(err.contains("the export's panic"), "{err}");
        assert!(err.contains(&super::report_tests::its_place()), "{err}");
        assert!(err.contains("backtrace:"), "{err}");
        assert!(!err.contains("unreachable"), "{err}");
    }
}

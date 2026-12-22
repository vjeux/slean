//! What a process has one of, for a run that shares its process with others (spec 044 FR48).
//! Each test is a child process, whose sessions are its own.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::frame::Owned;
use slean_rt_core::io;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Ended, Session};
use slean_rt_core::stop::run_apart;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// Runs `test` of this binary, whose body is `body`, as a child.
fn in_a_child(test: &str, body: impl FnOnce()) {
    if std::env::var_os("SLEAN_OWN_CASE").is_some() {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        session::enable();
        session::freeze();
        slean_rt_core::task::lean_init_task_manager_using(1);
        body();
        println!("all well");
        slean_rt_core::io::process_exit(0);
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env("SLEAN_OWN_CASE", "1")
        .output()
        .unwrap();
    let (said, erred) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        said.contains("all well") && out.status.success() && !erred.contains("after it left"),
        "{said}{erred}\n{}",
        out.status
    );
}

/// A session of a run that shares the process.
fn sharing(may_leave: bool) -> Arc<Session> {
    let s = Session::new();
    s.shares_process(may_leave);
    s
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("slean-own-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// `IO.FS.createDir path`: whether it did.
fn create_dir(path: &Path) -> bool {
    let path = Owned::string(path.as_os_str().as_encoded_bytes()).into_raw();
    // SAFETY: a string this owns, lent and released; the result is owned.
    unsafe {
        let r = io::lean_io_create_dir(path);
        lean_dec(path);
        let ok = lean_io_result_is_ok(r);
        lean_dec(r);
        ok
    }
}

/// Waits until `done`, for 20 seconds at most: whether it was.
fn wait(done: impl Fn() -> bool) -> bool {
    let until = Instant::now() + Duration::from_secs(20);
    while !done() && Instant::now() < until {
        std::thread::sleep(Duration::from_millis(5));
    }
    done()
}

/// spec 044 FR48: a run that needs what belongs to a process leaves the one it shares while it has
/// changed nothing: its host hears of it at once, even when its code goes on for ever, and nothing it
/// does afterwards changes anything, nor is it seen: what the runtime itself writes to its standard
/// error (an exception nobody caught) goes nowhere either, as the session keeps what it has until its
/// code has returned. One that changed something stays, one that is about to write its result, one
/// that made a temporary file, one whose host can't run it elsewhere, and one that has its process
/// to itself.
#[test]
fn a_run_leaves_while_it_has_changed_nothing() {
    in_a_child("a_run_leaves_while_it_has_changed_nothing", || {
        let dir = scratch("leaves");
        let s = sharing(true);
        let captured = std::fs::File::create(scratch("error")).unwrap();
        s.capture(2, captured.into()).unwrap();
        let gone = Arc::downgrade(&s);
        let late = dir.clone();
        static MADE: AtomicBool = AtomicBool::new(true);
        static WRITES: AtomicBool = AtomicBool::new(true);
        static ENDS: AtomicBool = AtomicBool::new(false);
        let r = run_apart(&s, move || {
            assert!(session::leave("a test") && session::leave("a test"));
            MADE.store(create_dir(&late), Ordering::Relaxed);
            WRITES.store(session::writes_result(), Ordering::Relaxed);
            while !ENDS.load(Ordering::Relaxed) {
                std::thread::sleep(Duration::from_millis(1));
            }
            // (to the process's standard error, had the session let go of its own)
            // SAFETY: an owned result that holds an error, lent and released.
            unsafe {
                let r = Owned::io_user_error("said after it left").into_raw();
                io::lean_io_result_show_error(r);
                lean_dec(r);
            }
        });
        assert_eq!(r.unwrap(), Err(Ended::Left));
        ENDS.store(true, Ordering::Relaxed);
        drop(s);
        assert!(
            wait(|| gone.upgrade().is_none()),
            "the session is let go of"
        );
        assert!(!MADE.load(Ordering::Relaxed) && !WRITES.load(Ordering::Relaxed));
        assert!(!dir.exists());

        type Before = fn(&Path);
        let stays: [(&str, bool, Before); 5] = [
            ("changed", true, |dir| assert!(create_dir(dir))),
            ("result", true, |_| assert!(session::writes_result())),
            ("temporary", true, |_| {
                // SAFETY: the result, a new directory's path, is owned.
                unsafe {
                    let r = io::lean_io_create_tempdir();
                    assert!(lean_io_result_is_ok(r));
                    let path = Owned::from_raw(r);
                    drop(path);
                }
            }),
            ("host", false, |_| ()),
            ("alone", false, |_| ()),
        ];
        for (name, may_leave, before) in stays {
            let dir = scratch(name);
            let s = if name == "alone" {
                Session::new()
            } else {
                sharing(may_leave)
            };
            let at = dir.clone();
            let r = run_apart(&s, move || {
                before(&at);
                (session::leave("a test"), session::shares_process())
            });
            assert_eq!(r.unwrap(), Ok((false, name != "alone")), "{name}");
            let _ = std::fs::remove_dir_all(&dir);
        }
    });
}

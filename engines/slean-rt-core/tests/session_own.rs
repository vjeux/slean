//! What a process has one of, for a run that shares its process with others (spec 044 FR43, FR48).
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

/// A closure that runs `f` once (its argument the unit value), for a task.
fn closure(f: fn()) -> *mut lean_object {
    unsafe extern "C-unwind" fn run(f: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
        // SAFETY: the address of a `fn()`, boxed below.
        let f: fn() = unsafe { std::mem::transmute(lean_unbox(f)) };
        f();
        lean_box(0)
    }
    // SAFETY: a closure of arity 2 with its first argument, a scalar.
    unsafe {
        let c = lean_alloc_closure(run as *mut std::ffi::c_void, 2, 1);
        lean_closure_set(c, 0, lean_box(f as usize));
        c
    }
}

/// Runs `f` as a task of the bound session, on the one worker there is, and waits for it.
fn on_the_worker(f: fn()) {
    // SAFETY: an owned closure; the task's value is read once it is there, and the task released.
    unsafe {
        let t = slean_rt_core::task::lean_task_spawn_core(closure(f), 0, false);
        slean_rt_core::task::lean_task_get(t);
        lean_dec(t);
    }
}

/// spec 044 FR43: code of the process's own that loads a native library waits until the runs that share
/// the process are over, whose tasks go on meanwhile: it waits on the only worker, whose place another
/// waiting task was given already. None starts there from then on.
#[test]
fn a_library_of_the_process_waits_for_the_runs_that_share_it() {
    in_a_child(
        "a_library_of_the_process_waits_for_the_runs_that_share_it",
        || {
            static WAITS: AtomicBool = AtomicBool::new(false);
            static RAN: AtomicBool = AtomicBool::new(false);
            static LOADED: AtomicBool = AtomicBool::new(false);
            let place = session::share_process().expect("nothing is loaded yet");
            let loads = || {
                WAITS.store(true, Ordering::SeqCst);
                session::alone(|| {
                    assert!(RAN.load(Ordering::SeqCst));
                    LOADED.store(true, Ordering::SeqCst);
                });
            };
            let waits = || {
                slean_rt_core::task::blocking(|| {
                    assert!(wait(|| LOADED.load(Ordering::SeqCst)));
                });
            };
            // SAFETY: owned closures; the tasks are kept until they ended.
            let [waiter, loader] = unsafe {
                [waits, loads]
                    .map(|f: fn()| slean_rt_core::task::lean_task_spawn_core(closure(f), 0, false))
            };
            assert!(wait(|| WAITS.load(Ordering::SeqCst)));
            assert!(wait(|| session::share_process().is_none()));
            let run = run_apart(&sharing(false), || {
                on_the_worker(|| {
                    std::thread::sleep(Duration::from_millis(50));
                    RAN.store(true, Ordering::SeqCst);
                })
            });
            run.unwrap().unwrap();
            assert!(
                !LOADED.load(Ordering::SeqCst),
                "the run has its place still"
            );
            drop(place);
            // SAFETY: the owned tasks' values are read once they are there, and the tasks released.
            unsafe {
                for task in [loader, waiter] {
                    slean_rt_core::task::lean_task_get(task);
                    lean_dec(task);
                }
            }
            assert!(LOADED.load(Ordering::SeqCst) && session::share_process().is_none());
        },
    );
}

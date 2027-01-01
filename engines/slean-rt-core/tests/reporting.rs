//! What the commands of a `lean` have to say is said before one below them ends the process, or the session (spec 010 FR101).
#![cfg(feature = "abi")]

// (the Init functions that the runtime calls)
use slean_init as _;

use slean_rt_core::lean::*;
use slean_rt_core::reporting::Reporting;
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_task_spawn_core, resolve_promise,
};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// A priority above the highest: the task has a thread of its own.
const DEDICATED: u32 = 9;

/// The runtime with three workers.
fn start() {
    // SAFETY: once per process: the runtime's handle class and default streams.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(3);
}

/// A command's promise of what it has to say, as an address that another thread may have.
fn promise() -> usize {
    // SAFETY: a fresh promise, which nothing frees: any thread may resolve it.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        p as usize
    }
}

fn keep(promise: usize) {
    // SAFETY: a live promise, a scalar for its value.
    unsafe { resolve_promise(lean_box(0), promise as *mut lean_object) };
}

/// A task that calls `f` with `n` and is kept, with a thread of its own (`DEDICATED`) or a worker's.
fn by_a_task(f: fn(usize), n: usize, prio: u32) {
    unsafe extern "C-unwind" fn run(
        f: *mut lean_object,
        n: *mut lean_object,
        _: *mut lean_object,
    ) -> *mut lean_object {
        // SAFETY: the address of a `fn(usize)`, put there below.
        unsafe { std::mem::transmute::<usize, fn(usize)>(lean_unbox(f))(lean_unbox(n)) };
        lean_box(0)
    }
    // SAFETY: a closure of arity 3 with its first two arguments, scalars; the task takes it, and is kept.
    unsafe {
        let c = lean_alloc_closure(run as *mut std::ffi::c_void, 3, 2);
        lean_closure_set(c, 0, lean_box(f as usize));
        lean_closure_set(c, 1, lean_box(n));
        lean_task_spawn_core(c, prio, false);
    }
}

/// The task of `promise`, as long as that one lives.
fn task(promise: usize) -> *mut lean_object {
    // SAFETY: a live promise.
    unsafe { (*lean_to_promise(promise as *mut lean_object)).m_result as *mut lean_object }
}

/// The time in milliseconds, the same for two processes.
fn clock() -> u64 {
    let since = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    // fits: for some hundred million years
    since.as_millis() as u64
}

fn sleep(ms: u64) {
    std::thread::sleep(Duration::from_millis(ms));
}

/// Prints `s` on the standard output, as `IO.print` does.
fn print(s: &std::ffi::CStr) {
    // SAFETY: an owned stream's `putStr` applied to a fresh string and the world.
    unsafe {
        let out = slean_rt_core::io::lean_get_stdout();
        let put = lean_ctor_get(out, 4);
        lean_inc(put);
        lean_dec(out);
        let s = slean_rt_core::string::lean_mk_string(s.as_ptr());
        lean_dec(slean_rt_core::apply::lean_apply_2(put, s, lean_box(0)));
    }
}

/// Reports for two commands. The first is done as this thread waits for it, and this thread takes `takes` ms to say what it says; in the
/// next instant the second one, which is never done, ends the process or the session by `end`. Before them stand a command whose linter,
/// `lints`, is at work by then, and one whose linter never comes to its end, on which nobody works.
fn two_commands(takes: u64, lints: fn(usize), end: impl FnOnce() + Send + 'static) {
    let [linted, never, first, second] = [(); 4].map(|()| promise());
    let reporting = Reporting::begins();
    let session = slean_rt_core::session::current();
    std::thread::spawn(move || {
        let _bound = session.map(slean_rt_core::session::bind);
        sleep(20);
        keep(first);
        by_a_task(lints, linted, 0);
        end()
    });
    // SAFETY: tasks of live promises.
    let waits = |promise| unsafe { reporting.has_more(task(promise)) };
    // SAFETY: as above.
    let still_waits = |promise| unsafe { reporting.has_this_yet(task(promise)) };
    assert!(waits(first));
    // (what a report takes on a busy machine)
    sleep(takes);
    print(c"said");
    assert!(!waits(second));
    if still_waits(linted) {
        print(c", linted");
    }
    if still_waits(never) {
        print(c", and what nobody says");
    }
    reporting.the_end_comes();
}

/// A linter that has 50 ms to go.
fn lints_a_while(promise: usize) {
    sleep(50);
    keep(promise);
}

/// The case that this process is to run, when it is a child.
fn case() -> Option<String> {
    std::env::var("SLEAN_REPORTING_CASE").ok()
}

/// spec 010 FR101: by its exit, a task's, two tasks' at once, or an internal panic, a process ends once the thread that reports says that all
/// is said: what's done, and what a linter of a command further up still has to say. It waits for nothing that nobody works on, and a report
/// that never comes to its end holds it up for a second.
#[test]
fn what_is_done_is_said_before_the_end() {
    let test = "what_is_done_is_said_before_the_end";
    let Some(how) = case() else {
        for (how, code, said) in [
            ("exit", 3, true),
            ("task", 3, true),
            ("two tasks", 3, true),
            ("a task with a thread of its own", 3, true),
            ("panic", 1, true),
            ("busy", 3, false),
        ] {
            for round in 0..if said { 10 } else { 1 } {
                let out = std::process::Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", test, "--nocapture"])
                    .env("SLEAN_REPORTING_CASE", how)
                    .env_remove("LEAN_ABORT_ON_PANIC")
                    .output()
                    .unwrap();
                let now = clock();
                let text = String::from_utf8_lossy(&out.stdout);
                assert_eq!(out.status.code(), Some(code), "{how} {round}: {out:?}");
                assert_eq!(
                    text.contains("said, linted"),
                    said,
                    "{how} {round}: {out:?}"
                );
                assert!(!text.contains("nobody"), "{how} {round}: {out:?}");
                // (from where the end came: before that, a busy machine takes what it takes to start a process)
                let at_most = if said { 900 } else { 20_000 };
                let said = String::from_utf8_lossy(&out.stderr);
                let came = said.split_once("the end comes at ").expect("it came").1;
                let came: u64 = came.lines().next().unwrap().parse().unwrap();
                let took = now.saturating_sub(came);
                assert!(took < at_most, "{how} {round}: {took} ms");
            }
        }
        return;
    };
    start();
    let exits: fn(usize) = |code| {
        // fits: it's 3
        let _ = slean_rt_core::io::lean_io_exit(code as u8);
    };
    let takes = if how == "busy" { 60_000 } else { 20 };
    two_commands(takes, lints_a_while, move || {
        eprintln!("the end comes at {}", clock());
        match &how[..] {
            "panic" => slean_rt_core::object::internal_panic(b"boom"),
            "task" => by_a_task(exits, 3, 0),
            "two tasks" => [exits, exits]
                .into_iter()
                .for_each(|exits| by_a_task(exits, 3, 0)),
            "a task with a thread of its own" => by_a_task(exits, 3, DEDICATED),
            _ => exits(3),
        }
    });
    unreachable!("the last command ends the process");
}

/// spec 010 FR101: so it is with the exit of a session. It waits for its own reports: the process's, which says nothing here for
/// as long as the test runs, holds up none. What's said behind the end is lost, and the thread that reports goes on then, also while a linter
/// is still at work, which nobody can stop.
#[cfg(unix)]
#[test]
fn what_is_done_is_said_before_its_session_ends() {
    use std::io::{Read as _, Seek as _};
    start();
    let _of_the_process = Reporting::begins();
    static STOPS: AtomicBool = AtomicBool::new(false);
    let never_ends = |promise| {
        let begun = Instant::now();
        while !STOPS.load(Ordering::Acquire) && begun.elapsed() < Duration::from_secs(20) {
            sleep(1);
        }
        keep(promise);
    };
    for round in 0..52 {
        let is_linted = round < 50;
        let s = Session::new();
        let path = std::env::temp_dir().join(format!("slean-said-{}-{round}", std::process::id()));
        let new = std::fs::File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path);
        let mut out = new.unwrap();
        std::fs::remove_file(&path).unwrap();
        s.capture(1, out.try_clone().unwrap()).unwrap();
        let end = || assert!(slean_rt_core::session::end_by_exit(3));
        let begun = Instant::now();
        s.run(|| {
            two_commands(20, if is_linted { lints_a_while } else { never_ends }, end);
            print(c"behind the end");
        })
        .unwrap();
        // (the end waits a second for a linter that goes on)
        let at_most = Duration::from_millis(if is_linted { 900 } else { 10_000 });
        assert!(begun.elapsed() < at_most, "{round}: {:?}", begun.elapsed());
        STOPS.store(true, Ordering::Release);
        let mut text = String::new();
        out.rewind().unwrap();
        out.read_to_string(&mut text).unwrap();
        assert_eq!(
            text,
            if is_linted { "said, linted" } else { "said" },
            "{round}"
        );
        s.end();
        while s.runs_on() {
            sleep(1);
        }
        STOPS.store(false, Ordering::Release);
    }
}

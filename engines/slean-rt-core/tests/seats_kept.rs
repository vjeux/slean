//! spec 010 FR83, FR85: a seat that was kept for a module is another one's as soon as it isn't kept any more, whoever looks
//! after the queue. Its own process: the task manager is global, made here with two workers.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use slean_rt_core::task::{
    keep_or_init_task_manager, lean_init_task_manager_using, lean_io_promise_new,
    lean_io_promise_resolve, lean_task_spawn_core,
};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

fn spawn(f: Body) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

fn get(t: *mut lean_object) -> usize {
    // SAFETY: a task spawned above, its value a scalar.
    lean_unbox(unsafe { lean_task_get_own(t) })
}

/// What the tasks and the modules tell each other.
#[derive(Default)]
struct Flags {
    long_runs: AtomicBool,
    short_runs: AtomicBool,
    short_may_end: AtomicBool,
    short_is_over: AtomicBool,
    next_ran: AtomicBool,
}
static FLAGS: Flags = Flags {
    long_runs: AtomicBool::new(false),
    short_runs: AtomicBool::new(false),
    short_may_end: AtomicBool::new(false),
    short_is_over: AtomicBool::new(false),
    next_ran: AtomicBool::new(false),
};
/// A promise that nobody keeps before the test is over.
static PROMISE: AtomicUsize = AtomicUsize::new(0);

fn until(flag: &AtomicBool) {
    let start = Instant::now();
    while !flag.load(Ordering::SeqCst) {
        assert!(start.elapsed() < Duration::from_secs(30), "nobody says so");
        std::hint::spin_loop();
    }
}

/// It computes until the next task of its module has run.
extern "C" fn long(_unit: *mut lean_object) -> *mut lean_object {
    FLAGS.long_runs.store(true, Ordering::SeqCst);
    until(&FLAGS.next_ran);
    lean_box(1)
}
extern "C" fn next(_unit: *mut lean_object) -> *mut lean_object {
    FLAGS.next_ran.store(true, Ordering::SeqCst);
    lean_box(1)
}
extern "C" fn short(_unit: *mut lean_object) -> *mut lean_object {
    FLAGS.short_runs.store(true, Ordering::SeqCst);
    until(&FLAGS.short_may_end);
    FLAGS.short_is_over.store(true, Ordering::SeqCst);
    lean_box(1)
}
/// As [`short`], but it goes on to wait for the promise.
extern "C" fn short_that_waits(unit: *mut lean_object) -> *mut lean_object {
    let one = short(unit);
    // SAFETY: the promise's task, which the test keeps alive.
    unsafe {
        lean_task_get(lean_io_promise_result_opt(
            PROMISE.load(Ordering::SeqCst) as *mut lean_object
        ))
    };
    one
}
extern "C" fn nothing(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(1)
}

/// `f` as a module's run, whose `lean` has 64 workers in stock Lean.
fn module<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> std::thread::JoinHandle<T> {
    std::thread::spawn(move || {
        let run = move || {
            keep_or_init_task_manager(64, true);
            f()
        };
        run_apart(&Session::new(), run).unwrap().unwrap()
    })
}

/// The process's one task manager, with two workers, for one test at a time.
fn two_workers() -> std::sync::MutexGuard<'static, ()> {
    static ONE: Mutex<()> = Mutex::new(());
    static MADE: std::sync::Once = std::sync::Once::new();
    let one = ONE.lock().unwrap_or_else(|e| e.into_inner());
    MADE.call_once(|| {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        slean_rt_core::session::enable();
        slean_rt_core::session::freeze();
        lean_init_task_manager_using(2);
    });
    let f = &FLAGS;
    for flag in [
        &f.long_runs,
        &f.short_runs,
        &f.short_may_end,
        &f.short_is_over,
        &f.next_ran,
    ] {
        flag.store(false, Ordering::SeqCst);
    }
    one
}

/// spec 010 FR83: a module computes, and its next task is queued while another module's short one has the other seat. That one ends: its seat
/// is kept for a tenth of a second, and then it's the first module's. How long that takes after the short task's end.
#[test]
fn a_seat_is_given_away_when_its_time_is_over() {
    let _one = two_workers();
    let other = module(|| {
        until(&FLAGS.long_runs);
        let t = spawn(short);
        until(&FLAGS.next_ran);
        get(t)
    });
    let took = module(|| {
        let t = spawn(long);
        until(&FLAGS.short_runs);
        let n = spawn(next);
        // (a third worker looks after the queue by then)
        std::thread::sleep(Duration::from_millis(50));
        FLAGS.short_may_end.store(true, Ordering::SeqCst);
        let start = Instant::now();
        assert_eq!((get(n), get(t)), (1, 1));
        start.elapsed()
    });
    let took = took.join().unwrap();
    other.join().unwrap();
    assert!(took < Duration::from_millis(500), "{took:?}");
}

/// spec 010 FR83: the same where the queue was empty as the short task came to wait for another one, and a worker still waits for its clock,
/// which was right for what was queued before. (It slept on, a second and up to a minute, with a seat free.)
#[test]
fn a_task_queued_while_a_seat_is_kept_runs_when_its_time_is_over() {
    let _one = two_workers();
    // SAFETY: a promise that this test keeps.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        PROMISE.store(p as usize, Ordering::SeqCst);
    }
    let other = module(|| {
        until(&FLAGS.long_runs);
        let t = spawn(short_that_waits);
        get(t)
    });
    let took = module(|| {
        let t = spawn(long);
        until(&FLAGS.short_runs);
        // a third module's task, for which there's no seat: a third worker looks after it, and the module ends
        module(|| {
            spawn(nothing);
            std::thread::sleep(Duration::from_millis(50));
        })
        .join()
        .unwrap();
        FLAGS.short_may_end.store(true, Ordering::SeqCst);
        until(&FLAGS.short_is_over);
        std::thread::sleep(Duration::from_millis(10));
        let start = Instant::now();
        let n = spawn(next);
        assert_eq!((get(n), get(t)), (1, 1));
        start.elapsed()
    });
    let took = took.join().unwrap();
    // SAFETY: the promise, still this test's.
    unsafe {
        lean_io_promise_resolve(
            lean_box(1),
            PROMISE.load(Ordering::SeqCst) as *mut lean_object,
        )
    };
    other.join().unwrap();
    assert!(took < Duration::from_millis(500), "{took:?}");
}

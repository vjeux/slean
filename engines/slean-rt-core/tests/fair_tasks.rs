//! spec 010 FR83: what one module queues doesn't keep the next tasks of another one waiting. Its own process: the task
//! manager is global, made here with two workers.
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
    keep_or_init_task_manager, lean_init_task_manager_using, lean_task_map_core,
    lean_task_spawn_core,
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Barrier, Condvar, Mutex};
use std::time::{Duration, Instant};

/// The modules that queue many tasks at once, and how many each.
const MANY: usize = 5;
const EACH: usize = 300;
/// How many tasks the chain has.
const LINKS: usize = 50;

/// How many of the many have run.
static RAN: AtomicUsize = AtomicUsize::new(0);
/// All of them are queued.
static QUEUED: Barrier = Barrier::new(MANY + 1);

extern "C" fn short(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(2));
    RAN.fetch_add(1, Ordering::SeqCst);
    lean_box(1)
}

extern "C" fn next(n: *mut lean_object) -> *mut lean_object {
    lean_box(lean_unbox(n) + 1)
}

/// A closure over `f`, of arity 1.
fn closure(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure without arguments.
    unsafe { lean_alloc_closure(f as *mut c_void, 1, 0) }
}

/// `f` as a module's run, whose `lean` has 64 workers in stock Lean.
fn module(f: impl FnOnce() + Send + 'static) -> std::thread::JoinHandle<()> {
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
    one
}

/// spec 010 FR83: a chain of tasks, each queued when the last one ends, goes on beside five modules that have queued 300
/// tasks each before it began: each round of the queue has one of its tasks and one of each of theirs. (In order, each of
/// its tasks waited behind all of theirs, and the chain ended after the last of the 1,500.)
#[test]
fn a_chain_of_tasks_does_not_wait_behind_what_the_others_queued() {
    let _one = two_workers();
    let many = [(); MANY].map(|()| {
        module(|| {
            // SAFETY: fresh closures, moved into the tasks; a task's value, a scalar, taken with the task.
            let tasks =
                [(); EACH].map(|()| unsafe { lean_task_spawn_core(closure(short), 0, false) });
            QUEUED.wait();
            for t in tasks {
                assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 1);
            }
        })
    });
    let chain = module(|| {
        QUEUED.wait();
        let before = RAN.load(Ordering::SeqCst);
        // SAFETY: as above; each task is moved into the next one.
        let end = unsafe {
            let first = lean_task_spawn_core(closure(next), 0, false);
            let last = (1..LINKS).fold(first, |t, _| {
                lean_task_map_core(closure(next), t, 0, false, false)
            });
            lean_unbox(lean_task_get_own(last))
        };
        assert_eq!(end, LINKS);
        let ran = RAN.load(Ordering::SeqCst) - before;
        // (a round for each link; twice that, as the machine may be busy)
        assert!(ran < 2 * LINKS * MANY, "{ran} of {}", MANY * EACH);
    });
    chain.join().unwrap();
    for m in many {
        m.join().unwrap();
    }
}

/// How long a long task takes, unless the small ones are [`THROUGH`] before.
const LONG: Duration = Duration::from_millis(400);
static THROUGH: (Mutex<bool>, Condvar) = (Mutex::new(false), Condvar::new());

extern "C" fn long(_unit: *mut lean_object) -> *mut lean_object {
    let (through, told) = &THROUGH;
    let through = through.lock().unwrap();
    let _ = told.wait_timeout_while(through, LONG, |t| !*t).unwrap();
    lean_box(1)
}

/// spec 010 FR83: a module that queues a small task each few milliseconds finds a seat for each beside one that has a hundred
/// long ones: that one leaves it a seat between two. (It took both, and each small task waited for one of the long ones to end.)
#[test]
fn a_seat_is_kept_between_two_small_tasks() {
    let _one = two_workers();
    let queued = std::sync::Arc::new(Barrier::new(2));
    let both = queued.clone();
    let few = module(move || {
        // SAFETY (each): a fresh closure, moved into the task; its value, a scalar, taken with the task.
        let one = || unsafe {
            let t = lean_task_spawn_core(closure(next), 0, false);
            lean_unbox(lean_task_get_own(t))
        };
        one();
        both.wait();
        let waits_long = |_: &usize| {
            std::thread::sleep(Duration::from_millis(5));
            let from = Instant::now();
            assert_eq!(one(), 1);
            from.elapsed() >= LONG / 2
        };
        // (with both seats taken it's every second one or more; with one left, now and then one that the machine stopped)
        let long = (0..100).filter(waits_long).count();
        *THROUGH.0.lock().unwrap() = true;
        THROUGH.1.notify_all();
        assert!(long < 20, "{long} of 100 waited for a long one");
    });
    let many = module(move || {
        queued.wait();
        // SAFETY: as above.
        let tasks = [(); 100].map(|()| unsafe { lean_task_spawn_core(closure(long), 0, false) });
        for t in tasks {
            // SAFETY: as above.
            assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 1);
        }
    });
    few.join().unwrap();
    many.join().unwrap();
}

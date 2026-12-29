//! spec 014 FR107: how many of the task manager's workers have no task that computes. Its own process: the task manager is global, made here with 3 workers.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_io_promise_resolve,
    lean_task_spawn_core, workers_left,
};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

/// The tasks that compute may end.
static ENDS: AtomicBool = AtomicBool::new(false);
/// A promise that the test keeps later on.
static PROMISE: AtomicUsize = AtomicUsize::new(0);

extern "C" fn computes(_unit: *mut lean_object) -> *mut lean_object {
    while !ENDS.load(Ordering::SeqCst) {
        std::thread::yield_now();
    }
    lean_box(1)
}

/// It waits for the promise, and computes after that.
extern "C" fn waits(unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: the promise's task, which the test keeps alive.
    unsafe {
        lean_task_get(lean_io_promise_result_opt(
            PROMISE.load(Ordering::SeqCst) as *mut lean_object
        ))
    };
    computes(unit)
}

fn spawn(f: Body) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

#[track_caller]
fn left_comes_to(n: usize) {
    let from = Instant::now();
    while workers_left() != Some(n) {
        assert!(
            from.elapsed() < Duration::from_secs(20),
            "{:?} and not {n}",
            workers_left()
        );
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// A task that computes has a worker, one that waits for another task leaves it until it goes on, one in the queue has none, and never are there fewer than none.
#[test]
fn a_worker_is_left_where_no_task_computes() {
    assert_eq!(workers_left(), None, "there's no task manager yet");
    lean_init_task_manager_using(3);
    assert_eq!(workers_left(), Some(3));
    // SAFETY: a new promise, kept for as long as the process.
    let promise = unsafe { lean_io_promise_new() };
    PROMISE.store(promise as usize, Ordering::SeqCst);
    let mut tasks = vec![spawn(computes)];
    left_comes_to(2);
    tasks.push(spawn(waits));
    tasks.push(spawn(computes));
    left_comes_to(1);
    // (what there's no worker for stays in the queue)
    tasks.extend([spawn(computes), spawn(computes)]);
    left_comes_to(0);
    std::thread::sleep(Duration::from_millis(50));
    // SAFETY: an owned value for the promise, which stays.
    unsafe { lean_io_promise_resolve(lean_box(0), promise) };
    std::thread::sleep(Duration::from_millis(50));
    assert_eq!(
        workers_left(),
        Some(0),
        "one more than there are workers computes"
    );
    ENDS.store(true, Ordering::SeqCst);
    for t in tasks {
        // SAFETY: a task spawned above, its value a scalar.
        assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 1);
    }
    left_comes_to(3);
}

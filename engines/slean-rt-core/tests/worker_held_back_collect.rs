//! spec 010 FR16: a task manager worker held back by the worker limit, with tasks waiting in
//! the queue, gives back what its heap no longer uses. Its own process: the task manager is
//! global, started here with one worker.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_spawn_core, on_worker_idle};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The workers' collects (the idle hooks run with each).
static COLLECTS: AtomicUsize = AtomicUsize::new(0);
static LENT_STARTED: AtomicBool = AtomicBool::new(false);
static WAITER_RESUMED: AtomicBool = AtomicBool::new(false);

fn count_collect() {
    COLLECTS.fetch_add(1, Ordering::SeqCst);
}

fn spawn(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

/// What the lent worker runs. It takes over a second, so that the worker's own collect a second
/// ago or more does not hold its next one back.
extern "C" fn lent(_unit: *mut lean_object) -> *mut lean_object {
    LENT_STARTED.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(1200));
    lean_box(0)
}

/// The one worker the limit allows: it waits for `lent` (which lends it a second worker), then
/// runs on for five seconds, so the second worker stays past the limit that long.
extern "C" fn waiter(_unit: *mut lean_object) -> *mut lean_object {
    let t = spawn(lent);
    // SAFETY: a task spawned above, its value a scalar.
    unsafe { lean_task_get_own(t) };
    WAITER_RESUMED.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(5));
    lean_box(0)
}

/// Queued while both workers run. The lent worker may take this one before the waiter gives its
/// place back, which is why it is not quick and why another waits behind it.
extern "C" fn queued_first(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(300));
    lean_box(0)
}

extern "C" fn queued_second(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

fn until(what: &AtomicBool) {
    let start = Instant::now();
    while !what.load(Ordering::SeqCst) {
        assert!(start.elapsed() < Duration::from_secs(10), "it never came");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// spec 010 FR16, FR18: with one worker allowed, the worker lent for a `Task.get` collects its
/// heap once the limit holds it back behind queued tasks, the other worker still running. It
/// used to wait for the queue to empty, which in a build is the end of the build: every worker
/// past the limit kept what its heap had ever used, and a cold Mathlib with sixteen files at
/// once held 28.5 GB at its peak instead of about 20.
#[test]
fn a_worker_held_back_by_the_limit_collects_its_heap() {
    lean_init_task_manager_using(1);
    on_worker_idle(count_collect);
    let a = spawn(waiter);
    until(&LENT_STARTED);
    let d1 = spawn(queued_first);
    let d2 = spawn(queued_second);
    until(&WAITER_RESUMED);
    // The waiter runs for five seconds from here. The lent worker is past the limit, with a
    // task in the queue it may not run, and must collect well inside that time.
    let start = Instant::now();
    while COLLECTS.load(Ordering::SeqCst) == 0 && start.elapsed() < Duration::from_secs(3) {
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(
        COLLECTS.load(Ordering::SeqCst) > 0,
        "no collect in three seconds of a worker held back by the limit"
    );
    // SAFETY: tasks spawned above, their values scalars.
    unsafe {
        lean_task_get_own(a);
        lean_task_get_own(d1);
        lean_task_get_own(d2);
    }
}

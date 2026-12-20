//! spec 010 FR37: `collect_all` leaves the idle workers' order as it was. Its own process: the task
//! manager is global, started here with four workers.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{collect_all, lean_init_task_manager_using, lean_task_spawn_core};
use std::sync::{Barrier, Mutex};

static BARRIER: Barrier = Barrier::new(4);
static THREADS: Mutex<Vec<String>> = Mutex::new(Vec::new());

fn me() -> String {
    format!("{:?}", std::thread::current().id())
}

/// A task's function that waits until four tasks run at once (so that four workers start).
extern "C" fn together(_unit: *mut lean_object) -> *mut lean_object {
    BARRIER.wait();
    lean_box(0)
}

/// A task's function that leaves its worker's heap large (256 MiB of blocks allocated, one in 64
/// kept), as a request's heaviest work does: that heap takes the longest to sweep.
extern "C" fn heavy(_unit: *mut lean_object) -> *mut lean_object {
    let mut kept = Vec::new();
    for i in 0..(256 << 20) / 64 {
        // SAFETY: a fresh block of 64 bytes; freed at once, but one in 64 (leaked: the test's
        // process ends).
        unsafe {
            let p = slean_rt_core::alloc::alloc_small(64);
            if i % 64 == 0 {
                kept.push(p as usize);
            } else {
                slean_rt_core::alloc::free_small(p);
            }
        }
    }
    std::mem::forget(kept);
    THREADS.lock().unwrap().push(me());
    lean_box(1)
}

/// A task's function that records the thread running it.
extern "C" fn record(_unit: *mut lean_object) -> *mut lean_object {
    THREADS.lock().unwrap().push(me());
    lean_box(1)
}

fn run(f: extern "C" fn(*mut lean_object) -> *mut lean_object) {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task, whose value (a scalar) is
    // taken.
    unsafe {
        let t = lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false);
        lean_task_get_own(t);
    }
}

/// spec 010 FR37: the worker that ran the last task before `collect_all` (a request's heaviest
/// work, whose heap takes the longest to sweep) is still the one the next tasks wake: woken only
/// to collect, each worker waits again where it was on the idle stack. Before, each went back to
/// the bottom as it finished collecting, so the heaviest heap's worker went back last, under the
/// others, and the next request's work went to another worker.
#[test]
fn collect_all_keeps_the_most_recently_idle_worker_first() {
    lean_init_task_manager_using(4);
    let burst: Vec<_> = (0..4)
        // SAFETY: as in `run`.
        .map(|_| unsafe {
            lean_task_spawn_core(lean_alloc_closure(together as *mut c_void, 1, 0), 0, false)
        })
        .collect();
    for t in burst {
        // SAFETY: a task spawned above, its value a scalar.
        unsafe { lean_task_get_own(t) };
    }
    std::thread::sleep(std::time::Duration::from_millis(50));
    run(heavy);
    // the heavy task's worker is idle again, on top
    std::thread::sleep(std::time::Duration::from_millis(20));
    collect_all();
    // every worker has collected and waits again
    std::thread::sleep(std::time::Duration::from_millis(500));
    for _ in 0..8 {
        run(record);
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let threads = THREADS.lock().unwrap().clone();
    assert!(
        threads.iter().all(|t| *t == threads[0]),
        "after collect_all, the tasks ran on {threads:?} (the first is the heavy task's worker)"
    );
}

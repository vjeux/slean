//! spec 010 FR37: a queued task wakes the most recently idle standard worker. Its own process:
//! the task manager is global, started here with four workers.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_spawn_core};
use std::sync::{Barrier, Mutex};

static BARRIER: Barrier = Barrier::new(4);
static THREADS: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// A task's function that waits until four tasks run at once (so that four workers start).
extern "C" fn together(_unit: *mut lean_object) -> *mut lean_object {
    BARRIER.wait();
    lean_box(0)
}

/// A task's function that records the thread running it.
extern "C" fn record(_unit: *mut lean_object) -> *mut lean_object {
    let id = format!("{:?}", std::thread::current().id());
    THREADS.lock().unwrap().push(id);
    lean_box(1)
}

fn spawn(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

/// spec 010 FR37: after four workers ran tasks together and went idle, tasks run one after the
/// other all go to the same worker, the last one idle, instead of each to the worker idle the
/// longest (which spread work, and the memory it leaves behind, over every worker).
#[test]
fn queued_tasks_go_to_the_most_recently_idle_worker() {
    lean_init_task_manager_using(4);
    let burst: Vec<_> = (0..4).map(|_| spawn(together)).collect();
    for t in burst {
        // SAFETY: a task spawned above, its value a scalar.
        unsafe { lean_task_get_own(t) };
    }
    // the four workers go idle
    std::thread::sleep(std::time::Duration::from_millis(50));
    for _ in 0..12 {
        let t = spawn(record);
        // SAFETY: as above.
        unsafe { lean_task_get_own(t) };
        // each task's worker is idle again before the next one is queued
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let threads = THREADS.lock().unwrap().clone();
    let mut distinct = threads.clone();
    distinct.sort();
    distinct.dedup();
    assert_eq!(distinct.len(), 1, "tasks ran on {threads:?}");
}

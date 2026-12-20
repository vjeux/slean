//! spec 010 FR16: a task manager worker collects its heap at most once a second while its process
//! stays busy. Its own process: the task manager is global, started here with one worker.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_spawn_core, on_worker_idle};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The idle collects of the worker (the idle hooks run with each).
static COLLECTS: AtomicUsize = AtomicUsize::new(0);

fn count_collect() {
    COLLECTS.fetch_add(1, Ordering::SeqCst);
}

extern "C" fn unit(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// spec 010 FR16: a worker given a task every 150 ms for three seconds (idle past the 100 ms after
/// which it collects, between each two) collects at most about once a second, not after each
/// task: a lake worker's pool, running eight sessions' tasks in bursts, went idle for 100 ms many
/// times a second, and each collect swept the worker's whole heap (`sweep_heap`, 0.9% of a cold
/// Mathlib cone's cycles). Twenty collects without the bound.
#[test]
fn a_busy_worker_collects_at_most_once_a_second() {
    lean_init_task_manager_using(1);
    on_worker_idle(count_collect);
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(3) {
        // SAFETY: a fresh closure of arity 1 over `unit`, moved into the task, whose value (a
        // scalar) is read once.
        unsafe {
            let t = lean_task_spawn_core(lean_alloc_closure(unit as *mut c_void, 1, 0), 0, false);
            lean_task_get_own(t);
        }
        std::thread::sleep(Duration::from_millis(150));
    }
    let collects = COLLECTS.load(Ordering::SeqCst);
    assert!(
        collects <= 5,
        "{collects} idle collects in three seconds of tasks every 150 ms"
    );
}

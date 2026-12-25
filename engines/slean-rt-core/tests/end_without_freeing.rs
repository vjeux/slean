//! spec 044 FR53: a process whose program has returned waits for its tasks, and not until its threads have freed what they hold.
//! Its own process: the task manager is global, and ends here.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{
    keep_or_init_task_manager, lean_finalize_task_manager, lean_task_spawn_core,
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// What a worker keeps, as the elaborator keeps a module's info trees: it takes a while to free.
struct Kept;

impl Drop for Kept {
    fn drop(&mut self) {
        std::thread::sleep(Duration::from_secs(60));
    }
}

thread_local!(static KEEPS: Kept = const { Kept });

static ENDED: AtomicUsize = AtomicUsize::new(0);

extern "C" fn keeps(_unit: *mut lean_object) -> *mut lean_object {
    KEEPS.with(|_| ());
    std::thread::sleep(Duration::from_millis(500));
    ENDED.fetch_add(1, Ordering::SeqCst);
    lean_box(0)
}

/// spec 044 FR53: two workers run two tasks each, which each leave their worker something that takes a minute to free: the end comes
/// once all four have run, and long before that minute.
#[test]
fn the_end_waits_for_the_tasks_alone() {
    keep_or_init_task_manager(2, true);
    let tasks = [(); 4].map(|()| {
        // SAFETY: a fresh closure of arity 1, moved into the task.
        unsafe { lean_task_spawn_core(lean_alloc_closure(keeps as *mut c_void, 1, 0), 0, false) }
    });
    slean_rt_core::ending::work_is_done();
    let start = Instant::now();
    lean_finalize_task_manager();
    assert_eq!(ENDED.load(Ordering::SeqCst), 4);
    assert!(
        start.elapsed() < Duration::from_secs(30),
        "{:?}",
        start.elapsed()
    );
    for t in tasks {
        // SAFETY: a task made above, which has its value.
        unsafe { lean_dec(t) };
    }
}

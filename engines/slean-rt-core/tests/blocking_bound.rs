//! spec 010 FR47: `task::blocking` lends at most as many workers as the task manager's standard
//! workers, however many pool tasks wait in it. Its own process: the task manager is global,
//! started here with 4 workers.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{blocking, lean_init_task_manager_using, lean_task_spawn_core};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

const WORKERS: u32 = 4;
const TASKS: usize = 20_000;

/// Set once every task that could start waits.
static GO: AtomicBool = AtomicBool::new(false);
/// The tasks waiting in `blocking` now, and the most at once.
static INSIDE: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

extern "C" fn wait_for_go(_unit: *mut lean_object) -> *mut lean_object {
    blocking(|| {
        let now = INSIDE.fetch_add(1, Ordering::SeqCst) + 1;
        MOST.fetch_max(now, Ordering::SeqCst);
        while !GO.load(Ordering::SeqCst) {
            std::thread::sleep(Duration::from_millis(1));
        }
        INSIDE.fetch_sub(1, Ordering::SeqCst);
    });
    lean_box(0)
}

/// How many threads the process has, where the system says it (Linux), and what it has in memory, in bytes.
fn held() -> (Option<usize>, usize) {
    let threads = slean_os::threads_and_most_mappings().map(|(threads, _)| threads);
    (threads, slean_test_env::in_memory())
}

/// spec 010 FR47: 20,000 pool tasks waiting in `blocking` on a manager of 4 workers: at most 4
/// workers are lent, so at most 8 tasks wait at once, the threads grow by at most 8 and the
/// resident memory by less than 500 MB. Red first: a worker lent to each waiting task (slean's
/// Lake reached 19 GB in 3 s on a package of 24,000 jobs).
#[test]
fn blocking_lends_at_most_the_managers_workers() {
    lean_init_task_manager_using(WORKERS);
    let (threads0, held0) = held();
    let tasks: Vec<*mut lean_object> = (0..TASKS)
        // SAFETY: a fresh closure of arity 1 over `wait_for_go`, moved into the task.
        .map(|_| unsafe {
            lean_task_spawn_core(
                lean_alloc_closure(wait_for_go as *mut c_void, 1, 0),
                0,
                false,
            )
        })
        .collect();
    // The workers take every task they can meanwhile.
    std::thread::sleep(Duration::from_millis(500));
    let (threads1, held1) = held();
    GO.store(true, Ordering::SeqCst);
    for t in tasks {
        // SAFETY: a task spawned above, its value a scalar.
        assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 0);
    }
    let most = MOST.load(Ordering::SeqCst);
    assert!(
        most <= 2 * WORKERS as usize,
        "{most} tasks waited in blocking at once"
    );
    // (each has a worker of its own while it waits)
    assert!(
        threads1 <= threads0.map(|t| t + 2 * WORKERS as usize),
        "threads: {threads0:?} before, {threads1:?} while the tasks waited"
    );
    assert!(
        held1 < held0 + (500 << 20),
        "memory: {held0} bytes before, {held1} while the tasks waited"
    );
}

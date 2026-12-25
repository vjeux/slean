//! spec 010 FR100: as many workers are awake as the task manager's one lock can serve. Its own process: the task manager is global, and
//! has 64 seats here.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;

type Object = *mut lean_object;

/// spec 010 FR100: 64 chains of small tasks run beside each other, and something is queued all the time. The workers that are at the
/// manager's lock anyway take it, so few of the 64 are ever started. (Before, all were, and stood at the lock.)
#[test]
fn many_small_tasks_do_not_bring_every_worker_to_the_lock() {
    const WORKERS: usize = 64;
    const LINKS: usize = 3000;
    extern "C" fn next(x: Object) -> Object {
        lean_box(if lean_is_scalar(x) {
            lean_unbox(x) + 1
        } else {
            1
        })
    }
    // SAFETY: the runtime's start; fresh promises and closures, owned tasks, each used once.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(WORKERS as u32);
        let chains: Vec<(Object, Object)> = (0..WORKERS)
            .map(|_| {
                let p = lean_io_promise_new();
                lean_mark_mt(p);
                let first = lean_io_promise_result_opt(p);
                let link = |t, _| {
                    let c = lean_alloc_closure(next as *mut c_void, 1, 0);
                    lean_task_map_core(c, t, 0, false, false)
                };
                (p, (0..LINKS).fold(first, link))
            })
            .collect();
        for &(p, _) in &chains {
            lean_dec(lean_io_promise_resolve(lean_box(0), p));
            lean_dec(p);
        }
        for (_, last) in chains {
            assert_eq!(lean_unbox(lean_task_get_own(last)), LINKS);
        }
    }
    // (they stay as long as the process)
    let threads = std::fs::read_dir("/proc/self/task").unwrap().count();
    assert!(threads < WORKERS / 2, "{threads} threads");
}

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

const WORKERS: usize = 64;

/// The variable by which this test asks a process of its own, whose task manager nobody has used.
const CHILD: &str = "SLEAN_TASK_LOCK_CHILD";

/// spec 010 FR100: 64 chains of small tasks run beside each other, and something is queued all the time. The workers that are at the
/// manager's lock anyway take it, so few of the 64 are ever started. (Before, all were, and stood at the lock.)
///
/// Another worker is right to start where one loses its processor in the middle of a task, since that one isn't on its way to the queue. On a
/// machine that runs thousands of threads beside this that happens to many at once, now and then (41 threads, once in 4,000 runs), so a process
/// that started more is asked again. Without the rule, all 64 are started each time.
#[test]
fn many_small_tasks_do_not_bring_every_worker_to_the_lock() {
    if std::env::var_os(CHILD).is_some() {
        println!("{} threads", threads_after_small_tasks());
        return;
    }
    let threads = || {
        let test = "many_small_tasks_do_not_bring_every_worker_to_the_lock";
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(
            out.status.success(),
            "{said}{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let of = |l: &str| l.split_once(" threads")?.0.rsplit(' ').next()?.parse().ok();
        said.lines().find_map(of).expect("how many threads")
    };
    let mut all: Vec<usize> = Vec::new();
    for _ in 0..3 {
        all.push(threads());
        if all.last() < Some(&(WORKERS / 2)) {
            return;
        }
    }
    panic!("{all:?} threads");
}

/// How many threads this process has once 64 chains of 3,000 small tasks have run.
fn threads_after_small_tasks() -> usize {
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
    std::fs::read_dir("/proc/self/task").unwrap().count()
}

//! spec 010 FR100: where every worker has a task, or nothing is queued, whoever ends one takes the next without waiting for anybody. Its own process: the
//! task manager is global, and has 64 seats here.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session};
use slean_rt_core::task::{keep_or_init_task_manager, lean_init_task_manager_using};

type Object = *mut lean_object;

const WORKERS: usize = 64;

/// How many times the threads of this process have waited.
fn waits() -> u64 {
    let of = |status: String| {
        let line = status
            .lines()
            .find_map(|l| l.strip_prefix("voluntary_ctxt_switches:"));
        line.map_or(0, |n| n.trim().parse::<u64>().unwrap())
    };
    let threads = std::fs::read_dir("/proc/self/task").unwrap();
    let statuses =
        threads.filter_map(|t| std::fs::read_to_string(t.unwrap().path().join("status")).ok());
    statuses.map(of).sum()
}

/// How many tasks each chain has.
const LINKS: usize = 3000;

/// How often a thread waits while so many chains run beside each other.
fn waits_of(chains: usize) -> u64 {
    extern "C" fn next(x: Object) -> Object {
        lean_box(if lean_is_scalar(x) {
            lean_unbox(x) + 1
        } else {
            1
        })
    }
    let before = waits();
    // SAFETY: fresh promises and closures, owned tasks, each used once.
    unsafe {
        let chains: Vec<(Object, Object)> = (0..chains)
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
    waits() - before
}

/// The same in a module's session, which counts its tasks (spec 044 FR39).
fn waits_of_a_module(chains: usize) -> u64 {
    let run = move || {
        keep_or_init_task_manager(WORKERS as u32, true);
        waits_of(chains)
    };
    let ended = slean_rt_core::stop::run_apart(&Session::new(), run);
    ended.unwrap().unwrap()
}

/// spec 010 FR100: chains of 3,000 small tasks run beside each other, a program's and then a module's: each end queues the next task of its chain and takes the first one
/// that's queued. Both are one step that needs no lock, so there's fewer than one wait for fifty tasks. First 32 chains on 64 workers: Lean's runtime makes 32 workers for
/// them, none of which is ever idle, and nothing is queued. Then 64 chains, for which it makes all of them. (It's one for some 2,500 with any number of processors, and one for 350 where the
/// machine has more to do than it can. With one lock for all sessions' tasks, until Dec 30, 2026, it was one for ten.)
#[test]
fn many_small_tasks_wait_at_no_lock() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    session::enable();
    session::freeze();
    lean_init_task_manager_using(WORKERS as u32);
    let whose: [(&str, fn(usize) -> u64); 2] =
        [("a program's", waits_of), ("a module's", waits_of_a_module)];
    for (whose, waits_of) in whose {
        for chains in [WORKERS / 2, WORKERS] {
            let (waited, tasks) = (waits_of(chains), (chains * LINKS) as u64);
            let said = format!("{chains} chains, {whose}: {waited} waits for {tasks} tasks");
            println!("{said}");
            assert!(waited < tasks / 50, "{said}");
        }
    }
}

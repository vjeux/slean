//! spec 010 FR124: a task manager's worker that sleeps has given back what a deep task used of its stack, and of an evaluation's. A binary of its own: it measures the whole process, whose task manager has one worker.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::second_stack::evaluate;
use slean_rt_core::task::{collect_all, lean_init_task_manager_using, lean_task_spawn_core};
use slean_test_env::in_memory;
use std::time::{Duration, Instant};

const MIB: usize = 1 << 20;

fn goes_down_to(low: usize) -> usize {
    let frame = std::hint::black_box([1u8; 4096]);
    if slean_base::stack::here() < low {
        return in_memory();
    }
    goes_down_to(low).max(usize::from(std::hint::black_box(&frame)[7]))
}

/// What the process has in memory while its worker is 64 MiB down its stack, in KiB.
extern "C" fn deep(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(goes_down_to(slean_base::stack::here() - 64 * MIB) >> 10)
}

/// The same of an evaluation, which goes down a stack of its own.
extern "C" fn deep_evaluation(_unit: *mut lean_object) -> *mut lean_object {
    let its = evaluate(|| goes_down_to(slean_base::stack::here() - 64 * MIB));
    lean_box(its.expect("it returns") >> 10)
}

/// What `task` says, which the worker runs.
fn runs(task: extern "C" fn(*mut lean_object) -> *mut lean_object) -> usize {
    // SAFETY: a fresh closure of arity 1 over `task`, moved into the task, whose value is a number.
    unsafe {
        let t = lean_task_spawn_core(lean_alloc_closure(task as *mut c_void, 1, 0), 0, false);
        lean_unbox(lean_task_get_own(t)) << 10
    }
}

/// spec 010 FR124: a task that went 64 MiB down its worker's stack, or down that of an evaluation, leaves none of that in memory once its worker has slept for a while, or once somebody asks all of them to
/// give their memory back (without that all of it stays, for as long as the process runs); and the next one finds a stack as deep as the first did.
#[test]
fn a_worker_that_sleeps_gives_its_stack_back() {
    lean_init_task_manager_using(1);
    let before = in_memory();
    let kinds = [deep, deep_evaluation].map(|task| [false, true].map(|is_asked| (task, is_asked)));
    for (task, is_asked) in kinds.into_iter().flatten().cycle().take(8) {
        let most = runs(task);
        assert!(
            most > before + 60 * MIB,
            "it went down: {most} over {before}"
        );
        if is_asked {
            collect_all();
        }
        let begun = Instant::now();
        while in_memory() > before + 8 * MIB {
            assert!(
                begun.elapsed() < Duration::from_secs(60),
                "{} over {before} stay (asked: {is_asked})",
                in_memory()
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

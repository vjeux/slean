//! spec 010 FR27: a process forks a child that goes on running tasks, from a quiet task manager
//! (its workers parked). Without the test harness: the harness's threads would be threads the
//! runtime does not know to hold nothing, which `fork_runtime` refuses.

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{fork_runtime, lean_init_task_manager_using, lean_task_spawn_core};

/// A task's function: its unit argument ignored, the number 42.
extern "C" fn answer(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(42)
}

/// A task's function that takes a while.
extern "C" fn slow(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(std::time::Duration::from_millis(300));
    lean_box(7)
}

/// Runs `f` as a task and waits for its value.
fn run(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> usize {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task; the task's value is a
    // scalar.
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, 1, 0);
        let t = lean_task_spawn_core(c, 0, false);
        lean_unbox(lean_task_get_own(t))
    }
}

fn main() {
    lean_init_task_manager_using(2);
    // workers start, run, and park
    let ts: Vec<usize> = (0..4).map(|_| run(answer)).collect();
    assert_eq!(ts, [42; 4]);
    std::thread::sleep(std::time::Duration::from_millis(300));

    // a running task: no fork
    // SAFETY: as in `run`; the task is waited for below.
    let busy = unsafe {
        let c = lean_alloc_closure(slow as *mut c_void, 1, 0);
        lean_task_spawn_core(c, 0, false)
    };
    let refused = fork_runtime();
    assert!(refused.is_err(), "a fork while a task runs: {refused:?}");
    // SAFETY: the task spawned above, its value a scalar.
    assert_eq!(unsafe { lean_unbox(lean_task_get_own(busy)) }, 7);
    std::thread::sleep(std::time::Duration::from_millis(300));

    match fork_runtime() {
        Ok(0) => {
            // the child: its first task starts a worker of its own (and a hung child dies)
            // SAFETY: a timer for this process alone.
            unsafe { libc::alarm(30) };
            let ok = run(answer) == 42 && run(answer) == 42;
            std::process::exit(if ok { 0 } else { 1 });
        }
        Ok(pid) => {
            let mut status = 0;
            // SAFETY: waits for the child forked above.
            let r = unsafe { libc::waitpid(pid, &mut status, 0) };
            assert_eq!(r, pid);
            assert!(
                libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0,
                "the child ran its tasks (status {status:#x})"
            );
        }
        Err(e) => panic!("fork_runtime refused a quiet task manager: {e}"),
    }
    // the parent's parked workers go on
    assert_eq!(run(answer), 42);
    println!("fork_runtime: ok");
}

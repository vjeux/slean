//! spec 010 FR27: a process forks a child that goes on running tasks, from a quiet task manager
//! (its workers parked). Without the test harness: the harness's threads would be threads the
//! runtime does not know to hold nothing, which `fork_runtime` refuses. A child's standard streams
//! go to its parent's pipe after `redirect_stdio` (spec 010 FR28).

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::process::redirect_stdio;
use slean_rt_core::task::{
    fork_runtime, init_or_resize_task_manager, lean_init_task_manager_using, lean_task_spawn_core,
};
use std::io::Read as _;
use std::os::fd::{FromRawFd as _, OwnedFd};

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

#[cfg(not(unix))]
fn main() {}

#[cfg(unix)]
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
    // spec 031 FR66: not a refusal a restart cures (the task is the process's own)
    assert!(!slean_rt_core::task::fork_refused_for_threads(
        &refused.unwrap_err()
    ));
    // SAFETY: the task spawned above, its value a scalar.
    assert_eq!(unsafe { lean_unbox(lean_task_get_own(busy)) }, 7);
    std::thread::sleep(std::time::Duration::from_millis(300));

    match fork_runtime() {
        Ok(0) => {
            // the child: its first task starts a worker of its own (and a hung child dies)
            // SAFETY: a timer for this process alone.
            unsafe { libc::alarm(30) };
            // spec 010 FR33: a shell started here keeps the inherited manager, with its own limit
            let kept = init_or_resize_task_manager(1);
            let ok = kept && run(answer) == 42 && run(answer) == 42;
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

    // spec 010 FR28: a child's standard streams redirected to the parent's pipe, every writer
    // included; what the parent buffered before the fork is written once
    print!("buffered before the fork ");
    let mut fds = [0; 2];
    // SAFETY: a fresh pipe, its two ends owned below.
    assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0);
    std::thread::sleep(std::time::Duration::from_millis(300));
    match fork_runtime() {
        Ok(0) => {
            // SAFETY: the pipe's ends, owned by this process alone from here.
            let (w, w2) = unsafe {
                libc::close(fds[0]);
                (
                    OwnedFd::from_raw_fd(fds[1]),
                    OwnedFd::from_raw_fd(libc::dup(fds[1])),
                )
            };
            redirect_stdio(w, w2).expect("redirected");
            println!("child out");
            eprintln!("child err");
            // SAFETY: a write of a static buffer to descriptor 1.
            unsafe { libc::write(1, b"raw\n".as_ptr().cast(), 4) };
            std::process::exit(0);
        }
        Ok(pid) => {
            // SAFETY: the write end is the child's; the read end is read to its end below.
            let mut r = unsafe {
                libc::close(fds[1]);
                std::fs::File::from_raw_fd(fds[0])
            };
            let mut got = String::new();
            r.read_to_string(&mut got).unwrap();
            let mut status = 0;
            // SAFETY: waits for the child forked above.
            assert_eq!(unsafe { libc::waitpid(pid, &mut status, 0) }, pid);
            assert_eq!(
                got, "child out\nchild err\nraw\n",
                "the child's three writers"
            );
        }
        Err(e) => panic!("fork_runtime refused a quiet task manager: {e}"),
    }
    // spec 010 FR27: a fork from the stand-in thread `lean_run_main` runs a program's main on
    // (`repl --serve` and fork servers run there): the blocked main thread counts as quiet
    // SAFETY: a main function of this file's, with no arguments.
    let r = unsafe { slean_rt_core::init::lean_run_main(fork_from_main, 0, core::ptr::null_mut()) };
    assert_eq!(lean_unbox(r), 7, "the fork from the stand-in ran");
    // spec 031 FR66: another thread alive (a library's pool, slean-db's decoding threads): no
    // fork, a refusal a fork server cures by restarting in place
    let (tx, rx) = std::sync::mpsc::channel::<()>();
    let other = std::thread::spawn(move || rx.recv());
    match fork_runtime() {
        Err(e) => assert!(
            slean_rt_core::task::fork_refused_for_threads(&e),
            "a refusal for a thread: {e}"
        ),
        Ok(0) => std::process::exit(1),
        Ok(pid) => panic!("forked {pid} with another thread alive"),
    }
    tx.send(()).unwrap();
    let _ = other.join();
    println!("fork_runtime: ok");
}

/// A program's main for `lean_run_main`: forks a child that runs a task and exits 0; the parent
/// waits for it and returns 7 (boxed), or 0 when the fork was refused or the child failed.
unsafe extern "C-unwind" fn fork_from_main(
    _argc: i32,
    _argv: *mut *mut core::ffi::c_char,
) -> *mut lean_object {
    std::thread::sleep(std::time::Duration::from_millis(300));
    match fork_runtime() {
        Ok(0) => {
            // SAFETY: a timer for this process alone.
            unsafe { libc::alarm(30) };
            std::process::exit(if run(answer) == 42 { 0 } else { 1 });
        }
        Ok(pid) => {
            let mut status = 0;
            // SAFETY: waits for the child forked above.
            let ok = unsafe { libc::waitpid(pid, &mut status, 0) } == pid
                && libc::WIFEXITED(status)
                && libc::WEXITSTATUS(status) == 0;
            lean_box(if ok { 7 } else { 0 })
        }
        Err(e) => {
            eprintln!("fork_runtime from lean_run_main's stand-in: {e}");
            lean_box(0)
        }
    }
}

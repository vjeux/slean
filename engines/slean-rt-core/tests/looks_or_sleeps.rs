//! spec 043 FR39: Lean code that waits for something that nobody tells it of says so first: it sleeps, asks for the time or whether another thread is through, or waits for the other end of a pipe. Its own
//! process: whom it tells is set once.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::lean::*;
#[cfg(unix)]
use slean_rt_core::string::lean_mk_string;
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_check_canceled, lean_io_get_task_state,
    lean_io_promise_new, lean_io_promise_result_opt, slean_io_get_task_state,
};
use std::cell::Cell;

thread_local!(static TOLD: Cell<usize> = const { Cell::new(0) });

unsafe extern "C" {
    fn l_IO_sleep___boxed(ms: *mut lean_object, w: *mut lean_object) -> *mut lean_object;
    fn l_IO_hasFinished___redArg___boxed(
        t: *mut lean_object,
        w: *mut lean_object,
    ) -> *mut lean_object;
}

/// How often `f` tells.
fn tells(f: impl FnOnce()) -> usize {
    let before = TOLD.get();
    f();
    TOLD.get() - before
}

/// Each way to wait or look tells on its own thread, before that; and slean's own code doesn't, nor what reads a file on a disk or makes a promise.
#[test]
fn who_looks_or_sleeps_says_so() {
    lean_init_task_manager_using(2);
    slean_rt_core::observe::set_looks_hook(|| TOLD.set(TOLD.get() + 1));
    // SAFETY: the entries' Lean signatures: a fresh promise's task, borrowed; scalars.
    unsafe {
        let promise = lean_io_promise_new();
        let task = lean_io_promise_result_opt(promise);
        let ways: [(&str, usize, &dyn Fn()); 9] = [
            ("sleeps", 1, &|| {
                l_IO_sleep___boxed(lean_box_uint32(1), lean_box(0));
            }),
            ("asks for the time", 1, &|| {
                lean_dec(slean_rt_core::io::lean_io_mono_ms_now())
            }),
            ("the same, finer", 1, &|| {
                lean_dec(slean_rt_core::io::lean_io_mono_nanos_now())
            }),
            ("whether it's canceled", 1, &|| {
                lean_io_check_canceled();
            }),
            ("whether a task has ended", 1, &|| {
                lean_io_get_task_state(task);
            }),
            ("the same, by a function that slean has in Rust", 1, &|| {
                lean_inc(task);
                l_IO_hasFinished___redArg___boxed(task, lean_box(0));
            }),
            ("slean's own code asks", 0, &|| {
                slean_io_get_task_state(task);
            }),
            ("a promise is made", 0, &|| lean_dec(lean_io_promise_new())),
            ("a timer is to ring", 1, &|| {
                let made = slean_rt_core::uv::timer::lean_uv_timer_mk(1, 0);
                let timer = lean_ctor_get(made, 0);
                lean_dec(slean_rt_core::uv::timer::lean_uv_timer_next(timer));
                lean_dec(made);
            }),
        ];
        for (what, n, f) in ways {
            assert_eq!(tells(f), n, "{what}");
        }
        lean_dec(task);
        lean_dec(promise);
    }
    #[cfg(unix)]
    a_pipe_and_a_file();
}

/// A line read from a pipe tells, and from a file it doesn't.
#[cfg(unix)]
fn a_pipe_and_a_file() {
    let path = std::env::temp_dir().join(format!("slean-looks-{}", std::process::id()));
    std::fs::write(&path, "a line\n").unwrap();
    let pipe = path.with_extension("pipe");
    let name = |path: &std::path::Path| std::ffi::CString::new(path.to_str().unwrap()).unwrap();
    // SAFETY: a name with its end; a stream over each path, an answer of `IO`'s, and a line of it.
    unsafe {
        assert_eq!(libc::mkfifo(name(&pipe).as_ptr(), 0o600), 0);
        let there = pipe.clone();
        let other = std::thread::spawn(move || std::fs::write(there, "a line\n").unwrap());
        for (path, n) in [(&pipe, 1), (&path, 0)] {
            let its = lean_mk_string(name(path).as_ptr());
            let opened = slean_rt_core::io::lean_io_prim_handle_mk(its, 0);
            lean_dec(its);
            let handle = lean_ctor_get(opened, 0);
            let reads = || lean_dec(slean_rt_core::io::lean_io_prim_handle_get_line(handle));
            assert_eq!(tells(reads), n);
            lean_dec(opened);
        }
        other.join().unwrap();
    }
    std::fs::remove_file(&path).unwrap();
    std::fs::remove_file(&pipe).unwrap();
}

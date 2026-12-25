//! spec 010 FR80: how long a timer runs. Its own process, which has one event loop: this test keeps the loop's thread, and where a test
//! beside it kept that for longer than the timer runs, the timer was over before it was started over.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::uv::timer::*;

mod frame_stubs;

/// The owned `IO` result `r`'s value, retained (and `r` released); panics on an error.
unsafe fn value(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned result.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// spec 010 FR80: a timer runs its whole time from the call that starts it, or starts it over, though the loop hasn't
/// asked the clock for long: its thread is kept here by what waited for another timer. (The clock counts whole
/// milliseconds, one of which may be nearly over.)
#[test]
fn a_timer_never_ends_before_its_time() {
    use std::time::{Duration, Instant};
    static STARTED: std::sync::Mutex<Option<Instant>> = std::sync::Mutex::new(None);
    /// Keeps the loop's thread, then starts `timer`, or starts it over: its promise.
    unsafe extern "C-unwind" fn late(
        timer: *mut lean_object,
        over: *mut lean_object,
        _ticked: *mut lean_object,
    ) -> *mut lean_object {
        assert_eq!(std::thread::current().name(), Some("lean-uv-loop"));
        std::thread::sleep(Duration::from_millis(300));
        *STARTED.lock().unwrap() = Some(Instant::now());
        // SAFETY: an owned timer, borrowed for the entries; owned results.
        unsafe {
            if lean_unbox(over) != 0 {
                assert!(lean_io_result_is_ok(lean_uv_timer_reset(timer)));
            }
            let promise = value(lean_uv_timer_next(timer));
            lean_dec(timer);
            promise
        }
    }
    // SAFETY: the runtime's initialization and the task manager's start (promises need it), once in this process.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(2);
    }
    for over in [false, true] {
        // SAFETY: the entries' Lean signatures; a closure of arity 3 with its first two arguments, owned; the promise's
        // task is taken with a reference of its own.
        unsafe {
            let timer = value(lean_uv_timer_mk(100, 0));
            if over {
                lean_dec(value(lean_uv_timer_next(timer)));
            }
            let f = lean_alloc_closure(late as *mut std::ffi::c_void, 3, 2);
            lean_closure_set(f, 0, timer);
            lean_closure_set(f, 1, lean_box(over.into()));
            let first = value(lean_uv_timer_mk(5, 0));
            let ticked = value(lean_uv_timer_next(first));
            let ticked = slean_rt_core::task::lean_io_promise_result_opt(ticked);
            let task = slean_rt_core::task::lean_task_map_core(f, ticked, 0, true, false);
            let promise = slean_rt_core::task::lean_task_get(task);
            // (whoever asks the loop something wakes it, and it asks the clock)
            let _ = slean_rt_core::uv::event_loop::lean_uv_event_loop_alive();
            // SAFETY: a live promise's task, waited for.
            let _ = slean_rt_core::task::lean_task_get(
                (*lean_to_promise(promise)).m_result as *mut lean_object,
            );
            let took = STARTED.lock().unwrap().unwrap().elapsed();
            assert!(took >= Duration::from_millis(98), "{took:?}, over: {over}");
            lean_dec(task);
            lean_dec(first);
        }
    }
}

//! spec 010 FR62: a thunk whose closure unwinds is forced again. The thread that forces a thunk
//! takes its closure out and runs it; the others wait for the value it stores. A run that unwound
//! (a panic, in the builds that unwind: dev, test, gate) left the closure taken and no value, and
//! every later force waited for that value forever, spinning on its core.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use core::sync::atomic::{AtomicU32, Ordering};
use slean_rt_core::lean::*;
use slean_rt_core::object::{lean_mark_mt, lean_thunk_get_core};
use std::time::Duration;

/// How many times [`body`] ran.
static RUNS: AtomicU32 = AtomicU32::new(0);

/// The thunk's closure: its first run unwinds, the next ones give 42.
unsafe extern "C-unwind" fn body(_unit: lean_obj_arg) -> lean_obj_res {
    if RUNS.fetch_add(1, Ordering::SeqCst) == 0 {
        panic!("the first force unwinds");
    }
    lean_box(42)
}

/// A thunk's address, sent to the thread that forces it.
#[derive(Clone, Copy)]
struct Thunk(usize);
// SAFETY: the thunk is multi-threaded (marked so before it is shared) and outlives the threads.
unsafe impl Send for Thunk {}

/// spec 010 FR62: after the first force unwinds, a force on another thread runs the closure again
/// and gets its value, within seconds. Positive control: without the put-back, that force spun
/// forever (the test's 30 s wait ran out).
#[test]
fn a_thunk_whose_closure_unwound_is_forced_again() {
    // SAFETY: the thunk is made here (its closure takes the unit argument), marked multi-threaded
    // before another thread forces it, and leaked: a thread that failed the test may still spin on
    // it.
    unsafe {
        let c = lean_alloc_closure(body as *mut c_void, 1, 0);
        let t = lean_mk_thunk(c);
        lean_mark_mt(t);
        let thunk = Thunk(t as usize);
        let first = std::thread::spawn(move || {
            let thunk = thunk;
            std::panic::catch_unwind(|| {
                // SAFETY: the shared thunk, alive for the test.
                unsafe { lean_thunk_get_core(thunk.0 as *mut lean_object) as usize }
            })
            .is_err()
        });
        assert!(first.join().unwrap(), "the first force did not unwind");
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let thunk = thunk;
            // SAFETY: the shared thunk, alive for the test.
            let v = unsafe { lean_thunk_get_core(thunk.0 as *mut lean_object) };
            let _ = tx.send(v as usize);
        });
        let v = rx
            .recv_timeout(Duration::from_secs(30))
            .expect("the second force still waits for a value no thread will store");
        assert_eq!(v, lean_box(42) as usize);
        assert_eq!(RUNS.load(Ordering::SeqCst), 2, "the closure ran again once");
        // The value stays: a third force reads it without running the closure.
        assert_eq!(lean_thunk_get_core(t), lean_box(42));
        assert_eq!(RUNS.load(Ordering::SeqCst), 2);
    }
}

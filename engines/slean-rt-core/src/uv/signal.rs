//! `Std.Internal.UV.Signal`: one-shot and repeating signal watchers whose deliveries resolve
//! promises. Ported from `src/runtime/uv/signal.cpp` (Lean 4, Apache 2.0).
//!
//! `promise` may be null in any state: `stop` leaves a finished signal without one, and `cancel`
//! leaves it running without one. A repeating signal also keeps its last promise after resolving
//! it, until `next` replaces it.

use super::ev::Handle;
use super::event_loop::Guard;
use super::signal_ev::{self, Signal};
use super::timer::promise_is_resolved;
use super::{io_result_mk_uv_error, mk_except_ok, mk_mt_promise, promise_resolve};
use crate::abi;
use crate::lean::*;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Initial,
    Running,
    Finished,
}

#[repr(C)]
struct SignalObj {
    uv: Signal,
    promise: *mut lean_object,
    signum: c_int,
    /// `signum` in the encoding of `Signal.toInt32`, reported to waiters.
    lean_signum: c_int,
    repeating: bool,
    /// A repeating signal arrived while no promise was pending.
    received: bool,
    state: State,
}

static CLASS: OnceLock<usize> = OnceLock::new();

/// # Safety
/// Called by the runtime once, as the external object holding the `SignalObj` `p` dies.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    unsafe {
        let s = p as *mut SignalObj;
        let promise;
        {
            let g = Guard::new();
            // The Lean object is being freed: the close callback gets the struct instead.
            (*s).uv.handle.data = s as *mut c_void;
            g.lp().close(s as *mut Handle, Some(free_on_close), |lp| {
                signal_ev::signal_stop(lp, s as *mut Signal)
            });
            promise = (*s).promise;
        }
        if !promise.is_null() {
            lean_dec(promise);
        }
    }
}

/// # Safety
/// `h` is a closed signal handle whose `data` is its boxed `SignalObj` (set by `finalize`), freed
/// here once.
unsafe fn free_on_close(h: *mut Handle) {
    unsafe { drop(Box::from_raw((*h).data as *mut SignalObj)) }
}

/// # Safety
/// `p` is a live `SignalObj` and `f` a live closure (borrowed).
unsafe extern "C-unwind" fn foreach(p: *mut c_void, f: b_lean_obj_arg) {
    unsafe {
        let promise = (*(p as *mut SignalObj)).promise;
        if !promise.is_null() {
            lean_inc(f);
            lean_inc(promise);
            lean_dec(lean_apply_1(f, promise));
        }
    }
}

fn class() -> *mut lean_external_class {
    *CLASS.get_or_init(|| lean_register_external_class(Some(finalize), Some(foreach)) as usize)
        as *mut lean_external_class
}

/// # Safety
/// `o` is a live signal object (an external object of this module's class).
#[inline]
unsafe fn obj_of(o: b_lean_obj_arg) -> *mut SignalObj {
    unsafe { lean_get_external_data(o) as *mut SignalObj }
}

/// # Safety
/// `s` is a live `SignalObj` whose `promise` is null or live.
unsafe fn promise_is_finished(s: *mut SignalObj) -> bool {
    unsafe { (*s).promise.is_null() || promise_is_resolved((*s).promise) }
}

/// # Safety
/// Called by the loop, with its lock held, for a started signal whose `data` is its live Lean
/// object.
unsafe fn handle_signal_event(h: *mut Signal, _signum: c_int) {
    unsafe {
        let obj = (*h).handle.data as *mut lean_object;
        let s = obj_of(obj);
        // read before `lean_dec(obj)` below may free the signal
        let signum = (*s).lean_signum;
        if (*s).repeating {
            if promise_is_finished(s) {
                // kept for the next `next`, so that a signal between two waits is not lost
                (*s).received = true;
            } else {
                // resolving runs `(sync := true)` continuations inline, which may `cancel` or `stop`
                // the signal and release the field's reference
                let promise = (*s).promise;
                lean_inc(promise);
                promise_resolve(mk_except_ok(lean_box(signum as u32 as usize)), promise);
                lean_dec(promise);
            }
        } else {
            signal_ev::signal_stop(&mut *super::event_loop::loop_ptr(), h);
            (*s).state = State::Finished;
            // without a pending promise the loop holds no reference
            let loop_ref = !(*s).promise.is_null();
            if !loop_ref {
                // kept for the next `next`, so that a signal after a `cancel` is not lost
                (*s).promise = mk_mt_promise();
            }
            let promise = (*s).promise;
            lean_inc(promise);
            if loop_ref {
                lean_dec(obj);
            }
            // the signal may be freed by now
            if !promise_is_resolved(promise) {
                promise_resolve(mk_except_ok(lean_box(signum as u32 as usize)), promise);
            }
            lean_dec(promise);
        }
    }
}

/// `Signal.toInt32` numbers (Linux numbering) to this platform's signal numbers.
fn signum_of(lean: c_int) -> c_int {
    #[cfg(unix)]
    {
        match lean {
            1 => libc::SIGHUP,
            2 => libc::SIGINT,
            3 => libc::SIGQUIT,
            6 => libc::SIGABRT,
            15 => libc::SIGTERM,
            28 => libc::SIGWINCH,
            5 => libc::SIGTRAP,
            10 => libc::SIGUSR1,
            12 => libc::SIGUSR2,
            14 => libc::SIGALRM,
            17 => libc::SIGCHLD,
            18 => libc::SIGCONT,
            20 => libc::SIGTSTP,
            21 => libc::SIGTTIN,
            22 => libc::SIGTTOU,
            23 => libc::SIGURG,
            24 => libc::SIGXCPU,
            25 => libc::SIGXFSZ,
            26 => libc::SIGVTALRM,
            27 => libc::SIGPROF,
            29 => libc::SIGIO,
            31 => libc::SIGSYS,
            _ => 0,
        }
    }
    #[cfg(windows)]
    {
        // libuv on Windows supports SIGHUP (1), SIGINT (2), SIGWINCH (28), SIGBREAK (21).
        match lean {
            1 => 1,            // SIGHUP (CTRL_CLOSE_EVENT)
            2 => libc::SIGINT, // SIGINT (CTRL_C_EVENT)
            6 => libc::SIGABRT,
            15 => libc::SIGTERM,
            28 => 28, // SIGWINCH
            _ => 0,
        }
    }
}

/// `Std.Internal.UV.Signal.mk (signum : Int32) (repeating : Bool) : IO Signal`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_signal_mk(signum: u32, repeating: u8) -> lean_obj_res {
    unsafe {
        let lean_signum = signum as i32;
        let s = Box::into_raw(Box::new(SignalObj {
            uv: Signal::new(),
            promise: null_mut(),
            signum: signum_of(lean_signum),
            lean_signum,
            repeating: repeating != 0,
            received: false,
            state: State::Initial,
        }));
        let r = {
            let g = Guard::new();
            if super::event_loop::is_stopped() {
                crate::io::LEAN_UV_ESTOPPED
            } else {
                let rc = signal_ev::signal_init(g.lp(), s as *mut Signal);
                if rc == 0 {
                    g.lp().register_handle(s as *mut Handle);
                }
                rc
            }
        };
        if r != 0 {
            drop(Box::from_raw(s));
            return io_result_mk_uv_error(r);
        }
        let obj = lean_alloc_external(class(), s as *mut c_void);
        lean_mark_mt(obj);
        (*s).uv.handle.data = obj as *mut c_void;
        lean_io_result_mk_ok(obj)
    }
}

/// `Std.Internal.UV.Signal.next (signal : @& Signal) : IO (IO.Promise Int)`
///
/// # Safety
/// `obj` is a live signal object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_signal_next(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let s = obj_of(obj);
        // stays null when `stop` dropped this signal's promise
        let mut promise = null_mut();
        let mut result = 0;
        {
            let g = Guard::new();
            if super::event_loop::is_stopped() {
                return io_result_mk_uv_error(crate::io::LEAN_UV_ESTOPPED);
            }
            let mut setup = |promise: &mut *mut lean_object| {
                let p = mk_mt_promise();
                (*s).promise = p;
                (*s).state = State::Running;
                // the event loop keeps the signal alive while it runs
                lean_inc(obj);
                lean_inc(p);
                *promise = p;
                result = signal_ev::signal_start(
                    g.lp(),
                    s as *mut Signal,
                    handle_signal_event,
                    (*s).signum,
                    !(*s).repeating,
                );
                if result != 0 {
                    // a failed start must not leave the signal advertising a promise
                    (*s).state = State::Initial;
                    (*s).promise = null_mut();
                }
            };
            if (*s).repeating {
                match (*s).state {
                    State::Initial => setup(&mut promise),
                    State::Running => {
                        if promise_is_finished(s) {
                            if !(*s).promise.is_null() {
                                lean_dec((*s).promise);
                            } else {
                                // `cancel` released the loop's reference along with the promise
                                lean_inc(obj);
                            }
                            (*s).promise = mk_mt_promise();
                            if (*s).received {
                                (*s).received = false;
                                promise_resolve(
                                    mk_except_ok(lean_box((*s).lean_signum as u32 as usize)),
                                    (*s).promise,
                                );
                            }
                        }
                        promise = (*s).promise;
                        lean_inc(promise);
                    }
                    State::Finished => {
                        if !(*s).promise.is_null() {
                            promise = (*s).promise;
                            lean_inc(promise);
                        }
                    }
                }
            } else if (*s).state == State::Initial {
                setup(&mut promise);
            } else if (*s).state == State::Running && (*s).promise.is_null() {
                // still listening after a `cancel`, which released the loop's reference
                lean_inc(obj);
                promise = mk_mt_promise();
                (*s).promise = promise;
                lean_inc(promise);
            } else if !(*s).promise.is_null() {
                promise = (*s).promise;
                lean_inc(promise);
            }
        }
        if result != 0 {
            lean_dec(promise); // the structure does not own it
            lean_dec(promise); // and it is not returned
            lean_dec(obj);
            return io_result_mk_uv_error(result);
        }
        if promise.is_null() {
            promise = mk_mt_promise();
        }
        lean_io_result_mk_ok(promise)
    }
}

/// `Std.Internal.UV.Signal.stop (signal : @& Signal) : IO Unit`
///
/// # Safety
/// `obj` is a live signal object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_signal_stop(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let s = obj_of(obj);
        let mut promise = null_mut();
        {
            // locked so that a firing one-shot signal cannot finish it concurrently
            let g = Guard::new();
            if (*s).state == State::Running {
                signal_ev::signal_stop(g.lp(), s as *mut Signal);
                promise = (*s).promise;
                (*s).promise = null_mut();
                (*s).state = State::Finished;
            }
        }
        // after the unlock: dropping the last reference resolves the result with `none` and runs
        // `(sync := true)` continuations inline
        if !promise.is_null() {
            lean_dec(promise);
            // the loop holds a reference only while a promise is pending
            lean_dec(obj);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `Std.Internal.UV.Signal.cancel (signal : @& Signal) : IO Unit`
///
/// # Safety
/// `obj` is a live signal object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_signal_cancel(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let s = obj_of(obj);
        let mut promise = null_mut();
        {
            let _g = Guard::new();
            // the signal keeps listening, so one that arrives before the next `next` is not lost
            if (*s).state == State::Running && !(*s).promise.is_null() {
                promise = (*s).promise;
                (*s).promise = null_mut();
            }
        }
        if !promise.is_null() {
            lean_dec(promise);
            lean_dec(obj);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// Takes a pending signal's promise during `lean_uv_stop` (`signal_take_pending` of `signal.cpp`).
///
/// # Safety
/// Called under the event-loop lock; `h` is a live non-closing `SignalObj` handle.
pub(crate) unsafe fn take_pending(
    lp: &mut super::ev::Loop,
    h: *mut Handle,
    batch: &mut super::event_loop::FinalizeBatch,
) {
    unsafe {
        let s = h as *mut SignalObj;
        let obj = (*h).data as *mut lean_object;
        if (*s).state == State::Running {
            signal_ev::signal_stop(lp, s as *mut Signal);
            (*s).state = State::Finished;
            let p = core::mem::replace(&mut (*s).promise, null_mut());
            if !p.is_null() {
                if !promise_is_resolved(p) {
                    batch.promises.push(p);
                } else {
                    batch.release.push(p);
                }
                if !obj.is_null() {
                    batch.release.push(obj);
                }
            }
        }
    }
}

/// Stops a signal watcher during `lean_uv_stop_for_exit` so default signal actions return.
///
/// # Safety
/// Called under the event-loop lock; `h` is a live non-closing `SignalObj` handle.
pub(crate) unsafe fn stop_for_exit(lp: &mut super::ev::Loop, h: *mut Handle) {
    unsafe {
        signal_ev::signal_stop(lp, h as *mut Signal);
    }
}

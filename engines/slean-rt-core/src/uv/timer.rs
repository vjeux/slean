//! `Std.Internal.UV.Timer`: one-shot and repeating timers whose ticks resolve promises. Ported from
//! `src/runtime/uv/timer.cpp` (Lean 4, Apache 2.0).
//!
//! `promise` may be null in any state: `stop` leaves a finished timer without one, and a tick or
//! `cancel` leaves a repeating timer running without one. The event loop holds a reference to the
//! timer object exactly while it is running with a non-null `promise`.

use super::ev::{Handle, Timer};
use super::event_loop::Guard;
use super::{mk_except_ok, mk_mt_promise, promise_resolve};
use crate::abi;
use crate::lean::*;
use core::ffi::c_void;
use core::ptr::null_mut;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Initial,
    Running,
    Finished,
}

#[repr(C)]
struct TimerObj {
    uv: Timer,
    promise: *mut lean_object,
    timeout: u64,
    repeating: bool,
    state: State,
}

static CLASS: OnceLock<usize> = OnceLock::new();

/// # Safety
/// Called by the runtime once, as the external object holding the `TimerObj` `p` dies.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    unsafe {
        if p.is_null() {
            return;
        }
        let t = p as *mut TimerObj;
        let promise;
        {
            // A repeating timer without a pending promise may still be running, so the handle is
            // closed under the loop lock its callback runs under.
            let g = Guard::new();
            // The Lean object is being freed: the close callback gets the struct instead.
            (*t).uv.handle.data = t as *mut c_void;
            let h = t as *mut Handle;
            g.lp()
                .close(h, Some(free_on_close), |lp| lp.timer_stop(t as *mut Timer));
            promise = (*t).promise;
        }
        if !promise.is_null() {
            lean_dec(promise);
        }
    }
}

/// # Safety
/// `h` is a closed timer handle whose `data` is its boxed `TimerObj` (set by `finalize`), freed
/// here once.
unsafe fn free_on_close(h: *mut Handle) {
    unsafe { drop(Box::from_raw((*h).data as *mut TimerObj)) }
}

/// # Safety
/// `p` is a live `TimerObj` and `f` a live closure (borrowed).
unsafe extern "C-unwind" fn foreach(p: *mut c_void, f: b_lean_obj_arg) {
    unsafe {
        let promise = (*(p as *mut TimerObj)).promise;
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
/// `o` is a live timer object (an external object of this module's class).
#[inline]
unsafe fn obj_of(o: b_lean_obj_arg) -> *mut TimerObj {
    unsafe { lean_get_external_data(o) as *mut TimerObj }
}

/// # Safety
/// `p` is a live promise object (borrowed).
pub(crate) unsafe fn promise_is_resolved(p: b_lean_obj_arg) -> bool {
    unsafe {
        crate::task::lean_io_get_task_state_core((*lean_to_promise(p)).m_result as *mut lean_object)
            == LEAN_TASK_STATE_FINISHED
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a running timer whose `data` is its live Lean object
/// (holding the loop's reference).
unsafe fn handle_timer_event(t: *mut Timer) {
    unsafe {
        let obj = (*t).handle.data as *mut lean_object;
        let timer = obj_of(obj);
        if (*timer).repeating {
            // A tick without a promise is dropped.
            if !(*timer).promise.is_null() {
                // The field's reference moves to `promise`, and the loop's reference is released
                // with it; `next` takes both again.
                let promise = (*timer).promise;
                (*timer).promise = null_mut();
                lean_dec(obj);
                // The timer may be freed by now.
                if !promise_is_resolved(promise) {
                    promise_resolve(mk_except_ok(lean_box(0)), promise);
                }
                lean_dec(promise);
            }
        } else {
            (*super::event_loop::loop_ptr()).timer_stop(t);
            (*timer).state = State::Finished;
            let promise = (*timer).promise;
            if !promise.is_null() {
                lean_inc(promise);
            }
            // The loop does not need to keep the timer alive anymore.
            lean_dec(obj);
            if !promise.is_null() {
                if !promise_is_resolved(promise) {
                    promise_resolve(mk_except_ok(lean_box(0)), promise);
                }
                lean_dec(promise);
            }
        }
    }
}

/// `Std.Internal.UV.Timer.mk (timeout : UInt64) (repeating : Bool) : IO Timer`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_timer_mk(timeout: u64, repeating: u8) -> lean_obj_res {
    unsafe {
        let repeating = repeating != 0;
        let t = Box::into_raw(Box::new(TimerObj {
            uv: Timer::new(),
            promise: null_mut(),
            // a repeat period of 0 would make a one-shot timer
            timeout: if repeating && timeout == 0 {
                1
            } else {
                timeout
            },
            repeating,
            state: State::Initial,
        }));
        let obj = {
            let g = Guard::new();
            if super::event_loop::is_stopped() {
                drop(Box::from_raw(t));
                return super::io_result_mk_uv_error(crate::io::LEAN_UV_ESTOPPED);
            }
            let obj = lean_alloc_external(class(), t as *mut c_void);
            lean_mark_mt(obj);
            (*t).uv.handle.data = obj as *mut c_void;
            g.lp().register_handle(t as *mut Handle);
            obj
        };
        lean_io_result_mk_ok(obj)
    }
}

/// `Std.Internal.UV.Timer.next (timer : @& Timer) : IO (IO.Promise Unit)`
///
/// # Safety
/// `obj` is a live timer object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_timer_next(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let timer = obj_of(obj);
        // Stays null when `stop` dropped this timer's promise.
        let mut promise = null_mut();
        {
            let g = Guard::new();
            if super::event_loop::is_stopped() {
                return super::io_result_mk_uv_error(crate::io::LEAN_UV_ESTOPPED);
            }
            let setup = |promise: &mut *mut lean_object| {
                let p = mk_mt_promise();
                (*timer).promise = p;
                (*timer).state = State::Running;
                // The event loop keeps the timer alive while it runs.
                lean_inc(obj);
                lean_inc(p);
                let (timeout, repeat) = if (*timer).repeating {
                    (0, (*timer).timeout)
                } else {
                    ((*timer).timeout, 0)
                };
                g.lp()
                    .timer_start(timer as *mut Timer, handle_timer_event, timeout, repeat);
                *promise = p;
            };
            if (*timer).repeating {
                match (*timer).state {
                    State::Initial => setup(&mut promise),
                    State::Running => {
                        if (*timer).promise.is_null() || promise_is_resolved((*timer).promise) {
                            if !(*timer).promise.is_null() {
                                lean_dec((*timer).promise);
                            } else {
                                // A tick or `cancel` released the loop's reference with the promise.
                                lean_inc(obj);
                            }
                            (*timer).promise = mk_mt_promise();
                        }
                        promise = (*timer).promise;
                        lean_inc(promise);
                    }
                    State::Finished => {
                        if !(*timer).promise.is_null() {
                            promise = (*timer).promise;
                            lean_inc(promise);
                        }
                    }
                }
            } else if (*timer).state == State::Initial {
                setup(&mut promise);
            } else if !(*timer).promise.is_null() {
                promise = (*timer).promise;
                lean_inc(promise);
            }
        }
        if promise.is_null() {
            // `stop` dropped this timer's promise: the fresh one is never resolved, as documented on
            // `next`.
            promise = mk_mt_promise();
        }
        lean_io_result_mk_ok(promise)
    }
}

/// `Std.Internal.UV.Timer.reset (timer : @& Timer) : IO Unit`
///
/// # Safety
/// `obj` is a live timer object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_timer_reset(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let timer = obj_of(obj);
        {
            let g = Guard::new();
            if (*timer).state == State::Running {
                let t = timer as *mut Timer;
                g.lp().timer_stop(t);
                let repeat = if (*timer).repeating {
                    (*timer).timeout
                } else {
                    0
                };
                g.lp()
                    .timer_start(t, handle_timer_event, (*timer).timeout, repeat);
            }
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `Std.Internal.UV.Timer.stop (timer : @& Timer) : IO Unit`
///
/// # Safety
/// `obj` is a live timer object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_timer_stop(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let timer = obj_of(obj);
        let mut promise = null_mut();
        {
            let g = Guard::new();
            if (*timer).state == State::Running {
                g.lp().timer_stop(timer as *mut Timer);
                promise = (*timer).promise;
                (*timer).promise = null_mut();
                (*timer).state = State::Finished;
            }
        }
        // Released after the state change and outside the lock, since dropping the last reference
        // runs continuations inline, which may re-enter this handle.
        if !promise.is_null() {
            lean_dec(promise);
            // The loop holds a reference only while a promise is pending.
            lean_dec(obj);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `Std.Internal.UV.Timer.cancel (timer : @& Timer) : IO Unit`
///
/// # Safety
/// `obj` is a live timer object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_timer_cancel(obj: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let timer = obj_of(obj);
        let mut promise = null_mut();
        {
            let g = Guard::new();
            if (*timer).state == State::Running && !(*timer).promise.is_null() {
                promise = (*timer).promise;
                (*timer).promise = null_mut();
                // A repeating timer keeps running, but the loop stops keeping it alive.
                if !(*timer).repeating {
                    g.lp().timer_stop(timer as *mut Timer);
                    (*timer).state = State::Initial;
                }
            }
        }
        if !promise.is_null() {
            lean_dec(promise);
            lean_dec(obj);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// Takes a pending timer's promise during `lean_uv_stop` (`timer_take_pending` of `timer.cpp`).
///
/// # Safety
/// Called under the event-loop lock; `h` is a live non-closing `TimerObj` handle.
pub(crate) unsafe fn take_pending(
    lp: &mut super::ev::Loop,
    h: *mut Handle,
    batch: &mut super::event_loop::FinalizeBatch,
) {
    unsafe {
        let t = h as *mut TimerObj;
        let obj = (*h).data as *mut lean_object;
        if (*t).state == State::Running {
            lp.timer_stop(t as *mut Timer);
            (*t).state = State::Finished;
            let p = core::mem::replace(&mut (*t).promise, null_mut());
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

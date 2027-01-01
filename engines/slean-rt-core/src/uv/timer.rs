//! `Std.Internal.UV.Timer`: one-shot and repeating timers whose ticks resolve promises. Ported from
//! `src/runtime/uv/timer.cpp` (Lean 4, Apache 2.0).
//!
//! `promise` may be null in any state: `stop` leaves a finished timer without one, and a tick or
//! `cancel` leaves a repeating timer running without one. The event loop holds a reference to the
//! timer object exactly while it is running with a non-null `promise`.

use super::ev::{Handle, Timer};
use super::event_loop::{Guard, here};
use super::{mk_mt_promise, promise_resolve};
use crate::abi;
use crate::frame::{AsObj, Borrowed, Owned};
use crate::lean::*;
use core::ffi::c_void;
use core::ptr::null_mut;
use slean_base::sync::OnceLock;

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

pub(super) static CLASS: OnceLock<usize> = OnceLock::new();

/// # Safety
/// Called by the runtime once, as the external object holding the `TimerObj` `p` dies.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    unsafe {
        let t = p as *mut TimerObj;
        let promise;
        {
            // A repeating timer without a pending promise may still be running, so the handle is
            // closed under the loop lock its callback runs under.
            let g = Guard::new();
            promise = (*t).promise;
            // The Lean object is being freed: the close callback gets the struct instead.
            (*t).uv.handle.data = t as *mut c_void;
            let h = t as *mut Handle;
            if here() {
                // (it may be this timer's own callback that runs)
                g.lp()
                    .close(h, Some(free_on_close), |lp| lp.timer_stop(t as *mut Timer));
            } else {
                // spec 010 FR98: the loop's thread is in no callback now, and nobody else has the timer
                g.lp().timer_stop(t as *mut Timer);
                free_on_close(h);
            }
        }
        if !promise.is_null() {
            lean_dec(promise);
        }
    }
}

/// # Safety
/// `h` is a timer handle that the loop has no more, whose `data` is its boxed `TimerObj` (set by `finalize`), freed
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
                    promise_resolve(lean_box(0), promise);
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
                    promise_resolve(lean_box(0), promise);
                }
                lean_dec(promise);
            }
        }
    }
}

/// spec 003 FR19: a borrowed timer object (an external object of this module's class) and its
/// `TimerObj`, whose operations each run under the loop's lock; the event loop holds a reference to
/// the object exactly while it runs with a pending promise (the module's invariant).
#[derive(Clone, Copy)]
struct TimerRef<'a> {
    obj: Borrowed<'a>,
    t: *mut TimerObj,
}

impl<'a> TimerRef<'a> {
    /// The timer `obj` names.
    fn of(obj: Borrowed<'a>) -> TimerRef<'a> {
        let t = obj.external_data(class()).expect("a Std.Internal.UV.Timer") as *mut TimerObj;
        TimerRef { obj, t }
    }

    /// A new timer object of `timeout` milliseconds, repeating or not, not started.
    fn make(timeout: u64, repeating: bool) -> Owned {
        // SAFETY: a fresh boxed `TimerObj` owned by a fresh external object of this module's class
        // (its finalizer closes the handle and frees the box), marked multi-threaded since the loop
        // thread reaches it, its handle naming it.
        unsafe {
            let t = Box::into_raw(Box::new(TimerObj {
                uv: Timer::new(),
                promise: null_mut(),
                // v4.35.0 passes `timeout` directly as repeat (0 acts as one-shot).
                timeout,
                repeating,
                state: State::Initial,
            }));
            let obj = lean_alloc_external(class(), t as *mut c_void);
            lean_mark_mt(obj);
            (*t).uv.handle.data = obj as *mut c_void;
            Owned::from_raw(obj)
        }
    }

    /// The object, its reference count moved for the loop.
    fn raw(self) -> *mut lean_object {
        self.obj.obj()
    }

    /// `next`: the promise of the next tick, the timer started if it was not.
    fn next(self) -> Owned {
        let (timer, obj) = (self.t, self.raw());
        // SAFETY: the live timer's fields, read and written under the loop's lock; the loop takes a
        // reference to the object when it starts holding the pending promise (module invariant);
        // the promise returned is a new reference.
        unsafe {
            // Stays null when `stop` dropped this timer's promise.
            let mut promise = null_mut();
            {
                let g = Guard::new();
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
                    g.lp().update_time();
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
                                    // A tick or `cancel` released the loop's reference with the
                                    // promise.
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
                // `stop` dropped this timer's promise: the fresh one is never resolved, as documented
                // on `next`.
                promise = mk_mt_promise();
            }
            Owned::from_raw(promise)
        }
    }

    /// `reset`: a running timer started over from now.
    fn reset(self) {
        let timer = self.t;
        // SAFETY: the live timer's fields and handle, under the loop's lock.
        unsafe {
            let g = Guard::new();
            if (*timer).state == State::Running {
                let t = timer as *mut Timer;
                g.lp().timer_stop(t);
                let repeat = if (*timer).repeating {
                    (*timer).timeout
                } else {
                    0
                };
                g.lp().update_time();
                g.lp()
                    .timer_start(t, handle_timer_event, (*timer).timeout, repeat);
            }
        }
    }

    /// `stop`: a running timer stopped, its promise dropped (never resolved).
    fn stop(self) {
        let (timer, obj) = (self.t, self.raw());
        // SAFETY: the live timer's fields and handle, under the loop's lock; the promise and the
        // loop's reference to the object, released after the state change and outside the lock,
        // since dropping the last reference runs continuations inline, which may re-enter this
        // handle.
        unsafe {
            let mut promise = null_mut();
            let mut had_loop_ref = false;
            {
                let g = Guard::new();
                // v4.35.0 drops the promise in any state, and a timer that never ran stays startable.
                if (*timer).state == State::Running {
                    g.lp().timer_stop(timer as *mut Timer);
                    had_loop_ref = !(*timer).promise.is_null();
                    (*timer).state = State::Finished;
                }
                if !(*timer).promise.is_null() {
                    promise = (*timer).promise;
                    (*timer).promise = null_mut();
                }
            }
            if !promise.is_null() {
                lean_dec(promise);
            }
            if had_loop_ref {
                // The loop holds a reference only while running with a pending promise.
                lean_dec(obj);
            }
        }
    }

    /// `cancel`: a pending promise dropped; a one-shot timer stopped (back to its initial state), a
    /// repeating one left running without it.
    fn cancel(self) {
        let (timer, obj) = (self.t, self.raw());
        // SAFETY: as `stop`.
        unsafe {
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
        }
    }
}

/// `Std.Internal.UV.Timer.mk (timeout : UInt64) (repeating : Bool) : IO Timer`
#[abi(frame)]
pub fn lean_uv_timer_mk(timeout: u64, repeating: u8) -> Owned {
    crate::observe::outside();
    Owned::io_ok(TimerRef::make(timeout, repeating != 0))
}

/// `Std.Internal.UV.Timer.next (timer : @& Timer) : IO (IO.Promise Unit)`
#[abi(frame)]
pub fn lean_uv_timer_next(obj: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    Owned::io_ok(TimerRef::of(obj).next())
}

/// `Std.Internal.UV.Timer.reset (timer : @& Timer) : IO Unit`
#[abi(frame)]
pub fn lean_uv_timer_reset(obj: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    TimerRef::of(obj).reset();
    Owned::io_unit()
}

/// `Std.Internal.UV.Timer.stop (timer : @& Timer) : IO Unit`
#[abi(frame)]
pub fn lean_uv_timer_stop(obj: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    TimerRef::of(obj).stop();
    Owned::io_unit()
}

/// `Std.Internal.UV.Timer.cancel (timer : @& Timer) : IO Unit`
#[abi(frame)]
pub fn lean_uv_timer_cancel(obj: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    TimerRef::of(obj).cancel();
    Owned::io_unit()
}

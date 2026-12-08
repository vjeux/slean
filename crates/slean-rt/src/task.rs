//! Tasks and promises.
//!
//! This first version has no task manager: like Lean's runtime when it runs without one
//! (`lean_init_task_manager_using(0)`), `Task.spawn` and `Task.map` run their closure immediately
//! and every task is created finished. The threaded task manager (Lean's `task_manager` in
//! `src/runtime/object.cpp`, Apache 2.0) replaces it behind the same functions.

use crate::lean::*;
use core::ffi::c_void;
use core::sync::atomic::{AtomicPtr, Ordering};

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_init_task_manager() {}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_init_task_manager_using(_num_workers: u32) {}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_finalize_task_manager() {}

unsafe fn alloc_task_value(v: lean_obj_arg) -> *mut lean_task_object {
    unsafe {
        let o = lean_alloc_small_object(core::mem::size_of::<lean_task_object>() as u32);
        lean_set_st_header(o, LeanTask as u32, 0);
        let t = lean_to_task(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(v));
        (&raw mut (*t).m_imp).write(AtomicPtr::new(core::ptr::null_mut()));
        t
    }
}

unsafe fn free_task(t: *mut lean_task_object) {
    unsafe {
        let imp = (*t).m_imp.load(Ordering::Relaxed);
        if !imp.is_null() {
            lean_free_small_object(imp as *mut lean_object);
        }
        lean_free_small_object(t as *mut lean_object);
    }
}

pub(crate) unsafe fn deactivate_task(t: *mut lean_task_object) {
    unsafe {
        let v = (*t).m_value.load(Ordering::Acquire);
        if !v.is_null() {
            lean_dec(v);
        }
        free_task(t);
    }
}

pub(crate) unsafe fn deactivate_promise(_p: *mut lean_promise_object) {
    lean_internal_panic(c"slean-rt: promises need the task manager (not implemented yet)".as_ptr());
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_task_pure(a: lean_obj_arg) -> lean_obj_res {
    unsafe { alloc_task_value(a) as lean_obj_res }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_task_spawn_core(
    c: lean_obj_arg,
    _prio: u32,
    _keep_alive: bool,
) -> lean_obj_res {
    unsafe { lean_task_pure(lean_apply_1(c, lean_box(0))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_task_map_core(
    f: lean_obj_arg,
    t: lean_obj_arg,
    _prio: u32,
    _sync: bool,
    _keep_alive: bool,
) -> lean_obj_res {
    unsafe { lean_task_pure(lean_apply_1(f, lean_task_get_own(t))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_task_bind_core(
    x: lean_obj_arg,
    f: lean_obj_arg,
    _prio: u32,
    _sync: bool,
    _keep_alive: bool,
) -> lean_obj_res {
    unsafe { lean_apply_1(f, lean_task_get_own(x)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_task_get(t: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { (*lean_to_task(t)).m_value.load(Ordering::Acquire) }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_check_canceled_core() -> bool {
    false
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_cancel_core(_t: b_lean_obj_arg) {}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_get_task_state_core(_t: b_lean_obj_arg) -> u8 {
    LEAN_TASK_STATE_FINISHED
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_wait_any_core(task_list: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_ctor_get(task_list, 0) }
}

// ---------------------------------------------------------------------------------------------
// IO wrappers (`src/runtime/io.cpp`)

unsafe extern "C-unwind" fn io_as_task_fn(act: lean_obj_arg, _w: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_apply_1(act, lean_io_mk_world()) }
}

unsafe extern "C-unwind" fn io_bind_task_fn(f: lean_obj_arg, a: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_apply_2(f, a, lean_io_mk_world()) }
}

/// `asTask {α : Type} (act : BaseIO α) (prio : Nat) : BaseIO (Task α)`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_as_task(
    act: lean_obj_arg,
    prio: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let c = lean_alloc_closure(io_as_task_fn as *mut c_void, 2, 1);
        lean_closure_set(c, 0, act);
        lean_task_spawn_core(c, lean_unbox(prio) as u32, true)
    }
}

/// `mapTask (f : α → BaseIO β) (t : Task α) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_map_task(
    f: lean_obj_arg,
    t: lean_obj_arg,
    prio: lean_obj_arg,
    sync: u8,
) -> lean_obj_res {
    unsafe {
        let c = lean_alloc_closure(io_bind_task_fn as *mut c_void, 2, 1);
        lean_closure_set(c, 0, f);
        lean_task_map_core(c, t, lean_unbox(prio) as u32, sync != 0, true)
    }
}

/// `bindTask (t : Task α) (f : α → BaseIO (Task β)) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_bind_task(
    t: lean_obj_arg,
    f: lean_obj_arg,
    prio: lean_obj_arg,
    sync: u8,
) -> lean_obj_res {
    unsafe {
        let c = lean_alloc_closure(io_bind_task_fn as *mut c_void, 2, 1);
        lean_closure_set(c, 0, f);
        lean_task_bind_core(t, c, lean_unbox(prio) as u32, sync != 0, true)
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_check_canceled() -> u8 {
    lean_io_check_canceled_core() as u8
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_cancel(t: b_lean_obj_arg) -> lean_obj_res {
    lean_io_cancel_core(t);
    lean_box(0)
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_get_task_state(t: b_lean_obj_arg) -> u8 {
    lean_io_get_task_state_core(t)
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_wait(t: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_task_get_own(t) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_wait_any(task_list: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let t = lean_io_wait_any_core(task_list);
        let v = lean_task_get(t);
        lean_inc(v);
        v
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_promise_new() -> lean_obj_res {
    lean_internal_panic(
        c"`IO.Promise.new` called before the task manager is running; this typically happens when called (directly or transitively, e.g. via `IO.CancelToken.new`) from an `initialize` block. Construct lazily on first use instead."
            .as_ptr(),
    )
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_promise_resolve(
    _value: lean_obj_arg,
    _promise: b_lean_obj_arg,
) -> lean_obj_res {
    lean_internal_panic(c"slean-rt: promises need the task manager (not implemented yet)".as_ptr())
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_promise_result_opt(
    promise: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let t = (*lean_to_promise(promise)).m_result as lean_obj_res;
        lean_inc_ref(t);
        t
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_option_get_or_block(o: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(o) {
            let v = lean_ctor_get(o, 0);
            lean_inc(v);
            lean_dec(o);
            return v;
        }
        crate::object::lean_panic(
            c"PANIC: Promise.result!: promise has been dropped without ever being resolved"
                .as_ptr(),
            true,
        );
        loop {
            std::thread::sleep(std::time::Duration::from_secs(u64::MAX));
        }
    }
}

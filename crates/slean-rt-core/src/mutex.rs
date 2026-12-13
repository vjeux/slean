//! `Std.Mutex`, `Std.RecursiveMutex`, `Std.SharedMutex` and `Std.Condvar` primitives: external
//! objects wrapping pthread primitives (C++'s `std::mutex` & co. on Linux). Ported from
//! `src/runtime/mutex.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::lean::*;
use core::ffi::c_void;
use std::sync::OnceLock;

struct Classes {
    mutex: usize,
    recmutex: usize,
    sharedmutex: usize,
    condvar: usize,
}

static CLASSES: OnceLock<Classes> = OnceLock::new();

unsafe extern "C-unwind" fn mutex_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread mutex boxed by `new_mutex`, no longer
    // locked (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_mutex_destroy(p as *mut libc::pthread_mutex_t);
        drop(Box::from_raw(p as *mut libc::pthread_mutex_t));
    }
}

unsafe extern "C-unwind" fn rwlock_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread rwlock boxed by `lean_io_basesharedmutex_new`,
    // no longer held (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_rwlock_destroy(p as *mut libc::pthread_rwlock_t);
        drop(Box::from_raw(p as *mut libc::pthread_rwlock_t));
    }
}

unsafe extern "C-unwind" fn condvar_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread condvar boxed by `lean_io_condvar_new`, no
    // longer waited on (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_cond_destroy(p as *mut libc::pthread_cond_t);
        drop(Box::from_raw(p as *mut libc::pthread_cond_t));
    }
}

unsafe extern "C-unwind" fn noop_foreach(_: *mut c_void, _: b_lean_obj_arg) {}

fn classes() -> &'static Classes {
    CLASSES.get_or_init(|| Classes {
        mutex: lean_register_external_class(Some(mutex_finalizer), Some(noop_foreach)) as usize,
        recmutex: lean_register_external_class(Some(mutex_finalizer), Some(noop_foreach)) as usize,
        sharedmutex: lean_register_external_class(Some(rwlock_finalizer), Some(noop_foreach))
            as usize,
        condvar: lean_register_external_class(Some(condvar_finalizer), Some(noop_foreach)) as usize,
    })
}

unsafe fn new_mutex(recursive: bool) -> *mut libc::pthread_mutex_t {
    // SAFETY: a boxed zeroed mutex that `pthread_mutex_init` initializes, with a local attribute
    // initialized before use and destroyed after.
    unsafe {
        let m = Box::into_raw(Box::new(core::mem::zeroed::<libc::pthread_mutex_t>()));
        let mut attr: libc::pthread_mutexattr_t = core::mem::zeroed();
        libc::pthread_mutexattr_init(&mut attr);
        if recursive {
            libc::pthread_mutexattr_settype(&mut attr, libc::PTHREAD_MUTEX_RECURSIVE);
        }
        libc::pthread_mutex_init(m, &attr);
        libc::pthread_mutexattr_destroy(&mut attr);
        m
    }
}

#[inline(always)]
unsafe fn data<T>(o: b_lean_obj_arg) -> *mut T {
    // SAFETY: `o` is a borrowed external object (the caller's contract), whose data pointer reads.
    unsafe { lean_get_external_data(o) as *mut T }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_new() -> lean_obj_res {
    // SAFETY: a fresh external object of the mutex class owning a newly initialized mutex.
    unsafe {
        lean_alloc_external(
            classes().mutex as *mut lean_external_class,
            new_mutex(false) as *mut c_void,
        )
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_lock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex` or `Std.RecursiveMutex` (an external object of
    // that class), its data the mutex its `_new` initialized.
    unsafe { libc::pthread_mutex_lock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_try_lock(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basemutex_lock`.
    unsafe { (libc::pthread_mutex_trylock(data(m)) == 0) as u8 }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_unlock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex` or `Std.RecursiveMutex` (an external object of
    // that class), its data the mutex its `_new` initialized.
    unsafe { libc::pthread_mutex_unlock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_new() -> lean_obj_res {
    // SAFETY: a boxed zeroed condvar that `pthread_cond_init` initializes, owned by a fresh
    // external object of the condvar class.
    unsafe {
        let c = Box::into_raw(Box::new(core::mem::zeroed::<libc::pthread_cond_t>()));
        libc::pthread_cond_init(c, core::ptr::null());
        lean_alloc_external(
            classes().condvar as *mut lean_external_class,
            c as *mut c_void,
        )
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_wait(
    c: b_lean_obj_arg,
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `c` and `m` are a borrowed `Std.Condvar` and the `Std.Mutex` the caller holds
    // (external objects of those classes), their data initialized by their `_new`.
    unsafe { libc::pthread_cond_wait(data(c), data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_notify_one(c: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `c` is a borrowed `Std.Condvar` (an external object of that class), its data the
    // condvar `lean_io_condvar_new` initialized.
    unsafe { libc::pthread_cond_signal(data(c)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_notify_all(c: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `c` is a borrowed `Std.Condvar` (an external object of that class), its data the
    // condvar `lean_io_condvar_new` initialized.
    unsafe { libc::pthread_cond_broadcast(data(c)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_new() -> lean_obj_res {
    // SAFETY: a fresh external object of the recursive-mutex class owning a newly initialized
    // recursive mutex.
    unsafe {
        lean_alloc_external(
            classes().recmutex as *mut lean_external_class,
            new_mutex(true) as *mut c_void,
        )
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_lock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex` or `Std.RecursiveMutex` (an external object of
    // that class), its data the mutex its `_new` initialized.
    unsafe { libc::pthread_mutex_lock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_try_lock(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_baserecmutex_lock`.
    unsafe { (libc::pthread_mutex_trylock(data(m)) == 0) as u8 }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_unlock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex` or `Std.RecursiveMutex` (an external object of
    // that class), its data the mutex its `_new` initialized.
    unsafe { libc::pthread_mutex_unlock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_new() -> lean_obj_res {
    // SAFETY: a boxed zeroed rwlock that `pthread_rwlock_init` initializes, owned by a fresh
    // external object of the shared-mutex class.
    unsafe {
        let l = Box::into_raw(Box::new(core::mem::zeroed::<libc::pthread_rwlock_t>()));
        libc::pthread_rwlock_init(l, core::ptr::null());
        lean_alloc_external(
            classes().sharedmutex as *mut lean_external_class,
            l as *mut c_void,
        )
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_write(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex` (an external object of that class), its data
    // the rwlock `lean_io_basesharedmutex_new` initialized.
    unsafe { libc::pthread_rwlock_wrlock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_try_write(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basesharedmutex_write`.
    unsafe { (libc::pthread_rwlock_trywrlock(data(m)) == 0) as u8 }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_unlock_write(
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex` (an external object of that class), its data
    // the rwlock `lean_io_basesharedmutex_new` initialized.
    unsafe { libc::pthread_rwlock_unlock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_read(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex` (an external object of that class), its data
    // the rwlock `lean_io_basesharedmutex_new` initialized.
    unsafe { libc::pthread_rwlock_rdlock(data(m)) };
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_try_read(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basesharedmutex_read`.
    unsafe { (libc::pthread_rwlock_tryrdlock(data(m)) == 0) as u8 }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_unlock_read(
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex` (an external object of that class), its data
    // the rwlock `lean_io_basesharedmutex_new` initialized.
    unsafe { libc::pthread_rwlock_unlock(data(m)) };
    lean_box(0)
}

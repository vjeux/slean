//! `Std.Mutex`, `Std.RecursiveMutex`, `Std.SharedMutex` and `Std.Condvar` primitives: external
//! objects wrapping pthread primitives on Unix and Win32 `SRWLOCK` / `CRITICAL_SECTION` /
//! `CONDITION_VARIABLE` on Windows. Ported from `src/runtime/mutex.cpp` (Lean 4, Apache 2.0).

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

#[cfg(unix)]
unsafe extern "C-unwind" fn mutex_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread mutex boxed by `new_mutex`, no longer
    // locked (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_mutex_destroy(p as *mut libc::pthread_mutex_t);
        drop(Box::from_raw(p as *mut libc::pthread_mutex_t));
    }
}

#[cfg(unix)]
unsafe extern "C-unwind" fn rwlock_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread rwlock boxed by `lean_io_basesharedmutex_new`,
    // no longer held (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_rwlock_destroy(p as *mut libc::pthread_rwlock_t);
        drop(Box::from_raw(p as *mut libc::pthread_rwlock_t));
    }
}

#[cfg(unix)]
unsafe extern "C-unwind" fn condvar_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a pthread condvar boxed by `lean_io_condvar_new`, no
    // longer waited on (its object is being freed), destroyed then unboxed once.
    unsafe {
        libc::pthread_cond_destroy(p as *mut libc::pthread_cond_t);
        drop(Box::from_raw(p as *mut libc::pthread_cond_t));
    }
}

#[cfg(windows)]
unsafe extern "C-unwind" fn srwlock_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a boxed `SRWLOCK` (needs no OS destroy), unboxed once.
    unsafe {
        drop(Box::from_raw(
            p as *mut windows_sys::Win32::System::Threading::SRWLOCK,
        ));
    }
}

#[cfg(windows)]
unsafe extern "C-unwind" fn recmutex_finalizer(p: *mut c_void) {
    use windows_sys::Win32::System::Threading::{CRITICAL_SECTION, DeleteCriticalSection};
    // SAFETY: the external object's data: a boxed initialized `CRITICAL_SECTION`, no longer held,
    // deleted then unboxed once.
    unsafe {
        DeleteCriticalSection(p as *mut CRITICAL_SECTION);
        drop(Box::from_raw(p as *mut CRITICAL_SECTION));
    }
}

#[cfg(windows)]
unsafe extern "C-unwind" fn condvar_finalizer(p: *mut c_void) {
    // SAFETY: the external object's data: a boxed `CONDITION_VARIABLE` (needs no OS destroy),
    // unboxed once.
    unsafe {
        drop(Box::from_raw(
            p as *mut windows_sys::Win32::System::Threading::CONDITION_VARIABLE,
        ));
    }
}

unsafe extern "C-unwind" fn noop_foreach(_: *mut c_void, _: b_lean_obj_arg) {}

fn classes() -> &'static Classes {
    #[cfg(unix)]
    let (m_fin, rm_fin, sm_fin) = (
        mutex_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
        mutex_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
        rwlock_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
    );
    #[cfg(windows)]
    let (m_fin, rm_fin, sm_fin) = (
        srwlock_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
        recmutex_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
        srwlock_finalizer as unsafe extern "C-unwind" fn(*mut c_void),
    );
    CLASSES.get_or_init(|| Classes {
        mutex: lean_register_external_class(Some(m_fin), Some(noop_foreach)) as usize,
        recmutex: lean_register_external_class(Some(rm_fin), Some(noop_foreach)) as usize,
        sharedmutex: lean_register_external_class(Some(sm_fin), Some(noop_foreach)) as usize,
        condvar: lean_register_external_class(Some(condvar_finalizer), Some(noop_foreach)) as usize,
    })
}

#[cfg(unix)]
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
        #[cfg(unix)]
        let ptr = new_mutex(false) as *mut c_void;
        #[cfg(windows)]
        let ptr = Box::into_raw(Box::new(
            windows_sys::Win32::System::Threading::SRWLOCK_INIT,
        )) as *mut c_void;
        lean_alloc_external(classes().mutex as *mut lean_external_class, ptr)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_lock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex` (an external object of that class), its data the mutex
    // its `_new` initialized.
    unsafe {
        #[cfg(unix)]
        libc::pthread_mutex_lock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::AcquireSRWLockExclusive(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_try_lock(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basemutex_lock`.
    unsafe {
        #[cfg(unix)]
        {
            (libc::pthread_mutex_trylock(data(m)) == 0) as u8
        }
        #[cfg(windows)]
        {
            windows_sys::Win32::System::Threading::TryAcquireSRWLockExclusive(data(m)) as u8
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basemutex_unlock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.Mutex`, its data the mutex its `_new` initialized.
    unsafe {
        #[cfg(unix)]
        libc::pthread_mutex_unlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::ReleaseSRWLockExclusive(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_new() -> lean_obj_res {
    // SAFETY: a boxed zeroed condvar initialized and owned by a fresh external object of the
    // condvar class.
    unsafe {
        #[cfg(unix)]
        let ptr = {
            let c = Box::into_raw(Box::new(core::mem::zeroed::<libc::pthread_cond_t>()));
            libc::pthread_cond_init(c, core::ptr::null());
            c as *mut c_void
        };
        #[cfg(windows)]
        let ptr = Box::into_raw(Box::new(
            windows_sys::Win32::System::Threading::CONDITION_VARIABLE_INIT,
        )) as *mut c_void;
        lean_alloc_external(classes().condvar as *mut lean_external_class, ptr)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_wait(
    c: b_lean_obj_arg,
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `c` and `m` are a borrowed `Std.Condvar` and the `Std.Mutex` the caller holds
    // (external objects of those classes), their data initialized by their `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_cond_wait(data(c), data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::SleepConditionVariableSRW(
            data(c),
            data(m),
            windows_sys::Win32::System::Threading::INFINITE,
            0,
        );
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_notify_one(c: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `c` is a borrowed `Std.Condvar`, its data initialized by `lean_io_condvar_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_cond_signal(data(c));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::WakeConditionVariable(data(c));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_condvar_notify_all(c: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `c` is a borrowed `Std.Condvar`, its data initialized by `lean_io_condvar_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_cond_broadcast(data(c));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::WakeAllConditionVariable(data(c));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_new() -> lean_obj_res {
    // SAFETY: a fresh external object of the recursive-mutex class owning a newly initialized
    // recursive mutex.
    unsafe {
        #[cfg(unix)]
        let ptr = new_mutex(true) as *mut c_void;
        #[cfg(windows)]
        let ptr = {
            use windows_sys::Win32::System::Threading::{
                CRITICAL_SECTION, InitializeCriticalSection,
            };
            let cs = Box::into_raw(Box::new(core::mem::zeroed::<CRITICAL_SECTION>()));
            InitializeCriticalSection(cs);
            cs as *mut c_void
        };
        lean_alloc_external(classes().recmutex as *mut lean_external_class, ptr)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_lock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.RecursiveMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_mutex_lock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::EnterCriticalSection(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_try_lock(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_baserecmutex_lock`.
    unsafe {
        #[cfg(unix)]
        {
            (libc::pthread_mutex_trylock(data(m)) == 0) as u8
        }
        #[cfg(windows)]
        {
            (windows_sys::Win32::System::Threading::TryEnterCriticalSection(data(m)) != 0) as u8
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_baserecmutex_unlock(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.RecursiveMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_mutex_unlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::LeaveCriticalSection(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_new() -> lean_obj_res {
    // SAFETY: a boxed initialized rwlock owned by a fresh external object of the shared-mutex class.
    unsafe {
        #[cfg(unix)]
        let ptr = {
            let l = Box::into_raw(Box::new(core::mem::zeroed::<libc::pthread_rwlock_t>()));
            libc::pthread_rwlock_init(l, core::ptr::null());
            l as *mut c_void
        };
        #[cfg(windows)]
        let ptr = Box::into_raw(Box::new(
            windows_sys::Win32::System::Threading::SRWLOCK_INIT,
        )) as *mut c_void;
        lean_alloc_external(classes().sharedmutex as *mut lean_external_class, ptr)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_write(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_rwlock_wrlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::AcquireSRWLockExclusive(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_try_write(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basesharedmutex_write`.
    unsafe {
        #[cfg(unix)]
        {
            (libc::pthread_rwlock_trywrlock(data(m)) == 0) as u8
        }
        #[cfg(windows)]
        {
            windows_sys::Win32::System::Threading::TryAcquireSRWLockExclusive(data(m)) as u8
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_unlock_write(
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_rwlock_unlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::ReleaseSRWLockExclusive(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_read(m: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_rwlock_rdlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::AcquireSRWLockShared(data(m));
    }
    lean_box(0)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_try_read(m: b_lean_obj_arg) -> u8 {
    // SAFETY: as `lean_io_basesharedmutex_read`.
    unsafe {
        #[cfg(unix)]
        {
            (libc::pthread_rwlock_tryrdlock(data(m)) == 0) as u8
        }
        #[cfg(windows)]
        {
            windows_sys::Win32::System::Threading::TryAcquireSRWLockShared(data(m)) as u8
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_basesharedmutex_unlock_read(
    m: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `m` is a borrowed `Std.SharedMutex`, its data initialized by `_new`.
    unsafe {
        #[cfg(unix)]
        libc::pthread_rwlock_unlock(data(m));
        #[cfg(windows)]
        windows_sys::Win32::System::Threading::ReleaseSRWLockShared(data(m));
    }
    lean_box(0)
}

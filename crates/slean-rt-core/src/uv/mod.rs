//! `Std.Internal.UV`: Lean's bindings of event-loop IO (timers, signals, TCP, UDP, DNS) and system
//! information, ported from `src/runtime/uv/*.cpp` (Lean 4, Apache 2.0). Lean implements them on
//! libuv; slean-rt ports the parts of libuv they use to Rust (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`), keeping libuv's semantics and error codes (`UV_E*` = `-errno` on Linux).

pub mod dns;
pub mod ev;
pub mod event_loop;
pub mod inet;
pub mod net_addr;
pub(crate) mod net_os;
pub mod signal;
pub mod signal_ev;
pub mod stream;
pub mod sys;
pub mod system;
pub mod tcp;
pub mod timer;
pub mod udp;
pub mod udp_ev;

use crate::lean::*;
use core::ffi::c_int;

/// libuv error codes used directly (all others are `-errno`).
pub const UV_ENOBUFS: c_int = -libc::ENOBUFS;
pub const UV_ENOENT: c_int = -libc::ENOENT;
pub const UV_EINVAL: c_int = -libc::EINVAL;
pub const UV_E2BIG: c_int = -libc::E2BIG;
pub const UV_ENOMEM: c_int = -libc::ENOMEM;
pub const UV_ENOSPC: c_int = -libc::ENOSPC;
pub const UV_EAFNOSUPPORT: c_int = -libc::EAFNOSUPPORT;

/// `UV__ERR(errno)`
#[cfg(unix)]
#[inline]
pub(crate) fn uv_errno() -> c_int {
    -crate::io::errno()
}

pub(crate) fn io_result_mk_uv_error(err: c_int) -> lean_obj_res {
    // SAFETY: the decoded error is a fresh object (no file name: null), passed on owned.
    unsafe { lean_io_result_mk_error(crate::io::lean_decode_uv_error(err, core::ptr::null_mut())) }
}

/// A promise the loop thread resolves and releases: its reference count must be atomic.
///
/// # Safety
/// The runtime is initialized (promises need the task manager's support).
pub(crate) unsafe fn mk_mt_promise() -> lean_obj_res {
    unsafe {
        let p = crate::task::lean_io_promise_new();
        lean_mark_mt(p);
        p
    }
}

/// # Safety
/// The runtime's allocator is set up; `v` is owned and moves into the result.
pub(crate) unsafe fn mk_except_ok(v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

/// # Safety
/// The runtime's allocator is set up; `v` is owned and moves into the result.
pub(crate) unsafe fn mk_except_err(v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

/// # Safety
/// The runtime's allocator is set up; `v` is owned and moves into the result.
pub(crate) unsafe fn mk_option_some(v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

/// # Safety
/// `value` is owned and `promise` is a live promise (borrowed).
pub(crate) unsafe fn promise_resolve(value: lean_obj_arg, promise: b_lean_obj_arg) {
    unsafe {
        crate::task::lean_io_promise_resolve(value, promise);
    }
}

/// Resolves `promise` with `.ok ()` if `status` is zero, and with the decoded libuv error otherwise.
///
/// # Safety
/// `promise` is a live promise (borrowed).
pub(crate) unsafe fn resolve_with_code(status: c_int, promise: b_lean_obj_arg) {
    unsafe {
        let res = if status == 0 {
            mk_except_ok(lean_box(0))
        } else {
            mk_except_err(crate::io::lean_decode_uv_error(
                status,
                core::ptr::null_mut(),
            ))
        };
        promise_resolve(res, promise);
    }
}

/// The bytes of a Lean string up to its terminator, or `None` if it contains NUL bytes.
///
/// # Safety
/// `s` is a live string object that outlives `'a`.
pub(crate) unsafe fn c_str<'a>(s: b_lean_obj_arg) -> Option<&'a core::ffi::CStr> {
    unsafe { crate::io::c_path(s).map(|p| core::ffi::CStr::from_ptr(p)) }
}

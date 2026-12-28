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

/// Whether the external object `o` is a handle of the event loop's.
///
/// # Safety
/// `o` is an external object, live or just dead.
pub(crate) unsafe fn is_the_loop_s(o: *mut lean_object) -> bool {
    let its = unsafe { lean_get_external_class(o) } as usize;
    let all = [&timer::CLASS, &tcp::CLASS, &udp::CLASS, &signal::CLASS];
    all.iter().any(|class| class.get() == Some(&its))
}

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

/// The `IO.Error` of the libuv error `code` (a negated `errno`), about no file.
pub(crate) fn uv_error(code: c_int) -> lean_obj_res {
    crate::frame::Owned::uv_error(code, None).into_raw()
}

pub(crate) fn io_result_mk_uv_error(err: c_int) -> lean_obj_res {
    crate::frame::Owned::io_uv_error(err, None).into_raw()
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
        crate::task::resolve_promise(value, promise);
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
            mk_except_err(uv_error(status))
        };
        promise_resolve(res, promise);
    }
}

//! `Std.Internal.IO.Async.DNS`: name resolution on worker threads, completed on the loop thread.
//! Ported from `src/runtime/uv/dns.cpp` (Lean 4, Apache 2.0) and libuv's `getaddrinfo.c`,
//! `getnameinfo.c`, `idna.c` (ASCII path) and its work queue (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`).

use super::event_loop::{Guard, loop_ptr};
use super::net_addr::{bytes_to_ip_addr, socket_address_to_sockaddr};
use super::net_os::{
    AF_INET, AF_INET6, AF_UNSPEC, AddrInfo, SockAddr, SockAddrIn, SockAddrIn6, freeaddrinfo_raw,
    getaddrinfo_raw, getnameinfo_raw, in4_bytes, in6_bytes,
};
use super::{
    UV_EINVAL, io_result_mk_uv_error, mk_except_ok, mk_mt_promise, promise_resolve,
    resolve_with_code,
};
use crate::abi;
use crate::lean::*;
use core::ffi::{c_char, c_int};
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, Once};

/// Work done on a worker thread whose completion runs on the loop thread.
type Done = Box<dyn FnOnce() + Send>;

struct QueuedWork {
    promise: SendPtr<*mut lean_object>,
    run: Box<dyn FnOnce() + Send>,
}

static COMPLETED: Mutex<Vec<Done>> = Mutex::new(Vec::new());
static WORK_QUEUE: Mutex<VecDeque<QueuedWork>> = Mutex::new(VecDeque::new());
static WORK_CV: Condvar = Condvar::new();
static WORKERS_STARTED: Once = Once::new();

fn ensure_workers() {
    WORKERS_STARTED.call_once(|| {
        for _ in 0..4 {
            let _ = std::thread::Builder::new()
                .name("lean-uv-work".into())
                .spawn(|| {
                    loop {
                        let item = {
                            let mut q = WORK_QUEUE.lock().unwrap_or_else(|e| e.into_inner());
                            while q.is_empty() {
                                q = WORK_CV.wait(q).unwrap_or_else(|e| e.into_inner());
                            }
                            q.pop_front()
                        };
                        if let Some(item) = item {
                            (item.run)();
                        }
                    }
                });
        }
    });
}

/// Cancels queued (not yet started) thread-pool work (`cancel_queued_work` of `libuv.cpp`).
///
/// # Safety
/// Called under the event-loop lock.
pub(crate) unsafe fn cancel_queued(lp: &mut super::ev::Loop, promises: &mut Vec<*mut lean_object>) {
    let items: Vec<QueuedWork> = {
        let mut q = WORK_QUEUE.lock().unwrap_or_else(|e| e.into_inner());
        q.drain(..).collect()
    };
    for item in items {
        lp.req_unregister();
        if !item.promise.0.is_null() {
            promises.push(item.promise.0);
        }
    }
}

/// Runs `work` on the UV thread pool, then `done` with its result on the loop thread. The request
/// keeps the loop alive meanwhile (`uv__work_submit`).
pub(crate) fn work_submit<T: Send + 'static>(
    lp: &mut super::ev::Loop,
    promise: *mut lean_object,
    work: impl FnOnce() -> T + Send + 'static,
    done: impl FnOnce(T) + Send + 'static,
) {
    ensure_workers();
    lp.req_register();
    let fd = lp.async_fd();
    let item = QueuedWork {
        promise: SendPtr(promise),
        run: Box::new(move || {
            let r = work();
            if super::event_loop::is_stopped() {
                return;
            }
            COMPLETED
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push(Box::new(move || done(r)));
            // SAFETY: `fd` is the loop's async wakeup descriptor/socket, open for the whole process.
            unsafe { super::ev::Loop::async_send_fd(fd) };
        }),
    };
    WORK_QUEUE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push_back(item);
    WORK_CV.notify_one();
}

/// Completions of finished work (on the loop thread, from the async wakeup).
///
/// # Safety
/// Called on the loop thread with the loop's lock held (the async wakeup), with no reference to the
/// loop live.
pub(crate) unsafe fn run_completed() {
    let batch: Vec<Done> =
        core::mem::take(&mut *COMPLETED.lock().unwrap_or_else(|e| e.into_inner()));
    let stopped = super::event_loop::is_stopped();
    for f in batch {
        // SAFETY: the function's contract (the loop is not borrowed across `f`).
        unsafe { (*loop_ptr()).req_unregister() };
        if !stopped {
            f();
        }
    }
}

/// `uv__getaddrinfo_translate_error`: system `EAI_*` / `WSA*` codes to libuv's `UV_EAI_*` codes.
#[cfg(unix)]
fn translate_eai(err: c_int) -> c_int {
    match err {
        0 => 0,
        -9 => -3000,              // EAI_ADDRFAMILY
        -3 => -3001,              // EAI_AGAIN
        -1 => -3002,              // EAI_BADFLAGS
        -101 => -3003,            // EAI_CANCELED
        -4 => -3004,              // EAI_FAIL
        -6 => -3005,              // EAI_FAMILY
        -10 => -3006,             // EAI_MEMORY
        -5 => -3007,              // EAI_NODATA
        -2 => -3008,              // EAI_NONAME
        -12 => -3009,             // EAI_OVERFLOW
        -8 => -3010,              // EAI_SERVICE
        -7 => -3011,              // EAI_SOCKTYPE
        -11 => super::uv_errno(), // EAI_SYSTEM
        // libuv aborts on unknown codes
        _ => std::process::abort(),
    }
}

#[cfg(windows)]
fn translate_eai(err: c_int) -> c_int {
    use windows_sys::Win32::Networking::WinSock::*;
    match err {
        0 => 0,
        WSATRY_AGAIN => -3001,          // EAI_AGAIN
        WSAEINVAL => -3002,             // EAI_BADFLAGS
        WSANO_RECOVERY => -3004,        // EAI_FAIL
        WSAEAFNOSUPPORT => -3005,       // EAI_FAMILY
        WSA_NOT_ENOUGH_MEMORY => -3006, // EAI_MEMORY
        WSANO_DATA => -3007,            // EAI_NODATA
        WSAHOST_NOT_FOUND => -3008,     // EAI_NONAME
        WSATYPE_NOT_FOUND => -3010,     // EAI_SERVICE
        WSAESOCKTNOSUPPORT => -3011,    // EAI_SOCKTYPE
        _ => -3004,
    }
}

fn is_safe_ascii(s: &[u8]) -> bool {
    s.iter()
        .all(|&c| c.is_ascii_alphanumeric() || b"-_.:/+~@=,%".contains(&c))
}

/// Pointers sent to a worker thread (the request owns them).
struct SendPtr<T>(T);
// SAFETY: it carries a promise whose reference count is atomic (`mk_mt_promise`), a socket address
// (plain data) and `getaddrinfo`'s list, which only the receiving side uses and frees.
unsafe impl<T> Send for SendPtr<T> {}

/// `Std.Internal.IO.Async.DNS.getAddrInfo (host service : @& String) (family : UInt8) : IO (IO.Promise (Except IO.Error (Array IPAddr)))`
///
/// # Safety
/// `name` and `service` are live string objects (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_dns_get_info(
    name: b_lean_obj_arg,
    service: b_lean_obj_arg,
    family: u8,
) -> lean_obj_res {
    unsafe {
        let host = core::ffi::CStr::from_ptr(lean_string_cstr(name) as *const c_char)
            .to_bytes()
            .to_vec();
        let serv = core::ffi::CStr::from_ptr(lean_string_cstr(service) as *const c_char)
            .to_bytes()
            .to_vec();
        if !is_safe_ascii(&lean_string_bytes(name)[..lean_string_size(name) - 1]) {
            return lean_io_result_mk_error(crate::io::lean_mk_io_error_invalid_argument(
                libc::EINVAL as u32,
                crate::string::mk_string("name is not ASCII"),
            ));
        }
        if !is_safe_ascii(&lean_string_bytes(service)[..lean_string_size(service) - 1]) {
            return lean_io_result_mk_error(crate::io::lean_mk_io_error_invalid_argument(
                libc::EINVAL as u32,
                crate::string::mk_string("service is not ASCII"),
            ));
        }
        // IDNA of an ASCII name (`uv__idna_toascii`): empty or 256 bytes and more is invalid
        if host.is_empty() || host.len() >= 256 {
            return io_result_mk_uv_error(UV_EINVAL);
        }
        let ai_family = match family {
            1 => AF_INET,
            2 => AF_INET6,
            _ => AF_UNSPEC,
        };
        let g = Guard::new();
        if super::event_loop::is_stopped() {
            return io_result_mk_uv_error(crate::io::LEAN_UV_ESTOPPED);
        }
        let promise = mk_mt_promise();
        lean_inc(promise);
        let p = SendPtr(promise);
        work_submit(
            g.lp(),
            promise,
            move || {
                let host = std::ffi::CString::new(host).unwrap();
                let serv = std::ffi::CString::new(serv).unwrap();
                let mut hints: AddrInfo = core::mem::zeroed();
                hints.ai_family = ai_family;
                let mut res: *mut AddrInfo = core::ptr::null_mut();
                let err = getaddrinfo_raw(host.as_ptr(), serv.as_ptr(), &hints, &mut res);
                (translate_eai(err), SendPtr(res))
            },
            move |(status, res)| {
                let p = p;
                let promise = p.0;
                if status != 0 {
                    resolve_with_code(status, promise);
                    lean_dec(promise);
                    return;
                }
                let mut arr = lean_alloc_array(0, 1);
                let mut ai = res.0;
                while !ai.is_null() {
                    let sa = (*ai).ai_addr;
                    match (*sa).sa_family as c_int {
                        AF_INET => {
                            let a = &*(sa as *const SockAddrIn);
                            arr = lean_array_push(
                                arr,
                                bytes_to_ip_addr(AF_INET, &in4_bytes(a)).into_raw(),
                            );
                        }
                        AF_INET6 => {
                            let a = &*(sa as *const SockAddrIn6);
                            arr = lean_array_push(
                                arr,
                                bytes_to_ip_addr(AF_INET6, &in6_bytes(a)).into_raw(),
                            );
                        }
                        _ => {}
                    }
                    ai = (*ai).ai_next;
                }
                promise_resolve(mk_except_ok(arr), promise);
                if !res.0.is_null() {
                    freeaddrinfo_raw(res.0);
                }
                lean_dec(promise);
            },
        );
        lean_io_result_mk_ok(promise)
    }
}

/// `Std.Internal.IO.Async.DNS.getNameInfo (host : @& SocketAddress) : IO (IO.Promise (Except IO.Error (String × String)))`
///
/// # Safety
/// `addr` is a live `SocketAddress` (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_dns_get_name(addr: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let (ss, len) = socket_address_to_sockaddr(addr);
        let g = Guard::new();
        if super::event_loop::is_stopped() {
            return io_result_mk_uv_error(crate::io::LEAN_UV_ESTOPPED);
        }
        let promise = mk_mt_promise();
        lean_inc(promise);
        let p = SendPtr(promise);
        let ss = SendPtr(ss);
        work_submit(
            g.lp(),
            promise,
            move || {
                let ss = ss;
                let mut host = [0 as c_char; 1025];
                let mut serv = [0 as c_char; 32];
                let err = getnameinfo_raw(
                    &ss.0 as *const _ as *const SockAddr,
                    len,
                    host.as_mut_ptr(),
                    host.len() as u32,
                    serv.as_mut_ptr(),
                    serv.len() as u32,
                );
                let h = core::ffi::CStr::from_ptr(host.as_ptr()).to_bytes().to_vec();
                let s = core::ffi::CStr::from_ptr(serv.as_ptr()).to_bytes().to_vec();
                (translate_eai(err), h, s)
            },
            move |(status, h, s)| {
                let p = p;
                let promise = p.0;
                if status != 0 {
                    resolve_with_code(status, promise);
                    lean_dec(promise);
                    return;
                }
                let r = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(r, 0, crate::string::mk_string_from_bytes(&h));
                lean_ctor_set(r, 1, crate::string::mk_string_from_bytes(&s));
                promise_resolve(mk_except_ok(r), promise);
                lean_dec(promise);
            },
        );
        lean_io_result_mk_ok(promise)
    }
}

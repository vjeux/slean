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
use super::{UV_EINVAL, mk_except_ok, mk_mt_promise, promise_resolve, resolve_with_code};
use crate::abi;
use crate::frame::{AsObj, Borrowed, Owned};
use crate::lean::*;
use core::ffi::{c_char, c_int};
use slean_base::sync::Mutex;

/// Work of a session (by its number) done on a worker thread, whose completion runs on the loop
/// thread.
type Done = (u64, Box<dyn FnOnce() + Send>);

static COMPLETED: Mutex<Vec<Done>> = Mutex::new(Vec::new());

/// Runs `work`, a call of the system's that waits, on a thread of its own, then `done` with its result on the loop
/// thread. The request keeps the loop alive meanwhile (`uv__work_submit`).
pub(crate) fn work_submit<T: Send + 'static>(
    lp: &mut super::ev::Loop,
    work: impl FnOnce() -> T + Send + 'static,
    done: impl FnOnce(T) + Send + 'static,
) {
    let of = crate::session::bound_session_id();
    lp.req_register(of);
    let fd = lp.async_fd();
    let run = move || {
        let r = work();
        COMPLETED
            .lock()
            .unwrap()
            .push((of, Box::new(move || done(r))));
        // SAFETY: `fd` is the loop's async wakeup descriptor/socket, open for the whole process.
        unsafe { super::ev::Loop::async_send_fd(fd) };
    };
    slean_base::desks::outside("lean-uv-work", "a call of the system's that waits", run)
        .unwrap_or_else(|e| crate::stop::no_thread(&e));
}

/// Completions of finished work (on the loop thread, from the async wakeup).
///
/// # Safety
/// Called on the loop thread with the loop's lock held (the async wakeup), with no reference to the
/// loop live.
pub(crate) unsafe fn run_completed() {
    let batch: Vec<Done> = core::mem::take(&mut *COMPLETED.lock().unwrap());
    for (of, f) in batch {
        // SAFETY: the function's contract (the loop is not borrowed across `f`).
        unsafe { (*loop_ptr()).req_unregister(of) };
        f();
    }
}

/// `uv__getaddrinfo_translate_error`: system `EAI_*` / `WSA*` codes to libuv's `UV_EAI_*` codes.
/// Every system numbers its own; those `libc` does not name are glibc's and Darwin's.
#[cfg(unix)]
fn translate_eai(err: c_int) -> c_int {
    const EAI_ADDRFAMILY: c_int = if cfg!(target_os = "macos") { 1 } else { -9 };
    match err {
        0 => 0,
        EAI_ADDRFAMILY => -3000,
        libc::EAI_AGAIN => -3001,
        libc::EAI_BADFLAGS => -3002,
        -101 if cfg!(target_os = "linux") => -3003, // EAI_CANCELED
        libc::EAI_FAIL => -3004,
        libc::EAI_FAMILY => -3005,
        libc::EAI_MEMORY => -3006,
        libc::EAI_NODATA => -3007,
        libc::EAI_NONAME => -3008,
        libc::EAI_OVERFLOW => -3009,
        libc::EAI_SERVICE => -3010,
        libc::EAI_SOCKTYPE => -3011,
        12 if cfg!(target_os = "macos") => -3013, // EAI_BADHINTS
        13 if cfg!(target_os = "macos") => -3014, // EAI_PROTOCOL
        libc::EAI_SYSTEM => super::uv_errno(),
        // libuv aborts on unknown codes
        _ => slean_os::abort(),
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
        WSAHOST_NOT_FOUND => -3008,     // EAI_NONAME
        WSATYPE_NOT_FOUND => -3010,     // EAI_SERVICE
        WSAESOCKTNOSUPPORT => -3011,    // EAI_SOCKTYPE
        // (as any other error of the system)
        err => -crate::win_errors::uv_errno(err as u32),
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
#[abi(frame)]
pub fn lean_uv_dns_get_info(name: Borrowed<'_>, service: Borrowed<'_>, family: u8) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::looks_outside();
    crate::runs::effect();
    let name = name.str_bytes().expect("a String");
    let service = service.str_bytes().expect("a String");
    if !is_safe_ascii(name) {
        return Owned::io_invalid_argument("name is not ASCII");
    }
    if !is_safe_ascii(service) {
        return Owned::io_invalid_argument("service is not ASCII");
    }
    // IDNA of an ASCII name (`uv__idna_toascii`): empty or 256 bytes and more is invalid
    if name.is_empty() || name.len() >= 256 {
        return Owned::io_uv_error(UV_EINVAL, None);
    }
    Owned::io_ok(get_info(name.to_vec(), service.to_vec(), family))
}

/// The promise of `getaddrinfo(host, serv)`'s addresses of `family` (0 any, 1 IPv4, 2 IPv6), looked
/// up by the loop's worker threads.
fn get_info(host: Vec<u8>, serv: Vec<u8>, family: u8) -> Owned {
    // SAFETY: a fresh multi-threaded promise, one reference returned and one carried to the
    // worker's completion, which resolves it on the loop thread and releases its reference; the
    // worker's `getaddrinfo` list is read, then freed, there.
    unsafe {
        let ai_family = match family {
            1 => AF_INET,
            2 => AF_INET6,
            _ => AF_UNSPEC,
        };
        let promise = mk_mt_promise();
        lean_inc(promise);
        let p = SendPtr(promise);
        let g = Guard::new();
        work_submit(
            g.lp(),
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
        Owned::from_raw(promise)
    }
}

/// `Std.Internal.IO.Async.DNS.getNameInfo (host : @& SocketAddress) : IO (IO.Promise (Except IO.Error (String × String)))`
#[abi(frame)]
pub fn lean_uv_dns_get_name(addr: Borrowed<'_>) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::looks_outside();
    crate::runs::effect();
    Owned::io_ok(get_name(addr))
}

/// The promise of `getnameinfo(addr)`'s host and service names, looked up by the loop's worker
/// threads.
fn get_name(addr: Borrowed<'_>) -> Owned {
    // SAFETY: the borrowed `SocketAddress` read into a socket address (plain data carried to the
    // worker); the promise as `get_info`'s.
    unsafe {
        let (ss, len) = socket_address_to_sockaddr(addr.obj());
        let promise = mk_mt_promise();
        lean_inc(promise);
        let p = SendPtr(promise);
        let ss = SendPtr(ss);
        let g = Guard::new();
        work_submit(
            g.lp(),
            move || {
                let ss = ss;
                let mut host = [0 as c_char; 1025];
                let mut serv = [0 as c_char; 32];
                let err = getnameinfo_raw(
                    &ss.0 as *const _ as *const SockAddr,
                    len,
                    host.as_mut_ptr(),
                    // fits: an array of 1,025 bytes
                    host.len() as u32,
                    serv.as_mut_ptr(),
                    // fits: an array of 32 bytes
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
        Owned::from_raw(promise)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// spec 010 FR75: the errors of this system's `getaddrinfo` are libuv's, whatever numbers the
    /// system gives them: a name that does not exist, a service that does not, and flags none has (which macOS' takes: stock Lean asks the same function).
    #[test]
    fn a_failed_lookup_has_libuv_s_error() {
        let ask = |host: &core::ffi::CStr, serv: &core::ffi::CStr, flags: c_int| {
            // SAFETY: NUL-terminated names, hints without pointers, and a list freed at once.
            unsafe {
                let mut hints: AddrInfo = core::mem::zeroed();
                hints.ai_family = AF_INET;
                hints.ai_flags = flags;
                let mut res: *mut AddrInfo = core::ptr::null_mut();
                let e = getaddrinfo_raw(host.as_ptr(), serv.as_ptr(), &hints, &mut res);
                if !res.is_null() {
                    freeaddrinfo_raw(res);
                }
                translate_eai(e)
            }
        };
        assert_eq!(ask(c"127.0.0.1", c"80", 0), 0);
        assert_eq!(ask(c"not an address", c"80", libc::AI_NUMERICHOST), -3008);
        #[cfg(target_os = "linux")]
        assert_eq!(ask(c"127.0.0.1", c"80", 1 << 30), -3002);
        for (system, uv) in [
            (libc::EAI_AGAIN, -3001),
            (libc::EAI_BADFLAGS, -3002),
            (libc::EAI_FAIL, -3004),
            (libc::EAI_FAMILY, -3005),
            (libc::EAI_MEMORY, -3006),
            (libc::EAI_NODATA, -3007),
            (libc::EAI_OVERFLOW, -3009),
            (libc::EAI_SERVICE, -3010),
            (libc::EAI_SOCKTYPE, -3011),
        ] {
            assert_eq!(translate_eai(system), uv);
        }
    }
}

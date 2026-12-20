//! IO primitives: standard streams, file handles, errors, environment, time, randomness.
//! Ported from `src/runtime/io.cpp` (Lean 4, Apache 2.0). Handles wrap C `FILE*` streams, as in
//! Lean, so buffering behaves identically. Error messages are libuv 1.53.0's `uv_strerror` texts
//! (the libuv version Lean v4.37.0 bundles).

use crate::abi;
use crate::frame::{Borrowed, Owned, errno_of};
use crate::lean::*;
use core::ffi::{c_char, c_int, c_void};
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};

// The `unsafe` blocks of this file rely on these invariants, cited as IO1-IO3, and on `lean.h`'s
// object model (object.rs's O1-O4):
// IO1. `IO_HANDLE_CLASS` and `STREAM_STDIN/STDOUT/STDERR` are written once, by `initialize_io`
//      at runtime initialization (before any Lean code or thread runs), and only read after; the
//      three streams are persistent.
// IO2. A handle (`IO.FS.Handle`) is an external object of `IO_HANDLE_CLASS` owning an open C
//      `FILE*` (closed once, by its finalizer); a borrowed handle keeps its stream open.
// IO3. The C library gets valid arguments: NUL-terminated strings (`c_path`'s checked paths,
//      C string literals, a borrowed Lean string's bytes, which a NUL follows) and buffers of the
//      sizes passed with them.

unsafe extern "C-unwind" {
    // Defined in Lean's `Init` (`@[export]`); the runtime builds IO errors and streams with them.
    fn lean_stream_of_handle(h: lean_obj_arg) -> lean_obj_res;
    fn lean_io_error_to_string(err: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_already_exists(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_already_exists_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_mk_io_error_hardware_fault(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_illegal_operation(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_inappropriate_type(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_inappropriate_type_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_mk_io_error_interrupted(f: lean_obj_arg, e: u32, d: lean_obj_arg) -> lean_obj_res;
    pub(crate) fn lean_mk_io_error_invalid_argument(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_invalid_argument_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    pub(crate) fn lean_mk_io_error_no_file_or_directory(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_mk_io_error_no_such_thing(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_no_such_thing_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    pub(crate) fn lean_mk_io_error_other_error(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_permission_denied(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_permission_denied_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_mk_io_error_protocol_error(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_resource_busy(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_resource_exhausted(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_resource_exhausted_file(
        f: lean_obj_arg,
        e: u32,
        d: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_mk_io_error_resource_vanished(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_time_expired(e: u32, d: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_io_error_unsatisfied_constraints(e: u32, d: lean_obj_arg) -> lean_obj_res;
    pub(crate) fn lean_mk_io_error_unsupported_operation(e: u32, d: lean_obj_arg) -> lean_obj_res;
    pub(crate) fn lean_mk_io_user_error(s: lean_obj_arg) -> lean_obj_res;
}

#[cfg(unix)]
unsafe extern "C" {
    // Darwin's <stdio.h> defines `stdin`/`stdout`/`stderr` as macros over `__stdinp`/
    // `__stdoutp`/`__stderrp`: its libc has no symbols by the macro names.
    #[cfg_attr(target_vendor = "apple", link_name = "__stdinp")]
    static mut stdin: *mut libc::FILE;
    #[cfg_attr(target_vendor = "apple", link_name = "__stdoutp")]
    pub(crate) static mut stdout: *mut libc::FILE;
    #[cfg_attr(target_vendor = "apple", link_name = "__stderrp")]
    static mut stderr: *mut libc::FILE;
    fn flockfile(f: *mut libc::FILE);
    fn funlockfile(f: *mut libc::FILE);
    fn getc_unlocked(f: *mut libc::FILE) -> c_int;
}

#[cfg(windows)]
unsafe extern "C" {
    fn __acrt_iob_func(idx: u32) -> *mut libc::FILE;
    #[link_name = "_lock_file"]
    fn flockfile(f: *mut libc::FILE);
    #[link_name = "_unlock_file"]
    fn funlockfile(f: *mut libc::FILE);
    #[link_name = "_getc_nolock"]
    fn getc_unlocked(f: *mut libc::FILE) -> c_int;
    fn _fileno(f: *mut libc::FILE) -> c_int;
    fn _get_osfhandle(fd: c_int) -> isize;
    fn _open_osfhandle(osfhandle: isize, flags: c_int) -> c_int;
    fn _fdopen(fd: c_int, mode: *const c_char) -> *mut libc::FILE;
    fn _ftelli64(f: *mut libc::FILE) -> i64;
    fn _chsize_s(fd: c_int, size: i64) -> c_int;
    fn clearerr(f: *mut libc::FILE);
}

#[inline]
pub(crate) unsafe fn stdio_in() -> *mut libc::FILE {
    #[cfg(unix)]
    // SAFETY: C library's standard input stream, open for the life of the process.
    unsafe {
        stdin
    }
    #[cfg(windows)]
    // SAFETY: UCRT standard input stream (index 0).
    unsafe {
        __acrt_iob_func(0)
    }
}

#[inline]
pub(crate) unsafe fn stdio_out() -> *mut libc::FILE {
    #[cfg(unix)]
    // SAFETY: C library's standard output stream, open for the life of the process.
    unsafe {
        stdout
    }
    #[cfg(windows)]
    // SAFETY: UCRT standard output stream (index 1).
    unsafe {
        __acrt_iob_func(1)
    }
}

#[inline]
pub(crate) unsafe fn stdio_err() -> *mut libc::FILE {
    #[cfg(unix)]
    // SAFETY: C library's standard error stream, open for the life of the process.
    unsafe {
        stderr
    }
    #[cfg(windows)]
    // SAFETY: UCRT standard error stream (index 2).
    unsafe {
        __acrt_iob_func(2)
    }
}

// ---------------------------------------------------------------------------------------------
// Initialization flag

static INITIALIZING: AtomicBool = AtomicBool::new(true);

#[abi]
pub extern "C-unwind" fn lean_io_mark_end_initialization() {
    INITIALIZING.store(false, Ordering::Relaxed);
}

#[abi]
pub extern "C-unwind" fn lean_io_initializing() -> u8 {
    INITIALIZING.load(Ordering::Relaxed) as u8
}

/// spec 031 FR85: initialization running again, or over again, for a program that initializes
/// some modules after its `main` started (`lake`'s Lean frontend, on its first use): their
/// builtin registrations, which `IO.initializing` guards, then succeed as at startup.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn slean_io_set_initializing(on: u8) {
    INITIALIZING.store(on != 0, Ordering::Relaxed);
}

// ---------------------------------------------------------------------------------------------
// Errors

/// libuv 1.53.0 `uv_strerror` messages, by (negated) errno.
fn uv_strerror(code: c_int) -> String {
    use libc::*;
    let msg = match -code {
        E2BIG => "argument list too long",
        EACCES => "permission denied",
        EADDRINUSE => "address already in use",
        EADDRNOTAVAIL => "address not available",
        EAFNOSUPPORT => "address family not supported",
        EAGAIN => "resource temporarily unavailable",
        EALREADY => "connection already in progress",
        EBADF => "bad file descriptor",
        EBUSY => "resource busy or locked",
        ECANCELED => "operation canceled",
        ECONNABORTED => "software caused connection abort",
        ECONNREFUSED => "connection refused",
        ECONNRESET => "connection reset by peer",
        EDESTADDRREQ => "destination address required",
        EEXIST => "file already exists",
        EFAULT => "bad address in system call argument",
        EFBIG => "file too large",
        EHOSTUNREACH => "host is unreachable",
        EINTR => "interrupted system call",
        EINVAL => "invalid argument",
        ENOEXEC => "exec format error",
        EIO => "i/o error",
        EISCONN => "socket is already connected",
        EISDIR => "illegal operation on a directory",
        ELOOP => "too many symbolic links encountered",
        EMFILE => "too many open files",
        EMSGSIZE => "message too long",
        ENAMETOOLONG => "name too long",
        ENETDOWN => "network is down",
        ENETUNREACH => "network is unreachable",
        ENFILE => "file table overflow",
        ENOBUFS => "no buffer space available",
        ENODEV => "no such device",
        ENOENT => "no such file or directory",
        ENOMEM => "not enough memory",
        // libuv's own codes where the system has no such errno (`UV__ENONET`, ...)
        #[cfg(target_os = "linux")]
        ENONET => "machine is not on the network",
        #[cfg(not(target_os = "linux"))]
        4056 => "machine is not on the network",
        ENOPROTOOPT => "protocol not available",
        ENOSPC => "no space left on device",
        ENOSYS => "function not implemented",
        ENOTCONN => "socket is not connected",
        ENOTDIR => "not a directory",
        ENOTEMPTY => "directory not empty",
        ENOTSOCK => "socket operation on non-socket",
        ENOTSUP => "operation not supported on socket",
        EOVERFLOW => "value too large for defined data type",
        EPERM => "operation not permitted",
        EPIPE => "broken pipe",
        EPROTO => "protocol error",
        EPROTONOSUPPORT => "protocol not supported",
        EPROTOTYPE => "protocol wrong type for socket",
        ERANGE => "result too large",
        EROFS => "read-only file system",
        #[cfg(unix)]
        ESHUTDOWN => "cannot send after transport endpoint shutdown",
        #[cfg(windows)]
        4042 => "cannot send after transport endpoint shutdown",
        ESPIPE => "invalid seek",
        ESRCH => "no such process",
        ETIMEDOUT => "connection timed out",
        ETXTBSY => "text file is busy",
        EXDEV => "cross-device link not permitted",
        ENXIO => "no such device or address",
        EMLINK => "too many links",
        #[cfg(unix)]
        EHOSTDOWN => "host is down",
        #[cfg(windows)]
        4031 => "host is down",
        #[cfg(target_os = "linux")]
        EREMOTEIO => "remote I/O error",
        #[cfg(not(target_os = "linux"))]
        4030 => "remote I/O error",
        ENOTTY => "inappropriate ioctl for device",
        EILSEQ => "illegal byte sequence",
        #[cfg(unix)]
        ESOCKTNOSUPPORT => "socket type not supported",
        #[cfg(windows)]
        4041 => "socket type not supported",
        ENODATA => "no data available",
        #[cfg(target_os = "linux")]
        EUNATCH => "protocol driver not attached",
        #[cfg(not(target_os = "linux"))]
        4023 => "protocol driver not attached",
        // libuv's own codes, the same on every platform: `getaddrinfo`'s errors (`UV__EAI_*`,
        // what `uv__getaddrinfo_translate_error` makes of them; a failed DNS lookup is
        // `UV_EAI_NONAME`, oracle, Dec 18), the end of a stream, an unknown error, a character
        // encoding error
        _ => match code {
            -3000 => "address family not supported",
            -3001 => "temporary failure",
            -3002 => "bad ai_flags value",
            -3003 => "request canceled",
            -3004 => "permanent failure",
            -3005 => "ai_family not supported",
            -3006 => "out of memory",
            -3007 => "no address",
            -3008 => "unknown node or service",
            -3009 => "argument buffer overflow",
            -3010 => "service not available for socket type",
            -3011 => "socket type not supported",
            -3013 => "invalid value for hints",
            -3014 => "resolved protocol is unknown",
            -4095 => "end of file",
            -4094 => "unknown error",
            -4080 => "invalid Unicode character",
            _ => return format!("Unknown system error {code}"),
        },
    };
    msg.to_string()
}

/// Translates an `errno` value into the libuv error code (`lean_crt_to_uv_err`, libuv 1.53.0:
/// `ENOEXEC` is its own code, `UV_ENOEXEC`, since libuv 1.50).
fn crt_to_uv_err(err: c_int) -> c_int {
    use libc::*;
    match err {
        EBADMSG => -EPROTO,
        ECHILD => -ESRCH,
        EDEADLK => -EBUSY,
        EDOM => -EINVAL,
        EIDRM => -EPIPE,
        EINPROGRESS => -EISCONN,
        ENETRESET => -ECONNRESET,
        ENOLCK => -EAGAIN,
        ENOLINK => -ECONNRESET,
        ENOSR => -ENOBUFS,
        ENOSTR => -EINVAL,
        ETIME => -ETIMEDOUT,
        ENOMSG => -ENODATA,
        _ => -err,
    }
}

unsafe fn decode_uv_error_impl(code: c_int, posix: c_int, fname: b_lean_obj_arg) -> lean_obj_res {
    use libc::*;
    // SAFETY: O2: the borrowed file name (or null) gets a reference for each error built with it;
    // the details string is fresh and passes on owned to Lean's error constructors.
    unsafe {
        let details = crate::string::mk_string(&uv_strerror(code));
        let e = posix as u32;
        let has_f = !fname.is_null();
        let f = || {
            lean_inc(fname);
            fname
        };
        let f_or_empty = || {
            if fname.is_null() {
                crate::string::mk_string("")
            } else {
                f()
            }
        };
        match -code {
            EINTR => lean_mk_io_error_interrupted(f_or_empty(), e, details),
            ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EINVAL | EILSEQ | ENOTCONN | ENOTSOCK
            | ENOEXEC => {
                if has_f {
                    lean_mk_io_error_invalid_argument_file(f(), e, details)
                } else {
                    lean_mk_io_error_invalid_argument(e, details)
                }
            }
            ENOENT => lean_mk_io_error_no_file_or_directory(f_or_empty(), e, details),
            EACCES | EROFS | ECONNABORTED | EFBIG | EPERM => {
                if has_f {
                    lean_mk_io_error_permission_denied_file(f(), e, details)
                } else {
                    lean_mk_io_error_permission_denied(e, details)
                }
            }
            EMFILE | ENFILE | ENOSPC | E2BIG | EAGAIN | EMLINK | EMSGSIZE | ENOBUFS | ENOMEM => {
                if has_f {
                    lean_mk_io_error_resource_exhausted_file(f(), e, details)
                } else {
                    lean_mk_io_error_resource_exhausted(e, details)
                }
            }
            EISDIR | ENOTDIR => {
                if has_f {
                    lean_mk_io_error_inappropriate_type_file(f(), e, details)
                } else {
                    lean_mk_io_error_inappropriate_type(e, details)
                }
            }
            ENXIO | EHOSTUNREACH | ENETUNREACH | ECONNREFUSED | ENODATA | ESRCH => {
                if has_f {
                    lean_mk_io_error_no_such_thing_file(f(), e, details)
                } else {
                    lean_mk_io_error_no_such_thing(e, details)
                }
            }
            EEXIST | EISCONN => {
                if has_f {
                    lean_mk_io_error_already_exists_file(f(), e, details)
                } else {
                    lean_mk_io_error_already_exists(e, details)
                }
            }
            EIO => lean_mk_io_error_hardware_fault(e, details),
            ENOTEMPTY => lean_mk_io_error_unsatisfied_constraints(e, details),
            ENOTTY => lean_mk_io_error_illegal_operation(e, details),
            ECONNRESET | ENETDOWN | EPIPE => lean_mk_io_error_resource_vanished(e, details),
            EPROTO | EPROTONOSUPPORT | EPROTOTYPE => lean_mk_io_error_protocol_error(e, details),
            ETIMEDOUT => lean_mk_io_error_time_expired(e, details),
            EADDRINUSE | EBUSY | ETXTBSY => lean_mk_io_error_resource_busy(e, details),
            EADDRNOTAVAIL | EAFNOSUPPORT | ENODEV | ENOPROTOOPT | ENOSYS | ENOTSUP | ERANGE
            | ESPIPE | EXDEV => lean_mk_io_error_unsupported_operation(e, details),
            _ => lean_mk_io_error_other_error(e, details),
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_decode_io_error(
    errnum: c_int,
    fname: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the borrowed file name (or null) passes on borrowed.
    unsafe { decode_uv_error_impl(crt_to_uv_err(errnum), errnum, fname) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_decode_uv_error(
    errnum: c_int,
    fname: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: as `lean_decode_io_error`.
    unsafe { decode_uv_error_impl(errnum, -errnum, fname) }
}

pub(crate) fn errno() -> c_int {
    #[cfg(unix)]
    {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
    #[cfg(windows)]
    // SAFETY: reads the calling thread's UCRT `_errno()` cell.
    unsafe {
        *crate::os::errno_location()
    }
}

/// Maps a Win32 error code (from `GetLastError` or `std::io::Error::raw_os_error`) to a POSIX
/// `errno` value for Lean's IO error decoder.
#[cfg(windows)]
pub(crate) fn win32_to_errno(err: u32) -> c_int {
    use windows_sys::Win32::Foundation::*;
    match err {
        0 => 0,
        ERROR_FILE_NOT_FOUND | ERROR_PATH_NOT_FOUND | ERROR_INVALID_DRIVE | ERROR_BAD_NETPATH
        | ERROR_MOD_NOT_FOUND => libc::ENOENT,
        ERROR_ACCESS_DENIED
        | ERROR_SHARING_VIOLATION
        | ERROR_WRITE_PROTECT
        | ERROR_CANNOT_MAKE
        | ERROR_PRIVILEGE_NOT_HELD => libc::EACCES,
        ERROR_INVALID_HANDLE => libc::EBADF,
        ERROR_NOT_ENOUGH_MEMORY | ERROR_OUTOFMEMORY => libc::ENOMEM,
        ERROR_TOO_MANY_OPEN_FILES => libc::EMFILE,
        ERROR_FILE_EXISTS | ERROR_ALREADY_EXISTS => libc::EEXIST,
        ERROR_NOT_SAME_DEVICE => libc::EXDEV,
        ERROR_DIRECTORY => libc::ENOTDIR,
        ERROR_DIR_NOT_EMPTY => libc::ENOTEMPTY,
        ERROR_DISK_FULL | ERROR_HANDLE_DISK_FULL => libc::ENOSPC,
        ERROR_BROKEN_PIPE | ERROR_NO_DATA => libc::EPIPE,
        ERROR_LOCK_VIOLATION | ERROR_BUSY => libc::EBUSY,
        ERROR_FILENAME_EXCED_RANGE => libc::ENAMETOOLONG,
        ERROR_NOT_SUPPORTED | ERROR_CALL_NOT_IMPLEMENTED => libc::ENOSYS,
        ERROR_OPERATION_ABORTED => libc::ECANCELED,
        ERROR_TIMEOUT | WAIT_TIMEOUT => libc::ETIMEDOUT,
        ERROR_INVALID_PARAMETER | ERROR_INVALID_NAME | ERROR_BAD_PATHNAME => libc::EINVAL,
        _ => libc::EIO,
    }
}

#[cfg(windows)]
pub(crate) fn utf16_path(s: &[u8]) -> Vec<u16> {
    use std::os::windows::ffi::OsStrExt;
    // SAFETY: Lean strings are valid UTF-8 (or WTF-8-compatible bytes); `OsStr::from_encoded_bytes_unchecked`
    // is valid for UTF-8 on Windows, and we fall back lossily if non-UTF-8 bytes ever appear.
    let os = match core::str::from_utf8(s) {
        Ok(t) => std::ffi::OsString::from(t),
        Err(_) => std::ffi::OsString::from(String::from_utf8_lossy(s).into_owned()),
    };
    os.encode_wide().chain(core::iter::once(0)).collect()
}

pub(crate) unsafe fn io_error_errno(fname: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: as `lean_decode_io_error`; the error passes on owned into a fresh result.
    unsafe { lean_io_result_mk_error(lean_decode_io_error(errno(), fname)) }
}

/// An `IO` error result with a user error message (`io_result_mk_error` of Lean's `io.cpp`).
pub fn io_result_mk_error_str(msg: &str) -> lean_obj_res {
    // SAFETY: a fresh message string, passed on owned.
    unsafe { lean_io_result_mk_error(lean_mk_io_user_error(crate::string::mk_string(msg))) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_result_show_error(r: b_lean_obj_arg) {
    // SAFETY: O1, O2: the borrowed error result's error gets the reference `IO.Error.toString`
    // takes; its string result is read, then released.
    unsafe {
        let err = lean_io_result_get_error(r);
        lean_inc(err);
        let s = lean_io_error_to_string(err);
        let mut msg = b"uncaught exception: ".to_vec();
        msg.extend_from_slice(lean_string_bytes(s));
        msg.push(b'\n');
        crate::object::cerr(&msg);
        lean_dec(s);
    }
}

// ---------------------------------------------------------------------------------------------
// Handles and streams

static mut IO_HANDLE_CLASS: *mut lean_external_class = core::ptr::null_mut();

unsafe extern "C-unwind" fn io_handle_finalizer(h: *mut c_void) {
    // SAFETY: IO2: the dead handle's own stream, closed once.
    unsafe { libc::fclose(h as *mut libc::FILE) };
}

unsafe extern "C-unwind" fn io_handle_foreach(_: *mut c_void, _: b_lean_obj_arg) {}

/// spec 044 FR7: an `IO.FS.Stream` over the C stream `f`, which its handle closes when freed.
///
/// # Safety
/// `f` is an open C stream that nothing else closes.
pub(crate) unsafe fn stream_of_file(f: *mut libc::FILE) -> lean_obj_res {
    // SAFETY: the handle takes `f` (the caller's contract), the stream the handle.
    unsafe { lean_stream_of_handle(io_wrap_handle(f)) }
}

pub(crate) unsafe fn io_wrap_handle(f: *mut libc::FILE) -> lean_obj_res {
    // SAFETY: IO1, IO2: a fresh handle of the registered class taking ownership of the stream.
    unsafe { lean_alloc_external(IO_HANDLE_CLASS, f as *mut c_void) }
}

#[inline(always)]
unsafe fn io_get_handle(h: b_lean_obj_arg) -> *mut libc::FILE {
    // SAFETY: IO2: `h` is a borrowed handle (the caller's contract).
    unsafe { lean_get_external_data(h) as *mut libc::FILE }
}

static mut STREAM_STDIN: *mut lean_object = core::ptr::null_mut();
static mut STREAM_STDOUT: *mut lean_object = core::ptr::null_mut();
static mut STREAM_STDERR: *mut lean_object = core::ptr::null_mut();

thread_local! {
    /// The current streams of this thread (`IO.setStdout` etc.); `None` = the process defaults.
    static CUR_STREAMS: RefCell<[Option<usize>; 3]> = const { RefCell::new([None, None, None]) };
}

fn get_stream(i: usize) -> lean_obj_res {
    // SAFETY: IO1: the defaults are read-only after initialization (null before it: then the
    // result is null); a thread's own stream (set by `get_set_stream`) is kept alive by the
    // reference its slot owns; the caller gets a new one.
    unsafe {
        if let Some(p) = CUR_STREAMS.with(|c| c.borrow()[i]) {
            let o = p as *mut lean_object;
            lean_inc(o);
            return o;
        }
        // spec 044 FR7: a session's own streams (the bound session holds them)
        if let Some(o) = crate::session::current().and_then(|s| s.stream(i)) {
            lean_inc(o);
            return o;
        }
        let o = match i {
            0 => STREAM_STDIN,
            1 => STREAM_STDOUT,
            _ => STREAM_STDERR,
        };
        if !o.is_null() {
            lean_inc(o);
        }
        o
    }
}

unsafe fn get_set_stream(i: usize, h: lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO1, O2: the slot takes the owned `h` (released instead when it is the default); the
    // stream it held (its own reference, or a new reference to the default) goes to the caller.
    unsafe {
        // spec 044 FR7: the thread's default is the bound session's stream, else the process's:
        // what the call returns when the thread set none, and what setting back clears the slot
        // to (`withIsolatedStreams` restores what it got: the process's stream once sent a
        // session's messages to the worker's own standard output, and a task manager's thread
        // then carried it into other work)
        let default = match crate::session::current().and_then(|s| s.stream(i)) {
            Some(o) => o,
            None => match i {
                0 => STREAM_STDIN,
                1 => STREAM_STDOUT,
                _ => STREAM_STDERR,
            },
        };
        let new = (h != default).then_some(h as usize);
        if new.is_none() && !h.is_null() {
            lean_dec(h);
        }
        let old = CUR_STREAMS.with(|c| core::mem::replace(&mut c.borrow_mut()[i], new));
        match old {
            Some(p) => p as *mut lean_object,
            None => {
                if !default.is_null() {
                    lean_inc(default);
                }
                default
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_get_stdin() -> lean_obj_res {
    get_stream(0)
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_stdout() -> lean_obj_res {
    get_stream(1)
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_stderr() -> lean_obj_res {
    get_stream(2)
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_set_stdin(h: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the owned stream passes on owned.
    unsafe { get_set_stream(0, h) }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_set_stdout(h: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the owned stream passes on owned.
    unsafe { get_set_stream(1, h) }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_set_stderr(h: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the owned stream passes on owned.
    unsafe { get_set_stream(2, h) }
}

/// Prints `s` and a newline on Lean's current stderr stream (consumes `s`): `IO.eprintln s`
/// (Init/System/IO.lean: `getStderr`, then its `putStr` of `s.push '\n'`), here rather than through
/// Init's exported `eprintlnAux` so that the runtime needs no `Init` to print (spec 010 FR12). When
/// the runtime's streams are not set up (a unit test linked without `Init`), the process's stderr.
pub unsafe fn io_eprintln(s: lean_obj_arg) {
    // `IO.FS.Stream.putStr`'s field: flush, read, write, getLine, putStr, isTty.
    const PUT_STR: u32 = 4;
    // SAFETY: IO1, O2: the owned string is read within its size and released; the line built from
    // it (`s.push '\n'`, a new string: `String.push` lives in slean-rt-std) passes on owned to the
    // stream's `putStr` (applied to it and the world, the result released); `get_stream` returns an
    // owned stream, a constructor whose `putStr` field is a closure, retained before the stream is
    // released; the defaults are read-only after initialization (null before it).
    unsafe {
        let n = lean_string_size(s) - 1;
        let mut line = Vec::with_capacity(n + 1);
        line.extend_from_slice(std::slice::from_raw_parts(lean_string_cstr(s), n));
        line.push(b'\n');
        lean_dec(s);
        let out = get_stream(2);
        if out.is_null() {
            crate::object::raw_stderr(&line);
            return;
        }
        let put_str = lean_ctor_get(out, PUT_STR);
        lean_inc(put_str);
        lean_dec(out);
        let line = crate::string::mk_string_from_bytes(&line);
        lean_dec(lean_apply_2(put_str, line, lean_box(0)));
    }
}

pub fn flush_std_streams() {
    // SAFETY: the C library's own `stdout` and `stderr` streams, open for the process.
    unsafe {
        libc::fflush(stdio_out());
        libc::fflush(stdio_err());
    }
}

pub(crate) unsafe fn initialize_io() {
    // SAFETY: IO1: once, at runtime initialization, before any reader: registers the handle class
    // and builds the three default streams (made persistent) from the C library's streams.
    unsafe {
        // io.cpp: each closed standard stream connected to the null device, so that no descriptor
        // opened later (the event loop's, a file) takes its number and is read, written and passed
        // to children as that stream
        #[cfg(unix)]
        for fd in 0..=2 {
            if libc::fcntl(fd, libc::F_GETFD) == -1 && errno() == libc::EBADF {
                // the lowest free descriptor is `fd`, unless another thread opens one meanwhile
                let null_fd = libc::open(c"/dev/null".as_ptr(), libc::O_RDWR);
                if null_fd > 2 {
                    libc::close(null_fd);
                }
            }
        }
        IO_HANDLE_CLASS =
            lean_register_external_class(Some(io_handle_finalizer), Some(io_handle_foreach));
        STREAM_STDOUT = lean_stream_of_handle(io_wrap_handle(stdio_out()));
        lean_mark_persistent(STREAM_STDOUT);
        STREAM_STDERR = lean_stream_of_handle(io_wrap_handle(stdio_err()));
        lean_mark_persistent(STREAM_STDERR);
        STREAM_STDIN = lean_stream_of_handle(io_wrap_handle(stdio_in()));
        lean_mark_persistent(STREAM_STDIN);
        // We want to handle SIGPIPE ourselves
        #[cfg(unix)]
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
}

pub(crate) unsafe fn embedded_nul_error(s: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: O2: the borrowed name gets the reference the error takes; the details are fresh.
    unsafe {
        lean_inc(s);
        lean_io_result_mk_error(lean_mk_io_error_invalid_argument_file(
            s,
            libc::EINVAL as u32,
            crate::string::mk_string("string contains NUL bytes"),
        ))
    }
}

/// The path of a Lean string as a C string, or `None` if it contains NUL bytes.
pub(crate) unsafe fn c_path(s: b_lean_obj_arg) -> Option<*const c_char> {
    // SAFETY: O1: a borrowed Lean string's bytes, which a NUL follows, so `strlen` stops within
    // them; the pointer lives as long as the borrow.
    unsafe {
        let p = lean_string_cstr(s) as *const c_char;
        if libc::strlen(p) != lean_string_size(s) - 1 {
            None
        } else {
            // spec 035 FR21: a file under a build directory being installed waits for it.
            slean_base::fsgate::wait_bytes(core::ffi::CStr::from_ptr(p).to_bytes());
            Some(p)
        }
    }
}

/// `Handle.mk (filename : @& String) (mode : FS.Mode) : IO Handle`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_mk(
    filename: b_lean_obj_arg,
    mode: u8,
) -> lean_obj_res {
    // SAFETY: IO3: a checked path (its bytes, NUL-terminated, live with the borrow) and C string
    // literal modes; the opened descriptor becomes a stream owned by a fresh handle (IO2).
    unsafe {
        let Some(fname) = c_path(filename) else {
            return embedded_nul_error(filename);
        };
        // spec 031 FR105: a file read by a lake worker's run.
        if mode == 0 || mode == 3 {
            crate::observe::open_read(core::ffi::CStr::from_ptr(fname).to_bytes());
        }
        #[cfg(unix)]
        let (fd, fp_mode) = {
            let flags = libc::O_CLOEXEC
                | match mode {
                    0 => libc::O_RDONLY,
                    1 => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                    2 => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_EXCL,
                    3 => libc::O_RDWR,
                    _ => libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND,
                };
            let fd = libc::open(fname, flags, 0o666);
            if slean_base::observe::on() {
                // The opened file's own metadata (`fstat`; the descriptor stays the stream's).
                let md = (fd != -1)
                    .then(|| {
                        let f = std::mem::ManuallyDrop::new(
                            <std::fs::File as std::os::fd::FromRawFd>::from_raw_fd(fd),
                        );
                        f.metadata().ok()
                    })
                    .flatten();
                slean_base::observe::opened(
                    lean_string_bytes(filename),
                    mode,
                    fd != -1,
                    md.as_ref(),
                );
            }
            let fp_mode: &core::ffi::CStr = match mode {
                0 => c"r",
                1 | 2 => c"w",
                3 => c"r+",
                _ => c"a",
            };
            (fd, fp_mode)
        };
        #[cfg(windows)]
        let (fd, fp_mode) = {
            let _ = fname;
            use std::os::windows::io::IntoRawHandle;
            let bytes = lean_string_bytes(filename);
            let path_s = String::from_utf8_lossy(bytes);
            let mut opts = std::fs::OpenOptions::new();
            match mode {
                0 => {
                    opts.read(true);
                }
                1 => {
                    opts.write(true).create(true).truncate(true);
                }
                2 => {
                    opts.write(true).create_new(true);
                }
                3 => {
                    opts.read(true).write(true);
                }
                _ => {
                    opts.append(true).create(true);
                }
            }
            let file = match opts.open(path_s.as_ref()) {
                Ok(f) => f,
                Err(e) => {
                    let code = win32_to_errno(e.raw_os_error().unwrap_or(0) as u32);
                    return lean_io_result_mk_error(lean_decode_io_error(code, filename));
                }
            };
            const O_BINARY: c_int = 0x8000;
            const O_RDONLY_W: c_int = 0;
            const O_APPEND_W: c_int = 0x0008;
            let oflags = O_BINARY
                | match mode {
                    0 => O_RDONLY_W,
                    4 => O_APPEND_W,
                    _ => 0,
                };
            let raw = file.into_raw_handle();
            let fd = _open_osfhandle(raw as isize, oflags);
            if fd == -1 {
                windows_sys::Win32::Foundation::CloseHandle(raw);
                return io_error_errno(filename);
            }
            let fp_mode: &core::ffi::CStr = match mode {
                0 => c"rb",
                1 | 2 => c"wb",
                3 => c"r+b",
                _ => c"ab",
            };
            (fd, fp_mode)
        };
        if fd == -1 {
            return io_error_errno(filename);
        }
        #[cfg(unix)]
        let fp = libc::fdopen(fd, fp_mode.as_ptr());
        #[cfg(windows)]
        let fp = _fdopen(fd, fp_mode.as_ptr());
        if fp.is_null() {
            let r = io_error_errno(filename);
            // the descriptor `fdopen` could not wrap is closed
            libc::close(fd);
            r
        } else {
            lean_io_result_mk_ok(io_wrap_handle(fp))
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_lock(h: b_lean_obj_arg, x: u8) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        #[cfg(unix)]
        let ok = libc::flock(
            libc::fileno(io_get_handle(h)),
            if x != 0 { libc::LOCK_EX } else { libc::LOCK_SH },
        ) == 0;
        #[cfg(windows)]
        let ok = {
            use windows_sys::Win32::Storage::FileSystem::{LOCKFILE_EXCLUSIVE_LOCK, LockFileEx};
            use windows_sys::Win32::System::IO::OVERLAPPED;
            let raw = _get_osfhandle(_fileno(io_get_handle(h)));
            let mut ov: OVERLAPPED = core::mem::zeroed();
            let flags = if x != 0 { LOCKFILE_EXCLUSIVE_LOCK } else { 0 };
            LockFileEx(raw as _, flags, 0, u32::MAX, u32::MAX, &mut ov) != 0
        };
        if ok {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            #[cfg(unix)]
            {
                io_error_errno(core::ptr::null_mut())
            }
            #[cfg(windows)]
            {
                let e = win32_to_errno(windows_sys::Win32::Foundation::GetLastError());
                lean_io_result_mk_error(lean_decode_io_error(e, core::ptr::null_mut()))
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_try_lock(
    h: b_lean_obj_arg,
    x: u8,
) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        #[cfg(unix)]
        {
            let op = (if x != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB;
            if libc::flock(libc::fileno(io_get_handle(h)), op) == 0 {
                lean_io_result_mk_ok(lean_box(1))
            } else if errno() == libc::EWOULDBLOCK {
                lean_io_result_mk_ok(lean_box(0))
            } else {
                io_error_errno(core::ptr::null_mut())
            }
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::Foundation::{ERROR_LOCK_VIOLATION, GetLastError};
            use windows_sys::Win32::Storage::FileSystem::{
                LOCKFILE_EXCLUSIVE_LOCK, LOCKFILE_FAIL_IMMEDIATELY, LockFileEx,
            };
            use windows_sys::Win32::System::IO::OVERLAPPED;
            let raw = _get_osfhandle(_fileno(io_get_handle(h)));
            let mut ov: OVERLAPPED = core::mem::zeroed();
            let flags =
                LOCKFILE_FAIL_IMMEDIATELY | if x != 0 { LOCKFILE_EXCLUSIVE_LOCK } else { 0 };
            if LockFileEx(raw as _, flags, 0, u32::MAX, u32::MAX, &mut ov) != 0 {
                lean_io_result_mk_ok(lean_box(1))
            } else {
                let err = GetLastError();
                if err == ERROR_LOCK_VIOLATION {
                    lean_io_result_mk_ok(lean_box(0))
                } else {
                    lean_io_result_mk_error(lean_decode_io_error(
                        win32_to_errno(err),
                        core::ptr::null_mut(),
                    ))
                }
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_unlock(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        #[cfg(unix)]
        {
            if libc::flock(libc::fileno(io_get_handle(h)), libc::LOCK_UN) == 0 {
                lean_io_result_mk_ok(lean_box(0))
            } else {
                io_error_errno(core::ptr::null_mut())
            }
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::Foundation::GetLastError;
            use windows_sys::Win32::Storage::FileSystem::UnlockFileEx;
            use windows_sys::Win32::System::IO::OVERLAPPED;
            let raw = _get_osfhandle(_fileno(io_get_handle(h)));
            let mut ov: OVERLAPPED = core::mem::zeroed();
            if UnlockFileEx(raw as _, 0, u32::MAX, u32::MAX, &mut ov) != 0 {
                lean_io_result_mk_ok(lean_box(0))
            } else {
                let e = win32_to_errno(GetLastError());
                lean_io_result_mk_error(lean_decode_io_error(e, core::ptr::null_mut()))
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_is_tty(h: b_lean_obj_arg) -> u8 {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        #[cfg(unix)]
        {
            (libc::isatty(libc::fileno(io_get_handle(h))) != 0) as u8
        }
        #[cfg(windows)]
        {
            (libc::isatty(_fileno(io_get_handle(h))) != 0) as u8
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_flush(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        if libc::fflush(io_get_handle(h)) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_rewind(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        if libc::fseek(io_get_handle(h), 0, libc::SEEK_SET) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_truncate(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        let fp = io_get_handle(h);
        #[cfg(unix)]
        let ok = libc::ftruncate(libc::fileno(fp), libc::ftello(fp)) == 0;
        #[cfg(windows)]
        let ok = _chsize_s(_fileno(fp), _ftelli64(fp)) == 0;
        if ok {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

/// The first buffer of a [`lean_io_prim_handle_read`]: doubled, up to the size asked for, while reads
/// fill it.
const READ_CHUNK: usize = 64 * 1024;

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_read(
    h: b_lean_obj_arg,
    nbytes: usize,
) -> lean_obj_res {
    // SAFETY: IO2, IO3: the borrowed handle's open stream; each `fread` fills at most the unfilled
    // capacity of a fresh byte array, its size kept at the bytes read so far; a larger array takes
    // over the bytes read, the old one released.
    unsafe {
        let fp = io_get_handle(h);
        if nbytes.checked_add(24).is_none() {
            return lean_io_result_mk_error(lean_decode_io_error(
                libc::ENOMEM,
                core::ptr::null_mut(),
            ));
        }
        // spec 010 FR22: the buffer grows as the bytes arrive (stock allocates all of `nbytes` up
        // front, and a language server client's `Content-Length: 900000000000` ended the server
        // on out-of-memory before a byte was read): the same `fread`s fill the same bytes.
        let mut res = lean_alloc_sarray(1, 0, nbytes.min(READ_CHUNK));
        if nbytes == 0 {
            return lean_io_result_mk_ok(res);
        }
        let mut n = 0usize;
        loop {
            let cap = lean_sarray_capacity(res);
            let got = libc::fread(lean_sarray_cptr(res).add(n) as *mut c_void, 1, cap - n, fp);
            n += got;
            lean_sarray_set_size(res, n);
            if n < cap || n == nbytes {
                break;
            }
            let bigger = lean_alloc_sarray(1, n, nbytes.min(cap.saturating_mul(2)));
            core::ptr::copy_nonoverlapping(lean_sarray_cptr(res), lean_sarray_cptr(bigger), n);
            lean_dec_ref(res);
            res = bigger;
        }
        if n > 0 {
            lean_sarray_set_size(res, n);
            lean_io_result_mk_ok(res)
        } else if libc::feof(fp) != 0 {
            #[cfg(unix)]
            libc::clearerr(fp);
            #[cfg(windows)]
            clearerr(fp);
            lean_sarray_set_size(res, n);
            lean_io_result_mk_ok(res)
        } else {
            let e = errno();
            lean_dec_ref(res);
            lean_io_result_mk_error(lean_decode_io_error(e, core::ptr::null_mut()))
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_write(
    h: b_lean_obj_arg,
    buf: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: IO2, IO3: the borrowed byte array's `n` bytes go to the borrowed handle's stream.
    unsafe {
        let n = lean_sarray_size(buf);
        let fp = io_get_handle(h);
        if slean_base::observe::on() {
            let fd = if fp == stdio_out() {
                1
            } else if fp == stdio_err() {
                2
            } else {
                0
            };
            slean_base::observe::output(fd, std::slice::from_raw_parts(lean_sarray_cptr(buf), n));
        }
        let m = libc::fwrite(lean_sarray_cptr(buf) as *const c_void, 1, n, fp);
        if m == n {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_get_line(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream, read under its own lock (`flockfile`) with
    // the unlocked `getc`.
    unsafe {
        let fp = io_get_handle(h);
        let mut result = Vec::new();
        flockfile(fp);
        loop {
            let c = getc_unlocked(fp);
            if c == libc::EOF {
                break;
            }
            result.push(c as u8);
            if c == b'\n' as c_int {
                break;
            }
        }
        funlockfile(fp);
        if libc::ferror(fp) != 0 {
            io_error_errno(core::ptr::null_mut())
        } else {
            if libc::feof(fp) != 0 {
                #[cfg(unix)]
                libc::clearerr(fp);
                #[cfg(windows)]
                clearerr(fp);
            }
            lean_io_result_mk_ok(crate::string::mk_string_from_bytes(&result))
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_put_str(
    h: b_lean_obj_arg,
    s: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: IO2, IO3: the borrowed string's bytes (without the NUL) go to the borrowed handle's
    // stream.
    unsafe {
        let n = lean_string_size(s) - 1;
        let fp = io_get_handle(h);
        if slean_base::observe::on() {
            let fd = if fp == stdio_out() {
                1
            } else if fp == stdio_err() {
                2
            } else {
                0
            };
            slean_base::observe::output(
                fd,
                std::slice::from_raw_parts(lean_string_cstr(s).cast(), n),
            );
        }
        let m = libc::fwrite(lean_string_cstr(s) as *const c_void, 1, n, fp);
        if m == n {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Time, randomness, heartbeats, environment, process exit

fn steady_now() -> std::time::Duration {
    #[cfg(unix)]
    {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `clock_gettime` writes the local `timespec`.
        unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
        std::time::Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32)
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Performance::{
            QueryPerformanceCounter, QueryPerformanceFrequency,
        };
        let (mut count, mut freq) = (0i64, 0i64);
        // SAFETY: both pointers are local `i64`s written by QPC/QPF.
        unsafe {
            QueryPerformanceFrequency(&mut freq);
            QueryPerformanceCounter(&mut count);
        }
        let nanos = if freq > 0 {
            ((count as u128) * 1_000_000_000 / (freq as u128)) as u64
        } else {
            0
        };
        std::time::Duration::from_nanos(nanos)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_mono_ms_now() -> lean_obj_res {
    lean_uint64_to_nat(steady_now().as_millis() as u64)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_mono_nanos_now() -> lean_obj_res {
    lean_uint64_to_nat(steady_now().as_nanos() as u64)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_get_current_time() -> lean_obj_res {
    // SAFETY: a fresh two-field constructor whose fields are fresh `Int`s.
    unsafe {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos() as i128)
            .unwrap_or(0);
        let ts = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(ts, 0, lean_int64_to_int((now / 1_000_000_000) as i64));
        lean_ctor_set(ts, 1, lean_int64_to_int((now % 1_000_000_000) as i64));
        lean_io_result_mk_ok(ts)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_get_random_bytes(nbytes: usize) -> lean_obj_res {
    // SAFETY: IO3: each call fills bytes `done..` of a fresh byte array of capacity `nbytes`,
    // within its remaining room; the size is set once all are filled.
    unsafe {
        // spec 031 FR106: random bytes after initialization are an input no plan observes
        // (`IO.stdGenRef`'s seed, drawn as it initializes, is used only through `IO.rand`, which
        // reports itself).
        if slean_base::observe::on() && !INITIALIZING.load(Ordering::Relaxed) {
            slean_base::observe::emit(&slean_base::observe::Event::Volatile { what: "randomness" });
        }
        // spec 010 FR42: as v4.36.0's runtime, a size whose array would overflow the address space
        // is an out-of-memory IO error, before anything is allocated (not an abort).
        if lean_alloc_sarray_would_overflow(1, nbytes) {
            return lean_io_result_mk_error(lean_decode_io_error(
                libc::ENOMEM,
                core::ptr::null_mut(),
            ));
        }
        let res = lean_alloc_sarray(1, 0, nbytes);
        let mut done = 0;
        while done < nbytes {
            // `getrandom` on Linux; `getentropy` on Darwin; `BCryptGenRandom` on Windows.
            #[cfg(target_os = "linux")]
            let n = libc::getrandom(
                lean_sarray_cptr(res).add(done) as *mut c_void,
                nbytes - done,
                0,
            );
            #[cfg(target_os = "macos")]
            let n = {
                let k = (nbytes - done).min(256);
                if libc::getentropy(lean_sarray_cptr(res).add(done) as *mut c_void, k) == 0 {
                    k as isize
                } else {
                    -1
                }
            };
            #[cfg(target_os = "windows")]
            let n = {
                use windows_sys::Win32::Security::Cryptography::{
                    BCRYPT_USE_SYSTEM_PREFERRED_RNG, BCryptGenRandom,
                };
                let k = (nbytes - done).min(u32::MAX as usize);
                if BCryptGenRandom(
                    core::ptr::null_mut(),
                    lean_sarray_cptr(res).add(done),
                    k as u32,
                    BCRYPT_USE_SYSTEM_PREFERRED_RNG,
                ) == 0
                {
                    k as isize
                } else {
                    *crate::os::errno_location() = libc::EIO;
                    -1
                }
            };
            if n < 0 {
                if errno() != libc::EINTR {
                    let e = errno();
                    lean_dec_ref(res);
                    return lean_io_result_mk_error(lean_decode_io_error(e, core::ptr::null_mut()));
                }
            } else {
                done += n as usize;
            }
        }
        lean_sarray_set_size(res, nbytes);
        lean_io_result_mk_ok(res)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_get_num_heartbeats() -> lean_obj_res {
    lean_uint64_to_nat(crate::alloc::get_num_heartbeats())
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_set_heartbeats(count: lean_obj_arg) -> lean_obj_res {
    // SAFETY: O2: the owned `Nat` is read, then released.
    unsafe {
        crate::alloc::set_heartbeats(lean_uint64_of_nat(count));
        lean_dec(count);
    }
    lean_box(0)
}

#[abi(frame)]
pub fn lean_io_getenv(var: Borrowed<'_>) -> Owned {
    let name = var.str_bytes().expect("a String");
    // a name holding a NUL has no variable (Lean's runtime: its C string ends there, unchecked)
    if name.contains(&0) {
        return Owned::none();
    }
    if !is_env_var_name(name) {
        return Owned::none();
    }
    // spec 044 FR8: check the bound session's environment overrides first so sessions never share
    // or mutate process-wide environment variables.
    let key = path_str(name);
    let found: Option<std::ffi::OsString> = match crate::session::env_var(key.as_ref()) {
        Some(Some(v)) => Some(std::ffi::OsString::from(v)),
        Some(None) => None,
        None => std::env::var_os(key.as_ref()),
    };
    match found {
        Some(v) => {
            // spec 031 FR105: a value a lake worker's run got.
            crate::observe::value(&String::from_utf8_lossy(name), v.as_encoded_bytes());
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::Env {
                    name,
                    value: Some(v.as_encoded_bytes()),
                });
            }
            Owned::some(Owned::string(v.as_encoded_bytes()))
        }
        None => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::Env { name, value: None });
            }
            Owned::none()
        }
    }
}

/// Functions run before the process exits through `IO.Process.exit` ([`at_exit`]), the newest
/// first: background work that must finish before the process ends (slean-meta's library-search
/// index saves, spec 027 FR7). Lean's shell ends with `IO.Process.exit`, so a dedicated task is
/// otherwise cut off with the process.
static EXIT_HOOKS: std::sync::Mutex<Vec<fn()>> = std::sync::Mutex::new(Vec::new());

/// Runs `f` before the process exits through `IO.Process.exit` (not `IO.Process.forceExit`).
pub fn at_exit(f: fn()) {
    EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()).push(f);
}

/// Ends the process with `code` after running [`at_exit`] hooks and flushing Rust and C stdio
/// streams (spec 010 FR41, spec 035 FR11).
///
/// On Windows, `std::process::exit` and UCRT `_exit` invoke `ExitProcess`, which suspends live
/// worker threads before running `DLL_PROCESS_DETACH` and FLS/TLS destructors (such as
/// `abandon_at_exit_win`), deadlocking whenever a suspended worker holds an allocator or CRT lock.
/// Once buffers are flushed, `TerminateProcess(GetCurrentProcess(), code as u32)` terminates the
/// process immediately without running detach/TLS callbacks on frozen threads.
pub fn process_exit(code: i32) -> ! {
    exit_impl(code, true, true)
}

fn exit_impl(code: i32, run_hooks: bool, flush: bool) -> ! {
    if run_hooks {
        let hooks = std::mem::take(&mut *EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()));
        for f in hooks.into_iter().rev() {
            f();
        }
    }
    if flush {
        use std::io::Write as _;
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
    }
    // SAFETY: on Windows, flushes every open C stream (when `flush` is set) and ends the current
    // process immediately via `TerminateProcess(GetCurrentProcess(), code as u32)` instead of UCRT
    // `exit`/`_exit` (`ExitProcess`, avoiding `DLL_PROCESS_DETACH`/FLS deadlocks with live
    // TaskManager workers); on Unix, calls `std::process::exit` when `run_hooks` or `_exit`
    // otherwise.
    unsafe {
        #[cfg(windows)]
        {
            if flush {
                libc::fflush(core::ptr::null_mut());
            }
            windows_sys::Win32::System::Threading::TerminateProcess(
                windows_sys::Win32::System::Threading::GetCurrentProcess(),
                code as u32,
            );
            std::process::abort()
        }
        #[cfg(not(windows))]
        {
            if run_hooks {
                std::process::exit(code as c_int)
            } else {
                libc::_exit(code as c_int)
            }
        }
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_exit(code: u8) -> lean_obj_res {
    // spec 044 FR10: Lean code's exit in a session ends the session, not the process
    if crate::session::end_by_exit(i32::from(code)) {
        return io_result_mk_error_str("the session exited");
    }
    exit_impl(i32::from(code), true, true)
}

#[abi]
pub extern "C-unwind" fn lean_io_force_exit(code: u8) -> lean_obj_res {
    if crate::session::end_by_exit(i32::from(code)) {
        return io_result_mk_error_str("the session exited");
    }
    exit_impl(i32::from(code), false, false)
}

/// `timeit {α : Type} (msg : @& String) (fn : IO α) : IO α`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_timeit(
    msg: b_lean_obj_arg,
    f: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: O2: the owned action is applied once; the borrowed message is only read; the
    // printed line is a fresh string passed on owned.
    unsafe {
        let start = steady_now();
        let r = lean_apply_1(f, lean_io_mk_world());
        let diff = (steady_now() - start).as_secs_f64();
        let m = String::from_utf8_lossy(lean_string_bytes(msg));
        let s = if diff < 1.0 {
            format!("{} {}ms", m, fmt_g3(diff * 1000.0))
        } else {
            format!("{} {}s", m, fmt_g3(diff))
        };
        io_eprintln(crate::string::mk_string(&s));
        r
    }
}

/// C++ `ostream << setprecision(3) << x` (`%.3g` without trailing zeros).
pub(crate) fn fmt_g3(x: f64) -> String {
    crate::float::format_g(x, 3)
}

/// The tool a multi-call binary runs as (`lake`, `leanchecker`, … as the name of the link in
/// `bin/` it was started through): `IO.appPath` is then the executable's directory joined with
/// that name, the path the tool's own executable has in Lean's toolchain (spec 004 FR26).
static APP_NAME: std::sync::OnceLock<std::ffi::OsString> = std::sync::OnceLock::new();

/// Sets the tool this process runs as, for `IO.appPath` (see [`APP_NAME`]); the first call wins.
pub fn set_app_name(name: &std::ffi::OsStr) {
    let _ = APP_NAME.set(name.to_os_string());
}

/// `IO.appPath` for an executable at `exe` (resolved, as `/proc/self/exe` gives it) running as
/// the tool `name`: `exe` itself, or the file `name` beside it when the binary runs as another
/// tool. A toolchain behind a symbolic link gives the resolved path, as Lean's own executables do.
pub fn app_path_as(exe: std::path::PathBuf, name: Option<&std::ffi::OsStr>) -> std::path::PathBuf {
    match name {
        Some(n) => {
            #[cfg(windows)]
            let target = {
                let exe_is_exe = exe
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("exe"));
                let n_path = std::path::Path::new(n);
                if exe_is_exe && n_path.extension().is_none() {
                    let mut s = n.to_os_string();
                    s.push(".exe");
                    s
                } else {
                    n.to_os_string()
                }
            };
            #[cfg(not(windows))]
            let target = n.to_os_string();
            if exe.file_name() != Some(target.as_os_str()) {
                exe.with_file_name(target)
            } else {
                exe
            }
        }
        None => exe,
    }
}

/// The tool among `tools` that a multi-call binary's program name (`argv[0]`, a path or a bare
/// name) names by its file name, if any (spec 004 FR26; strips `.exe` on Windows, spec 035 FR11).
pub fn tool_named<'a>(program: &std::ffi::OsStr, tools: &[&'a str]) -> Option<&'a str> {
    let name = std::path::Path::new(program).file_name()?.to_str()?;
    #[cfg(windows)]
    let name = name
        .strip_suffix(".exe")
        .or_else(|| name.strip_suffix(".EXE"))
        .unwrap_or(name);
    #[cfg(windows)]
    {
        tools.iter().copied().find(|t| t.eq_ignore_ascii_case(name))
    }
    #[cfg(not(windows))]
    {
        tools.iter().copied().find(|t| *t == name)
    }
}

#[abi(frame)]
pub fn lean_io_app_path() -> Owned {
    match std::env::current_exe() {
        Ok(p) => {
            let p = app_path_as(p, APP_NAME.get().map(|n| n.as_os_str()));
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::AppPath {
                    path: Some(p.as_os_str().as_encoded_bytes()),
                });
            }
            Owned::io_ok(Owned::string(p.as_os_str().as_encoded_bytes()))
        }
        Err(_) => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::AppPath { path: None });
            }
            Owned::io_user_error("failed to locate application")
        }
    }
}

#[abi(frame)]
pub fn lean_io_current_dir() -> Owned {
    // spec 031 FR105: a lake worker's run asked where it runs.
    crate::observe::current_dir();
    match std::env::current_dir() {
        Ok(p) => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::CurrentDir {
                    dir: Some(p.as_os_str().as_encoded_bytes()),
                });
            }
            Owned::io_ok(Owned::string(p.as_os_str().as_encoded_bytes()))
        }
        Err(_) => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::CurrentDir { dir: None });
            }
            Owned::io_user_error("failed to retrieve current working directory")
        }
    }
}

// ---------------------------------------------------------------------------------------------
// File system

/// spec 031 FR106: a change to the file system at `path` (`changed`: it changed something), for a
/// recorder.
fn mutated(what: &'static str, path: &[u8], changed: bool) {
    if slean_base::observe::on() {
        slean_base::observe::emit(&slean_base::observe::Event::Mutate {
            what,
            path,
            changed,
        });
    }
}

/// spec 017 FR45: a file the file system lacks that slean serves (a store-only release's Lean core:
/// the module part files `findOLean` names, which user code passes to `realPath` and `pathExists`):
/// its size and modification time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualFile {
    pub size: u64,
    pub mtime_sec: i64,
    pub mtime_nsec: u32,
}

/// Whether slean serves `path` (its bytes) as a file the file system lacks ([`VirtualFile`]):
/// `need_size` false when only its existence matters (its size is then 0).
pub type VirtualFileHook = fn(path: &[u8], need_size: bool) -> Option<VirtualFile>;

static VIRTUAL_FILE_HOOK: std::sync::OnceLock<VirtualFileHook> = std::sync::OnceLock::new();

/// Sets the hook [`lean_io_realpath`] and `IO.FS.metadata` ask about a path the file system
/// lacks (slean-env's store-held module parts; set once at startup).
pub fn set_virtual_file_hook(hook: VirtualFileHook) {
    let _ = VIRTUAL_FILE_HOOK.set(hook);
}

fn virtual_file(path: &[u8], need_size: bool) -> Option<VirtualFile> {
    VIRTUAL_FILE_HOOK.get()?(path, need_size)
}

/// `System.FilePath.pathExists`'s answer for `path`: whether its `IO.FS.metadata` (following
/// symbolic links) succeeds, the size a served file's metadata reports left out (spec 017 FR45: it
/// decodes the module holding the part, in every process). The file system's answer, else whether
/// slean serves the path ([`VirtualFile`]); a path holding a NUL byte has no metadata.
pub fn path_exists(path: &[u8]) -> bool {
    if path.contains(&0) {
        return false;
    }
    // spec 035 FR21: a file under a build directory being installed waits for it.
    slean_base::fsgate::wait_bytes(path);
    let md = std::fs::metadata(path_str(path).as_ref());
    if slean_base::observe::on() {
        slean_base::observe::emit(&slean_base::observe::Event::Stat {
            path,
            follow: true,
            stamp: md.as_ref().ok().map(slean_base::observe::Stamp::of),
        });
    }
    match md {
        Ok(_) => true,
        Err(e) => {
            e.kind() == std::io::ErrorKind::NotFound && {
                let v = virtual_file(path, false).is_some();
                if v && slean_base::observe::on() {
                    slean_base::observe::emit(&slean_base::observe::Event::Volatile {
                        what: "a file slean serves",
                    });
                }
                v
            }
        }
    }
}

/// The real path of a file slean serves ([`VirtualFile`]): its nearest existing ancestor's real
/// path, then the components after it.
fn virtual_realpath(path: &[u8]) -> Option<std::path::PathBuf> {
    virtual_file(path, false)?;
    let p = std::path::Path::new(std::str::from_utf8(path).ok()?);
    let mut rest: Vec<&std::ffi::OsStr> = Vec::new();
    let mut at = p;
    loop {
        let probe = if at.as_os_str().is_empty() {
            std::path::Path::new(".")
        } else {
            at
        };
        if let Ok(mut real) = std::fs::canonicalize(probe) {
            real.extend(rest.iter().rev());
            return Some(real);
        }
        rest.push(at.file_name()?);
        at = at.parent()?;
    }
}

#[abi(frame)]
pub fn lean_io_realpath(filename: Owned) -> Owned {
    let name = filename.borrow();
    let path = match fs_path(name) {
        Ok(path) => path,
        Err(e) => return e,
    };
    // `realpath` on Unix (std's `canonicalize`); any failure is the file's absence, as Lean's
    let real = std::fs::canonicalize(path.as_ref()).or_else(|e| {
        // spec 017 FR45: a file slean serves, the file system lacking it.
        (e.kind() == std::io::ErrorKind::NotFound)
            .then(|| virtual_realpath(name.str_bytes().unwrap_or_default()))
            .flatten()
            .ok_or(e)
    });
    match real {
        Ok(real) => {
            // Windows: without the verbatim prefix `canonicalize` adds
            #[cfg(windows)]
            let real = {
                let s = real.to_string_lossy().into_owned();
                std::path::PathBuf::from(s.strip_prefix(r"\\?\").unwrap_or(&s))
            };
            // spec 031 FR105: a value a lake worker's run got.
            crate::observe::value("realPath", real.as_os_str().as_encoded_bytes());
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::RealPath {
                    path: name.str_bytes().unwrap_or_default(),
                    real: Some(real.as_os_str().as_encoded_bytes()),
                });
            }
            Owned::io_ok(Owned::string(real.as_os_str().as_encoded_bytes()))
        }
        Err(_) => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::RealPath {
                    path: name.str_bytes().unwrap_or_default(),
                    real: None,
                });
            }
            Owned::io_file_not_found(name)
        }
    }
}

/// `readDir : @& FilePath → IO (Array DirEntry)` with `DirEntry = {root, filename}`.
#[abi(frame)]
pub fn lean_io_read_dir(dirname: Borrowed<'_>) -> Owned {
    let path = match fs_path(dirname) {
        Ok(path) => path,
        Err(e) => return e,
    };
    // spec 031 FR105: a directory a lake worker's run listed reads its entries.
    crate::observe::open_read(dirname.str_bytes().unwrap_or_default());
    // `opendir`/`readdir` on Unix, without `.` and `..` (std's `read_dir`)
    let rd = match std::fs::read_dir(path.as_ref()) {
        Ok(rd) => rd,
        Err(e) => {
            if slean_base::observe::on() {
                slean_base::observe::emit(&slean_base::observe::Event::List {
                    path: dirname.str_bytes().unwrap_or_default(),
                    names: None,
                });
            }
            return Owned::io_os_error(errno_of(&e), Some(&dirname));
        }
    };
    let mut seen: Vec<Vec<u8>> = Vec::new();
    let observing = slean_base::observe::on();
    let entries = rd
        // an entry that cannot be read is left out (std ends the listing after a failed `readdir`)
        .filter_map(Result::ok)
        .map(|entry| {
            if observing {
                seen.push(entry.file_name().as_encoded_bytes().to_vec());
            }
            // `IO.FS.DirEntry`: the directory (a new reference to the name) and the entry's name
            let name = Owned::string(entry.file_name().as_encoded_bytes());
            Owned::ctor(0, vec![dirname.to_owned(), name], &[])
        })
        .collect();
    if observing {
        slean_base::observe::emit(&slean_base::observe::Event::List {
            path: dirname.str_bytes().unwrap_or_default(),
            names: Some(&seen),
        });
    }
    Owned::io_ok(Owned::array(entries))
}

#[cfg(windows)]
fn filetime_to_unix(ft_100ns: u64) -> (i64, i64) {
    const EPOCH_DIFF_100NS: i128 = 116_444_736_000_000_000;
    let delta = ft_100ns as i128 - EPOCH_DIFF_100NS;
    let sec = delta.div_euclid(10_000_000) as i64;
    let nsec = (delta.rem_euclid(10_000_000) * 100) as i64;
    (sec, nsec)
}

/// `IO.FS.Metadata` of `filename`: accessed, modified, byteSize, (nlink), type; following a symbolic
/// link (`stat`) or not (`lstat`), as std's `metadata` and `symlink_metadata`.
fn stat_common(filename: Borrowed<'_>, follow: bool) -> Owned {
    let path = match fs_path(filename) {
        Ok(path) => path,
        Err(e) => return e,
    };
    let md = if follow {
        std::fs::metadata(path.as_ref())
    } else {
        std::fs::symlink_metadata(path.as_ref())
    };
    if slean_base::observe::on() {
        slean_base::observe::emit(&slean_base::observe::Event::Stat {
            path: filename.str_bytes().unwrap_or_default(),
            follow,
            stamp: md.as_ref().ok().map(slean_base::observe::Stamp::of),
        });
    }
    let (accessed, modified, size, nlink, ty) = match md {
        Ok(md) => {
            let ft = md.file_type();
            let ty: u8 = if ft.is_symlink() {
                2
            } else if ft.is_dir() {
                0
            } else if ft.is_file() {
                1
            } else {
                3
            };
            #[cfg(unix)]
            let (a, m, nlink) = {
                use std::os::unix::fs::MetadataExt;
                (
                    (md.atime(), md.atime_nsec()),
                    (md.mtime(), md.mtime_nsec()),
                    md.nlink(),
                )
            };
            #[cfg(windows)]
            let (a, m, nlink) = {
                use std::os::windows::fs::MetadataExt;
                (
                    filetime_to_unix(md.last_access_time()),
                    filetime_to_unix(md.last_write_time()),
                    1u64,
                )
            };
            (a, m, md.len(), nlink, ty)
        }
        Err(e) => {
            // spec 017 FR45: a file slean serves, the file system lacking it: a regular file.
            let v = (e.kind() == std::io::ErrorKind::NotFound)
                .then(|| virtual_file(filename.str_bytes().unwrap_or_default(), true))
                .flatten();
            match v {
                Some(v) => {
                    if slean_base::observe::on() {
                        slean_base::observe::emit(&slean_base::observe::Event::Volatile {
                            what: "a file slean serves",
                        });
                    }
                    let t = (v.mtime_sec, i64::from(v.mtime_nsec));
                    (t, t, v.size, 1, 1)
                }
                None => return Owned::io_uv_error(-errno_of(&e), Some(&filename)),
            }
        }
    };
    // `IO.FS.SystemTime`: seconds (an `Int`) and nanoseconds (a `UInt32`)
    let time = |(sec, nsec): (i64, i64)| {
        Owned::ctor(0, vec![Owned::int(sec)], &(nsec as u32).to_ne_bytes())
    };
    let mut scalars = Vec::with_capacity(2 * 8 + 1);
    scalars.extend_from_slice(&size.to_ne_bytes());
    scalars.extend_from_slice(&nlink.to_ne_bytes());
    scalars.push(ty);
    Owned::io_ok(Owned::ctor(
        0,
        vec![time(accessed), time(modified)],
        &scalars,
    ))
}

#[abi(frame)]
pub fn lean_io_metadata(filename: Borrowed<'_>) -> Owned {
    stat_common(filename, true)
}

#[abi(frame)]
pub fn lean_io_symlink_metadata(filename: Borrowed<'_>) -> Owned {
    stat_common(filename, false)
}

#[abi(frame)]
pub fn lean_io_create_dir(p: Borrowed<'_>) -> Owned {
    let path = match fs_path(p) {
        Ok(path) => path,
        Err(e) => return e,
    };
    // `mkdir` with mode 0777 on Unix (std's `create_dir`)
    let r = std::fs::create_dir(path.as_ref());
    mutated("create-dir", p.str_bytes().unwrap_or_default(), r.is_ok());
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&p)),
    }
}

#[abi(frame)]
pub fn lean_io_remove_dir(p: Borrowed<'_>) -> Owned {
    let path = match fs_path(p) {
        Ok(path) => path,
        Err(e) => return e,
    };
    let r = std::fs::remove_dir(path.as_ref());
    mutated("remove", p.str_bytes().unwrap_or_default(), r.is_ok());
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&p)),
    }
}

#[abi(frame)]
pub fn lean_io_rename(from: Borrowed<'_>, to: Borrowed<'_>) -> Owned {
    let (f, t) = match (fs_path(from), fs_path(to)) {
        (Ok(f), Ok(t)) => (f, t),
        (Err(e), _) | (_, Err(e)) => return e,
    };
    // `rename` on Unix, `MoveFileExW` replacing an existing file on Windows (std's `rename`)
    let r = std::fs::rename(f.as_ref(), t.as_ref());
    mutated("rename", from.str_bytes().unwrap_or_default(), r.is_ok());
    mutated("rename", to.str_bytes().unwrap_or_default(), r.is_ok());
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => {
            // the error names "`from` and/or `to`"
            let mut both = from.str_bytes().unwrap_or_default().to_vec();
            both.extend_from_slice(b" and/or ");
            both.extend_from_slice(to.str_bytes().unwrap_or_default());
            Owned::io_os_error(errno_of(&e), Some(&Owned::string(&both)))
        }
    }
}

/// The error of a failed rename of `from` to `to`, from `errno`: about "`from` and/or `to`".
#[cfg(not(windows))]
unsafe fn rename_error(from: b_lean_obj_arg, to: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: caller guarantees `from` and `to` are valid borrowed Lean `String` objects.
    unsafe {
        let e = errno();
        let mut both = lean_string_bytes(from).to_vec();
        both.extend_from_slice(b" and/or ");
        both.extend_from_slice(lean_string_bytes(to));
        let out = crate::string::mk_string_from_bytes(&both);
        let r = lean_io_result_mk_error(lean_decode_io_error(e, out));
        lean_dec(out);
        r
    }
}

/// `IO.FS.renameIfNew (old new : @& FilePath) : IO Unit` (`lean_io_rename_if_new`, Lean v4.37's io.cpp):
/// a rename that fails when `new` exists (`renameat2`'s `RENAME_NOREPLACE`; `renameatx_np`'s
/// `RENAME_EXCL` on Darwin; `MoveFileExW(..., 0)` on Windows).
///
/// # Safety
/// `from` and `to` are live strings (borrowed).
pub unsafe fn rename_if_new(from: b_lean_obj_arg, to: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        mutated("rename", lean_string_bytes(from), true);
        mutated("rename", lean_string_bytes(to), true);
        let Some(f) = c_path(from) else {
            return embedded_nul_error(from);
        };
        let Some(t) = c_path(to) else {
            return embedded_nul_error(to);
        };
        #[cfg(target_os = "linux")]
        let ok = libc::syscall(
            libc::SYS_renameat2,
            libc::AT_FDCWD,
            f,
            libc::AT_FDCWD,
            t,
            libc::RENAME_NOREPLACE,
        ) == 0;
        #[cfg(target_os = "macos")]
        let ok = libc::renameatx_np(libc::AT_FDCWD, f, libc::AT_FDCWD, t, libc::RENAME_EXCL) == 0;
        // io.cpp: on Windows a user error naming both paths and Windows' error code
        #[cfg(target_os = "windows")]
        {
            let _ = (f, t);
            use windows_sys::Win32::Foundation::GetLastError;
            use windows_sys::Win32::Storage::FileSystem::MoveFileExW;
            let (fb, tb) = (lean_string_bytes(from), lean_string_bytes(to));
            let (fw, tw) = (utf16_path(fb), utf16_path(tb));
            if MoveFileExW(fw.as_ptr(), tw.as_ptr(), 0) != 0 {
                return lean_io_result_mk_ok(lean_box(0));
            }
            let msg = format!(
                "failed to rename '{}' to '{}': {}",
                String::from_utf8_lossy(fb),
                String::from_utf8_lossy(tb),
                GetLastError()
            );
            io_result_mk_error_str(&msg)
        }
        #[cfg(not(target_os = "windows"))]
        {
            if ok {
                return lean_io_result_mk_ok(lean_box(0));
            }
            rename_error(from, to)
        }
    }
}

/// `IO.FS.renameIfNew` (v4.37): [`rename_if_new`].
#[abi]
pub unsafe extern "C-unwind" fn lean_io_rename_if_new(
    from: b_lean_obj_arg,
    to: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: Lean's C ABI guarantees `from` and `to` are valid borrowed `String` objects.
    unsafe { rename_if_new(from, to) }
}

/// `hardLink (orig link : @& FilePath) : IO Unit`
#[abi(frame)]
pub fn lean_io_hard_link(orig: Borrowed<'_>, link: Borrowed<'_>) -> Owned {
    let (o, l) = match (fs_path(orig), fs_path(link)) {
        (Ok(o), Ok(l)) => (o, l),
        (Err(e), _) | (_, Err(e)) => return e,
    };
    let r = std::fs::hard_link(o.as_ref(), l.as_ref());
    mutated("link", link.str_bytes().unwrap_or_default(), r.is_ok());
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(-errno_of(&e), Some(&orig)),
    }
}

/// libuv's `uv_os_tmpdir`: `$TMPDIR`, `$TMP`, `$TEMP`, `$TEMPDIR`, else `/tmp`, without a
/// trailing slash.
#[cfg(unix)]
fn uv_os_tmpdir() -> Vec<u8> {
    let mut dir = ["TMPDIR", "TMP", "TEMP", "TEMPDIR"]
        .iter()
        .find_map(std::env::var_os)
        .map(|v| v.into_encoded_bytes())
        .unwrap_or_else(|| b"/tmp".to_vec());
    if dir.len() > 1 && dir.last() == Some(&b'/') {
        dir.pop();
    }
    dir
}

/// The `tmp.XXXXXXXX` template in the temporary directory.
#[cfg(unix)]
fn temp_template() -> Result<Vec<u8>, c_int> {
    let mut path = uv_os_tmpdir();
    if path.is_empty() {
        return Err(-libc::ENOENT);
    }
    if path.last() != Some(&b'/') {
        path.push(b'/');
    }
    path.extend_from_slice(b"tmp.XXXXXXXX\0");
    Ok(path)
}

#[cfg(windows)]
fn win_temp_candidate() -> std::path::PathBuf {
    use core::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let t = steady_now().as_nanos() as u64;
    let hash = t
        .wrapping_mul(6364136223846793005)
        .wrapping_add(n.wrapping_mul(1442695040888963407))
        ^ (std::process::id() as u64);
    std::env::temp_dir().join(format!("tmp.{:08x}", (hash >> 16) as u32))
}

/// Whether `name` can name an environment variable (io.cpp's `is_env_var_name`): not empty, and
/// without `=` (on Windows, after its first character: the hidden variables such as `=C:`).
pub fn is_env_var_name(name: &[u8]) -> bool {
    let rest = if cfg!(windows) {
        name.get(1..).unwrap_or_default()
    } else {
        name
    };
    !name.is_empty() && !rest.contains(&b'=')
}

/// `createTempFile : IO (Handle × FilePath)`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_create_tempfile() -> lean_obj_res {
    // SAFETY: IO3: creates a fresh exclusive temporary file, wraps its descriptor in a stream
    // owned by a fresh handle (IO2), and returns a fresh pair with both fields set.
    unsafe {
        mutated("temp", b"", true);
        #[cfg(unix)]
        {
            let mut path = match temp_template() {
                Ok(p) => p,
                Err(e) => {
                    return lean_io_result_mk_error(lean_decode_uv_error(e, core::ptr::null_mut()));
                }
            };
            let fd = crate::os::mkostemp(path.as_mut_ptr() as *mut c_char, libc::O_CLOEXEC);
            if fd < 0 {
                return lean_io_result_mk_error(lean_decode_uv_error(
                    -errno(),
                    core::ptr::null_mut(),
                ));
            }
            let fp = libc::fdopen(fd, c"r+".as_ptr());
            // a descriptor `fdopen` cannot wrap is closed, its file removed
            if fp.is_null() {
                let e = errno();
                libc::close(fd);
                libc::unlink(path.as_ptr() as *const c_char);
                return lean_io_result_mk_error(lean_decode_io_error(e, core::ptr::null_mut()));
            }
            let pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, io_wrap_handle(fp));
            lean_ctor_set(
                pair,
                1,
                crate::string::mk_string_from_bytes(&path[..path.len() - 1]),
            );
            lean_io_result_mk_ok(pair)
        }
        #[cfg(windows)]
        {
            use std::os::windows::io::IntoRawHandle;
            const O_BINARY: c_int = 0x8000;
            for _ in 0..128 {
                let path = win_temp_candidate();
                match std::fs::OpenOptions::new()
                    .read(true)
                    .write(true)
                    .create_new(true)
                    .open(&path)
                {
                    Ok(f) => {
                        let raw = f.into_raw_handle();
                        let fd = _open_osfhandle(raw as isize, O_BINARY);
                        if fd < 0 {
                            windows_sys::Win32::Foundation::CloseHandle(raw);
                            let _ = std::fs::remove_file(&path);
                            return io_error_errno(core::ptr::null_mut());
                        }
                        let fp = _fdopen(fd, c"r+b".as_ptr());
                        if fp.is_null() {
                            let e = errno();
                            libc::close(fd);
                            let _ = std::fs::remove_file(&path);
                            return lean_io_result_mk_error(lean_decode_io_error(
                                e,
                                core::ptr::null_mut(),
                            ));
                        }
                        let pair = lean_alloc_ctor(0, 2, 0);
                        lean_ctor_set(pair, 0, io_wrap_handle(fp));
                        lean_ctor_set(pair, 1, crate::string::mk_string(&path.to_string_lossy()));
                        return lean_io_result_mk_ok(pair);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        let code = win32_to_errno(e.raw_os_error().unwrap_or(0) as u32);
                        return lean_io_result_mk_error(lean_decode_uv_error(
                            -code,
                            core::ptr::null_mut(),
                        ));
                    }
                }
            }
            lean_io_result_mk_error(lean_decode_uv_error(-libc::EEXIST, core::ptr::null_mut()))
        }
    }
}

/// `createTempDir : IO FilePath`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_create_tempdir() -> lean_obj_res {
    // SAFETY: IO3: creates a fresh unique temporary directory and returns its path.
    unsafe {
        mutated("temp", b"", true);
        #[cfg(unix)]
        {
            let mut path = match temp_template() {
                Ok(p) => p,
                Err(e) => {
                    return lean_io_result_mk_error(lean_decode_uv_error(e, core::ptr::null_mut()));
                }
            };
            if libc::mkdtemp(path.as_mut_ptr() as *mut c_char).is_null() {
                return lean_io_result_mk_error(lean_decode_uv_error(
                    -errno(),
                    core::ptr::null_mut(),
                ));
            }
            lean_io_result_mk_ok(crate::string::mk_string_from_bytes(&path[..path.len() - 1]))
        }
        #[cfg(windows)]
        {
            for _ in 0..128 {
                let path = win_temp_candidate();
                match std::fs::create_dir(&path) {
                    Ok(()) => {
                        return lean_io_result_mk_ok(crate::string::mk_string(
                            &path.to_string_lossy(),
                        ));
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        let code = win32_to_errno(e.raw_os_error().unwrap_or(0) as u32);
                        return lean_io_result_mk_error(lean_decode_uv_error(
                            -code,
                            core::ptr::null_mut(),
                        ));
                    }
                }
            }
            lean_io_result_mk_error(lean_decode_uv_error(-libc::EEXIST, core::ptr::null_mut()))
        }
    }
}

#[abi(frame)]
pub fn lean_io_remove_file(filename: Borrowed<'_>) -> Owned {
    let p = match fs_path(filename) {
        Ok(p) => p,
        Err(e) => return e,
    };
    let r = std::fs::remove_file(p.as_ref());
    mutated(
        "remove",
        filename.str_bytes().unwrap_or_default(),
        r.is_ok(),
    );
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(-errno_of(&e), Some(&filename)),
    }
}

/// `IO.setAccessRights (filename : @& String) (mode : UInt32) : IO Unit`
#[abi]
pub unsafe extern "C-unwind" fn lean_chmod(filename: b_lean_obj_arg, mode: u32) -> lean_obj_res {
    // SAFETY: IO3: a checked path.
    unsafe {
        let Some(p) = c_path(filename) else {
            return embedded_nul_error(filename);
        };
        #[cfg(unix)]
        let rc = libc::chmod(p, mode as libc::mode_t);
        #[cfg(windows)]
        let rc = libc::chmod(p, (mode & 0o600) as c_int);
        mutated("chmod", lean_string_bytes(filename), rc == 0);
        if rc == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(filename)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Process information (`src/runtime/process.cpp`)

#[abi(frame)]
pub fn lean_io_process_get_current_dir() -> Owned {
    // `getcwd` on Unix (std's `current_dir`)
    match std::env::current_dir() {
        Ok(p) => Owned::io_ok(Owned::string(p.as_os_str().as_encoded_bytes())),
        Err(e) => Owned::io_os_error(errno_of(&e), None),
    }
}

#[abi(frame)]
pub fn lean_io_process_set_current_dir(path: Borrowed<'_>) -> Owned {
    // an embedded NUL ends the path, as `chdir` of the string's C string in Lean's runtime
    let bytes = path.str_bytes().expect("a String");
    let bytes = bytes.split(|&b| b == 0).next().unwrap_or_default();
    mutated("chdir", bytes, true);
    match std::env::set_current_dir(path_str(bytes).as_ref()) {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&path)),
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_process_get_pid() -> u32 {
    std::process::id()
}

#[abi]
pub extern "C-unwind" fn lean_io_get_tid() -> u64 {
    // the kernel's thread id: `gettid` on Linux, `pthread_threadid_np` on Darwin,
    // `GetCurrentThreadId` on Windows (as Lean's io.cpp)
    // SAFETY: thread-id queries take no borrowed pointers (Darwin writes the local `tid`).
    unsafe {
        #[cfg(target_os = "linux")]
        let tid = libc::syscall(libc::SYS_gettid) as u64;
        #[cfg(target_os = "macos")]
        let tid = {
            let mut tid: u64 = 0;
            libc::pthread_threadid_np(0, &mut tid);
            tid
        };
        #[cfg(target_os = "windows")]
        let tid = windows_sys::Win32::System::Threading::GetCurrentThreadId() as u64;
        tid
    }
}

// ---------------------------------------------------------------------------------------------
// Windows time zone database (not available elsewhere, as in Lean)

/// `Std.Time.Database.Windows.getNextTransition`
#[abi]
pub unsafe extern "C-unwind" fn lean_windows_get_next_transition(
    _tz: b_lean_obj_arg,
    _tm: u64,
    _default_time: u8,
) -> lean_obj_res {
    // SAFETY: a fresh error result with a fresh message.
    unsafe {
        lean_io_result_mk_error(lean_mk_io_error_invalid_argument(
            libc::EINVAL as u32,
            crate::string::mk_string("failed to get timezone, its windows only."),
        ))
    }
}

/// `Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt`
#[abi]
pub unsafe extern "C-unwind" fn lean_get_windows_local_timezone_id_at(_tm: u64) -> lean_obj_res {
    // SAFETY: a fresh error result with a fresh message.
    unsafe {
        lean_io_result_mk_error(lean_mk_io_error_invalid_argument(
            libc::EINVAL as u32,
            crate::string::mk_string("timezone retrieval is Windows-only"),
        ))
    }
}

/// Unit tests link without Lean's `Init`: with the `abi` feature every exported function is kept,
/// so the `Init` functions the runtime calls need definitions there. They are never called. Other
/// crates' tests get them from slean-init, which ports them (spec 010 FR20).
#[cfg(all(test, feature = "abi"))]
mod init_for_tests {
    macro_rules! absent {
        ($($name:ident),* $(,)?) => {$(
            #[unsafe(no_mangle)]
            extern "C-unwind" fn $name() -> ! {
                panic!(concat!("`", stringify!($name), "` is defined by Lean's Init, not linked into unit tests"))
            }
        )*};
    }
    absent!(
        lean_stream_of_handle,
        lean_io_error_to_string,
        lean_mk_io_error_already_exists,
        lean_mk_io_error_already_exists_file,
        lean_mk_io_error_hardware_fault,
        lean_mk_io_error_illegal_operation,
        lean_mk_io_error_inappropriate_type,
        lean_mk_io_error_inappropriate_type_file,
        lean_mk_io_error_interrupted,
        lean_mk_io_error_invalid_argument,
        lean_mk_io_error_invalid_argument_file,
        lean_mk_io_error_no_file_or_directory,
        lean_mk_io_error_no_such_thing,
        lean_mk_io_error_no_such_thing_file,
        lean_mk_io_error_other_error,
        lean_mk_io_error_permission_denied,
        lean_mk_io_error_permission_denied_file,
        lean_mk_io_error_protocol_error,
        lean_mk_io_error_resource_busy,
        lean_mk_io_error_resource_exhausted,
        lean_mk_io_error_resource_exhausted_file,
        lean_mk_io_error_resource_vanished,
        lean_mk_io_error_time_expired,
        lean_mk_io_error_unsatisfied_constraints,
        lean_mk_io_error_unsupported_operation,
        lean_mk_io_user_error,
    );
}

/// `allocprof {α : Type} (msg : @& String) (fn : IO α) : IO α`: allocation statistics are not
/// collected (as in Lean's release builds, without `LEAN_RUNTIME_STATS`).
#[abi]
pub unsafe extern "C-unwind" fn lean_io_allocprof(
    msg: b_lean_obj_arg,
    f: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: O2: the owned action is applied once; the borrowed message's bytes are copied into
    // a fresh string passed on owned.
    unsafe {
        let res = lean_apply_1(f, lean_io_mk_world());
        let mut out = lean_string_bytes(msg).to_vec();
        out.extend_from_slice(b"\nAllocation profiling data is not available, compile lean using `-D RUNTIME_STATS=ON`\n");
        io_eprintln(crate::string::mk_string_from_bytes(&out));
        res
    }
}

/// `ByteSlice` equality: `{ byteArray, start, stop }` views compared bytewise.
#[abi]
pub unsafe extern "C-unwind" fn lean_byteslice_beq(a: b_lean_obj_arg, b: b_lean_obj_arg) -> u8 {
    // SAFETY: O1: two borrowed `ByteSlice`s (a byte array and two small `Nat` bounds within it,
    // the structure's invariant), compared over their `na` bytes.
    unsafe {
        if a == b {
            return 1;
        }
        let view = |s: b_lean_obj_arg| {
            let arr = lean_ctor_get(s, 0);
            let (start, end) = (
                lean_unbox(lean_ctor_get(s, 1)),
                lean_unbox(lean_ctor_get(s, 2)),
            );
            (arr, start, end - start)
        };
        let ((xa, sa, na), (xb, sb, nb)) = (view(a), view(b));
        if na != nb {
            return 0;
        }
        if na == 0 {
            return 1;
        }
        let pa = core::slice::from_raw_parts(lean_sarray_cptr(xa).add(sa), na);
        let pb = core::slice::from_raw_parts(lean_sarray_cptr(xb).add(sb), na);
        (pa == pb) as u8
    }
}

/// `IO.Runtime.deepCopy`'s copy of `o` (`lean_runtime_deep_copy`, Lean v4.37's io.cpp): a fresh
/// single-threaded graph equal to `o`'s, sharing inside it preserved, an array's capacity its size.
/// A closure keeps its code, an evaluated thunk or a finished task (or a resolved promise's) is
/// copied with its value; an external object, a reference, an unevaluated thunk or an unfinished
/// task is an error (the partial copy, a valid graph, is released).
///
/// # Safety
/// `o` is a live object (borrowed).
pub unsafe fn deep_copy(o: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: every slot written is a field, element, argument or value cell of an object made
    // here (held by `root`'s graph), filled with `lean_box(0)` until its copy is stored; the sources
    // are live, borrowed through `o`'s graph; a task's or thunk's value is read once it is set.
    unsafe {
        let mut root: *mut lean_object = lean_box(0);
        let mut copies: std::collections::HashMap<*mut lean_object, *mut lean_object> =
            Default::default();
        let mut todo: Vec<(*mut lean_object, *mut *mut lean_object)> = vec![(o, &raw mut root)];
        // A copy of a finished task whose value is scheduled; null when it has not finished.
        let copy_finished_task = |src: *mut lean_task_object,
                                  todo: &mut Vec<(*mut lean_object, *mut *mut lean_object)>|
         -> *mut lean_object {
            let v = (*src).m_value.load(core::sync::atomic::Ordering::Acquire);
            if v.is_null() {
                return core::ptr::null_mut();
            }
            let t = crate::task::lean_task_pure(lean_box(0));
            todo.push((v, (*lean_to_task(t)).m_value.as_ptr()));
            t
        };
        let fail = |root: *mut lean_object, msg: &str| -> lean_obj_res {
            lean_dec(root);
            io_result_mk_error_str(msg)
        };
        while let Some((src, slot)) = todo.pop() {
            if lean_is_scalar(src) {
                *slot = src;
                continue;
            }
            if let Some(&c) = copies.get(&src) {
                lean_inc(c);
                *slot = c;
                continue;
            }
            let tag = lean_ptr_tag(src);
            let new_o = if tag <= LeanMaxCtorTag {
                let sz = crate::object::lean_object_byte_size(src);
                let num_objs = lean_ctor_num_objs(src) as usize;
                let n = lean_alloc_ctor_memory(sz as u32);
                lean_set_st_header(n, tag as u32, num_objs as u32);
                let off = core::mem::size_of::<lean_ctor_object>() + num_objs * 8;
                core::ptr::copy_nonoverlapping(
                    (src as *const u8).add(off),
                    (n as *mut u8).add(off),
                    sz - off,
                );
                let (src_objs, new_objs) = (lean_ctor_obj_cptr(src), lean_ctor_obj_cptr(n));
                for i in 0..num_objs {
                    *new_objs.add(i) = lean_box(0);
                    todo.push((*src_objs.add(i), new_objs.add(i)));
                }
                n
            } else {
                match tag {
                    LeanArray => {
                        let sz = lean_array_size(src);
                        let n = lean_alloc_array(sz, sz);
                        let (s, d) = (lean_array_cptr(src), lean_array_cptr(n));
                        for i in 0..sz {
                            *d.add(i) = lean_box(0);
                            todo.push((*s.add(i), d.add(i)));
                        }
                        n
                    }
                    LeanScalarArray => {
                        let sz = lean_sarray_size(src);
                        let elem = lean_sarray_elem_size(src);
                        let n = lean_alloc_sarray(elem, sz, sz);
                        core::ptr::copy_nonoverlapping(
                            lean_sarray_cptr(src),
                            lean_sarray_cptr(n),
                            elem as usize * sz,
                        );
                        n
                    }
                    LeanString => {
                        let sz = lean_string_size(src);
                        let n = lean_alloc_string(sz, sz, lean_string_len(src));
                        core::ptr::copy_nonoverlapping(
                            lean_string_cstr(src),
                            lean_string_cstr(n) as *mut u8,
                            sz,
                        );
                        n
                    }
                    LeanMPZ => crate::nat::alloc_mpz(&crate::nat::mpz_value(src)),
                    LeanClosure => {
                        let num_fixed = lean_closure_num_fixed(src) as usize;
                        // the code is shared; only the captured values are copied
                        let n = lean_alloc_closure(
                            lean_closure_fun(src),
                            lean_closure_arity(src),
                            num_fixed as u32,
                        );
                        let (s, d) = (lean_closure_arg_cptr(src), lean_closure_arg_cptr(n));
                        for i in 0..num_fixed {
                            *d.add(i) = lean_box(0);
                            todo.push((*s.add(i), d.add(i)));
                        }
                        n
                    }
                    LeanExternal => return fail(root, "external objects cannot be copied"),
                    LeanThunk => {
                        let v = (*lean_to_thunk(src))
                            .m_value
                            .load(core::sync::atomic::Ordering::Acquire);
                        if v.is_null() {
                            return fail(root, "only evaluated Thunks can be copied");
                        }
                        let n = lean_thunk_pure(lean_box(0));
                        todo.push((v, (*lean_to_thunk(n)).m_value.as_ptr()));
                        n
                    }
                    LeanTask => {
                        let n = copy_finished_task(lean_to_task(src), &mut todo);
                        if n.is_null() {
                            return fail(root, "only finished Tasks can be copied");
                        }
                        n
                    }
                    LeanPromise => {
                        // The task is copied at once: a promise cannot hold a `lean_box(0)` hole
                        // (freeing it would crash), and it may be shared in the graph.
                        let src_t = (*lean_to_promise(src)).m_result as *mut lean_object;
                        let new_t = match copies.get(&src_t) {
                            Some(&t) => {
                                lean_inc(t);
                                t
                            }
                            None => {
                                let t = copy_finished_task(lean_to_task(src_t), &mut todo);
                                if t.is_null() {
                                    return fail(root, "only resolved Promises can be copied");
                                }
                                copies.insert(src_t, t);
                                t
                            }
                        };
                        let n =
                            crate::alloc::alloc_small(core::mem::size_of::<lean_promise_object>());
                        lean_set_st_header(n, LeanPromise as u32, 0);
                        (*lean_to_promise(n)).m_result = lean_to_task(new_t);
                        n
                    }
                    LeanRef => return fail(root, "Refs cannot be copied"),
                    _ => crate::object::internal_panic(b"unreachable code has been reached"),
                }
            };
            copies.insert(src, new_o);
            *slot = new_o;
        }
        lean_io_result_mk_ok(root)
    }
}

/// `IO.Runtime.deepCopy` (v4.37): [`deep_copy`].
///
/// # Safety
/// `o` is a live object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_runtime_deep_copy(o: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: `o` is a live borrowed object per the C ABI contract.
    unsafe { deep_copy(o) }
}

#[cfg(test)]
mod uv_error_tests {
    /// spec 036 FR3: under libuv 1.53 (v4.37) `ENOEXEC` is its own libuv error, an invalid
    /// argument whose details are "exec format error" (libuv 1.48 decoded it as `EINVAL`).
    #[test]
    fn enoexec_is_its_own_libuv_error() {
        assert_eq!(super::crt_to_uv_err(libc::ENOEXEC), -libc::ENOEXEC);
        assert_eq!(super::uv_strerror(-libc::ENOEXEC), "exec format error");
    }
}

#[cfg(test)]
mod uv_strerror_tests {
    /// spec 010 FR1: libuv's own error codes have libuv's messages (uv.h's `UV_ERRNO_MAP`, which
    /// stock's `decode_uv_error` prints): `getaddrinfo`'s (a lookup of a name no server knows is
    /// `UV_EAI_NONAME`, "unknown node or service": slean said "unknown system error -3008", the
    /// oracle on a box without public DNS), the end of a stream, an unknown error; any other code
    /// as libuv words an unknown one.
    #[test]
    fn libuvs_own_codes_have_libuvs_messages() {
        let m = super::uv_strerror;
        assert_eq!(m(-3008), "unknown node or service");
        assert_eq!(m(-3001), "temporary failure");
        assert_eq!(m(-3000), "address family not supported");
        assert_eq!(m(-3003), "request canceled");
        assert_eq!(m(-3007), "no address");
        assert_eq!(m(-3011), "socket type not supported");
        assert_eq!(m(-3013), "invalid value for hints");
        assert_eq!(m(-3014), "resolved protocol is unknown");
        assert_eq!(m(-3012), "Unknown system error -3012");
        assert_eq!(m(-4095), "end of file");
        assert_eq!(m(-4094), "unknown error");
        assert_eq!(m(-4080), "invalid Unicode character");
        assert_eq!(m(-(libc::ENOENT)), "no such file or directory");
        assert_eq!(m(-99999), "Unknown system error -99999");
    }
}

#[cfg(test)]
mod app_path_tests {
    /// spec 004 FR26: a multi-call binary started through `bin/lake` reports `bin/lake` as its
    /// path (Lake exports it as `LAKE` and runs it again), and its own path as itself.
    #[test]
    fn app_path_is_the_tools_own() {
        use std::path::PathBuf;
        let exe = PathBuf::from("/toolchain/bin/lean");
        let lake: &std::ffi::OsStr = "lake".as_ref();
        let lean: &std::ffi::OsStr = "lean".as_ref();
        assert_eq!(
            super::app_path_as(exe.clone(), Some(lake)),
            PathBuf::from("/toolchain/bin/lake")
        );
        assert_eq!(super::app_path_as(exe.clone(), Some(lean)), exe);
        assert_eq!(super::app_path_as(exe.clone(), None), exe);
    }

    /// spec 004 FR26: the multi-call binary runs the tool its program name names (a path or a
    /// bare name), and none (`lean` itself) for any other name.
    #[test]
    fn program_names_choose_the_tool() {
        let tools = ["lake", "leanexport", "leanchecker", "leanir"];
        let name = |p: &str| super::tool_named(std::ffi::OsStr::new(p), &tools);
        assert_eq!(name("/toolchain/bin/lake"), Some("lake"));
        assert_eq!(name("leanchecker"), Some("leanchecker"));
        assert_eq!(name("./leanexport"), Some("leanexport"));
        assert_eq!(name("bin/leanir"), Some("leanir"));
        assert_eq!(name("/toolchain/bin/lean"), None);
        assert_eq!(name("slean"), None);
        assert_eq!(name("/toolchain/bin/lake-wrapper"), None);
        #[cfg(windows)]
        {
            assert_eq!(name(r"C:\toolchain\bin\lake.exe"), Some("lake"));
            assert_eq!(name("LEANCHECKER.EXE"), Some("leanchecker"));
            assert_eq!(name(r"C:\toolchain\bin\lean.exe"), None);
        }
    }
}

/// A Lean string's bytes as a path or variable name (valid UTF-8, as every Lean string; any other
/// byte replaced).
fn path_str(bytes: &[u8]) -> std::borrow::Cow<'_, str> {
    String::from_utf8_lossy(bytes)
}

/// The path a borrowed `FilePath` string names, or the `IO` error of one holding a NUL byte.
fn fs_path(p: Borrowed<'_>) -> Result<std::borrow::Cow<'_, str>, Owned> {
    let bytes = p.str_bytes().expect("a String");
    if bytes.contains(&0) {
        return Err(Owned::io_embedded_nul(p));
    }
    // spec 035 FR21: a file under a build directory being installed waits for it.
    slean_base::fsgate::wait_bytes(bytes);
    Ok(path_str(bytes))
}

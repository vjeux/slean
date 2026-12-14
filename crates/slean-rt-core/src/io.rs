//! IO primitives: standard streams, file handles, errors, environment, time, randomness.
//! Ported from `src/runtime/io.cpp` (Lean 4, Apache 2.0). Handles wrap C `FILE*` streams, as in
//! Lean, so buffering behaves identically. Error messages are libuv 1.48.0's `uv_strerror` texts
//! (the libuv version Lean v4.36.0 bundles).

use crate::abi;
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
    fn lean_mk_io_error_no_file_or_directory(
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
    fn lean_mk_io_error_unsupported_operation(e: u32, d: lean_obj_arg) -> lean_obj_res;
    pub(crate) fn lean_mk_io_user_error(s: lean_obj_arg) -> lean_obj_res;
}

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

// ---------------------------------------------------------------------------------------------
// Errors

/// libuv 1.48.0 `uv_strerror` messages, by (negated) errno.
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
        #[cfg(target_os = "macos")]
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
        ESHUTDOWN => "cannot send after transport endpoint shutdown",
        ESPIPE => "invalid seek",
        ESRCH => "no such process",
        ETIMEDOUT => "connection timed out",
        ETXTBSY => "text file is busy",
        EXDEV => "cross-device link not permitted",
        ENXIO => "no such device or address",
        EMLINK => "too many links",
        EHOSTDOWN => "host is down",
        #[cfg(target_os = "linux")]
        EREMOTEIO => "remote I/O error",
        #[cfg(target_os = "macos")]
        4030 => "remote I/O error",
        ENOTTY => "inappropriate ioctl for device",
        EILSEQ => "illegal byte sequence",
        ESOCKTNOSUPPORT => "socket type not supported",
        ENODATA => "no data available",
        #[cfg(target_os = "linux")]
        EUNATCH => "protocol driver not attached",
        #[cfg(target_os = "macos")]
        4023 => "protocol driver not attached",
        _ => return format!("Unknown system error {code}"),
    };
    msg.to_string()
}

/// Translates an `errno` value into the libuv error code (`lean_crt_to_uv_err`, libuv 1.48.0).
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
        ENOEXEC => -EINVAL,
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
            ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EINVAL | EILSEQ | ENOTCONN | ENOTSOCK => {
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
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

pub(crate) unsafe fn io_error_errno(fname: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: as `lean_decode_io_error`; the error passes on owned into a fresh result.
    unsafe { lean_io_result_mk_error(lean_decode_io_error(errno(), fname)) }
}

/// An `IO` error result with a user error message (`io_result_mk_error` of Lean's `io.cpp`).
pub unsafe fn io_result_mk_error_str(msg: &str) -> lean_obj_res {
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

unsafe fn get_stream(i: usize) -> lean_obj_res {
    // SAFETY: IO1: the defaults are read-only after initialization (null before it: then the
    // result is null); a thread's own stream (set by `get_set_stream`) is kept alive by the
    // reference its slot owns; the caller gets a new one.
    unsafe {
        let o = CUR_STREAMS
            .with(|c| c.borrow()[i])
            .map(|p| p as *mut lean_object)
            .unwrap_or(match i {
                0 => STREAM_STDIN,
                1 => STREAM_STDOUT,
                _ => STREAM_STDERR,
            });
        if !o.is_null() {
            lean_inc(o);
        }
        o
    }
}

unsafe fn get_set_stream(i: usize, h: lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO1, O2: the slot takes the owned `h`; the stream it held (its own reference, or a
    // new reference to the default) goes to the caller.
    unsafe {
        let old = CUR_STREAMS.with(|c| c.borrow_mut()[i].replace(h as usize));
        match old {
            Some(p) => p as *mut lean_object,
            None => {
                let d = match i {
                    0 => STREAM_STDIN,
                    1 => STREAM_STDOUT,
                    _ => STREAM_STDERR,
                };
                if !d.is_null() {
                    lean_inc(d);
                }
                d
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_get_stdin() -> lean_obj_res {
    // SAFETY: as `get_stream`.
    unsafe { get_stream(0) }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_stdout() -> lean_obj_res {
    // SAFETY: as `get_stream`.
    unsafe { get_stream(1) }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_get_stderr() -> lean_obj_res {
    // SAFETY: as `get_stream`.
    unsafe { get_stream(2) }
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
        libc::fflush(stdout);
        libc::fflush(stderr);
    }
}

pub(crate) unsafe fn initialize_io() {
    // SAFETY: IO1: once, at runtime initialization, before any reader: registers the handle class
    // and builds the three default streams (made persistent) from the C library's streams.
    unsafe {
        // v4.37 (io.cpp, spec 036 FR3): each closed standard stream connected to the null device,
        // so that no descriptor opened later (the event loop's, a file) takes its number and is read,
        // written and passed to children as that stream
        if slean_version::LEAN_MINOR >= 37 {
            for fd in 0..=2 {
                if libc::fcntl(fd, libc::F_GETFD) == -1 && errno() == libc::EBADF {
                    // the lowest free descriptor is `fd`, unless another thread opens one meanwhile
                    let null_fd = libc::open(c"/dev/null".as_ptr(), libc::O_RDWR);
                    if null_fd > 2 {
                        libc::close(null_fd);
                    }
                }
            }
        }
        IO_HANDLE_CLASS =
            lean_register_external_class(Some(io_handle_finalizer), Some(io_handle_foreach));
        STREAM_STDOUT = lean_stream_of_handle(io_wrap_handle(stdout));
        lean_mark_persistent(STREAM_STDOUT);
        STREAM_STDERR = lean_stream_of_handle(io_wrap_handle(stderr));
        lean_mark_persistent(STREAM_STDERR);
        STREAM_STDIN = lean_stream_of_handle(io_wrap_handle(stdin));
        lean_mark_persistent(STREAM_STDIN);
        // We want to handle SIGPIPE ourselves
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
    // SAFETY: IO3: a checked path and C string literal modes; the opened descriptor becomes a
    // stream owned by a fresh handle (IO2).
    unsafe {
        let Some(fname) = c_path(filename) else {
            return embedded_nul_error(filename);
        };
        let flags = libc::O_CLOEXEC
            | match mode {
                0 => libc::O_RDONLY,
                1 => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                2 => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_EXCL,
                3 => libc::O_RDWR,
                _ => libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND,
            };
        let fd = libc::open(fname, flags, 0o666);
        if fd == -1 {
            return io_error_errno(filename);
        }
        let fp_mode: &core::ffi::CStr = match mode {
            0 => c"r",
            1 | 2 => c"w",
            3 => c"r+",
            _ => c"a",
        };
        let fp = libc::fdopen(fd, fp_mode.as_ptr());
        if fp.is_null() {
            let r = io_error_errno(filename);
            // v4.37 (spec 036 FR3): the descriptor `fdopen` could not wrap is closed
            if slean_version::LEAN_MINOR >= 37 {
                libc::close(fd);
            }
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
        if libc::flock(
            libc::fileno(io_get_handle(h)),
            if x != 0 { libc::LOCK_EX } else { libc::LOCK_SH },
        ) == 0
        {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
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
        let op = (if x != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB;
        if libc::flock(libc::fileno(io_get_handle(h)), op) == 0 {
            lean_io_result_mk_ok(lean_box(1))
        } else if errno() == libc::EWOULDBLOCK {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_unlock(h: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe {
        if libc::flock(libc::fileno(io_get_handle(h)), libc::LOCK_UN) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_is_tty(h: b_lean_obj_arg) -> u8 {
    // SAFETY: IO2: the borrowed handle's open stream.
    unsafe { (libc::isatty(libc::fileno(io_get_handle(h))) != 0) as u8 }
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
        if libc::ftruncate(libc::fileno(fp), libc::ftello(fp)) == 0 {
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
            libc::clearerr(fp);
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
        let m = libc::fwrite(
            lean_sarray_cptr(buf) as *const c_void,
            1,
            n,
            io_get_handle(h),
        );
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
                libc::clearerr(fp);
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
        let m = libc::fwrite(lean_string_cstr(s) as *const c_void, 1, n, io_get_handle(h));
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
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `clock_gettime` writes the local `timespec`.
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
    std::time::Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_mono_ms_now() -> lean_obj_res {
    // SAFETY: a fresh `Nat`.
    unsafe { lean_uint64_to_nat(steady_now().as_millis() as u64) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_mono_nanos_now() -> lean_obj_res {
    // SAFETY: a fresh `Nat`.
    unsafe { lean_uint64_to_nat(steady_now().as_nanos() as u64) }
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
        let res = lean_alloc_sarray(1, 0, nbytes);
        let mut done = 0;
        while done < nbytes {
            // `getrandom` on Linux; `getentropy` on Darwin, at most 256 bytes a call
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
    // SAFETY: a fresh `Nat`.
    unsafe { lean_uint64_to_nat(crate::alloc::get_num_heartbeats()) }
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

#[abi]
pub unsafe extern "C-unwind" fn lean_io_getenv(var: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked name; `getenv`'s result, when not null, is a NUL-terminated string,
    // copied into a fresh `some` before anything can change the environment on this thread.
    unsafe {
        let Some(name) = c_path(var) else {
            return lean_box(0);
        };
        // v4.37 (spec 036 FR3): a name that cannot be a variable's (empty, or with `=`) has none.
        if slean_version::LEAN_MINOR >= 37 && !is_env_var_name(core::ffi::CStr::from_ptr(name)) {
            return lean_box(0);
        }
        let v = libc::getenv(name);
        if v.is_null() {
            lean_box(0)
        } else {
            let r = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(
                r,
                0,
                crate::string::mk_string_from_bytes(core::ffi::CStr::from_ptr(v).to_bytes()),
            );
            r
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

#[abi]
pub extern "C-unwind" fn lean_io_exit(code: u8) -> lean_obj_res {
    let hooks = std::mem::take(&mut *EXIT_HOOKS.lock().unwrap_or_else(|e| e.into_inner()));
    for f in hooks.into_iter().rev() {
        f();
    }
    // SAFETY: `exit` runs the C library's exit handlers and ends the process.
    unsafe { libc::exit(code as c_int) }
}

#[abi]
pub extern "C-unwind" fn lean_io_force_exit(code: u8) -> lean_obj_res {
    // SAFETY: `_exit` ends the process at once.
    unsafe { libc::_exit(code as c_int) }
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
        Some(n) if exe.file_name() != Some(n) => exe.with_file_name(n),
        _ => exe,
    }
}

/// The tool among `tools` that a multi-call binary's program name (`argv[0]`, a path or a bare
/// name) names by its file name, if any (spec 004 FR26).
pub fn tool_named<'a>(program: &std::ffi::OsStr, tools: &[&'a str]) -> Option<&'a str> {
    let name = std::path::Path::new(program).file_name()?.to_str()?;
    tools.iter().copied().find(|t| *t == name)
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_app_path() -> lean_obj_res {
    // SAFETY: fresh strings and results.
    unsafe {
        match std::env::current_exe() {
            Ok(p) => {
                let p = app_path_as(p, APP_NAME.get().map(|n| n.as_os_str()));
                lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                    p.as_os_str().as_encoded_bytes(),
                ))
            }
            Err(_) => io_result_mk_error_str("failed to locate application"),
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_current_dir() -> lean_obj_res {
    // SAFETY: fresh strings and results.
    unsafe {
        match std::env::current_dir() {
            Ok(p) => lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                p.as_os_str().as_encoded_bytes(),
            )),
            Err(_) => io_result_mk_error_str("failed to retrieve current working directory"),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// File system

unsafe fn mk_file_not_found_error(fname: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: O2: the borrowed name gets the reference the error takes; the details are fresh.
    unsafe {
        lean_inc(fname);
        lean_io_result_mk_error(lean_mk_io_error_no_file_or_directory(
            fname,
            libc::ENOENT as u32,
            crate::string::mk_string(""),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_realpath(filename: lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked path and a `PATH_MAX` buffer, which `realpath` fills with a
    // NUL-terminated path; O2: the owned name is released once, on every path.
    unsafe {
        let Some(p) = c_path(filename) else {
            let r = embedded_nul_error(filename);
            lean_dec_ref(filename);
            return r;
        };
        let mut buf = [0 as c_char; libc::PATH_MAX as usize];
        let r = libc::realpath(p, buf.as_mut_ptr());
        let res = if r.is_null() {
            mk_file_not_found_error(filename)
        } else {
            lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                core::ffi::CStr::from_ptr(r).to_bytes(),
            ))
        };
        lean_dec_ref(filename);
        res
    }
}

/// `readDir : @& FilePath → IO (Array DirEntry)` with `DirEntry = {root, filename}`.
#[abi]
pub unsafe extern "C-unwind" fn lean_io_read_dir(dirname: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked path; each `readdir` entry's name is NUL-terminated and read before
    // the next call; the stream is closed once; O2: each entry takes a new reference to the
    // borrowed directory name.
    unsafe {
        let Some(p) = c_path(dirname) else {
            return embedded_nul_error(dirname);
        };
        let dp = libc::opendir(p);
        if dp.is_null() {
            return io_error_errno(dirname);
        }
        let mut arr = lean_alloc_array(0, 0);
        loop {
            let entry = libc::readdir(dp);
            if entry.is_null() {
                break;
            }
            let name = core::ffi::CStr::from_ptr((*entry).d_name.as_ptr()).to_bytes();
            if name == b"." || name == b".." {
                continue;
            }
            let e = lean_alloc_ctor(0, 2, 0);
            lean_inc(dirname);
            lean_ctor_set(e, 0, dirname);
            lean_ctor_set(e, 1, crate::string::mk_string_from_bytes(name));
            arr = lean_array_push(arr, e);
        }
        libc::closedir(dp);
        lean_io_result_mk_ok(arr)
    }
}

unsafe fn timespec_to_obj(sec: i64, nsec: i64) -> lean_obj_res {
    // SAFETY: a fresh constructor of one object field and 4 scalar bytes, all set.
    unsafe {
        let o = lean_alloc_ctor(0, 1, 4);
        lean_ctor_set(o, 0, lean_int64_to_int(sec));
        lean_ctor_set_uint32(o, 8, nsec as u32);
        o
    }
}

/// `IO.FS.Metadata`: accessed, modified, byteSize, (nlink), type.
unsafe fn metadata_core(st: &libc::stat) -> lean_obj_res {
    // SAFETY: a fresh `Metadata` (two objects, two `UInt64`s and a `UInt8`), every field set.
    unsafe {
        let m = lean_alloc_ctor(0, 2, 2 * 8 + 1);
        lean_ctor_set(m, 0, timespec_to_obj(st.st_atime, st.st_atime_nsec));
        lean_ctor_set(m, 1, timespec_to_obj(st.st_mtime, st.st_mtime_nsec));
        lean_ctor_set_uint64(m, 16, st.st_size as u64);
        lean_ctor_set_uint64(m, 24, u64::from(st.st_nlink));
        let fmt = st.st_mode & libc::S_IFMT;
        let ty = match fmt {
            libc::S_IFDIR => 0,
            libc::S_IFREG => 1,
            libc::S_IFLNK => 2,
            _ => 3,
        };
        lean_ctor_set_uint8(m, 32, ty);
        lean_io_result_mk_ok(m)
    }
}

unsafe fn stat_common(filename: b_lean_obj_arg, follow: bool) -> lean_obj_res {
    // SAFETY: IO3: a checked path; `stat`/`lstat` fill a zeroed (valid) `stat`.
    unsafe {
        let Some(p) = c_path(filename) else {
            return embedded_nul_error(filename);
        };
        let mut st: libc::stat = core::mem::zeroed();
        let r = if follow {
            libc::stat(p, &mut st)
        } else {
            libc::lstat(p, &mut st)
        };
        if r < 0 {
            lean_io_result_mk_error(lean_decode_uv_error(-errno(), filename))
        } else {
            metadata_core(&st)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_metadata(filename: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: the borrowed name passes on borrowed.
    unsafe { stat_common(filename, true) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_symlink_metadata(filename: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: the borrowed name passes on borrowed.
    unsafe { stat_common(filename, false) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_create_dir(p: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked path.
    unsafe {
        let Some(s) = c_path(p) else {
            return embedded_nul_error(p);
        };
        if libc::mkdir(s, 0o777) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(p)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_remove_dir(p: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked path.
    unsafe {
        let Some(s) = c_path(p) else {
            return embedded_nul_error(p);
        };
        if libc::rmdir(s) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(p)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_rename(
    from: b_lean_obj_arg,
    to: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: IO3: checked paths; O2: the error's combined name is fresh, borrowed by the decoder
    // and released after.
    unsafe {
        let Some(f) = c_path(from) else {
            return embedded_nul_error(from);
        };
        let Some(t) = c_path(to) else {
            return embedded_nul_error(to);
        };
        if libc::rename(f, t) == 0 {
            return lean_io_result_mk_ok(lean_box(0));
        }
        rename_error(from, to)
    }
}

/// The error of a failed rename of `from` to `to`, from `errno`: about "`from` and/or `to`".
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
/// `RENAME_EXCL` on Darwin).
///
/// # Safety
/// `from` and `to` are live strings (borrowed).
pub unsafe fn rename_if_new(from: b_lean_obj_arg, to: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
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
        if ok {
            return lean_io_result_mk_ok(lean_box(0));
        }
        rename_error(from, to)
    }
}

slean_version::if_ge_4_37! {
    /// `IO.FS.renameIfNew` (v4.37): [`rename_if_new`].
    #[abi]
    pub unsafe extern "C-unwind" fn lean_io_rename_if_new(
        from: b_lean_obj_arg,
        to: b_lean_obj_arg,
    ) -> lean_obj_res {
        // SAFETY: Lean's C ABI guarantees `from` and `to` are valid borrowed `String` objects.
        unsafe { rename_if_new(from, to) }
    }
}

/// `hardLink (orig link : @& FilePath) : IO Unit`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_hard_link(
    orig: b_lean_obj_arg,
    link: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: IO3: checked paths.
    unsafe {
        let Some(o) = c_path(orig) else {
            return embedded_nul_error(orig);
        };
        let Some(l) = c_path(link) else {
            return embedded_nul_error(link);
        };
        if libc::link(o, l) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            lean_io_result_mk_error(lean_decode_uv_error(-errno(), orig))
        }
    }
}

/// libuv's `uv_os_tmpdir`: `$TMPDIR`, `$TMP`, `$TEMP`, `$TEMPDIR`, else `/tmp`, without a
/// trailing slash.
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

/// Whether `name` can name an environment variable (io.cpp's `is_env_var_name`, Lean v4.37): not
/// empty, without `=`.
pub fn is_env_var_name(name: &core::ffi::CStr) -> bool {
    let b = name.to_bytes();
    !b.is_empty() && !b.contains(&b'=')
}

/// `createTempFile : IO (Handle × FilePath)`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_create_tempfile() -> lean_obj_res {
    // SAFETY: IO3: `mkostemp` rewrites the template's `XXXXXXXX` in place (a NUL-terminated
    // buffer this function owns); the descriptor becomes a stream owned by a fresh handle (IO2),
    // and the pair is fresh with both fields set.
    unsafe {
        let mut path = match temp_template() {
            Ok(p) => p,
            Err(e) => {
                return lean_io_result_mk_error(lean_decode_uv_error(e, core::ptr::null_mut()));
            }
        };
        let fd = crate::os::mkostemp(path.as_mut_ptr() as *mut c_char, libc::O_CLOEXEC);
        if fd < 0 {
            return lean_io_result_mk_error(lean_decode_uv_error(-errno(), core::ptr::null_mut()));
        }
        let fp = libc::fdopen(fd, c"r+".as_ptr());
        // v4.37 (spec 036 FR3): a descriptor `fdopen` cannot wrap is closed, its file removed.
        if slean_version::LEAN_MINOR >= 37 && fp.is_null() {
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
}

/// `createTempDir : IO FilePath`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_create_tempdir() -> lean_obj_res {
    // SAFETY: IO3: `mkdtemp` rewrites the template's `XXXXXXXX` in place (a NUL-terminated buffer
    // this function owns).
    unsafe {
        let mut path = match temp_template() {
            Ok(p) => p,
            Err(e) => {
                return lean_io_result_mk_error(lean_decode_uv_error(e, core::ptr::null_mut()));
            }
        };
        if libc::mkdtemp(path.as_mut_ptr() as *mut c_char).is_null() {
            return lean_io_result_mk_error(lean_decode_uv_error(-errno(), core::ptr::null_mut()));
        }
        lean_io_result_mk_ok(crate::string::mk_string_from_bytes(&path[..path.len() - 1]))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_remove_file(filename: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: IO3: a checked path.
    unsafe {
        let Some(p) = c_path(filename) else {
            return embedded_nul_error(filename);
        };
        if libc::unlink(p) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            lean_io_result_mk_error(lean_decode_uv_error(-errno(), filename))
        }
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
        if libc::chmod(p, mode as libc::mode_t) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(filename)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Process information (`src/runtime/process.cpp`)

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_get_current_dir() -> lean_obj_res {
    // SAFETY: IO3: `getcwd` fills a `PATH_MAX` buffer with a NUL-terminated path when it
    // succeeds.
    unsafe {
        let mut buf = [0 as c_char; libc::PATH_MAX as usize];
        if libc::getcwd(buf.as_mut_ptr(), buf.len()).is_null() {
            io_error_errno(core::ptr::null_mut())
        } else {
            lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                core::ffi::CStr::from_ptr(buf.as_ptr()).to_bytes(),
            ))
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_set_current_dir(
    path: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: IO3: the borrowed string's bytes, which a NUL follows (an embedded NUL ends the
    // path early, as in Lean).
    unsafe {
        if libc::chdir(lean_string_cstr(path) as *const c_char) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(path)
        }
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_process_get_pid() -> u32 {
    std::process::id()
}

#[abi]
pub extern "C-unwind" fn lean_io_get_tid() -> u64 {
    // the kernel's thread id: `gettid` on Linux, `pthread_threadid_np` on Darwin (as Lean's
    // io.cpp)
    // SAFETY: `gettid` takes no arguments; `pthread_threadid_np` (thread 0: the calling one)
    // writes the local `tid`.
    unsafe {
        #[cfg(target_os = "linux")]
        let tid = libc::syscall(libc::SYS_gettid) as u64;
        #[cfg(target_os = "macos")]
        let tid = {
            let mut tid: u64 = 0;
            libc::pthread_threadid_np(0, &mut tid);
            tid
        };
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
/// crates' unit tests get them from the slean-test-stubs crate (spec 010 FR20).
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

slean_version::if_ge_4_37! {
    /// `IO.Runtime.deepCopy` (v4.37): [`deep_copy`].
    ///
    /// # Safety
    /// `o` is a live object (borrowed).
    #[abi]
    pub unsafe extern "C-unwind" fn lean_runtime_deep_copy(o: b_lean_obj_arg) -> lean_obj_res {
        // SAFETY: `o` is a live borrowed object per the C ABI contract.
        unsafe { deep_copy(o) }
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
    }
}

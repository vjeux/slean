//! IO primitives: standard streams, file handles, errors, environment, time, randomness.
//! Ported from `src/runtime/io.cpp` (Lean 4, Apache 2.0). Handles wrap C `FILE*` streams, as in
//! Lean, so buffering behaves identically. Error messages are libuv 1.48.0's `uv_strerror` texts
//! (the libuv version Lean v4.36.0 bundles).

use crate::lean::*;
use core::ffi::{c_char, c_int, c_void};
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};

unsafe extern "C-unwind" {
    // Defined in Lean's `Init` (`@[export]`); the runtime builds IO errors and streams with them.
    fn lean_stream_of_handle(h: lean_obj_arg) -> lean_obj_res;
    fn lean_io_eprintln(s: lean_obj_arg) -> lean_obj_res;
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
    fn lean_mk_io_error_invalid_argument(e: u32, d: lean_obj_arg) -> lean_obj_res;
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
    fn lean_mk_io_error_other_error(e: u32, d: lean_obj_arg) -> lean_obj_res;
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
    static mut stdin: *mut libc::FILE;
    static mut stdout: *mut libc::FILE;
    static mut stderr: *mut libc::FILE;
    fn flockfile(f: *mut libc::FILE);
    fn funlockfile(f: *mut libc::FILE);
    fn getc_unlocked(f: *mut libc::FILE) -> c_int;
}

// ---------------------------------------------------------------------------------------------
// Initialization flag

static INITIALIZING: AtomicBool = AtomicBool::new(true);

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_mark_end_initialization() {
    INITIALIZING.store(false, Ordering::Relaxed);
}

#[unsafe(no_mangle)]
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
        ENONET => "machine is not on the network",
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
        EREMOTEIO => "remote I/O error",
        ENOTTY => "inappropriate ioctl for device",
        EILSEQ => "illegal byte sequence",
        ESOCKTNOSUPPORT => "socket type not supported",
        ENODATA => "no data available",
        EUNATCH => "protocol driver not attached",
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_decode_io_error(
    errnum: c_int,
    fname: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe { decode_uv_error_impl(crt_to_uv_err(errnum), errnum, fname) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_decode_uv_error(
    errnum: c_int,
    fname: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe { decode_uv_error_impl(errnum, -errnum, fname) }
}

pub(crate) fn errno() -> c_int {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

pub(crate) unsafe fn io_error_errno(fname: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_io_result_mk_error(lean_decode_io_error(errno(), fname)) }
}

pub(crate) unsafe fn io_result_mk_error_str(msg: &str) -> lean_obj_res {
    unsafe { lean_io_result_mk_error(lean_mk_io_user_error(crate::string::mk_string(msg))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_result_show_error(r: b_lean_obj_arg) {
    unsafe {
        let err = lean_io_result_get_error(r);
        lean_inc(err);
        let s = lean_io_error_to_string(err);
        let mut msg = b"uncaught exception: ".to_vec();
        msg.extend_from_slice(lean_string_bytes(s));
        msg.push(b'\n');
        crate::object::raw_stderr(&msg);
        lean_dec(s);
    }
}

// ---------------------------------------------------------------------------------------------
// Handles and streams

static mut IO_HANDLE_CLASS: *mut lean_external_class = core::ptr::null_mut();

unsafe extern "C-unwind" fn io_handle_finalizer(h: *mut c_void) {
    unsafe { libc::fclose(h as *mut libc::FILE) };
}

unsafe extern "C-unwind" fn io_handle_foreach(_: *mut c_void, _: b_lean_obj_arg) {}

pub(crate) unsafe fn io_wrap_handle(f: *mut libc::FILE) -> lean_obj_res {
    unsafe { lean_alloc_external(IO_HANDLE_CLASS, f as *mut c_void) }
}

#[inline(always)]
unsafe fn io_get_handle(h: b_lean_obj_arg) -> *mut libc::FILE {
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
    unsafe {
        let o = CUR_STREAMS
            .with(|c| c.borrow()[i])
            .map(|p| p as *mut lean_object)
            .unwrap_or(match i {
                0 => STREAM_STDIN,
                1 => STREAM_STDOUT,
                _ => STREAM_STDERR,
            });
        lean_inc(o);
        o
    }
}

unsafe fn get_set_stream(i: usize, h: lean_obj_arg) -> lean_obj_res {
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
                lean_inc(d);
                d
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_stdin() -> lean_obj_res {
    unsafe { get_stream(0) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_stdout() -> lean_obj_res {
    unsafe { get_stream(1) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_stderr() -> lean_obj_res {
    unsafe { get_stream(2) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_set_stdin(h: lean_obj_arg) -> lean_obj_res {
    unsafe { get_set_stream(0, h) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_set_stdout(h: lean_obj_arg) -> lean_obj_res {
    unsafe { get_set_stream(1, h) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_set_stderr(h: lean_obj_arg) -> lean_obj_res {
    unsafe { get_set_stream(2, h) }
}

/// Prints `s` and a newline on Lean's current stderr stream (consumes `s`).
pub unsafe fn io_eprintln(s: lean_obj_arg) {
    unsafe {
        let r = lean_io_eprintln(s);
        lean_dec(r);
    }
}

pub fn flush_std_streams() {
    unsafe {
        libc::fflush(stdout);
        libc::fflush(stderr);
    }
}

pub(crate) unsafe fn initialize_io() {
    unsafe {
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

unsafe fn embedded_nul_error(s: b_lean_obj_arg) -> lean_obj_res {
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
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_mk(
    filename: b_lean_obj_arg,
    mode: u8,
) -> lean_obj_res {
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
            io_error_errno(filename)
        } else {
            lean_io_result_mk_ok(io_wrap_handle(fp))
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_lock(h: b_lean_obj_arg, x: u8) -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_try_lock(
    h: b_lean_obj_arg,
    x: u8,
) -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_unlock(h: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if libc::flock(libc::fileno(io_get_handle(h)), libc::LOCK_UN) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_is_tty(h: b_lean_obj_arg) -> u8 {
    unsafe { (libc::isatty(libc::fileno(io_get_handle(h))) != 0) as u8 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_flush(h: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if libc::fflush(io_get_handle(h)) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_rewind(h: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if libc::fseek(io_get_handle(h), 0, libc::SEEK_SET) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_truncate(h: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let fp = io_get_handle(h);
        if libc::ftruncate(libc::fileno(fp), libc::ftello(fp)) == 0 {
            lean_io_result_mk_ok(lean_box(0))
        } else {
            io_error_errno(core::ptr::null_mut())
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_read(
    h: b_lean_obj_arg,
    nbytes: usize,
) -> lean_obj_res {
    unsafe {
        let fp = io_get_handle(h);
        if nbytes.checked_add(24).is_none() {
            return lean_io_result_mk_error(lean_decode_io_error(
                libc::ENOMEM,
                core::ptr::null_mut(),
            ));
        }
        let res = lean_alloc_sarray(1, 0, nbytes);
        if nbytes == 0 {
            return lean_io_result_mk_ok(res);
        }
        let n = libc::fread(lean_sarray_cptr(res) as *mut c_void, 1, nbytes, fp);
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_write(
    h: b_lean_obj_arg,
    buf: b_lean_obj_arg,
) -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_get_line(h: b_lean_obj_arg) -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_prim_handle_put_str(
    h: b_lean_obj_arg,
    s: b_lean_obj_arg,
) -> lean_obj_res {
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
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
    std::time::Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32)
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_mono_ms_now() -> lean_obj_res {
    unsafe { lean_uint64_to_nat(steady_now().as_millis() as u64) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_mono_nanos_now() -> lean_obj_res {
    unsafe { lean_uint64_to_nat(steady_now().as_nanos() as u64) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_get_current_time() -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_get_random_bytes(nbytes: usize) -> lean_obj_res {
    unsafe {
        let res = lean_alloc_sarray(1, 0, nbytes);
        let mut done = 0;
        while done < nbytes {
            let n = libc::getrandom(
                lean_sarray_cptr(res).add(done) as *mut c_void,
                nbytes - done,
                0,
            );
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_get_num_heartbeats() -> lean_obj_res {
    unsafe { lean_uint64_to_nat(crate::alloc::get_num_heartbeats()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_set_heartbeats(count: lean_obj_arg) -> lean_obj_res {
    unsafe {
        crate::alloc::set_heartbeats(lean_uint64_of_nat(count));
        lean_dec(count);
    }
    lean_box(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_getenv(var: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(name) = c_path(var) else {
            return lean_box(0);
        };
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

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_exit(code: u8) -> lean_obj_res {
    unsafe { libc::exit(code as c_int) }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_force_exit(code: u8) -> lean_obj_res {
    unsafe { libc::_exit(code as c_int) }
}

/// `timeit {α : Type} (msg : @& String) (fn : IO α) : IO α`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_timeit(
    msg: b_lean_obj_arg,
    f: lean_obj_arg,
) -> lean_obj_res {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_app_path() -> lean_obj_res {
    unsafe {
        match std::env::current_exe() {
            Ok(p) => lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                p.as_os_str().as_encoded_bytes(),
            )),
            Err(_) => io_result_mk_error_str("failed to locate application"),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_current_dir() -> lean_obj_res {
    unsafe {
        match std::env::current_dir() {
            Ok(p) => lean_io_result_mk_ok(crate::string::mk_string_from_bytes(
                p.as_os_str().as_encoded_bytes(),
            )),
            Err(_) => io_result_mk_error_str("failed to retrieve current working directory"),
        }
    }
}

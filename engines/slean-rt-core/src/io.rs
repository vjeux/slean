//! IO primitives: standard streams, file handles, errors, environment, time, randomness.
//! Ported from `src/runtime/io.cpp` (Lean 4, Apache 2.0). Handles wrap C `FILE*` streams, as in
//! Lean, so buffering behaves identically. Error messages are libuv 1.48.0's `uv_strerror` texts
//! (the libuv version Lean v4.36.0 bundles).

use crate::abi;
use crate::frame::{Borrowed, Owned, OwnedString, errno_of, uv_errno_of};
use crate::lean::*;
use core::ffi::{c_int, c_void};
use slean_base::file::FileId;
use slean_base::observe::Event;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicBool, Ordering};

// The `unsafe` blocks of this file rely on these invariants, cited as IO1-IO3, and on `lean.h`'s
// object model (object.rs's O1-O4):
// IO1. `STREAM_STDIN/STDOUT/STDERR` are written once, by `initialize_io`
//      at runtime initialization (before any Lean code or thread runs), and only read after; the
//      three streams are persistent.
// IO2. A handle (`IO.FS.Handle`) is an external object of `handle_class`'s owning an open C
//      `FILE*` (closed once, by its finalizer); a borrowed handle keeps its stream open.
// IO3. The C library gets valid arguments: NUL-terminated strings (`c_path`'s checked paths,
//      C string literals, a borrowed Lean string's bytes, which a NUL follows) and buffers of the
//      sizes passed with them.

unsafe extern "C-unwind" {
    // Defined in Lean's `Init` (`@[export]`): the stream of a handle (an external object of
    // `handle_class`'s) and an `IO.Error`'s text.
    fn lean_stream_of_handle(h: lean_obj_arg) -> lean_obj_res;
    fn lean_io_error_to_string(err: lean_obj_arg) -> lean_obj_res;
}

// SAFETY: Init's `IO.Error` constructors (`@[export]`, spec 003 FR19): each makes a fresh error of
// its owned arguments, for any values of these types: an `OwnedString` is a `String` object by
// construction (what each constructor's Lean signature declares), and the `Owned` result an
// object (owned by the caller).
unsafe extern "C-unwind" {
    safe fn lean_mk_io_error_already_exists(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_already_exists_file(f: OwnedString, e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_hardware_fault(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_illegal_operation(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_inappropriate_type(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_inappropriate_type_file(
        f: OwnedString,
        e: u32,
        d: OwnedString,
    ) -> Owned;
    safe fn lean_mk_io_error_interrupted(f: OwnedString, e: u32, d: OwnedString) -> Owned;
    pub(crate) safe fn lean_mk_io_error_invalid_argument(e: u32, d: OwnedString) -> Owned;
    pub(crate) safe fn lean_mk_io_error_invalid_argument_file(
        f: OwnedString,
        e: u32,
        d: OwnedString,
    ) -> Owned;
    pub(crate) safe fn lean_mk_io_error_no_file_or_directory(
        f: OwnedString,
        e: u32,
        d: OwnedString,
    ) -> Owned;
    safe fn lean_mk_io_error_no_such_thing(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_no_such_thing_file(f: OwnedString, e: u32, d: OwnedString) -> Owned;
    pub(crate) safe fn lean_mk_io_error_other_error(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_permission_denied(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_permission_denied_file(
        f: OwnedString,
        e: u32,
        d: OwnedString,
    ) -> Owned;
    safe fn lean_mk_io_error_protocol_error(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_resource_busy(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_resource_exhausted(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_resource_exhausted_file(
        f: OwnedString,
        e: u32,
        d: OwnedString,
    ) -> Owned;
    safe fn lean_mk_io_error_resource_vanished(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_time_expired(e: u32, d: OwnedString) -> Owned;
    safe fn lean_mk_io_error_unsatisfied_constraints(e: u32, d: OwnedString) -> Owned;
    pub(crate) safe fn lean_mk_io_error_unsupported_operation(e: u32, d: OwnedString) -> Owned;
    pub(crate) safe fn lean_mk_io_user_error(s: OwnedString) -> Owned;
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
    fn _fdopen(fd: c_int, mode: *const core::ffi::c_char) -> *mut libc::FILE;
    fn _ftelli64(f: *mut libc::FILE) -> i64;
    fn _chsize_s(fd: c_int, size: i64) -> c_int;
    fn _setmode(fd: c_int, mode: c_int) -> c_int;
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

thread_local! {
    /// Whether this thread initializes modules after the process's initialization
    /// ([`slean_io_set_initializing`]).
    static INITIALIZING_HERE: Cell<bool> = const { Cell::new(false) };
}

slean_base::noted! {
    pub(crate) fn note { initializing: cell(INITIALIZING_HERE), on_disk: cell(ON_DISK) }
}

#[abi]
pub extern "C-unwind" fn lean_io_initializing() -> u8 {
    (INITIALIZING.load(Ordering::Relaxed) || INITIALIZING_HERE.with(Cell::get)) as u8
}

/// spec 031 FR85: initialization running again, or over again, on this thread, for a program that
/// initializes some modules after its `main` started (`lake`'s Lean frontend, on its first use): their
/// builtin registrations, which `IO.initializing` guards, then succeed as at startup. (On this
/// thread: the modules that run on the others at that time are not initializing, spec 044 FR45.)
#[unsafe(no_mangle)]
pub extern "C-unwind" fn slean_io_set_initializing(on: u8) {
    INITIALIZING_HERE.with(|h| h.set(on != 0));
}

// ---------------------------------------------------------------------------------------------
// Errors

/// libuv 1.48.0 `uv_strerror` messages, by (negated) errno.
fn uv_strerror(code: c_int) -> String {
    use libc::*;
    let msg = match code.wrapping_neg() {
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
        4025 => "socket type not supported",
        // (since libuv 1.50.0)
        #[cfg(windows)]
        ENOEXEC => "exec format error",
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
            // (`UV__EFTYPE`, where the system has no such number)
            #[cfg(not(target_vendor = "apple"))]
            -4028 => "inappropriate file type or format",
            #[cfg(target_vendor = "apple")]
            _ if code == -EFTYPE => "inappropriate file type or format",
            -4095 => "end of file",
            -4094 => "unknown error",
            -4080 => "invalid Unicode character",
            _ => {
                // (libuv writes it into 32 bytes, the last one a zero)
                let mut s = format!("Unknown system error {code}");
                s.truncate(31);
                return s;
            }
        },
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
        // (one number on Linux, two on Darwin)
        EOPNOTSUPP => -ENOTSUP,
        _ => -err,
    }
}

/// The `IO.Error` of the libuv error `code` (a negated `errno`) about the file `fname`, if any,
/// with the `errno` `posix` (io.cpp's `decode_uv_error`).
fn decode(code: c_int, posix: c_int, fname: Option<Borrowed<'_>>) -> Owned {
    use libc::*;
    let details = OwnedString::new(uv_strerror(code).as_bytes());
    let e = posix as u32;
    // the file name, a `String` as the Lean signature declares it (any other object: none)
    let fname = fname.and_then(Borrowed::to_owned_string);
    let or_empty = |f: Option<OwnedString>| f.unwrap_or_else(|| OwnedString::new(b""));
    match -code {
        EINTR => lean_mk_io_error_interrupted(or_empty(fname), e, details),
        // (`ENOEXEC`, which libuv has a text for since 1.50.0)
        ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EINVAL | EILSEQ | ENOTCONN | ENOTSOCK
        | ENOEXEC => match fname {
            Some(f) => lean_mk_io_error_invalid_argument_file(f, e, details),
            None => lean_mk_io_error_invalid_argument(e, details),
        },
        ENOENT => lean_mk_io_error_no_file_or_directory(or_empty(fname), e, details),
        EACCES | EROFS | ECONNABORTED | EFBIG | EPERM => match fname {
            Some(f) => lean_mk_io_error_permission_denied_file(f, e, details),
            None => lean_mk_io_error_permission_denied(e, details),
        },
        EMFILE | ENFILE | ENOSPC | E2BIG | EAGAIN | EMLINK | EMSGSIZE | ENOBUFS | ENOMEM => {
            match fname {
                Some(f) => lean_mk_io_error_resource_exhausted_file(f, e, details),
                None => lean_mk_io_error_resource_exhausted(e, details),
            }
        }
        EISDIR | ENOTDIR => match fname {
            Some(f) => lean_mk_io_error_inappropriate_type_file(f, e, details),
            None => lean_mk_io_error_inappropriate_type(e, details),
        },
        ENXIO | EHOSTUNREACH | ENETUNREACH | ECONNREFUSED | ENODATA | ESRCH => match fname {
            Some(f) => lean_mk_io_error_no_such_thing_file(f, e, details),
            None => lean_mk_io_error_no_such_thing(e, details),
        },
        EEXIST | EISCONN => match fname {
            Some(f) => lean_mk_io_error_already_exists_file(f, e, details),
            None => lean_mk_io_error_already_exists(e, details),
        },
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

/// The `IO.Error` of the OS error `errnum` (an `errno`) about the file `fname`, if any.
pub(crate) fn decode_io_error(errnum: c_int, fname: Option<Borrowed<'_>>) -> Owned {
    // (four that Lean's table leaves out: on Unix the number is libuv's code all the same, on Windows it's none)
    #[cfg(windows)]
    if matches!(
        errnum,
        libc::EALREADY | libc::ECANCELED | libc::ENOTSUP | libc::EOVERFLOW
    ) {
        return none_of_libuvs(-errnum);
    }
    decode(crt_to_uv_err(errnum), errnum, fname)
}

/// The `IO.Error` of the number `code`, which is no error of libuv's.
#[cfg(windows)]
fn none_of_libuvs(code: c_int) -> Owned {
    let words = OwnedString::new(format!("Unknown system error {code}").as_bytes());
    lean_mk_io_error_other_error(code.wrapping_neg() as u32, words)
}

/// The `IO.Error` of the libuv error `errnum` (a negated `errno`) about the file `fname`, if any.
pub(crate) fn decode_uv_error(errnum: c_int, fname: Option<Borrowed<'_>>) -> Owned {
    let number = -errnum;
    // (libuv has numbers of its own for its errors there, and the error holds those)
    #[cfg(windows)]
    let number = crate::win_errors::number_of_uv(number);
    decode(errnum, number, fname)
}

/// `lean_decode_io_error(errnum, fname)`: the `IO.Error` of an `errno` (the file name may be
/// null).
#[abi(frame)]
pub fn lean_decode_io_error(errnum: i32, fname: Option<Borrowed<'_>>) -> Owned {
    decode_io_error(errnum, fname)
}

/// `lean_decode_uv_error(errnum, fname)`: the `IO.Error` of a libuv error (the file name may be
/// null).
#[abi(frame)]
pub fn lean_decode_uv_error(errnum: i32, fname: Option<Borrowed<'_>>) -> Owned {
    // (it's C code that calls this, with what libuv itself gave it: a number of libuv's own there, and those are past 3,000)
    #[cfg(windows)]
    let errnum = match -errnum {
        number if number >= 3000 => -crate::win_errors::errno_of_uv(number),
        _ => return none_of_libuvs(errnum),
    };
    decode_uv_error(errnum, fname)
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

/// An `IO` error result with a user error message (`io_result_mk_error` of Lean's `io.cpp`).
pub fn io_result_mk_error_str(msg: &str) -> lean_obj_res {
    Owned::io_user_error(msg).into_raw()
}

#[abi(frame)]
pub fn lean_io_result_show_error(r: Borrowed<'_>) {
    // `EStateM.Result.error`'s error (field 0), shown by `IO.Error.toString`
    let s = io_error_to_string(r.field(0).to_owned());
    let mut msg = b"uncaught exception: ".to_vec();
    msg.extend_from_slice(c_text(s.borrow()));
    msg.push(b'\n');
    crate::object::cerr(&msg);
}

/// spec 010 FR72: what C++ reads of the string `s` through a `char *`: its bytes up to a NUL.
pub(crate) fn c_text(s: Borrowed<'_>) -> &[u8] {
    let bytes = s.str_bytes().expect("a String");
    bytes.split(|&b| b == 0).next().unwrap_or_default()
}

/// `IO.Error.toString e` (Init's, exported).
fn io_error_to_string(e: Owned) -> Owned {
    // SAFETY: an owned `IO.Error` passed on owned; the string result is owned.
    unsafe { Owned::from_raw(lean_io_error_to_string(e.into_raw())) }
}

// ---------------------------------------------------------------------------------------------
// Handles and streams

/// The class of a handle, registered with the first one: a file can be opened before anybody begins the runtime.
static IO_HANDLE_CLASS: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();

fn handle_class() -> *mut lean_external_class {
    let register =
        || lean_register_external_class(Some(io_handle_finalizer), Some(io_handle_foreach));
    *IO_HANDLE_CLASS.get_or_init(|| register() as usize) as *mut lean_external_class
}

unsafe extern "C-unwind" fn io_handle_finalizer(h: *mut c_void) {
    // SAFETY: IO2: the dead handle's own stream, closed once.
    unsafe {
        #[cfg(unix)]
        crate::open_files::forget_file(h as *mut libc::FILE);
        libc::fclose(h as *mut libc::FILE)
    };
}

/// Whether the external object `o` is an `IO.FS.Handle`.
///
/// # Safety
/// `o` is an external object, live or just dead.
pub(crate) unsafe fn is_a_file_s(o: *mut lean_object) -> bool {
    // SAFETY: the object's class.
    unsafe { lean_get_external_class(o) == handle_class() }
}

unsafe extern "C-unwind" fn io_handle_foreach(_: *mut c_void, _: b_lean_obj_arg) {}

/// spec 044 FR7: an `IO.FS.Stream` over the C stream `f`, which its handle closes when freed.
///
/// # Safety
/// `f` is an open C stream that nothing else closes.
#[cfg(unix)]
pub(crate) unsafe fn stream_of_file(f: *mut libc::FILE) -> lean_obj_res {
    // SAFETY: the handle takes `f` (the caller's contract), the stream the handle.
    unsafe { lean_stream_of_handle(io_wrap_handle(f)) }
}

pub(crate) unsafe fn io_wrap_handle(f: *mut libc::FILE) -> lean_obj_res {
    // SAFETY: IO2: a fresh handle of the registered class taking ownership of the stream.
    unsafe { lean_alloc_external(handle_class(), f as *mut c_void) }
}

static mut STREAM_STDIN: *mut lean_object = core::ptr::null_mut();
static mut STREAM_STDOUT: *mut lean_object = core::ptr::null_mut();
static mut STREAM_STDERR: *mut lean_object = core::ptr::null_mut();

thread_local! {
    /// The current streams of this thread (`IO.setStdout` etc.), `None` for the defaults, and the
    /// session whose code set them (spec 044 FR7: a thread runs many sessions' tasks, and in a
    /// process each has its own threads).
    static CUR_STREAMS: RefCell<(u64, [Option<usize>; 3])> =
        const { RefCell::new((0, [None, None, None])) };
}

/// The stream `i` this thread set, in the session it runs now.
fn thread_stream(i: usize) -> Option<usize> {
    let here = crate::session::bound_session_id();
    CUR_STREAMS.with(|c| {
        let (of, streams) = &*c.borrow();
        streams[i].filter(|_| *of == here)
    })
}

/// spec 044 FR7: lets go of the streams this thread set: it goes on with another session's work.
pub(crate) fn forget_streams() {
    let streams = CUR_STREAMS.with(|c| core::mem::take(&mut c.borrow_mut().1));
    for s in streams.into_iter().flatten() {
        // SAFETY: the reference the slot owned.
        unsafe { lean_dec(s as *mut lean_object) };
    }
}

/// The current stream `i` (0 stdin, 1 stdout, 2 stderr) of this thread: the one it set, else its
/// session's, else the process's (null before the runtime's initialization).
fn get_stream(i: usize) -> Owned {
    // SAFETY: the raw stream's reference is the caller's.
    unsafe { Owned::from_raw(get_stream_raw(i)) }
}

fn get_stream_raw(i: usize) -> lean_obj_res {
    // SAFETY: IO1: the defaults are read-only after initialization (null before it: then the
    // result is null); a thread's own stream (set by `get_set_stream`) is kept alive by the
    // reference its slot owns; the caller gets a new one.
    unsafe {
        if let Some(p) = thread_stream(i) {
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
        let here = crate::session::bound_session_id();
        if CUR_STREAMS.with(|c| c.borrow().0) != here {
            forget_streams();
        }
        let old = CUR_STREAMS.with(|c| {
            let (of, streams) = &mut *c.borrow_mut();
            *of = here;
            core::mem::replace(&mut streams[i], new)
        });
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

#[abi(frame)]
pub fn lean_get_stdin() -> Owned {
    get_stream(0)
}
#[abi(frame)]
pub fn lean_get_stdout() -> Owned {
    get_stream(1)
}
#[abi(frame)]
pub fn lean_get_stderr() -> Owned {
    get_stream(2)
}
#[abi(frame)]
pub fn lean_get_set_stdin(h: Owned) -> Owned {
    set_stream(0, h)
}
#[abi(frame)]
pub fn lean_get_set_stdout(h: Owned) -> Owned {
    set_stream(1, h)
}
#[abi(frame)]
pub fn lean_get_set_stderr(h: Owned) -> Owned {
    set_stream(2, h)
}

/// This thread's stream `i` set to `h` ([`get_set_stream`]): the one it replaces.
fn set_stream(i: usize, h: Owned) -> Owned {
    // SAFETY: the owned stream passes on owned; the replaced one's reference is the caller's.
    unsafe { Owned::from_raw(get_set_stream(i, h.into_raw())) }
}

/// The string `s` and a newline written to the current standard error stream ([`io_eprintln`]).
pub fn eprintln(s: Owned) {
    // SAFETY: an owned string, passed on owned.
    unsafe { io_eprintln(s.into_raw()) }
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
        let out = get_stream_raw(2);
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
    // spec 044 FR7: a session's standard streams are its own
    if crate::session::flush_current() {
        return;
    }
    // SAFETY: the C library's own `stdout` and `stderr` streams, open for the process.
    unsafe {
        libc::fflush(stdio_out());
        libc::fflush(stdio_err());
    }
}

/// Writes out what the C library's `stdout` buffers, on a path that may wait for no lock
/// (`alloc::out_of_memory`): nothing when another thread holds the stream (one blocked writing to
/// it, say).
pub(crate) fn flush_stdout_without_waiting() {
    // SAFETY: the C library's own `stdout`, open for the process.
    unsafe { flush_without_waiting(stdio_out()) }
}

/// [`flush_stdout_without_waiting`] of the C stream `out`.
///
/// # Safety
/// `out` is an open C stream.
pub(crate) unsafe fn flush_without_waiting(out: *mut libc::FILE) {
    // SAFETY: an open stream (the caller's contract), released only when taken here.
    unsafe {
        #[cfg(unix)]
        {
            unsafe extern "C" {
                fn ftrylockfile(f: *mut libc::FILE) -> core::ffi::c_int;
                fn funlockfile(f: *mut libc::FILE);
            }
            if ftrylockfile(out) == 0 {
                libc::fflush(out);
                funlockfile(out);
            }
        }
        #[cfg(windows)]
        libc::fflush(out);
    }
}

pub(crate) unsafe fn initialize_io() {
    // SAFETY: IO1: once, at runtime initialization, before any reader: builds the three default
    // streams (made persistent) from the C library's streams.
    unsafe {
        // io.cpp's `open_closed_standard_streams` (v4.37): each closed standard stream connected to
        // the null device, so that no descriptor opened later (the event loop's, a file) takes its
        // number and is read, written and passed to children as that stream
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
        // spec 035 FR11: every byte as it is, as in Lean's. The C library opens these three as text: a line's end is
        // written as two bytes and read as one, and the byte 26 ends what's read. (It fails for one that isn't there.)
        #[cfg(windows)]
        for f in [stdio_out(), stdio_err(), stdio_in()] {
            _setmode(_fileno(f), O_BINARY);
        }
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

/// `O_BINARY` (Windows' C library): a descriptor without newline translation.
#[cfg(windows)]
const O_BINARY: c_int = 0x8000;

/// A fresh handle owning `file` as a C stream opened with `mode` (`fdopen`; on Windows
/// `_open_osfhandle` with `win_oflags`, then `_fdopen`): the `errno` of a failure, which closes the
/// file.
fn handle_of(
    file: std::fs::File,
    mode: &core::ffi::CStr,
    win_oflags: c_int,
) -> Result<Owned, c_int> {
    #[cfg(unix)]
    {
        let _ = win_oflags;
        let fd = std::os::fd::IntoRawFd::into_raw_fd(file);
        // SAFETY: IO2: a descriptor this call owns becomes a C stream with a literal mode, owned by a
        // fresh handle; closed when that fails.
        unsafe {
            let fp = libc::fdopen(fd, mode.as_ptr());
            if fp.is_null() {
                let e = errno();
                libc::close(fd);
                return Err(e);
            }
            crate::open_files::note(fd, fp);
            Ok(Owned::from_raw(io_wrap_handle(fp)))
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::IntoRawHandle;
        let raw = file.into_raw_handle();
        // SAFETY: IO2: an OS handle this call owns becomes a descriptor, then a C stream with a
        // literal mode, owned by a fresh handle; closed when either fails.
        unsafe {
            let fd = _open_osfhandle(raw as isize, win_oflags);
            if fd == -1 {
                let e = errno();
                windows_sys::Win32::Foundation::CloseHandle(raw);
                return Err(e);
            }
            let fp = _fdopen(fd, mode.as_ptr());
            if fp.is_null() {
                let e = errno();
                libc::close(fd);
                return Err(e);
            }
            Ok(Owned::from_raw(io_wrap_handle(fp)))
        }
    }
}

/// spec 044 FR39: the error of an effect outside the process that a session which is over asks for
/// ([`crate::session::over`]): a `lean` process of its own would be gone, and would not have it.
pub(crate) fn refused() -> Option<Owned> {
    crate::session::over().then(|| Owned::io_user_error("the run of this file is over"))
}

/// spec 031 FR106: what opening `name` in Lean's `mode` saw or did, `opened` being what came of it: a
/// file read, by its stamp (the recorder judges whether that tells what the file holds); a path that
/// names none; a file written. Of an open that failed otherwise nothing is known.
fn saw_open(
    seen: crate::observe::Outside,
    name: &[u8],
    mode: u8,
    opened: &std::io::Result<std::fs::File>,
) {
    if !crate::observe::is_heard() {
        return seen.known();
    }
    match opened {
        Ok(_) if mode != 0 => seen.is(|| Event::Mutate {
            what: "write",
            path: name,
            changed: true,
        }),
        Ok(f) => {
            // (the opened file's own metadata, `fstat`)
            if let Ok(md) = f.metadata() {
                seen.is(|| Event::Read {
                    path: name,
                    stamp: Some(FileId::of(&md)),
                });
            }
        }
        Err(e) if mode == 0 && e.kind() == std::io::ErrorKind::NotFound => {
            seen.is(|| Event::Read {
                path: name,
                stamp: None,
            });
        }
        // (nothing where the file would be made)
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let path = os_str(name);
            saw_nothing_at(seen, parent_of(std::path::Path::new(&*path)));
        }
        Err(_) => {}
    }
}

/// spec 044 FR49: [`refused`]'s error, for a run that needs what belongs to a whole process and leaves
/// the one it shares ([`crate::session::leave`]).
pub(crate) fn leaves(what: &'static str) -> Option<Owned> {
    crate::session::leave(what).then(refused).flatten()
}

/// `path` opened for [`lean_io_prim_handle_mk`]'s `mode`: `open` with `O_CLOEXEC` (std's), the flags of each mode: read; write, created or
/// truncated; write, created new; read and write; append, created.
#[cfg(unix)]
fn opened_as(path: &std::path::Path, mode: u8) -> std::io::Result<std::fs::File> {
    let mut opts = std::fs::OpenOptions::new();
    match mode {
        0 => opts.read(true),
        1 => opts.write(true).create(true).truncate(true),
        2 => opts.write(true).create_new(true),
        3 => opts.read(true).write(true),
        _ => opts.append(true).create(true),
    };
    opts.open(path)
}

/// `path` opened for [`lean_io_prim_handle_mk`]'s `mode`, as the C library's `open` does it: as long as it's open, nobody removes or renames it, and one
/// that's appended to can be locked and cut, too. One to be written anew is made anew by Windows, which refuses that of a hidden file and does it of
/// a device. (std opens it first and cuts it then: a hidden one is written, and `NUL` can't be cut.)
#[cfg(windows)]
fn opened_as(path: &std::path::Path, mode: u8) -> std::io::Result<std::fs::File> {
    use std::os::windows::io::FromRawHandle as _;
    use windows_sys::Win32::Foundation::{GENERIC_READ, GENERIC_WRITE, INVALID_HANDLE_VALUE};
    use windows_sys::Win32::Storage::FileSystem::*;
    let (access, how) = match mode {
        0 => (GENERIC_READ, OPEN_EXISTING),
        1 => (GENERIC_WRITE, CREATE_ALWAYS),
        2 => (GENERIC_WRITE, CREATE_NEW),
        3 => (GENERIC_READ | GENERIC_WRITE, OPEN_EXISTING),
        _ => (GENERIC_WRITE, OPEN_ALWAYS),
    };
    let name = wide_name(path);
    let share = FILE_SHARE_READ | FILE_SHARE_WRITE;
    let none = core::ptr::null();
    // SAFETY: a name with a zero at its end; no attributes for a child of ours to have it by; what's opened is the file's own from here on.
    unsafe {
        let nobody = core::ptr::null_mut();
        match CreateFileW(
            name.as_ptr(),
            access,
            share,
            none,
            how,
            FILE_ATTRIBUTE_NORMAL,
            nobody,
        ) {
            INVALID_HANDLE_VALUE => Err(std::io::Error::last_os_error()),
            file => Ok(std::fs::File::from_raw_handle(file)),
        }
    }
}

/// `path` for a function of Windows', with a zero at its end: a long one, which those take in one form alone, in that, as std has it.
#[cfg(windows)]
fn wide_name(path: &std::path::Path) -> Vec<u16> {
    use std::os::windows::ffi::OsStrExt as _;
    // (a directory's name may have twelve letters less than `MAX_PATH`, so that a file's fits into it)
    const LONG: usize = 260 - 12;
    let units = |of: &std::ffi::OsStr| -> Vec<u16> { of.encode_wide().collect() };
    let whole = units(std::path::absolute(path).unwrap_or_default().as_os_str());
    let begins = |by: &str| whole.starts_with(&units(by.as_ref()));
    let name = match whole.get(1..3) == Some(&units(":\\".as_ref())) {
        _ if whole.len() < LONG || begins(r"\\?\") || begins(r"\\.\") => units(path.as_os_str()),
        true => [units(r"\\?\".as_ref()), whole].concat(),
        false if begins(r"\\") => [&units(r"\\?\UNC\".as_ref()), &whole[2..]].concat(),
        false => units(path.as_os_str()),
    };
    name.into_iter().chain([0]).collect()
}

/// `Handle.mk (filename : @& String) (mode : FS.Mode) : IO Handle`
#[abi(frame)]
pub fn lean_io_prim_handle_mk(filename: Borrowed<'_>, mode: u8) -> Owned {
    // a mode that creates or truncates the file
    if mode != 0
        && mode != 3
        && let Some(e) = refused()
    {
        return e;
    }
    let p = match fs_path(filename) {
        Ok(p) => p,
        Err(e) => return e,
    };
    let name = filename.str_bytes().unwrap_or_default();
    let seen = if mode == 0 {
        crate::observe::open_read(name)
    } else {
        if mode == 3 {
            crate::observe::open_read(name).known();
        }
        crate::observe::outside()
    };
    if mode != 0 {
        crate::runs::effect_on(p.as_ref());
    }
    let opened = opened_as(p.as_ref(), mode);
    // spec 017 FR45: a file slean serves, the file system lacking it.
    let served = match &opened {
        Err(e) if mode == 0 && e.kind() == std::io::ErrorKind::NotFound => virtual_open(name),
        _ => None,
    };
    let opened = match served {
        // (`seen` says nothing: what it is served is no file's)
        Some(file) => file,
        None => {
            saw_open(seen, name, mode, &opened);
            opened
        }
    };
    let file = match opened {
        Ok(f) => f,
        Err(e) => return Owned::io_os_error(errno_of(&e), Some(&filename)),
    };
    #[cfg(unix)]
    let (fp_mode, oflags) = (
        match mode {
            0 => c"r",
            1 | 2 => c"w",
            3 => c"r+",
            _ => c"a",
        },
        0,
    );
    #[cfg(windows)]
    let (fp_mode, oflags) = (
        match mode {
            0 => c"rb",
            1 | 2 => c"wb",
            3 => c"r+b",
            _ => c"ab",
        },
        // `_O_RDONLY` (0) for reading, `_O_APPEND` (8) for appending
        O_BINARY | if mode == 4 { 0x0008 } else { 0 },
    );
    match handle_of(file, fp_mode, oflags) {
        Ok(h) => Owned::io_ok(h),
        Err(e) => Owned::io_os_error(e, Some(&filename)),
    }
}

/// spec 003 FR19: a borrowed `IO.FS.Handle`'s open C stream (IO2), its operations safe methods,
/// each holding the audited block of its C calls; a failure is the `errno` it left.
#[derive(Clone, Copy)]
struct Stream<'a>(*mut libc::FILE, core::marker::PhantomData<&'a lean_object>);

impl<'a> Stream<'a> {
    /// The stream of the handle `h`, borrowed for the call.
    fn of(h: Borrowed<'a>) -> Stream<'a> {
        let f = h.external_data(handle_class()).expect("an IO.FS.Handle");
        Stream(f as *mut libc::FILE, core::marker::PhantomData)
    }

    /// spec 031 FR106: what an operation on the handle reached, `seen`, is covered by the observation
    /// of what made the handle: a file opened ([`saw_open`]), a process started. The process's
    /// standard input was there before either.
    fn covers(self, seen: crate::observe::Outside) {
        // SAFETY: the process's standard input compared by address.
        if self.0 != unsafe { stdio_in() } {
            seen.known();
        }
    }

    /// `f`, which reads or writes the stream: while it waits for the other end of a pipe, a terminal or the like,
    /// the queued tasks have this one's worker (spec 010 FR77). A file keeps nobody waiting.
    fn waiting<R>(self, f: impl FnOnce() -> R) -> R {
        match crate::task::may_lend() && !self.is_a_file() {
            true => crate::task::waiting(f),
            false => f(),
        }
    }

    /// Whether it is a file on a disk, or in memory.
    fn is_a_file(self) -> bool {
        if self.fd() < 0 {
            return true;
        }
        #[cfg(unix)]
        // SAFETY: `fstat` fills the local structure, whose zeroes are a value of it.
        unsafe {
            let mut st: libc::stat = core::mem::zeroed();
            libc::fstat(self.fd(), &mut st) == 0 && st.st_mode & libc::S_IFMT == libc::S_IFREG
        }
        #[cfg(windows)]
        // SAFETY: a question about the open stream's OS handle.
        unsafe {
            use windows_sys::Win32::Storage::FileSystem::{FILE_TYPE_DISK, GetFileType};
            GetFileType(_get_osfhandle(self.fd()) as _) == FILE_TYPE_DISK
        }
    }

    /// Which of the process's output streams it is: 1 standard output, 2 standard error.
    fn output(self) -> Option<u8> {
        // SAFETY: the process's standard streams compared by address.
        unsafe {
            if self.0 == stdio_out() {
                Some(1)
            } else if self.0 == stdio_err() {
                Some(2)
            } else {
                None
            }
        }
    }

    /// spec 044 FR51: it's about to be read. A build that has read from its standard input can't start over.
    fn is_read(self) {
        // SAFETY: the process's standard stream compared by address.
        if self.0 == unsafe { stdio_in() } {
            crate::runs::reads_input();
        }
    }

    /// Its file descriptor.
    fn fd(self) -> c_int {
        // SAFETY: IO2: the handle's open stream.
        unsafe {
            #[cfg(unix)]
            {
                libc::fileno(self.0)
            }
            #[cfg(windows)]
            {
                _fileno(self.0)
            }
        }
    }

    /// The file locked, shared or `exclusive`: waiting for it, or (`wait` false) whether it was
    /// free (`flock`; `LockFileEx` on Windows, over the whole file).
    fn lock(self, exclusive: bool, wait: bool) -> Result<bool, c_int> {
        #[cfg(unix)]
        {
            let op = if exclusive {
                libc::LOCK_EX
            } else {
                libc::LOCK_SH
            } | if wait { 0 } else { libc::LOCK_NB };
            // SAFETY: a lock request on the open stream's descriptor.
            if unsafe { libc::flock(self.fd(), op) } == 0 {
                if crate::session::over() {
                    // spec 044 FR46: taken on what the session's end put in the file's place
                    let _ = self.unlock();
                    return Err(libc::EBADF);
                }
                return Ok(true);
            }
            let e = errno();
            if !wait && e == libc::EWOULDBLOCK {
                return Ok(false);
            }
            Err(e)
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::Foundation::{ERROR_LOCK_VIOLATION, GetLastError};
            use windows_sys::Win32::Storage::FileSystem::{
                LOCKFILE_EXCLUSIVE_LOCK, LOCKFILE_FAIL_IMMEDIATELY, LockFileEx,
            };
            use windows_sys::Win32::System::IO::OVERLAPPED;
            let flags = if exclusive {
                LOCKFILE_EXCLUSIVE_LOCK
            } else {
                0
            } | if wait { 0 } else { LOCKFILE_FAIL_IMMEDIATELY };
            // SAFETY: a lock request on the open stream's OS handle, with a zeroed `OVERLAPPED`
            // (offset 0) of this frame.
            unsafe {
                let raw = _get_osfhandle(self.fd());
                let mut ov: OVERLAPPED = core::mem::zeroed();
                if LockFileEx(raw as _, flags, 0, u32::MAX, u32::MAX, &mut ov) != 0 {
                    return Ok(true);
                }
                let err = GetLastError();
                if !wait && err == ERROR_LOCK_VIOLATION {
                    return Ok(false);
                }
                Err(err as c_int)
            }
        }
    }

    /// The file's lock released (`flock`; `UnlockFileEx` on Windows).
    fn unlock(self) -> Result<(), c_int> {
        #[cfg(unix)]
        {
            // SAFETY: an unlock request on the open stream's descriptor.
            if unsafe { libc::flock(self.fd(), libc::LOCK_UN) } == 0 {
                Ok(())
            } else {
                Err(errno())
            }
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::Foundation::{ERROR_NOT_LOCKED, GetLastError};
            use windows_sys::Win32::Storage::FileSystem::UnlockFileEx;
            use windows_sys::Win32::System::IO::OVERLAPPED;
            // SAFETY: an unlock request on the open stream's OS handle, with a zeroed `OVERLAPPED`
            // of this frame.
            unsafe {
                let raw = _get_osfhandle(self.fd());
                let mut ov: OVERLAPPED = core::mem::zeroed();
                if UnlockFileEx(raw as _, 0, u32::MAX, u32::MAX, &mut ov) != 0 {
                    return Ok(());
                }
                match GetLastError() {
                    // (as `flock`, which has nothing to say of it)
                    ERROR_NOT_LOCKED => Ok(()),
                    e => Err(e as c_int),
                }
            }
        }
    }

    /// Whether it is a terminal.
    fn is_tty(self) -> bool {
        #[cfg(unix)]
        // SAFETY: a query on the open stream's descriptor.
        unsafe {
            libc::isatty(self.fd()) != 0
        }
        // (`isatty` there says so of every device, as of `NUL`: Lean asks whether it's a console)
        #[cfg(windows)]
        // SAFETY: a query on the open stream's OS handle, into a number of this frame.
        unsafe {
            let mut mode = 0;
            let console = _get_osfhandle(self.fd());
            windows_sys::Win32::System::Console::GetConsoleMode(console as _, &mut mode) != 0
        }
    }

    /// Its buffered output written (`fflush`).
    fn flush(self) -> Result<(), c_int> {
        // SAFETY: IO2: the handle's open stream.
        if unsafe { libc::fflush(self.0) } == 0 {
            Ok(())
        } else {
            Err(errno())
        }
    }

    /// Its position back at the start (`fseek(0, SEEK_SET)`).
    fn rewind(self) -> Result<(), c_int> {
        // SAFETY: IO2: the handle's open stream.
        if unsafe { libc::fseek(self.0, 0, libc::SEEK_SET) } == 0 {
            Ok(())
        } else {
            Err(errno())
        }
    }

    /// The file cut at the stream's position (`ftruncate` at `ftello`; `_chsize_s` at `_ftelli64` on
    /// Windows).
    fn truncate(self) -> Result<(), c_int> {
        // SAFETY: IO2: the handle's open stream and its descriptor.
        let ok = unsafe {
            #[cfg(unix)]
            {
                libc::ftruncate(self.fd(), libc::ftello(self.0)) == 0
            }
            #[cfg(windows)]
            {
                _chsize_s(self.fd(), _ftelli64(self.0)) == 0
            }
        };
        if ok { Ok(()) } else { Err(errno()) }
    }

    /// Its end-of-file flag cleared (and its error flag), after a read found the end.
    fn clear_eof(self) {
        // SAFETY: IO2: the handle's open stream.
        unsafe {
            #[cfg(unix)]
            libc::clearerr(self.0);
            #[cfg(windows)]
            clearerr(self.0);
        }
    }

    /// Up to `nbytes` bytes read (fewer at the end of the file), a `ByteArray`.
    fn read(self, nbytes: usize) -> Result<Owned, c_int> {
        if nbytes.checked_add(24).is_none() {
            return Err(libc::ENOMEM);
        }
        // SAFETY: IO2, IO3: the handle's open stream; each `fread` fills at most the unfilled
        // capacity of a fresh byte array, its size kept at the bytes read so far; a larger array
        // takes over the bytes read, the old one released; the array is owned throughout.
        unsafe {
            // spec 010 FR22: the buffer grows as the bytes arrive (stock allocates all of `nbytes`
            // up front, and a language server client's `Content-Length: 900000000000` ended the
            // server on out-of-memory before a byte was read): the same `fread`s fill the same
            // bytes.
            let mut res = lean_alloc_sarray(1, 0, nbytes.min(READ_CHUNK));
            if nbytes == 0 {
                return Ok(Owned::from_raw(res));
            }
            let mut n = 0usize;
            loop {
                let cap = lean_sarray_capacity(res);
                let got = libc::fread(
                    lean_sarray_cptr(res).add(n) as *mut c_void,
                    1,
                    cap - n,
                    self.0,
                );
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
            let res = Owned::from_raw(res);
            if n > 0 {
                Ok(res)
            } else if libc::feof(self.0) != 0 {
                self.clear_eof();
                Ok(res)
            } else {
                Err(errno())
            }
        }
    }

    /// spec 031 FR106: `seen` is `bytes` written: output of the process's, or into what an observation
    /// covers.
    fn saw_write(self, seen: crate::observe::Outside, bytes: &[u8]) {
        match self.output() {
            Some(fd) => seen.is(|| Event::Output { fd, bytes }),
            None => self.covers(seen),
        }
    }

    /// `bytes` written, all of them.
    fn write(self, bytes: &[u8]) -> Result<(), c_int> {
        // SAFETY: IO2, IO3: the slice's bytes go to the handle's open stream.
        let m = unsafe { libc::fwrite(bytes.as_ptr() as *const c_void, 1, bytes.len(), self.0) };
        if m == bytes.len() {
            Ok(())
        } else {
            Err(errno())
        }
    }

    /// The bytes up to and including the next newline (all that is left before the end of the file
    /// when none), read under the stream's lock.
    fn get_line(self) -> Result<Vec<u8>, c_int> {
        let mut line = Vec::new();
        // SAFETY: IO2: the handle's open stream, read under its own lock (`flockfile`) with the
        // unlocked `getc`.
        unsafe {
            flockfile(self.0);
            loop {
                let c = getc_unlocked(self.0);
                if c == libc::EOF {
                    break;
                }
                line.push(c as u8);
                if c == b'\n' as c_int {
                    break;
                }
            }
            funlockfile(self.0);
            if libc::ferror(self.0) != 0 {
                return Err(errno());
            }
            if libc::feof(self.0) != 0 {
                self.clear_eof();
            }
        }
        Ok(line)
    }
}

/// The `IO Unit` result of `r`.
fn io_unit_of(r: Result<(), c_int>) -> Owned {
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(e, None),
    }
}

/// The same of what Lean's runtime asks the system itself for.
fn system_unit_of(r: Result<(), c_int>) -> Owned {
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_system_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_prim_handle_lock(h: Borrowed<'_>, exclusive: u8) -> Owned {
    crate::observe::outside();
    if let Some(e) = refused() {
        return e;
    }
    crate::runs::effect();
    let locked = crate::task::waiting(|| Stream::of(h).lock(exclusive != 0, true));
    system_unit_of(locked.map(|_| ()))
}

#[abi(frame)]
pub fn lean_io_prim_handle_try_lock(h: Borrowed<'_>, exclusive: u8) -> Owned {
    crate::observe::outside();
    if let Some(e) = refused() {
        return e;
    }
    crate::runs::effect();
    match Stream::of(h).lock(exclusive != 0, false) {
        Ok(got) => Owned::io_ok(Owned::boxed(got as usize)),
        Err(e) => Owned::io_system_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_prim_handle_unlock(h: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    system_unit_of(Stream::of(h).unlock())
}

#[abi(frame)]
pub fn lean_io_prim_handle_is_tty(h: Borrowed<'_>) -> u8 {
    let (stream, seen) = (Stream::of(h), crate::observe::outside());
    // (whether the two output streams are terminals is part of what a plan is for)
    if stream.output().is_some() {
        seen.known();
    }
    stream.is_tty() as u8
}

#[abi(frame)]
pub fn lean_io_prim_handle_flush(h: Borrowed<'_>) -> Owned {
    Stream::of(h).covers(crate::observe::outside());
    let s = Stream::of(h);
    io_unit_of(s.waiting(|| s.flush()))
}

#[abi(frame)]
pub fn lean_io_prim_handle_rewind(h: Borrowed<'_>) -> Owned {
    Stream::of(h).covers(crate::observe::outside());
    io_unit_of(Stream::of(h).rewind())
}

#[abi(frame)]
pub fn lean_io_prim_handle_truncate(h: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    Stream::of(h).covers(crate::observe::outside());
    io_unit_of(Stream::of(h).truncate())
}

/// The first buffer of a [`lean_io_prim_handle_read`]: doubled, up to the size asked for, while reads
/// fill it.
const READ_CHUNK: usize = 64 * 1024;

#[abi(frame)]
pub fn lean_io_prim_handle_read(h: Borrowed<'_>, nbytes: usize) -> Owned {
    let s = Stream::of(h);
    s.covers(crate::observe::outside());
    s.is_read();
    match s.waiting(|| s.read(nbytes)) {
        Ok(bytes) => Owned::io_ok(bytes),
        Err(e) => Owned::io_os_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_prim_handle_write(h: Borrowed<'_>, buf: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let (s, bytes) = (Stream::of(h), buf.byte_array_bytes().expect("a ByteArray"));
    s.saw_write(crate::observe::outside(), bytes);
    io_unit_of(s.waiting(|| s.write(bytes)))
}

#[abi(frame)]
pub fn lean_io_prim_handle_get_line(h: Borrowed<'_>) -> Owned {
    let s = Stream::of(h);
    s.covers(crate::observe::outside());
    s.is_read();
    match s.waiting(|| s.get_line()) {
        Ok(line) => Owned::io_ok(Owned::string(&line)),
        Err(e) => Owned::io_os_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_prim_handle_put_str(h: Borrowed<'_>, s: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let (h, bytes) = (Stream::of(h), s.str_bytes().expect("a String"));
    h.saw_write(crate::observe::outside(), bytes);
    io_unit_of(h.waiting(|| h.write(bytes)))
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
        // libc++'s steady clock
        #[cfg(target_vendor = "apple")]
        let clock = libc::CLOCK_MONOTONIC_RAW;
        #[cfg(not(target_vendor = "apple"))]
        let clock = libc::CLOCK_MONOTONIC;
        // SAFETY: `clock_gettime` writes the local `timespec`.
        unsafe { libc::clock_gettime(clock, &mut ts) };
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

/// The clock [`lean_io_mono_ms_now`] reads, for slean's own code: how long a job took is no input of a
/// build (spec 031 FR106), as the time a target's own code asks for is.
pub fn mono_ms() -> u64 {
    steady_now().as_millis() as u64
}

#[abi(frame)]
pub fn lean_io_mono_ms_now() -> Owned {
    crate::observe::outside();
    Owned::nat(mono_ms())
}

#[abi(frame)]
pub fn lean_io_mono_nanos_now() -> Owned {
    crate::observe::outside();
    Owned::nat(steady_now().as_nanos() as u64)
}

#[abi(frame)]
pub fn lean_get_current_time() -> Owned {
    crate::observe::outside();
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    // `Std.Time.Timestamp`'s seconds and nanoseconds, both negative before 1970; whole microseconds
    // (libc++'s system clock)
    let (since, sign) = match now {
        Ok(after) => (after, 1),
        Err(before) => (before.duration(), -1),
    };
    let secs = i64::try_from(since.as_secs()).expect("a year that a clock has");
    let nanos = i64::from(since.subsec_micros()) * 1000;
    let parts = vec![Owned::int(sign * secs), Owned::int(sign * nanos)];
    Owned::io_ok(Owned::ctor(0, parts, &[]))
}

#[abi(frame)]
pub fn lean_io_get_random_bytes(nbytes: usize) -> Owned {
    let seen = crate::observe::outside();
    // spec 031 FR106: `IO.stdGenRef`'s seed, drawn as it initializes, is used only through `IO.rand`,
    // which tells itself.
    if INITIALIZING.load(Ordering::Relaxed) {
        seen.known();
    }
    // spec 010 FR42: as v4.36.0's runtime, a size whose array would overflow the address space is
    // an out-of-memory IO error, before anything is allocated (not an abort).
    match Owned::byte_array_filled(nbytes, crate::os::fill_random, libc::ENOMEM) {
        Ok(bytes) => Owned::io_ok(bytes),
        Err(e) => Owned::io_os_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_get_num_heartbeats() -> Owned {
    crate::observe::counted();
    Owned::nat(crate::alloc::get_num_heartbeats())
}

#[abi(frame)]
pub fn lean_io_set_heartbeats(count: Owned) -> Owned {
    crate::alloc::set_heartbeats(count.borrow().nat_u64());
    Owned::boxed(0)
}

#[abi(frame)]
pub fn lean_io_getenv(var: Borrowed<'_>) -> Owned {
    let seen = crate::observe::outside();
    let name = var.str_bytes().expect("a String");
    // a name holding a NUL has no variable (Lean's runtime: its C string ends there, unchecked)
    // (io.cpp, v4.37: nor has one that is empty or holds `=`)
    if !std::ffi::CString::new(name).is_ok_and(|n| is_env_var_name(&n)) {
        seen.known();
        return Owned::none();
    }
    #[cfg(windows)]
    let begun = crate::uv::system::as_begun(&os_str(name));
    #[cfg(not(windows))]
    let begun = None;
    let found = begun.unwrap_or_else(|| slean_base::env::any(&os_str(name)));
    seen.is(|| Event::Env {
        name,
        value: found.as_ref().map(|v| v.as_encoded_bytes()),
    });
    match found {
        Some(v) => Owned::some(Owned::string(&as_lean(&v))),
        None => Owned::none(),
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_exit(code: u8) -> lean_obj_res {
    // spec 044 FR10: Lean code's exit in a session ends the session, not the process
    if crate::session::end_by_exit(i32::from(code)) {
        return io_result_mk_error_str("the session exited");
    }
    crate::ending::process_exit(i32::from(code))
}

#[abi]
pub extern "C-unwind" fn lean_io_force_exit(code: u8) -> lean_obj_res {
    if crate::session::end_by_exit(i32::from(code)) {
        return io_result_mk_error_str("the session exited");
    }
    crate::ending::force_exit(i32::from(code))
}

/// `timeit {α : Type} (msg : @& String) (fn : IO α) : IO α`
#[abi(frame)]
pub fn lean_io_timeit(msg: Borrowed<'_>, f: Owned) -> Owned {
    crate::observe::outside();
    let start = steady_now();
    let r = f.apply_unit();
    let diff = (steady_now() - start).as_secs_f64();
    let m = String::from_utf8_lossy(c_text(msg));
    let line = if diff < 1.0 {
        format!("{} {}ms", m, fmt_g3(diff * 1000.0))
    } else {
        format!("{} {}s", m, fmt_g3(diff))
    };
    eprintln(Owned::string(line.as_bytes()));
    r
}

/// C++ `ostream << setprecision(3) << x` (`%.3g` without trailing zeros).
pub(crate) fn fmt_g3(x: f64) -> String {
    crate::float::format_g(x, 3)
}

/// The tool a multi-call binary runs as (`lake`, `leanchecker`, … as the name of the link in
/// `bin/` it was started through): `IO.appPath` is then the executable's directory joined with
/// that name, the path the tool's own executable has in Lean's toolchain (spec 004 FR26).
static APP_NAME: slean_base::sync::OnceLock<std::ffi::OsString> = slean_base::sync::OnceLock::new();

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

/// The path of the program that the calling thread runs in, `exe` being the process's executable: that of
/// the tool its session is a run of (spec 044 FR8), or of the one the process was started as.
pub fn program_path(exe: std::path::PathBuf) -> std::path::PathBuf {
    let tool = crate::session::tool().map(std::ffi::OsStr::new);
    app_path_as(exe, tool.or_else(|| APP_NAME.get().map(|n| n.as_os_str())))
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
    let seen = crate::observe::outside();
    let exe = std::env::current_exe();
    // Darwin names the path the program was started through; Linux's is resolved
    #[cfg(target_vendor = "apple")]
    let exe = exe.and_then(std::fs::canonicalize);
    match exe {
        Ok(p) => {
            let p = program_path(p);
            #[cfg(windows)]
            let p = std::path::PathBuf::from(slean_base::toolchain::as_lean_names(
                &p.to_string_lossy(),
            ));
            seen.is(|| Event::AppPath {
                path: Some(p.as_os_str().as_encoded_bytes()),
            });
            Owned::io_ok(Owned::string(p.as_os_str().as_encoded_bytes()))
        }
        Err(_) => {
            seen.is(|| Event::AppPath { path: None });
            Owned::io_user_error("failed to locate application")
        }
    }
}

#[abi(frame)]
pub fn lean_io_current_dir() -> Owned {
    let seen = crate::observe::outside();
    // spec 044 FR8: the bound session's own directory, once it set one
    match crate::session::getcwd() {
        Ok(p) => {
            seen.is(|| Event::CurrentDir {
                dir: Some(p.as_os_str().as_encoded_bytes()),
            });
            Owned::io_ok(Owned::string(p.as_os_str().as_encoded_bytes()))
        }
        Err(_) => {
            seen.is(|| Event::CurrentDir { dir: None });
            Owned::io_user_error("failed to retrieve current working directory")
        }
    }
}

// ---------------------------------------------------------------------------------------------
// File system

/// spec 031 FR106: `seen` is a change to the file system at `path`, when it was made (`r`). One that failed
/// because there is nothing at `needs` saw that; of any other failure nothing is known.
fn saw_change<T>(
    seen: crate::observe::Outside,
    what: &'static str,
    path: Borrowed<'_>,
    needs: Option<&std::path::Path>,
    r: &std::io::Result<T>,
) {
    match r {
        Ok(_) => seen.is(|| Event::Mutate {
            what,
            path: path.str_bytes().unwrap_or_default(),
            changed: true,
        }),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => saw_nothing_at(seen, needs),
        Err(_) => {}
    }
}

/// spec 031 FR106: `seen` is that there is nothing at `needs`, if that is so.
fn saw_nothing_at(seen: crate::observe::Outside, needs: Option<&std::path::Path>) {
    let absent = |p: &std::path::Path| {
        std::fs::symlink_metadata(p).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
    };
    if let Some(path) = needs.filter(|p| !crate::observe::is_heard() || absent(p)) {
        seen.is(|| Event::Stat {
            path: path.as_os_str().as_encoded_bytes(),
            follow: false,
            stamp: None,
        });
    }
}

/// The directory `path` lies in, as `path` names it (none for a name alone).
fn parent_of(path: &std::path::Path) -> Option<&std::path::Path> {
    path.parent().filter(|p| !p.as_os_str().is_empty())
}

/// spec 017 FR45: a file the file system lacks that slean serves (a store-only release's Lean core:
/// the module part files `findOLean` names, which user code passes to `realPath` and `pathExists`):
/// its size and modification time. Or a directory that would hold such files, `size` 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualFile {
    pub size: u64,
    pub mtime_sec: i64,
    pub mtime_nsec: u32,
    pub is_dir: bool,
}

/// Whether slean serves `path` (its bytes) as a file the file system lacks ([`VirtualFile`]):
/// `need_size` false when only its existence matters (its size is then 0).
pub type VirtualFileHook = fn(path: &[u8], need_size: bool) -> Option<VirtualFile>;

static VIRTUAL_FILE_HOOK: slean_base::sync::OnceLock<VirtualFileHook> =
    slean_base::sync::OnceLock::new();

/// Sets the hook [`lean_io_realpath`] and `IO.FS.metadata` ask about a path the file system
/// lacks (slean-env's store-held module parts; set once at startup).
pub fn set_virtual_file_hook(hook: VirtualFileHook) {
    let _ = VIRTUAL_FILE_HOOK.set(hook);
}

fn virtual_file(path: &[u8], need_size: bool) -> Option<VirtualFile> {
    if ON_DISK.get() {
        return None;
    }
    VIRTUAL_FILE_HOOK.get()?(path, need_size)
}

thread_local! {
    /// Whether this thread is in [`on_disk`].
    static ON_DISK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f`, for which there is what the file system has and nothing that slean serves ([`VirtualFile`]): for whoever makes a directory or deletes
/// one with all that's in it. What's served is in a file of another name, which goes with the rest, and nothing can be made below a directory
/// that's only served.
pub fn on_disk<T>(f: impl FnOnce() -> T) -> T {
    let _back = slean_base::scoped::set(&ON_DISK, true);
    f()
}

/// The names of what slean serves in the directory at `path`, one that the file system has or a
/// [`VirtualFile`], and whether each is a directory: `None` where it serves nothing.
pub type VirtualNamesHook = fn(path: &[u8]) -> Option<Vec<(String, bool)>>;

static VIRTUAL_NAMES_HOOK: slean_base::sync::OnceLock<VirtualNamesHook> =
    slean_base::sync::OnceLock::new();

/// Sets the hook `readDir` asks about every directory (set once at startup, as
/// [`set_virtual_file_hook`]).
pub fn set_virtual_names_hook(hook: VirtualNamesHook) {
    let _ = VIRTUAL_NAMES_HOOK.set(hook);
}

/// What slean serves in the directory at `path` ([`VirtualNamesHook`]).
pub fn served_in(path: &[u8]) -> Option<Vec<(String, bool)>> {
    if ON_DISK.get() {
        return None;
    }
    VIRTUAL_NAMES_HOOK.get()?(path)
}

/// The bytes of a file slean serves ([`VirtualFile`]), when it can be read: `None` for one whose
/// bytes are not kept.
pub type VirtualBytesHook = fn(path: &[u8]) -> Option<Vec<u8>>;

static VIRTUAL_BYTES_HOOK: slean_base::sync::OnceLock<VirtualBytesHook> =
    slean_base::sync::OnceLock::new();

/// Sets the hook `IO.FS.Handle.mk` asks about a path the file system lacks, opened for reading (set
/// once at startup, as [`set_virtual_file_hook`]).
pub fn set_virtual_bytes_hook(hook: VirtualBytesHook) {
    let _ = VIRTUAL_BYTES_HOOK.set(hook);
}

/// A file slean serves, open at its start: a file of its bytes that no path names.
fn virtual_open(path: &[u8]) -> Option<std::io::Result<std::fs::File>> {
    use std::io::{Seek as _, Write as _};
    let bytes = VIRTUAL_BYTES_HOOK.get()?(path)?;
    Some(unnamed_file().and_then(|mut file| {
        file.write_all(&bytes)?;
        file.rewind()?;
        Ok(file)
    }))
}

/// Tells a recorder that what a run saw of a file slean serves was no file's: no file's stamp or
/// content says whether it is still so.
fn note_virtual() {
    drop(crate::observe::outside());
}

/// `System.FilePath.pathExists`'s answer for `path`: whether its `IO.FS.metadata` (following
/// symbolic links) succeeds, the size a served file's metadata reports left out (spec 017 FR45: it
/// decodes the module holding the part, in every process). The file system's answer, else whether
/// slean serves the path ([`VirtualFile`]); a path holding a NUL byte has no metadata.
pub fn path_exists(path: &[u8]) -> bool {
    match stat_on_disk(path) {
        Ok(()) => true,
        Err(e) => {
            e.kind() == std::io::ErrorKind::NotFound && {
                let v = virtual_file(path, false).is_some();
                if v {
                    note_virtual();
                }
                v
            }
        }
    }
}

/// [`path_exists`] of the file system alone, where a file slean serves is not: for a build asking
/// whether what it writes is written.
pub fn path_exists_on_disk(path: &[u8]) -> bool {
    stat_on_disk(path).is_ok()
}

/// Whether the file system gives metadata for `path`, following symbolic links (observed).
fn stat_on_disk(path: &[u8]) -> std::io::Result<()> {
    let seen = crate::observe::outside();
    if path.contains(&0) {
        seen.known();
        return Err(std::io::ErrorKind::InvalidInput.into());
    }
    // spec 035 FR21: a file under a build directory being installed waits for it.
    slean_base::fsgate::wait_bytes(path);
    let Some(at) = in_uvs_words(path) else {
        seen.known();
        return Err(std::io::ErrorKind::NotFound.into());
    };
    #[cfg(windows)]
    let md = found(&at, true).map(|found| match found {
        Found::File(md, _) | Found::Link(md, ..) => Some(md),
        Found::Null => None,
    });
    #[cfg(not(windows))]
    let md = std::fs::metadata(at).map(Some);
    seen.is(|| Event::Stat {
        path,
        follow: true,
        stamp: md.as_ref().ok().and_then(|md| md.as_ref().map(FileId::of)),
    });
    md.map(|_| ())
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
    let seen = crate::observe::outside();
    let name = filename.borrow();
    let path = match fs_path(name) {
        Ok(path) => path,
        Err(e) => {
            seen.known();
            return e;
        }
    };
    // `realpath` on Unix (std's `canonicalize`); any failure is the file's absence, as Lean's
    let real = std::fs::canonicalize(path.as_ref()).or_else(|e| {
        // spec 017 FR45: a file slean serves, the file system lacking it.
        (e.kind() == std::io::ErrorKind::NotFound)
            .then(|| virtual_realpath(path.as_os_str().as_encoded_bytes()))
            .flatten()
            .ok_or(e)
    });
    match real {
        Ok(real) => {
            // Windows: without the verbatim prefix `canonicalize` adds
            #[cfg(windows)]
            let real = std::path::PathBuf::from(slean_base::toolchain::as_lean_names(
                &real.to_string_lossy(),
            ));
            seen.is(|| Event::RealPath {
                path: name.str_bytes().unwrap_or_default(),
                real: Some(real.as_os_str().as_encoded_bytes()),
            });
            Owned::io_ok(Owned::string(real.as_os_str().as_encoded_bytes()))
        }
        // (what can be opened and has no path, such as `NUL`, keeps the name that it was asked by)
        #[cfg(windows)]
        Err(_) if opened_to_ask(&path, true).is_ok() => Owned::io_ok(filename),
        Err(_) => {
            seen.is(|| Event::RealPath {
                path: name.str_bytes().unwrap_or_default(),
                real: None,
            });
            Owned::io_file_not_found(name)
        }
    }
}

/// The `errno` of `opendir` for `path`, which can't be listed: `e`'s.
#[cfg(unix)]
fn why_not_listed(_path: &std::path::Path, e: &std::io::Error) -> Option<c_int> {
    Some(errno_of(e))
}

/// The `errno` of `opendir` for `path`, which can't be listed: it's MinGW's there, which only asks by this function whether that's a directory, or a link made
/// for one. One that can't be read, or leads nowhere, has nothing in it, and that's no error.
#[cfg(windows)]
fn why_not_listed(path: &std::path::Path, _e: &std::io::Error) -> Option<c_int> {
    use windows_sys::Win32::Storage::FileSystem::{
        FILE_ATTRIBUTE_DIRECTORY, GetFileAttributesW, INVALID_FILE_ATTRIBUTES,
    };
    let name = wide_name(path);
    // SAFETY: a name with a zero at its end.
    match unsafe { GetFileAttributesW(name.as_ptr()) } {
        _ if path.as_os_str().is_empty() => Some(libc::ENOTDIR),
        INVALID_FILE_ATTRIBUTES => Some(libc::ENOENT),
        is if is & FILE_ATTRIBUTE_DIRECTORY != 0 => None,
        _ => Some(libc::ENOTDIR),
    }
}

/// `readDir : @& FilePath → IO (Array DirEntry)` with `DirEntry = {root, filename}`. What slean serves in the directory
/// (spec 017 FR45, [`VirtualNamesHook`]) comes after what's there.
#[abi(frame)]
pub fn lean_io_read_dir(dirname: Borrowed<'_>) -> Owned {
    let path = match fs_path(dirname) {
        Ok(path) => path,
        Err(e) => return e,
    };
    let of = dirname.str_bytes().unwrap_or_default();
    let seen = crate::observe::open_read(of);
    if slean_base::observe::on() {
        // Lean code gets the entries in the directory's order, which an entry removed and made again
        // changes, and the names alone do not tell: the directory's stamp does.
        let stamp = std::fs::metadata(path.as_ref()).ok();
        let stamp = stamp.as_ref().map(FileId::of);
        slean_base::observe::emit(&Event::Stat {
            path: of,
            follow: true,
            stamp,
        });
    }
    let served = served_in(of);
    // `opendir`/`readdir` on Unix, without `.` and `..` (std's `read_dir`)
    let rd = match std::fs::read_dir(path.as_ref()) {
        Ok(rd) => Some(rd),
        Err(e) => match why_not_listed(&path, &e) {
            None => None,
            Some(libc::ENOENT) if served.is_some() => None,
            // a file slean serves is no directory
            Some(libc::ENOENT) if virtual_file(of, false).is_some() => {
                return Owned::io_os_error(libc::ENOTDIR, Some(&dirname));
            }
            Some(errno) => {
                if errno == libc::ENOENT {
                    seen.is(|| Event::List {
                        path: of,
                        names: None,
                    });
                }
                return Owned::io_os_error(errno, Some(&dirname));
            }
        },
    };
    // an entry that cannot be read is left out (std ends the listing after a failed `readdir`)
    let there = rd.into_iter().flatten().filter_map(Result::ok);
    let mut names: Vec<Vec<u8>> = there
        .map(|entry| as_lean(&entry.file_name()).into_owned())
        .collect();
    match served {
        None => seen.is(|| Event::List {
            path: of,
            names: Some(&names),
        }),
        // (`seen` says nothing: what's served is no file's)
        Some(served) => {
            let on_disk: std::collections::HashSet<Vec<u8>> = names.iter().cloned().collect();
            let served = served.into_iter().map(|(name, _)| name.into_bytes());
            names.extend(served.filter(|name| !on_disk.contains(name)));
        }
    }
    // `IO.FS.DirEntry`: the directory (a new reference to the name) and the entry's name
    let entry = |name: &Vec<u8>| Owned::ctor(0, vec![dirname.to_owned(), Owned::string(name)], &[]);
    Owned::io_ok(Owned::array(names.iter().map(entry).collect()))
}

#[cfg(windows)]
fn filetime_to_unix(ft_100ns: u64) -> (i64, i64) {
    const EPOCH_DIFF_100NS: i128 = 116_444_736_000_000_000;
    let delta = ft_100ns as i128 - EPOCH_DIFF_100NS;
    let sec = delta.div_euclid(10_000_000) as i64;
    let nsec = (delta.rem_euclid(10_000_000) * 100) as i64;
    (in_a_long(sec), nsec)
}

/// The seconds of a file's time as libuv has them: in C's `long`, which is of 32 bits on Windows.
#[cfg(windows)]
fn in_a_long(seconds: i64) -> i64 {
    // truncates: as there, where 1601 and 2040 are other years
    i64::from(seconds as i32)
}

/// libuv's `uv_fs_unlink` there: the file goes though it's read-only, and so does a link to a directory, but no directory. Another name of the same file, a
/// hard link, is as read-only as before.
#[cfg(windows)]
fn remove_as_unlink(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::windows::fs::{FileTypeExt as _, MetadataExt as _, OpenOptionsExt as _};
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Win32::Storage::FileSystem::*;
    let md = std::fs::symlink_metadata(path).map_err(|e| {
        // (what libuv asks of a file to remove is a wrong argument to that device)
        let is_null = opened_to_ask(path, false).is_ok_and(|file| is_null(&file));
        let wrong = windows_sys::Win32::Foundation::ERROR_INVALID_PARAMETER as i32;
        match is_null {
            true => std::io::Error::from_raw_os_error(wrong),
            false => e,
        }
    })?;
    if md.file_type().is_symlink_dir() {
        return std::fs::remove_dir(path);
    }
    if !md.is_file() || md.file_attributes() & FILE_ATTRIBUTE_READONLY == 0 {
        return std::fs::remove_file(path);
    }
    let how = FILE_DISPOSITION_INFO_EX {
        Flags: FILE_DISPOSITION_FLAG_DELETE
            | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS
            | FILE_DISPOSITION_FLAG_IGNORE_READONLY_ATTRIBUTE,
    };
    let mut open = std::fs::File::options();
    let file = open
        .access_mode(DELETE | FILE_WRITE_ATTRIBUTES)
        .open(path)?;
    // SAFETY: the file is open, and `how` is the structure that this question goes with, of the length that's said.
    let gone = unsafe {
        let (what, size) = ((&raw const how).cast(), size_of_val(&how) as u32);
        SetFileInformationByHandle(file.as_raw_handle(), FileDispositionInfoEx, what, size) != 0
    };
    if gone {
        return Ok(());
    }
    drop(file);
    // (a file system, or a Windows, that has no such way)
    let mut may = md.permissions();
    may.set_readonly(false);
    std::fs::set_permissions(path, may)?;
    std::fs::remove_file(path)
}

/// The file at `path` open for what it is alone, which every user may ask of it, and of a directory too: the one that a link there leads to, if it's to be
/// followed (`follow`).
#[cfg(windows)]
fn opened_to_ask(path: &std::path::Path, follow: bool) -> std::io::Result<std::fs::File> {
    use std::os::windows::fs::OpenOptionsExt as _;
    use windows_sys::Win32::Storage::FileSystem::{
        FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT,
    };
    let link = if follow {
        0
    } else {
        FILE_FLAG_OPEN_REPARSE_POINT
    };
    let mut how = std::fs::File::options();
    let how = how.access_mode(0);
    how.custom_flags(FILE_FLAG_BACKUP_SEMANTICS | link)
        .open(path)
}

/// What lies at a path of Windows'.
#[cfg(windows)]
enum Found {
    /// A file or a directory, and how many names it has.
    File(std::fs::Metadata, u64),
    /// A link, how many names it has, and of how many bytes the one is that it leads to.
    Link(std::fs::Metadata, u64, u64),
    /// `NUL`.
    Null,
}

/// What lies at `path`, of one opening: what `std::fs::metadata` says of it, or `symlink_metadata` unless a link is to be followed (`follow`).
#[cfg(windows)]
fn found(path: &std::path::Path, follow: bool) -> std::io::Result<Found> {
    use std::os::windows::ffi::{OsStrExt as _, OsStringExt as _};
    use std::os::windows::fs::MetadataExt as _;
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Win32::Storage::FileSystem::*;
    // (as libuv's `fs__stat_prepare_path`: a file may have a slash behind its name)
    let mut name: Vec<u16> = path.as_os_str().encode_wide().collect();
    let [slash, backslash, colon] = [b'/', b'\\', b':'].map(u16::from);
    if let [.., before, last] = name[..]
        && [slash, backslash].contains(&last)
        && before != colon
    {
        name.pop();
    }
    let path = std::path::PathBuf::from(std::ffi::OsString::from_wide(&name));
    let Ok(file) = opened_to_ask(&path, follow) else {
        // (one that nobody else may open: `std` asks its directory)
        let of = if follow {
            std::fs::metadata
        } else {
            std::fs::symlink_metadata
        };
        return of(&path).map(|md| Found::File(md, 1));
    };
    let mut of = BY_HANDLE_FILE_INFORMATION::default();
    // SAFETY: the file is open for the calls, the second of which writes the structure that it's given.
    let (is_device, is_said) = unsafe {
        let file = file.as_raw_handle();
        let is_device = GetFileType(file) == FILE_TYPE_CHAR;
        let is_said = GetFileInformationByHandle(file, &mut of) != 0;
        (is_device, is_said)
    };
    // (libuv knows of one device, and Windows can't say what it's asked of another: the console, a serial port)
    if is_device && is_null(&file) {
        return Ok(Found::Null);
    }
    if is_device && !is_said {
        let why = windows_sys::Win32::Foundation::ERROR_INVALID_FUNCTION;
        return Err(std::io::Error::from_raw_os_error(why as i32));
    }
    let names = match is_said {
        true => u64::from(of.nNumberOfLinks),
        false => 1,
    };
    let md = file.metadata()?;
    if follow || md.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0 {
        return Ok(Found::File(md, names));
    }
    match leads_to(&file) {
        Some(bytes) => Ok(Found::Link(md, names, bytes)),
        None => found(&path, true),
    }
}

/// Whether `file` is `NUL`, by the kind of the device (`fs__stat_handle`).
#[cfg(windows)]
fn is_null(file: &std::fs::File) -> bool {
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Wdk::Storage::FileSystem::{
        FileFsDeviceInformation, NtQueryVolumeInformationFile,
    };
    use windows_sys::Win32::System::IO::IO_STATUS_BLOCK;
    const FILE_DEVICE_NULL: u32 = 0x15;
    // (`FILE_FS_DEVICE_INFORMATION`: the kind, and its characteristics)
    let mut kind = [0u32; 2];
    let mut status = IO_STATUS_BLOCK::default();
    // SAFETY: the file is open for the call, which writes no more than the two numbers.
    let said = unsafe {
        let (to, len) = (kind.as_mut_ptr().cast(), size_of_val(&kind) as u32);
        let of = file.as_raw_handle();
        NtQueryVolumeInformationFile(of, &mut status, to, len, FileFsDeviceInformation)
    };
    said >= 0 && kind[0] == FILE_DEVICE_NULL
}

/// How many bytes the name has that the link `file` leads to, as libuv gives it (`fs__readlink_handle`); `None` for what's no link to libuv, though it's a
/// `reparse point` too: a volume that's mounted there, a file whose bytes the system has elsewhere.
#[cfg(windows)]
fn leads_to(file: &std::fs::File) -> Option<u64> {
    use std::os::windows::ffi::OsStrExt as _;
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Win32::System::IO::DeviceIoControl;
    use windows_sys::Win32::System::Ioctl::FSCTL_GET_REPARSE_POINT;
    const SYMLINK: u32 = 0xa000_000c;
    const MOUNT_POINT: u32 = 0xa000_0003;
    const APP_EXEC_LINK: u32 = 0x8000_001b;
    let mut data = vec![0u8; 16 << 10];
    let mut len = 0;
    // SAFETY: the file is open for the call, which writes no more than the buffer has.
    let is_read = unsafe {
        let nothing = core::ptr::null();
        let to = data.as_mut_ptr().cast();
        let no_other = core::ptr::null_mut();
        let of = file.as_raw_handle();
        DeviceIoControl(
            of,
            FSCTL_GET_REPARSE_POINT,
            nothing,
            0,
            to,
            // fits: 16 KiB
            data.len() as u32,
            &mut len,
            no_other,
        )
    };
    let data = data.get(..len as usize).filter(|_| is_read != 0)?;
    let half = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
    let tag = u32::from(half(0)?) | u32::from(half(2)?) << 16;
    // (its name among all the names behind the head, which has flags for a link that isn't a junction)
    let named = |names: usize| -> Option<Vec<u16>> {
        let (at, len) = (names + usize::from(half(8)?), usize::from(half(10)?));
        (at..at + len).step_by(2).map(half).collect()
    };
    let units = |text: &str| -> Vec<u16> { std::ffi::OsStr::new(text).encode_wide().collect() };
    let has_drive = |name: &[u16]| {
        let is_letter = |c: &u16| u8::try_from(*c).is_ok_and(|c| c.is_ascii_alphabetic());
        name.first().is_some_and(is_letter) && name.get(1) == Some(&u16::from(b':'))
    };
    let is_all_or_slash = |name: &[u16]| name.get(2).is_none_or(|c| *c == u16::from(b'\\'));
    let to = match tag {
        SYMLINK => {
            let name = named(20)?;
            match name.strip_prefix(&units(r"\??\")[..]) {
                Some(to) if has_drive(to) && is_all_or_slash(to) => to.to_vec(),
                // (`\??\UNC\server\share` is `\\server\share`)
                Some(to)
                    if String::from_utf16_lossy(to)
                        .to_lowercase()
                        .starts_with(r"unc\") =>
                {
                    name[6..].to_vec()
                }
                _ => name,
            }
        }
        MOUNT_POINT => {
            let name = named(16)?;
            let to = name.strip_prefix(&units(r"\??\")[..])?;
            (has_drive(to) && is_all_or_slash(to)).then(|| to.to_vec())?
        }
        // (texts with a zero behind each, the third of which is the program)
        APP_EXEC_LINK if u32::from(half(8)?) >= 3 => {
            let all: Option<Vec<u16>> = (12..data.len() - 1).step_by(2).map(half).collect();
            let program = all?.split(|c| *c == 0).nth(2)?.to_vec();
            (has_drive(&program) && program.get(2) == Some(&u16::from(b'\\'))).then_some(program)?
        }
        _ => return None,
    };
    let bytes = char::decode_utf16(to).map(|c| c.map_or(3, char::len_utf8));
    Some(bytes.sum::<usize>() as u64)
}

/// `IO.FS.Metadata` of `filename`: accessed, modified, byteSize, (nlink), type; following a symbolic
/// link (`stat`) or not (`lstat`), as std's `metadata` and `symlink_metadata`.
fn stat_common(filename: Borrowed<'_>, follow: bool, seen: crate::observe::Outside) -> Owned {
    let path = match uv_path(filename) {
        Ok(path) => path,
        Err(e) => {
            seen.known();
            return e;
        }
    };
    #[cfg(windows)]
    let (md, names, leads_to) = match found(path.as_ref(), follow) {
        Ok(Found::File(md, names)) => (Ok(md), names, None),
        Ok(Found::Link(md, names, bytes)) => (Ok(md), names, Some(bytes)),
        // (libuv says nothing of it but that it's one)
        Ok(Found::Null) => {
            seen.known();
            return file_metadata((0, 0), (0, 0), 0, 1, 3);
        }
        Err(e) => (Err(e), 1, None),
    };
    #[cfg(not(windows))]
    let md = match follow {
        true => std::fs::metadata(path.as_ref()),
        false => std::fs::symlink_metadata(path.as_ref()),
    };
    let name = filename.str_bytes().unwrap_or_default();
    let stat = |stamp| Event::Stat {
        path: name,
        follow,
        stamp,
    };
    let (accessed, modified, size, nlink, ty) = match md {
        Ok(md) => {
            seen.is(|| stat(Some(FileId::of(&md))));
            let ft = md.file_type();
            // (what's a link on Windows, `found` says; a directory is of no bytes to libuv there, however many its list takes)
            #[cfg(windows)]
            let (is_link, size) = match leads_to {
                Some(bytes) => (true, bytes),
                None => (false, if ft.is_dir() { 0 } else { md.len() }),
            };
            #[cfg(not(windows))]
            let (is_link, size) = (ft.is_symlink(), md.len());
            let ty: u8 = if is_link {
                2
            } else if ft.is_dir() {
                0
            } else if ft.is_file() {
                1
            } else {
                3
            };
            #[cfg(unix)]
            let (a, nlink) = {
                use std::os::unix::fs::MetadataExt;
                ((md.atime(), md.atime_nsec()), md.nlink())
            };
            #[cfg(windows)]
            let (a, nlink) = {
                use std::os::windows::fs::MetadataExt;
                (filetime_to_unix(md.last_access_time()), names)
            };
            let (s, ns) = FileId::of(&md).written_at();
            #[cfg(windows)]
            let s = in_a_long(s);
            let m = (s, i64::from(ns));
            crate::observe::accessed(name, follow, a);
            (a, m, size, nlink, ty)
        }
        Err(e) => {
            // spec 017 FR45: a file slean serves, the file system lacking it: a regular file, or a directory of such files (of
            // which no stamp of the file system's says anything).
            let absent = e.kind() == std::io::ErrorKind::NotFound;
            let v = absent.then(|| virtual_file(name, true)).flatten();
            match v {
                Some(v) => {
                    let t = (v.mtime_sec, i64::from(v.mtime_nsec));
                    let (nlink, ty) = if v.is_dir { (2, 0) } else { (1, 1) };
                    (t, t, v.size, nlink, ty)
                }
                None => {
                    if absent {
                        seen.is(|| stat(None));
                    }
                    return Owned::io_uv_error(-uv_errno_of(&e), Some(&filename));
                }
            }
        }
    };
    file_metadata(accessed, modified, size, nlink, ty)
}

/// The `IO.FS.Metadata` of a file that was last read and written at these times, with so many bytes and names, and of the kind `ty`, by its place in
/// `IO.FS.FileType`.
fn file_metadata(
    accessed: (i64, i64),
    modified: (i64, i64),
    size: u64,
    nlink: u64,
    ty: u8,
) -> Owned {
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
    stat_common(filename, true, crate::observe::outside())
}

#[abi(frame)]
pub fn lean_io_symlink_metadata(filename: Borrowed<'_>) -> Owned {
    stat_common(filename, false, crate::observe::outside())
}

#[abi(frame)]
pub fn lean_io_create_dir(p: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let path = match fs_path(p) {
        Ok(path) => path,
        Err(e) => return e,
    };
    // `mkdir` with mode 0777 on Unix (std's `create_dir`)
    crate::runs::effect_on(path.as_ref());
    let r = std::fs::create_dir(path.as_ref());
    match &r {
        // what stands there already: an observation of it
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => seen.is(|| Event::Mutate {
            what: "create-dir",
            path: p.str_bytes().unwrap_or_default(),
            changed: false,
        }),
        r => saw_change(seen, "create-dir", p, parent_of(&path), r),
    }
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&p)),
    }
}

#[abi(frame)]
pub fn lean_io_remove_dir(p: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let path = match fs_path(p) {
        Ok(path) => path,
        Err(e) => return e,
    };
    crate::runs::effect_on(path.as_ref());
    let r = std::fs::remove_dir(path.as_ref());
    saw_change(seen, "remove", p, Some(&*path), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&p)),
    }
}

#[abi(frame)]
pub fn lean_io_rename(from: Borrowed<'_>, to: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let (f, t) = match (fs_path(from), fs_path(to)) {
        (Ok(f), Ok(t)) => (f, t),
        (Err(e), _) | (_, Err(e)) => return e,
    };
    crate::runs::effect_on(f.as_ref());
    crate::runs::effect_on(t.as_ref());
    #[cfg(unix)]
    let r = slean_base::replace::place(&f, &t);
    // (a path that's longer than what Windows' own functions take, and Lean's runtime with them, is std's; a read-only file isn't replaced there either)
    #[cfg(windows)]
    let r = match [&f, &t].iter().all(|p| p.as_os_str().len() < 248) {
        true => {
            use windows_sys::Win32::Storage::FileSystem::MOVEFILE_REPLACE_EXISTING;
            move_file(&f, &t, MOVEFILE_REPLACE_EXISTING)
        }
        false
            if std::fs::metadata(&t)
                .is_ok_and(|md| md.is_file() && md.permissions().readonly()) =>
        {
            use windows_sys::Win32::Foundation::ERROR_ACCESS_DENIED;
            Err(std::io::Error::from_raw_os_error(
                ERROR_ACCESS_DENIED as i32,
            ))
        }
        false => slean_base::replace::place(&f, &t),
    };
    saw_change(crate::observe::outside(), "rename", from, Some(&*f), &r);
    saw_change(seen, "rename", to, Some(&*f), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => not_renamed(from, to, &e),
    }
}

/// `MoveFileExW`, which Lean's runtime renames with on Windows. (std's `rename` goes on where that's denied, and replaces a file that's read-only or open.)
#[cfg(windows)]
fn move_file(from: &std::path::Path, to: &std::path::Path, how: u32) -> std::io::Result<()> {
    use std::os::windows::ffi::OsStrExt as _;
    use windows_sys::Win32::Storage::FileSystem::MoveFileExW;
    let wide = |path: &std::path::Path| -> Vec<u16> {
        path.as_os_str().encode_wide().chain([0]).collect()
    };
    let (from, to) = (wide(from), wide(to));
    // SAFETY: two paths, each with a zero at its end.
    match unsafe { MoveFileExW(from.as_ptr(), to.as_ptr(), how) } {
        0 => Err(std::io::Error::last_os_error()),
        _ => Ok(()),
    }
}

/// The error of a rename of `from` to `to` that failed with `e`: about "`from` and/or `to`"; on Windows a user error, with the number that Windows gave.
fn not_renamed(from: Borrowed<'_>, to: Borrowed<'_>, e: &std::io::Error) -> Owned {
    let [from, to] = [from, to].map(|name| name.str_bytes().unwrap_or_default());
    let code = e.raw_os_error().unwrap_or(libc::EIO);
    match cfg!(windows) {
        true => {
            let [from, to] = [from, to].map(String::from_utf8_lossy);
            let code = code as u32;
            Owned::io_user_error(&format!("failed to rename '{from}' to '{to}': {code}"))
        }
        false => {
            let both = [from, b" and/or ", to].concat();
            Owned::io_os_error(code, Some(&Owned::string(&both)))
        }
    }
}

/// `IO.FS.renameIfNew (old new : @& FilePath) : IO Unit` (v4.37's io.cpp): a rename that fails when `new`
/// exists (`renameat2`'s `RENAME_NOREPLACE`; `renameatx_np`'s `RENAME_EXCL` on Darwin; `MoveFileExW(..., 0)`
/// on Windows).
#[abi(frame)]
pub fn lean_io_rename_if_new(from: Borrowed<'_>, to: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let (f, t) = match (fs_path(from), fs_path(to)) {
        (Ok(f), Ok(t)) => (f, t),
        (Err(e), _) | (_, Err(e)) => return e,
    };
    crate::runs::effect_on(f.as_ref());
    crate::runs::effect_on(t.as_ref());
    #[cfg(unix)]
    let ok = {
        let c = |p: &std::path::Path| {
            std::ffi::CString::new(p.as_os_str().as_encoded_bytes()).expect("no NUL (`fs_path`)")
        };
        let (f, t) = (c(&f), c(&t));
        // SAFETY: two C strings, read only.
        unsafe {
            #[cfg(target_vendor = "apple")]
            let ok = libc::renameatx_np(
                libc::AT_FDCWD,
                f.as_ptr(),
                libc::AT_FDCWD,
                t.as_ptr(),
                libc::RENAME_EXCL,
            ) == 0;
            // (a system call: glibc has `renameat2` since 2.28)
            #[cfg(not(target_vendor = "apple"))]
            let ok = libc::syscall(
                libc::SYS_renameat2,
                libc::AT_FDCWD,
                f.as_ptr(),
                libc::AT_FDCWD,
                t.as_ptr(),
                libc::RENAME_NOREPLACE,
            ) == 0;
            ok
        }
    };
    #[cfg(unix)]
    let r = match ok {
        true => Ok(()),
        false => Err(std::io::Error::last_os_error()),
    };
    #[cfg(windows)]
    let r = move_file(&f, &t, 0);
    saw_change(crate::observe::outside(), "rename", from, Some(&*f), &r);
    saw_change(seen, "rename", to, Some(&*f), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => not_renamed(from, to, &e),
    }
}

/// `hardLink (orig link : @& FilePath) : IO Unit`
#[abi(frame)]
pub fn lean_io_hard_link(orig: Borrowed<'_>, link: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let (o, l) = match (uv_path(orig), uv_path(link)) {
        (Ok(o), Ok(l)) => (o, l),
        (Err(e), _) | (_, Err(e)) => return e,
    };
    // (what's written by the new name is in the file that had one before)
    crate::runs::effect_on(o.as_ref());
    crate::runs::effect_on(l.as_ref());
    #[cfg(not(target_vendor = "apple"))]
    let r = std::fs::hard_link(o.as_ref(), l.as_ref());
    // `link`, which follows a symbolic link on Darwin; std's `linkat` does not
    #[cfg(target_vendor = "apple")]
    let r = {
        let c = |p: &std::path::Path| {
            std::ffi::CString::new(p.as_os_str().as_encoded_bytes()).expect("no NUL (`fs_path`)")
        };
        let (o, l) = (c(&o), c(&l));
        // SAFETY: two C strings, read only.
        match unsafe { libc::link(o.as_ptr(), l.as_ptr()) } {
            0 => Ok(()),
            _ => Err(std::io::Error::last_os_error()),
        }
    };
    saw_change(seen, "link", link, Some(&*o), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(-uv_errno_of(&e), Some(&orig)),
    }
}

/// The `tmp.XXXXXXXX` template in the temporary directory.
#[cfg(unix)]
fn temp_template() -> Result<Vec<u8>, c_int> {
    // fits: a small constant
    let mut path = crate::uv::sys::tmpdir_within(libc::PATH_MAX as usize)?;
    if path.is_empty() {
        return Err(-libc::ENOENT);
    }
    if path.last() != Some(&b'/') {
        path.push(b'/');
    }
    path.extend_from_slice(b"tmp.XXXXXXXX\0");
    Ok(path)
}

/// A path in the temporary directory for a new file or directory, as libuv makes it of the `tmp.XXXXXXXX` that Lean's runtime gives it: the last six letters
/// are drawn.
#[cfg(windows)]
fn win_temp_candidate() -> Result<std::path::PathBuf, c_int> {
    use core::hash::BuildHasher as _;
    const LETTERS: &[u8; 62] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
    // (keys that the system draws, others for each call)
    let mut drawn = std::hash::RandomState::new().hash_one(std::process::id());
    let mut name = String::from("tmp.XX");
    for _ in 0..6 {
        name.push(LETTERS[(drawn % 62) as usize].into());
        drawn /= 62;
    }
    let dir = crate::uv::sys::tmpdir()?;
    Ok(std::path::Path::new(&*os_str(&dir)).join(name))
}

#[cfg(target_os = "linux")]
use crate::os::unnamed_file;

/// A new empty file, open for reading and writing, that goes with its last handle: in the temporary
/// directory, its name removed at once, or by Windows when it closes the file.
#[cfg(all(unix, not(target_os = "linux")))]
fn unnamed_file() -> std::io::Result<std::fs::File> {
    use std::os::unix::ffi::OsStrExt as _;
    let mut path = temp_template().map_err(|e| std::io::Error::from_raw_os_error(-e))?;
    let file = crate::os::make_temp_file(&mut path).map_err(std::io::Error::from_raw_os_error)?;
    std::fs::remove_file(std::ffi::OsStr::from_bytes(&path[..path.len() - 1]))?;
    Ok(file)
}

/// As the other platforms'.
#[cfg(windows)]
fn unnamed_file() -> std::io::Result<std::fs::File> {
    use std::os::windows::fs::OpenOptionsExt as _;
    use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_DELETE_ON_CLOSE;
    let path = win_temp_candidate().map_err(|_| std::io::ErrorKind::NotFound)?;
    std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .custom_flags(FILE_FLAG_DELETE_ON_CLOSE)
        .open(path)
}

/// Whether `name` can name an environment variable (io.cpp's `is_env_var_name`, Lean v4.37): not
/// empty, without `=`.
pub fn is_env_var_name(name: &core::ffi::CStr) -> bool {
    let b = name.to_bytes();
    // Windows keeps hidden variables whose names start with `=`, such as `=C:`
    let rest = if cfg!(windows) {
        b.get(1..).unwrap_or_default()
    } else {
        b
    };
    !b.is_empty() && !rest.contains(&b'=')
}

/// `createTempFile : IO (Handle × FilePath)`
#[abi(frame)]
pub fn lean_io_create_tempfile() -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    crate::observe::outside();
    #[cfg(unix)]
    {
        let mut path = match temp_template() {
            Ok(p) => p,
            Err(e) => return Owned::io_uv_error(e, None),
        };
        let file = match crate::os::make_temp_file(&mut path) {
            Ok(f) => f,
            Err(e) => return Owned::io_uv_error(-e, None),
        };
        match handle_of(file, c"r+", 0) {
            Ok(h) => {
                crate::runs::made_temporary((*os_str(&path[..path.len() - 1])).as_ref());
                let name = Owned::string(&path[..path.len() - 1]);
                Owned::io_ok(Owned::ctor(0, vec![h, name], &[]))
            }
            Err(e) => {
                // io.cpp: the file whose descriptor `fdopen` could not wrap is removed
                use std::os::unix::ffi::OsStrExt as _;
                let name = std::ffi::OsStr::from_bytes(&path[..path.len() - 1]);
                let _ = std::fs::remove_file(name);
                Owned::io_os_error(e, None)
            }
        }
    }
    #[cfg(windows)]
    {
        for _ in 0..128 {
            let path = match win_temp_candidate() {
                Ok(path) => path,
                Err(e) => return Owned::io_uv_error(e, None),
            };
            match std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(f) => {
                    crate::runs::made_temporary(&path);
                    return match handle_of(f, c"r+b", O_BINARY) {
                        Ok(h) => {
                            let name = Owned::string(path.to_string_lossy().as_bytes());
                            Owned::io_ok(Owned::ctor(0, vec![h, name], &[]))
                        }
                        Err(e) => {
                            let _ = std::fs::remove_file(&path);
                            Owned::io_os_error(e, None)
                        }
                    };
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Owned::io_uv_error(-uv_errno_of(&e), None),
            }
        }
        Owned::io_uv_error(-libc::EEXIST, None)
    }
}

/// `createTempDir : IO FilePath`
#[abi(frame)]
pub fn lean_io_create_tempdir() -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    crate::observe::outside();
    #[cfg(unix)]
    {
        let mut path = match temp_template() {
            Ok(p) => p,
            Err(e) => return Owned::io_uv_error(e, None),
        };
        match crate::os::make_temp_dir(&mut path) {
            Ok(()) => {
                crate::runs::made_temporary((*os_str(&path[..path.len() - 1])).as_ref());
                Owned::io_ok(Owned::string(&path[..path.len() - 1]))
            }
            Err(e) => Owned::io_uv_error(-e, None),
        }
    }
    #[cfg(windows)]
    {
        for _ in 0..128 {
            let path = match win_temp_candidate() {
                Ok(path) => path,
                Err(e) => return Owned::io_uv_error(e, None),
            };
            match std::fs::create_dir(&path) {
                Ok(()) => {
                    crate::runs::made_temporary(&path);
                    return Owned::io_ok(Owned::string(path.to_string_lossy().as_bytes()));
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Owned::io_uv_error(-uv_errno_of(&e), None),
            }
        }
        Owned::io_uv_error(-libc::EEXIST, None)
    }
}

#[abi(frame)]
pub fn lean_io_remove_file(filename: Borrowed<'_>) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let p = match uv_path(filename) {
        Ok(p) => p,
        Err(e) => return e,
    };
    crate::runs::effect_on(p.as_ref());
    #[cfg(windows)]
    let r = remove_as_unlink(p.as_ref());
    #[cfg(not(windows))]
    let r = std::fs::remove_file(p.as_ref());
    saw_change(seen, "remove", filename, Some(&*p), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(-uv_errno_of(&e), Some(&filename)),
    }
}

/// `IO.setAccessRights (filename : @& String) (mode : UInt32) : IO Unit`
#[abi(frame)]
pub fn lean_chmod(filename: Borrowed<'_>, mode: u32) -> Owned {
    if let Some(e) = refused() {
        return e;
    }
    let seen = crate::observe::outside();
    let p = match fs_path(filename) {
        Ok(p) => p,
        Err(e) => return e,
    };
    crate::runs::effect_on(p.as_ref());
    // `chmod` (std's `set_permissions`); on Windows only the owner's write bit, as the C
    // library's `_chmod` (a file without it is read-only; of a link, the link)
    #[cfg(unix)]
    let r = {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(p.as_ref(), std::fs::Permissions::from_mode(mode))
    };
    #[cfg(windows)]
    let r = std::fs::symlink_metadata(p.as_ref()).and_then(|m| {
        let mut perms = m.permissions();
        perms.set_readonly(mode & 0o200 == 0);
        std::fs::set_permissions(p.as_ref(), perms)
    });
    saw_change(seen, "chmod", filename, Some(&*p), &r);
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(errno_of(&e), Some(&filename)),
    }
}

// ---------------------------------------------------------------------------------------------
// Process information (`src/runtime/process.cpp`)

#[abi(frame)]
pub fn lean_io_process_get_current_dir() -> Owned {
    let seen = crate::observe::outside();
    // `getcwd` on Unix (std's `current_dir`); spec 044 FR8: the bound session's own directory, once
    // it set one
    match crate::session::getcwd() {
        Ok(p) => {
            let dir = p.as_os_str();
            seen.is(|| Event::CurrentDir {
                dir: Some(dir.as_encoded_bytes()),
            });
            Owned::io_ok(Owned::string(&as_lean(dir)))
        }
        Err(e) => Owned::io_system_error(e.raw_os_error().unwrap_or(libc::EIO), None),
    }
}

#[abi(frame)]
pub fn lean_io_process_set_current_dir(path: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    // an embedded NUL ends the path, as `chdir` of the string's C string in Lean's runtime
    let bytes = path.str_bytes().expect("a String");
    let bytes = bytes.split(|&b| b == 0).next().unwrap_or_default();
    // spec 044 FR8: a session moves its own directory, never the process's (every session's)
    if let Some(r) = crate::session::change_dir(bytes) {
        return match r {
            Ok(()) => Owned::io_unit(),
            Err(code) => Owned::io_system_error(code, Some(&path)),
        };
    }
    match std::env::set_current_dir(&*os_str(bytes)) {
        Ok(()) => Owned::io_unit(),
        Err(e) => {
            let code = e.raw_os_error().unwrap_or(libc::EIO);
            Owned::io_system_error(code, Some(&path))
        }
    }
}

#[abi(frame)]
pub fn lean_io_process_get_pid() -> u32 {
    crate::observe::outside();
    crate::own_pid::id()
}

#[abi]
pub extern "C-unwind" fn lean_io_get_tid() -> u64 {
    crate::observe::outside();
    thread_id()
}

/// This thread's id, for slean's own code: Lean's elaborator keeps it beside each asynchronous
/// step's trace, which shows it in a profile only, so that no command depends on it (spec 043
/// FR3), as one whose own code asks for it does ([`lean_io_get_tid`]).
pub fn thread_id() -> u64 {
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

/// `Std.Time.Database.Windows.getNextTransition : @&String → Int64 → Bool → IO (Option (Int64 × TimeZone))`
#[abi(frame)]
pub fn lean_windows_get_next_transition(tz: Borrowed<'_>, tm: u64, default_time: u8) -> Owned {
    crate::observe::outside();
    #[cfg(windows)]
    let next = windows_zones::next_transition(
        tz.str_bytes().expect("a String"),
        tm as i64,
        default_time != 0,
    );
    #[cfg(not(windows))]
    let next: Result<Owned, &str> = {
        let _ = (tz, tm, default_time);
        Err("failed to get timezone, its windows only.")
    };
    next.map_or_else(Owned::io_invalid_argument, Owned::io_ok)
}

/// `Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt : Int64 → IO String`
#[abi(frame)]
pub fn lean_get_windows_local_timezone_id_at(tm: u64) -> Owned {
    crate::observe::outside();
    #[cfg(windows)]
    let id = windows_zones::local_id_at(tm as i64);
    #[cfg(not(windows))]
    let id: Result<Owned, &str> = {
        let _ = tm;
        Err("timezone retrieval is Windows-only")
    };
    id.map_or_else(Owned::io_invalid_argument, Owned::io_ok)
}

/// spec 035 FR11: Windows' time zones, by the ICU that Windows brings, as in Lean's `src/runtime/io.cpp` line by line, its errors'
/// words and the lengths of its buffers included: a zone whose name is longer than 32 letters is an error there too.
#[cfg(windows)]
mod windows_zones {
    use super::Owned;
    use core::ffi::{c_char, c_void};
    use windows_sys::Win32::Globalization::{
        UCAL_DST, UCAL_DST_OFFSET, UCAL_GREGORIAN, UCAL_SHORT_DST, UCAL_SHORT_STANDARD,
        UCAL_STANDARD, UCAL_TZ_TRANSITION_NEXT, UCAL_ZONE_OFFSET, UErrorCode,
    };

    // From `icu.dll`, as Lean's. `windows-sys` takes them from the two libraries before it, which a program may only use
    // once it has called `CoInitializeEx` (Microsoft's page on ICU).
    #[link(name = "icu", kind = "raw-dylib")]
    unsafe extern "C" {
        fn ucal_open(
            zone: *const u16,
            len: i32,
            locale: *const c_char,
            kind: i32,
            status: *mut UErrorCode,
        ) -> *mut c_void;
        fn ucal_close(cal: *mut c_void);
        fn ucal_setMillis(cal: *mut c_void, millis: f64, status: *mut UErrorCode);
        fn ucal_get(cal: *const c_void, field: i32, status: *mut UErrorCode) -> i32;
        fn ucal_getTimeZoneTransitionDate(
            cal: *const c_void,
            which: i32,
            millis: *mut f64,
            status: *mut UErrorCode,
        ) -> i8;
        fn ucal_getTimeZoneDisplayName(
            cal: *const c_void,
            kind: i32,
            locale: *const c_char,
            to: *mut u16,
            room: i32,
            status: *mut UErrorCode,
        ) -> i32;
        fn ucal_getTimeZoneID(
            cal: *const c_void,
            to: *mut u16,
            room: i32,
            status: *mut UErrorCode,
        ) -> i32;
        fn u_strFromUTF8(
            to: *mut u16,
            room: i32,
            written: *mut i32,
            from: *const c_char,
            len: i32,
            status: *mut UErrorCode,
        ) -> *mut u16;
        fn u_strToUTF8(
            to: *mut c_char,
            room: i32,
            written: *mut i32,
            from: *const u16,
            len: i32,
            status: *mut UErrorCode,
        ) -> *mut c_char;
    }

    /// A calendar, closed with the last use of it.
    struct Calendar(*mut c_void);

    impl Drop for Calendar {
        fn drop(&mut self) {
            // SAFETY: a calendar that `ucal_open` gave and nothing else has, or null, for which this does nothing.
            unsafe { ucal_close(self.0) };
        }
    }

    /// A number below 0 is a warning.
    fn right(status: UErrorCode, or: &'static str) -> Result<(), &'static str> {
        if status > 0 { Err(or) } else { Ok(()) }
    }

    impl Calendar {
        /// Of the zone `id`, which a 0 ends, or where there's none of the one that this machine is in.
        fn open(id: Option<&[u16]>) -> Result<Calendar, &'static str> {
            let id = id.map_or(core::ptr::null(), |id| {
                assert!(id.contains(&0));
                id.as_ptr()
            });
            let mut status = 0;
            // SAFETY: letters that end with a 0 (checked above), or null for the machine's own zone; null for the default locale.
            let cal = Calendar(unsafe {
                ucal_open(id, -1, core::ptr::null(), UCAL_GREGORIAN, &mut status)
            });
            right(status, "failed to open calendar")?;
            Ok(cal)
        }

        fn set(&mut self, seconds: i64) -> Result<(), &'static str> {
            let mut status = 0;
            // SAFETY: an open calendar.
            unsafe { ucal_setMillis(self.0, seconds.wrapping_mul(1000) as f64, &mut status) };
            right(status, "failed to set calendar time")
        }

        fn get(&self, field: i32, or: &'static str) -> Result<i32, &'static str> {
            let mut status = 0;
            // SAFETY: an open calendar.
            let value = unsafe { ucal_get(self.0, field, &mut status) };
            right(status, or)?;
            Ok(value)
        }

        /// The name of `kind` that the calendar's zone has in English, in UTF-8.
        fn name(&self, kind: i32, or: [&'static str; 2]) -> Result<Vec<u8>, &'static str> {
            let mut status = 0;
            let mut name = [0; 32];
            // SAFETY: an open calendar; room for as many letters as it's told.
            let len = unsafe {
                let cal = self.0;
                let en = c"en_US".as_ptr();
                ucal_getTimeZoneDisplayName(cal, kind, en, name.as_mut_ptr(), 32, &mut status)
            };
            right(status, or[0])?;
            utf8(&name, len, or[1])
        }
    }

    /// The first `len` of `letters` in UTF-8.
    fn utf8(letters: &[u16], len: i32, or: &'static str) -> Result<Vec<u8>, &'static str> {
        assert!(usize::try_from(len).is_ok_and(|n| n <= letters.len()));
        let (mut status, mut out, mut n) = (0, [0u8; 256], 0);
        // SAFETY: `len` letters are there (checked above), and room for as many bytes as it's told.
        unsafe {
            let to = out.as_mut_ptr().cast();
            u_strToUTF8(to, 256, &mut n, letters.as_ptr(), len, &mut status);
        }
        right(status, or)?;
        // fits: no more than the 256 that there is room for, else it's an error
        Ok(out[..n as usize].to_vec())
    }

    /// The first change of the zone `id` after `tm`, in seconds since 1970, and what holds at `tm`: `(time, zone)`, or none if
    /// nothing changes any more. By `default_time` what holds now, with a 0.
    pub(super) fn next_transition(
        id: &[u8],
        tm: i64,
        default_time: bool,
    ) -> Result<Owned, &'static str> {
        let mut status = 0;
        // (one letter more than it's told of, which stays 0)
        let mut zone = [0u16; 257];
        // SAFETY: the string's bytes, and room for as many letters as it's told.
        unsafe {
            // fits: a string's length here; a longer one than 2 GiB is an error either way
            let len = i32::try_from(id.len()).unwrap_or(i32::MAX);
            let to = zone.as_mut_ptr();
            u_strFromUTF8(
                to,
                256,
                core::ptr::null_mut(),
                id.as_ptr().cast(),
                len,
                &mut status,
            );
        }
        right(status, "failed to read identifier")?;
        let mut cal = Calendar::open(Some(&zone))?;
        let mut time = 0;
        if !default_time {
            cal.set(tm)?;
            let (mut status, mut next) = (0, 0f64);
            // SAFETY: an open calendar.
            let there_is = unsafe {
                let cal = cal.0;
                ucal_getTimeZoneTransitionDate(cal, UCAL_TZ_TRANSITION_NEXT, &mut next, &mut status)
            };
            if there_is == 0 {
                return Ok(Owned::none());
            }
            right(status, "failed to get next transition")?;
            // Round up to whole seconds: Windows models midnight transitions as 23:59:59.999 on the preceding day, and
            // truncation would move such transitions a full second early.
            time = (next / 1000.0).ceil() as i64;
        }
        let dst = cal.get(UCAL_DST_OFFSET, "failed to get dst_offset")?;
        let is_dst = dst != 0;
        let (long, short) = match is_dst {
            true => (UCAL_DST, UCAL_SHORT_DST),
            false => (UCAL_STANDARD, UCAL_SHORT_STANDARD),
        };
        let name = cal.name(
            long,
            [
                "failed to timezone identifier",
                "failed to convert DST name to UTF-8",
            ],
        )?;
        let abbreviation = cal.name(
            short,
            [
                "failed to read abbreaviation",
                "failed to get abbreviation to cstr",
            ],
        )?;
        let offset = cal.get(UCAL_ZONE_OFFSET, "failed to get zone_offset")? + dst;
        let zone = vec![
            Owned::int(i64::from(offset / 1000)),
            Owned::string(&name),
            Owned::string(&abbreviation),
        ];
        let zone = Owned::ctor(0, zone, &[u8::from(is_dst)]);
        let pair = Owned::ctor(0, vec![Owned::uint64(time as u64), zone], &[]);
        Ok(Owned::some(pair))
    }

    /// The name of the zone that this machine is in.
    pub(super) fn local_id_at(tm: i64) -> Result<Owned, &'static str> {
        let mut cal = Calendar::open(None)?;
        cal.set(tm)?;
        let (mut status, mut id) = (0, [0u16; 256]);
        // SAFETY: an open calendar; room for as many letters as it's told.
        let len = unsafe {
            let cal = cal.0;
            ucal_getTimeZoneID(cal, id.as_mut_ptr(), 256, &mut status)
        };
        right(status, "failed to get timezone ID")?;
        let id = utf8(&id, len, "failed to convert timezone ID to UTF-8")?;
        Ok(Owned::string(&id))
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
#[abi(frame)]
pub fn lean_io_allocprof(msg: Borrowed<'_>, f: Owned) -> Owned {
    crate::observe::outside();
    let res = f.apply_unit();
    let mut out = c_text(msg).to_vec();
    out.extend_from_slice(
        b"\nAllocation profiling data is not available, compile lean using `-D RUNTIME_STATS=ON`\n",
    );
    eprintln(Owned::string(&out));
    res
}

/// `ByteSlice` equality: `{ byteArray, start, stop }` views compared bytewise.
#[abi(frame)]
pub fn lean_byteslice_beq(a: Borrowed<'_>, b: Borrowed<'_>) -> u8 {
    (byte_slice(a) == byte_slice(b)) as u8
}

/// A `ByteSlice`'s bytes (its array's from `start` to `stop`).
fn byte_slice(s: Borrowed<'_>) -> &[u8] {
    let bytes = s.field(0).byte_array_bytes().expect("a ByteArray");
    &bytes[s.field(1).unbox()..s.field(2).unbox()]
}

/// `Runtime.deepCopy`'s copy of `o` (`lean_runtime_deep_copy`, Lean v4.37's io.cpp): a fresh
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
        // Where a value isn't there yet: what comes later, on another thread or by another command, says otherwise, and nobody tells of it.
        let not_yet = |root: *mut lean_object, msg: &str| -> lean_obj_res {
            crate::observe::reads(crate::observe::Reads::Unseen);
            fail(root, msg)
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
                crate::observe::goes_through(src);
                let num_objs = crate::object::own_fields(src) as usize;
                let head = |fields: usize| core::mem::size_of::<lean_ctor_object>() + fields * 8;
                let from = head(lean_ctor_num_objs(src) as usize);
                let scalars = crate::object::lean_object_byte_size(src) - from;
                // fits: a constructor's size, a small object's
                let n = lean_alloc_ctor_memory((head(num_objs) + scalars) as u32);
                lean_set_st_header(n, crate::object::own_tag(src) as u32, num_objs as u32);
                core::ptr::copy_nonoverlapping(
                    (src as *const u8).add(from),
                    (n as *mut u8).add(head(num_objs)),
                    scalars,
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
                        crate::object::with_entries(src);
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
                        string_marks_go_along(src, n);
                        n
                    }
                    LeanMPZ => crate::nat::alloc_mpz(crate::nat::mpz_is_neg(src), mpz_limbs(src)),
                    LeanClosure => {
                        let num_fixed = lean_closure_num_fixed(src) as usize;
                        // the code is shared; only the captured values are copied
                        let n = lean_alloc_closure(
                            lean_closure_fun(src),
                            lean_closure_arity(src),
                            // fits: read from a `u16`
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
                            return not_yet(root, "only evaluated Thunks can be copied");
                        }
                        let n = lean_thunk_pure(lean_box(0));
                        todo.push((v, (*lean_to_thunk(n)).m_value.as_ptr()));
                        n
                    }
                    LeanTask => {
                        let n = copy_finished_task(lean_to_task(src), &mut todo);
                        if n.is_null() {
                            return not_yet(root, "only finished Tasks can be copied");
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
                                    return not_yet(root, "only resolved Promises can be copied");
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

/// `Runtime.deepCopy` (v4.37): [`deep_copy`].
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

#[cfg(all(test, unix))]
mod tmpdir_tests {
    /// spec 044 FR8: the temporary directory a session's run makes its files in
    /// (`IO.FS.createTempFile`, `createTempDir`) is its environment's: `TMPDIR` set by the session
    /// wins, and one it unset falls through to the next variable, without the process's.
    #[test]
    fn a_session_s_temporary_directory_is_its_environment_s() {
        let s = crate::session::Session::new();
        s.set_env([("TMPDIR".to_string(), "/session/tmp/".to_string())]);
        assert_eq!(
            s.run(crate::uv::sys::tmpdir),
            Ok(Ok(b"/session/tmp".to_vec()))
        );
        let t = crate::session::Session::new();
        t.unset_env("TMPDIR");
        t.set_env([("TMP".to_string(), "/session/tmp2".to_string())]);
        assert_eq!(
            t.run(crate::uv::sys::tmpdir),
            Ok(Ok(b"/session/tmp2".to_vec()))
        );
    }

    /// spec 010 FR1: `IO.FS.createTempFile` and `createTempDir` ask libuv for the directory with a buffer of `PATH_MAX`
    /// bytes (4096 on Linux, 1024 on macOS), and give its error `UV_ENOBUFS` for a longer name (the system's own `ENAMETOOLONG` before).
    #[test]
    fn a_temporary_directory_with_too_long_a_name_is_libuv_s_error() {
        let asked = |len: usize| {
            let s = crate::session::Session::new();
            s.set_env([("TMPDIR".to_string(), format!("/{}", "a".repeat(len - 1)))]);
            s.run(|| super::temp_template().map(|t| t.len())).unwrap()
        };
        let room = libc::PATH_MAX as usize;
        assert_eq!(asked(room - 1), Ok(room + "/tmp.XXXXXXXX".len()));
        assert_eq!(asked(room), Err(-libc::ENOBUFS));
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
        assert_eq!(m(i32::MIN), "Unknown system error -214748364");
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

/// A Lean string's bytes as a path or a variable's name: on Unix as they are, text or not (spec 010 FR84); on Windows, whose
/// own are UTF-16, with what is no text replaced.
#[cfg(unix)]
pub(crate) fn os_str(bytes: &[u8]) -> std::borrow::Cow<'_, std::ffi::OsStr> {
    std::borrow::Cow::Borrowed(std::os::unix::ffi::OsStrExt::from_bytes(bytes))
}
/// A Lean string's bytes as a path or a variable's name: on Unix as they are, text or not (spec 010 FR84); on Windows, whose
/// own are UTF-16, with what is no text replaced, by Windows itself as for the names that Lean's runtime gives its functions.
#[cfg(windows)]
pub(crate) fn os_str(bytes: &[u8]) -> std::borrow::Cow<'_, std::ffi::OsStr> {
    use std::os::windows::ffi::OsStringExt as _;
    use windows_sys::Win32::Globalization::{CP_UTF8, MultiByteToWideChar};
    if let Ok(text) = std::str::from_utf8(bytes) {
        return std::borrow::Cow::Borrowed(text.as_ref());
    }
    // fits: a name (and each byte makes one unit at most)
    let mut wide = vec![0u16; bytes.len()];
    let [from, to] = [bytes.len(), wide.len()].map(|n| n as i32);
    // SAFETY: both are as long as is said.
    let units =
        unsafe { MultiByteToWideChar(CP_UTF8, 0, bytes.as_ptr(), from, wide.as_mut_ptr(), to) };
    wide.truncate(units as usize);
    std::borrow::Cow::Owned(std::ffi::OsString::from_wide(&wide))
}

/// The C library's words for its own number `errno` (`strerror`). Windows has other numbers for the same errors, and other words.
pub fn c_words(errno: c_int) -> String {
    #[cfg(unix)]
    return slean_base::os_error::text(&std::io::Error::from_raw_os_error(errno));
    // SAFETY: the C library has a text for every number, which stays as it is until this thread asks again.
    #[cfg(windows)]
    unsafe {
        let words = libc::strerror(errno);
        core::ffi::CStr::from_ptr(words).to_string_lossy().into()
    }
}

/// What the system calls something, as a Lean string's bytes: on Unix as it is, text or not; on Windows text always, where half of a character, which a name can
/// have there, is replaced as Windows does it for Lean's runtime.
pub(crate) fn as_lean(name: &std::ffi::OsStr) -> std::borrow::Cow<'_, [u8]> {
    match (cfg!(windows), name.to_string_lossy()) {
        (true, std::borrow::Cow::Owned(text)) => text.into_bytes().into(),
        _ => name.as_encoded_bytes().into(),
    }
}

/// The path a borrowed `FilePath` string names, or the `IO` error of one holding a NUL byte.
fn fs_path(p: Borrowed<'_>) -> Result<std::borrow::Cow<'_, std::path::Path>, Owned> {
    let bytes = p.str_bytes().expect("a String");
    if bytes.contains(&0) {
        return Err(Owned::io_embedded_nul(p));
    }
    // spec 035 FR21: a file under a build directory being installed waits for it.
    slean_base::fsgate::wait_bytes(bytes);
    Ok(in_session_dir(bytes))
}

/// [`fs_path`] for the calls that Lean's runtime leaves to libuv (`stat`, `unlink`, `link`): a name that it can't read is no file's.
fn uv_path(p: Borrowed<'_>) -> Result<std::borrow::Cow<'_, std::path::Path>, Owned> {
    fs_path(p)?;
    let path = in_uvs_words(p.str_bytes().expect("a String"));
    path.ok_or_else(|| Owned::io_uv_error(-libc::ENOENT, Some(&p)))
}

/// [`in_session_dir`] as libuv reads the name. On Windows that's otherwise than Windows' own functions do, which put a mark for each byte that is no text
/// ([`slean_base::utf8::wtf8`]): `None` for a name that it can't read.
fn in_uvs_words(name: &[u8]) -> Option<std::borrow::Cow<'_, std::path::Path>> {
    #[cfg(windows)]
    if std::str::from_utf8(name).is_err() {
        use std::os::windows::ffi::OsStringExt as _;
        let path = std::path::PathBuf::from(std::ffi::OsString::from_wide(
            &slean_base::utf8::wtf8(name)?,
        ));
        let own = crate::session::resolve(&path);
        return Some(own.unwrap_or(path).into());
    }
    Some(in_session_dir(name))
}

/// The path that `bytes` name. spec 044 FR8: a relative one is in the bound session's own current directory, once the session
/// set one (the process's directory is every session's).
fn in_session_dir(bytes: &[u8]) -> std::borrow::Cow<'_, std::path::Path> {
    use std::borrow::Cow;
    let p = os_str(bytes);
    if let Some(r) = crate::session::resolve(std::path::Path::new(&*p)) {
        return Cow::Owned(r);
    }
    match p {
        Cow::Borrowed(p) => Cow::Borrowed(std::path::Path::new(p)),
        Cow::Owned(p) => Cow::Owned(p.into()),
    }
}

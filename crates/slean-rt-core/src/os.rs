//! What differs between the systems the runtime runs on, Linux and Darwin (macOS): the calling
//! thread's `errno` cell, descriptors made close-on-exec and non-blocking where Darwin has no
//! `SOCK_CLOEXEC`/`O_CLOEXEC` flag on creation, and zero-initialized C structs.

use core::ffi::c_int;

/// The calling thread's `errno` cell (`__errno_location` on Linux, `__error` on Darwin).
#[cfg(target_os = "linux")]
pub(crate) use libc::__errno_location as errno_location;
#[cfg(target_os = "macos")]
pub(crate) use libc::__error as errno_location;

/// `mkostemp(template, flags)`: in Darwin's libc (since macOS 10.12) but not in the `libc`
/// crate's Darwin bindings.
#[cfg(target_os = "linux")]
pub(crate) use libc::mkostemp;
#[cfg(target_os = "macos")]
unsafe extern "C" {
    pub(crate) fn mkostemp(template: *mut core::ffi::c_char, flags: c_int) -> c_int;
}

/// C structs whose all-zero bit pattern is a valid value: integers, arrays of them and raw
/// pointers, which the C call then fills in.
///
/// # Safety
///
/// Implement it only for such types.
pub(crate) unsafe trait Zeroable: Sized {}

// SAFETY: integers, `c_char` arrays and raw pointers only.
unsafe impl Zeroable for libc::passwd {}
// SAFETY: integers and raw pointers only.
unsafe impl Zeroable for libc::group {}
// SAFETY: `c_char` arrays only.
unsafe impl Zeroable for libc::utsname {}
// SAFETY: integers and `timeval`s only.
unsafe impl Zeroable for libc::rusage {}
// SAFETY: integers and byte arrays only.
unsafe impl Zeroable for libc::sockaddr_storage {}
// SAFETY: integers and an integer array only.
#[cfg(target_os = "linux")]
unsafe impl Zeroable for libc::sysinfo {}

/// A zero-initialized C struct (`memset(&s, 0, sizeof s)`).
pub(crate) fn zeroed<T: Zeroable>() -> T {
    // SAFETY: an all-zero `T` is a valid value (`Zeroable`).
    unsafe { core::mem::zeroed() }
}

/// `pipe2(fds, O_CLOEXEC | O_NONBLOCK?)`: on Darwin, which has no `pipe2`, a `pipe` whose ends
/// then get the flags. Returns 0 or `-errno`.
pub(crate) fn pipe_cloexec(fds: &mut [c_int; 2], nonblock: bool) -> c_int {
    // SAFETY: `fds` holds the two descriptors `pipe` writes; on failure both are closed.
    unsafe {
        #[cfg(target_os = "linux")]
        {
            let flags = libc::O_CLOEXEC | if nonblock { libc::O_NONBLOCK } else { 0 };
            if libc::pipe2(fds.as_mut_ptr(), flags) != 0 {
                return -crate::io::errno();
            }
        }
        #[cfg(target_os = "macos")]
        {
            if libc::pipe(fds.as_mut_ptr()) != 0 {
                return -crate::io::errno();
            }
            for i in 0..2 {
                let e = set_cloexec_nonblock(fds[i], nonblock);
                if e != 0 {
                    libc::close(fds[0]);
                    libc::close(fds[1]);
                    return e;
                }
            }
        }
    }
    0
}

/// Makes `fd` close-on-exec, and non-blocking when `nonblock`, as Linux's `SOCK_CLOEXEC |
/// SOCK_NONBLOCK` and `O_CLOEXEC | O_NONBLOCK` do at creation (libuv's `uv__cloexec` and
/// `uv__nonblock` on Darwin). Returns 0 or `-errno`.
#[cfg(target_os = "macos")]
pub(crate) fn set_cloexec_nonblock(fd: c_int, nonblock: bool) -> c_int {
    // SAFETY: `fcntl` on a descriptor the caller owns.
    let ok = unsafe {
        libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) != -1
            && (!nonblock || {
                let fl = libc::fcntl(fd, libc::F_GETFL);
                fl != -1 && libc::fcntl(fd, libc::F_SETFL, fl | libc::O_NONBLOCK) != -1
            })
    };
    if ok { 0 } else { -crate::io::errno() }
}

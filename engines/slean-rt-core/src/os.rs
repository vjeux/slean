//! What differs between the systems the runtime runs on (Linux, Darwin/macOS, Windows): the calling
//! thread's `errno` cell, descriptors made close-on-exec and non-blocking, and zero-initialized C
//! structs.

use core::ffi::{c_int, c_void};

/// The calling thread's `errno` cell (`__errno_location` on Linux, `__error` on Darwin, `_errno`
/// on Windows UCRT).
#[cfg(target_os = "linux")]
pub(crate) use libc::__errno_location as errno_location;
#[cfg(target_os = "macos")]
pub(crate) use libc::__error as errno_location;
#[cfg(target_os = "windows")]
unsafe extern "C" {
    #[link_name = "_errno"]
    pub(crate) fn errno_location() -> *mut c_int;
}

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
#[cfg(unix)]
unsafe impl Zeroable for libc::passwd {}
// SAFETY: integers and raw pointers only.
#[cfg(unix)]
unsafe impl Zeroable for libc::group {}
// SAFETY: `c_char` arrays only.
#[cfg(unix)]
unsafe impl Zeroable for libc::utsname {}
// SAFETY: integers and `timeval`s only.
#[cfg(unix)]
unsafe impl Zeroable for libc::rusage {}
// SAFETY: integers and byte arrays only.
#[cfg(unix)]
unsafe impl Zeroable for libc::sockaddr_storage {}
// SAFETY: integers and byte arrays only.
#[cfg(windows)]
unsafe impl Zeroable for windows_sys::Win32::Networking::WinSock::SOCKADDR_STORAGE {}
// SAFETY: integers and an integer array only.
#[cfg(target_os = "linux")]
unsafe impl Zeroable for libc::sysinfo {}

/// A zero-initialized C struct (`memset(&s, 0, sizeof s)`).
pub(crate) fn zeroed<T: Zeroable>() -> T {
    // SAFETY: an all-zero `T` is a valid value (`Zeroable`).
    unsafe { core::mem::zeroed() }
}

/// The status of the child process `pid` once it has exited (`waitpid`; with `block` false, `None`
/// while it runs): the `errno` of a failure.
#[cfg(unix)]
pub(crate) fn wait_child(pid: libc::pid_t, block: bool) -> Result<Option<c_int>, c_int> {
    let mut status = 0;
    let flags = if block { 0 } else { libc::WNOHANG };
    crate::runs::before_reaping(pid, block);
    // SAFETY: `waitpid` writes the local status.
    match unsafe { libc::waitpid(pid, &mut status, flags) } {
        -1 => Err(crate::io::errno()),
        0 => Ok(None),
        _ => Ok(Some(status)),
    }
}

/// The signal `sig` sent to the process `pid`, or to its process group (`group`): the `errno` of a
/// failure.
#[cfg(unix)]
pub(crate) fn signal_child(pid: libc::pid_t, sig: c_int, group: bool) -> Result<(), c_int> {
    // SAFETY: a signal sent; no memory passes.
    let r = unsafe {
        if group {
            libc::killpg(pid, sig)
        } else {
            libc::kill(pid, sig)
        }
    };
    if r == -1 {
        Err(crate::io::errno())
    } else {
        Ok(())
    }
}

/// A new exclusive file named after `template` (a path ending in `XXXXXX` and a NUL, its X's
/// replaced with the name made): close-on-exec (`mkostemp`); the `errno` of a failure.
#[cfg(unix)]
pub(crate) fn make_temp_file(template: &mut [u8]) -> Result<std::fs::File, c_int> {
    assert_eq!(template.last(), Some(&0), "a NUL-terminated template");
    // SAFETY: a NUL-terminated buffer `mkostemp` rewrites in place (its X's).
    let fd = unsafe {
        mkostemp(
            template.as_mut_ptr() as *mut core::ffi::c_char,
            libc::O_CLOEXEC,
        )
    };
    if fd < 0 {
        return Err(crate::io::errno());
    }
    // SAFETY: a fresh descriptor nothing else owns.
    Ok(unsafe { <std::fs::File as std::os::fd::FromRawFd>::from_raw_fd(fd) })
}

/// A new empty file, open for reading and writing, that no path names and that goes with its last
/// descriptor: in memory on Linux (`memfd_create`), so that neither a full disk nor a temporary
/// directory that cannot be written stops it.
#[cfg(target_os = "linux")]
pub(crate) fn unnamed_file() -> std::io::Result<std::fs::File> {
    // SAFETY: a NUL-terminated literal, for the file's name in /proc; no other memory passes.
    let fd = unsafe { libc::memfd_create(c"slean".as_ptr(), libc::MFD_CLOEXEC) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    // SAFETY: a fresh descriptor nothing else owns.
    Ok(unsafe { <std::fs::File as std::os::fd::FromRawFd>::from_raw_fd(fd) })
}

/// A new directory named after `template` (as [`make_temp_file`]'s; `mkdtemp`): the `errno` of a
/// failure.
#[cfg(unix)]
pub(crate) fn make_temp_dir(template: &mut [u8]) -> Result<(), c_int> {
    assert_eq!(template.last(), Some(&0), "a NUL-terminated template");
    // SAFETY: a NUL-terminated buffer `mkdtemp` rewrites in place (its X's).
    if unsafe { libc::mkdtemp(template.as_mut_ptr() as *mut core::ffi::c_char) }.is_null() {
        Err(crate::io::errno())
    } else {
        Ok(())
    }
}

/// `buf` filled with random bytes from the system's source (`getrandom` on Linux, `getentropy` on
/// Darwin, `BCryptGenRandom` on Windows, as Lean's io.cpp), an interrupted call retried: the
/// `errno` of a failure.
pub(crate) fn fill_random(buf: &mut [u8]) -> Result<(), c_int> {
    let mut done = 0;
    while done < buf.len() {
        let rest = &mut buf[done..];
        #[cfg(target_os = "linux")]
        // SAFETY: `getrandom` writes at most `rest.len()` bytes, into `rest`.
        let n = unsafe { libc::getrandom(rest.as_mut_ptr() as *mut c_void, rest.len(), 0) };
        #[cfg(target_os = "macos")]
        let n = {
            let k = rest.len().min(256);
            // SAFETY: `getentropy` writes `k` (at most 256) bytes, into `rest`.
            if unsafe { libc::getentropy(rest.as_mut_ptr() as *mut c_void, k) } == 0 {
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
            let k = rest.len().min(u32::MAX as usize);
            // SAFETY: `BCryptGenRandom` writes `k` bytes, into `rest`, with the system's generator
            // (no algorithm handle).
            if unsafe {
                BCryptGenRandom(
                    core::ptr::null_mut(),
                    rest.as_mut_ptr(),
                    // fits: clipped to `u32::MAX` above
                    k as u32,
                    BCRYPT_USE_SYSTEM_PREFERRED_RNG,
                )
            } == 0
            {
                k as isize
            } else {
                return Err(libc::EIO);
            }
        };
        if n < 0 {
            let e = std::io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(libc::EIO);
            if e != libc::EINTR {
                return Err(e);
            }
        } else {
            done += n as usize;
        }
    }
    Ok(())
}

/// `pipe2(fds, O_CLOEXEC | O_NONBLOCK?)`: on Darwin, which has no `pipe2`, a `pipe` whose ends
/// then get the flags, while no program is started (spec 010 FR121). Returns 0 or `-errno`.
#[cfg(unix)]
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
            return slean_base::starts::alone(|| {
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
                0
            });
        }
        #[cfg(target_os = "linux")]
        0
    }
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

//! What a Windows error is to Lean's runtime (its number, `GetLastError`'s): that depends on whom a function of the runtime asks for it (io.cpp,
//! process.cpp of Lean v4.36.0).
//! - **The C library** (`open`, `mkdir`, `rmdir`, `chmod`): the `errno` that it makes of the number, [`crt_errno`].
//! - **libuv** (`stat`, `unlink`, `link`, a temporary file, and all of `Std.Internal.UV`): the code that it makes of it, [`uv_errno`], as the `errno` of
//!   that name. libuv's codes on Windows are numbers of its own, [`number_of_uv`], and those are what an `IO.Error` holds.
//! - **Windows itself** (a lock, a rename, the current directory, the end of a child): the number, in the words of a user error.
//!
//! Windows' errors are written as numbers here, with their names beside them, so that the tables can be asked on every system.

use core::ffi::c_int;
use libc::{
    E2BIG, EACCES, EADDRINUSE, EADDRNOTAVAIL, EAFNOSUPPORT, EAGAIN, EALREADY, EBADF, EBUSY,
    ECANCELED, ECHILD, ECONNABORTED, ECONNREFUSED, ECONNRESET, EDESTADDRREQ, EEXIST, EFAULT, EFBIG,
    EHOSTUNREACH, EILSEQ, EINTR, EINVAL, EIO, EISCONN, EISDIR, ELOOP, EMFILE, EMLINK, EMSGSIZE,
    ENAMETOOLONG, ENETDOWN, ENETUNREACH, ENFILE, ENOBUFS, ENODATA, ENODEV, ENOENT, ENOEXEC, ENOMEM,
    ENOPROTOOPT, ENOSPC, ENOSYS, ENOTCONN, ENOTDIR, ENOTEMPTY, ENOTSOCK, ENOTSUP, ENOTTY, ENXIO,
    EOVERFLOW, EPERM, EPIPE, EPROTO, EPROTONOSUPPORT, EPROTOTYPE, ERANGE, EROFS, ESPIPE, ESRCH,
    ETIMEDOUT, ETXTBSY, EXDEV,
};

/// libuv's codes that name no `errno` of Windows' C library, below zero as its others.
pub(crate) const UV_UNKNOWN: c_int = 4094;
pub(crate) const UV_EOF: c_int = 4095;
pub(crate) const UV_ECHARSET: c_int = 4080;
pub(crate) const UV_EFTYPE: c_int = 4028;
pub(crate) const UV_ESOCKTNOSUPPORT: c_int = 4025;

/// The `errno` that Windows' C library makes of the error `code` (`__acrt_errno_from_os_error`, the Universal C Runtime's).
pub(crate) fn crt_errno(code: u32) -> c_int {
    match code {
        0 => 0,
        // FILE_NOT_FOUND, PATH_NOT_FOUND, INVALID_DRIVE, NO_MORE_FILES, BAD_NETPATH, BAD_NET_NAME, BAD_PATHNAME, FILENAME_EXCED_RANGE
        2 | 3 | 15 | 18 | 53 | 67 | 161 | 206 => ENOENT,
        // TOO_MANY_OPEN_FILES
        4 => EMFILE,
        // ACCESS_DENIED, CURRENT_DIRECTORY, NETWORK_ACCESS_DENIED, CANNOT_MAKE, FAIL_I24, DRIVE_LOCKED, SEEK_ON_DEVICE, NOT_LOCKED, LOCK_FAILED
        5 | 16 | 65 | 82 | 83 | 108 | 132 | 158 | 167 => EACCES,
        // INVALID_HANDLE, INVALID_TARGET_HANDLE, DIRECT_ACCESS_HANDLE
        6 | 114 | 130 => EBADF,
        // ARENA_TRASHED, NOT_ENOUGH_MEMORY, INVALID_BLOCK, NOT_ENOUGH_QUOTA
        7 | 8 | 9 | 1816 => ENOMEM,
        // BAD_ENVIRONMENT
        10 => E2BIG,
        // BAD_FORMAT
        11 => ENOEXEC,
        // NOT_SAME_DEVICE
        17 => EXDEV,
        // FILE_EXISTS, ALREADY_EXISTS
        80 | 183 => EEXIST,
        // NO_PROC_SLOTS, MAX_THRDS_REACHED, NESTING_NOT_ALLOWED
        89 | 164 | 215 => EAGAIN,
        // BROKEN_PIPE
        109 => EPIPE,
        // DISK_FULL
        112 => ENOSPC,
        // WAIT_NO_CHILDREN, CHILD_NOT_COMPLETE
        128 | 129 => ECHILD,
        // DIR_NOT_EMPTY
        145 => ENOTEMPTY,
        // NO_UNICODE_TRANSLATION
        1113 => EILSEQ,
        // from WRITE_PROTECT to SHARING_BUFFER_EXCEEDED, SHARING_VIOLATION and LOCK_VIOLATION among them
        19..=36 => EACCES,
        // from INVALID_STARTING_CODESEG to INFLOOP_IN_RELOC_CHAIN
        188..=202 => ENOEXEC,
        _ => EINVAL,
    }
}

/// The code that libuv makes of the error `code` of Windows' or of its sockets', as the `errno` of its name, or as its own number where there's none
/// (`uv_translate_sys_error` of libuv 1.52.1, which official Lean 4.36.0 for Windows has; its libuv on Linux is 1.48.0).
pub(crate) fn uv_errno(code: u32) -> c_int {
    match code {
        0 => 0,
        // WSAEACCES, ELEVATION_REQUIRED, CANT_ACCESS_FILE
        10013 | 740 | 1920 => EACCES,
        // ADDRESS_ALREADY_ASSOCIATED, WSAEADDRINUSE
        1227 | 10048 => EADDRINUSE,
        // WSAEADDRNOTAVAIL
        10049 => EADDRNOTAVAIL,
        // WSAEAFNOSUPPORT
        10047 => EAFNOSUPPORT,
        // NO_DATA, WSAEWOULDBLOCK
        232 | 10035 => EAGAIN,
        // WSAEALREADY
        10037 => EALREADY,
        // INVALID_FLAGS, INVALID_HANDLE
        1004 | 6 => EBADF,
        // LOCK_VIOLATION, PIPE_BUSY, SHARING_VIOLATION
        33 | 231 | 32 => EBUSY,
        // OPERATION_ABORTED, WSAEINTR
        995 | 10004 => ECANCELED,
        // NO_UNICODE_TRANSLATION
        1113 => UV_ECHARSET,
        // CONNECTION_ABORTED, WSAECONNABORTED
        1236 | 10053 => ECONNABORTED,
        // CONNECTION_REFUSED, WSAECONNREFUSED
        1225 | 10061 => ECONNREFUSED,
        // NETNAME_DELETED, WSAECONNRESET
        64 | 10054 => ECONNRESET,
        // ALREADY_EXISTS, FILE_EXISTS
        183 | 80 => EEXIST,
        // NOACCESS, WSAEFAULT
        998 | 10014 => EFAULT,
        // BAD_EXE_FORMAT
        193 => UV_EFTYPE,
        // HOST_UNREACHABLE, WSAEHOSTUNREACH
        1232 | 10065 => EHOSTUNREACH,
        // INSUFFICIENT_BUFFER, INVALID_DATA, INVALID_PARAMETER, SYMLINK_NOT_SUPPORTED, WSAEINVAL, WSAEPFNOSUPPORT
        122 | 13 | 87 | 1464 | 10022 | 10046 => EINVAL,
        // BEGINNING_OF_MEDIA, BUS_RESET, CRC, DEVICE_DOOR_OPEN, DEVICE_REQUIRES_CLEANING, DISK_CORRUPT, EOM_OVERFLOW, FILEMARK_DETECTED, GEN_FAILURE
        1102 | 1111 | 23 | 1166 | 1165 | 1393 | 1129 | 1101 | 31 => EIO,
        // INVALID_BLOCK_LENGTH, IO_DEVICE, NO_DATA_DETECTED, NO_SIGNAL_SENT, OPEN_FAILED, SETMARK_DETECTED, SIGNAL_REFUSED
        1106 | 1117 | 1104 | 205 | 110 | 1103 | 156 => EIO,
        // WSAEISCONN
        10056 => EISCONN,
        // CANT_RESOLVE_FILENAME
        1921 => ELOOP,
        // TOO_MANY_OPEN_FILES, WSAEMFILE
        4 | 10024 => EMFILE,
        // WSAEMSGSIZE
        10040 => EMSGSIZE,
        // BUFFER_OVERFLOW, FILENAME_EXCED_RANGE
        111 | 206 => ENAMETOOLONG,
        // NETWORK_UNREACHABLE, WSAENETUNREACH
        1231 | 10051 => ENETUNREACH,
        // WSAENOBUFS
        10055 => ENOBUFS,
        // BAD_PATHNAME, DIRECTORY, ENVVAR_NOT_FOUND, FILE_NOT_FOUND, INVALID_NAME, INVALID_DRIVE, INVALID_REPARSE_DATA, MOD_NOT_FOUND, PATH_NOT_FOUND
        161 | 267 | 203 | 2 | 123 | 15 | 4392 | 126 | 3 => ENOENT,
        // WSAHOST_NOT_FOUND, WSANO_DATA
        11001 | 11004 => ENOENT,
        // NOT_ENOUGH_MEMORY, OUTOFMEMORY
        8 | 14 => ENOMEM,
        // CANNOT_MAKE, DISK_FULL, EA_TABLE_FULL, END_OF_MEDIA, HANDLE_DISK_FULL
        82 | 112 | 277 | 1100 | 39 => ENOSPC,
        // NOT_CONNECTED, WSAENOTCONN
        2250 | 10057 => ENOTCONN,
        // DIR_NOT_EMPTY
        145 => ENOTEMPTY,
        // WSAENOTSOCK
        10038 => ENOTSOCK,
        // NOT_SUPPORTED
        50 => ENOTSUP,
        // BROKEN_PIPE
        109 => UV_EOF,
        // ACCESS_DENIED, PRIVILEGE_NOT_HELD
        5 | 1314 => EPERM,
        // BAD_PIPE, PIPE_NOT_CONNECTED, WSAESHUTDOWN
        230 | 233 | 10058 => EPIPE,
        // WSAEPROTONOSUPPORT
        10043 => EPROTONOSUPPORT,
        // WRITE_PROTECT
        19 => EROFS,
        // SEM_TIMEOUT, WSAETIMEDOUT
        121 | 10060 => ETIMEDOUT,
        // NOT_SAME_DEVICE
        17 => EXDEV,
        // INVALID_FUNCTION
        1 => EISDIR,
        // META_EXPANSION_TOO_LONG
        208 => E2BIG,
        // WSAESOCKTNOSUPPORT
        10044 => UV_ESOCKTNOSUPPORT,
        _ => UV_UNKNOWN,
    }
}

/// libuv's codes on Windows (uv/errno.h), each with the `errno` of its name.
const NUMBERS: &[(c_int, c_int)] = &[
    (E2BIG, 4093),
    (EACCES, 4092),
    (EADDRINUSE, 4091),
    (EADDRNOTAVAIL, 4090),
    (EAFNOSUPPORT, 4089),
    (EAGAIN, 4088),
    (EALREADY, 4084),
    (EBADF, 4083),
    (EBUSY, 4082),
    (ECANCELED, 4081),
    (ECONNABORTED, 4079),
    (ECONNREFUSED, 4078),
    (ECONNRESET, 4077),
    (EDESTADDRREQ, 4076),
    (EEXIST, 4075),
    (EFAULT, 4074),
    (EHOSTUNREACH, 4073),
    (EINTR, 4072),
    (EINVAL, 4071),
    (EIO, 4070),
    (EISCONN, 4069),
    (EISDIR, 4068),
    (ELOOP, 4067),
    (EMFILE, 4066),
    (EMSGSIZE, 4065),
    (ENAMETOOLONG, 4064),
    (ENETDOWN, 4063),
    (ENETUNREACH, 4062),
    (ENFILE, 4061),
    (ENOBUFS, 4060),
    (ENODEV, 4059),
    (ENOENT, 4058),
    (ENOMEM, 4057),
    (ENOSPC, 4055),
    (ENOSYS, 4054),
    (ENOTCONN, 4053),
    (ENOTDIR, 4052),
    (ENOTEMPTY, 4051),
    (ENOTSOCK, 4050),
    (ENOTSUP, 4049),
    (EPERM, 4048),
    (EPIPE, 4047),
    (EPROTO, 4046),
    (EPROTONOSUPPORT, 4045),
    (EPROTOTYPE, 4044),
    (EROFS, 4043),
    (ESPIPE, 4041),
    (ESRCH, 4040),
    (ETIMEDOUT, 4039),
    (ETXTBSY, 4038),
    (EXDEV, 4037),
    (EFBIG, 4036),
    (ENOPROTOOPT, 4035),
    (ERANGE, 4034),
    (ENXIO, 4033),
    (EMLINK, 4032),
    (ENOTTY, 4029),
    (EILSEQ, 4027),
    (EOVERFLOW, 4026),
    (ENODATA, 4024),
    (ENOEXEC, 4022),
];

/// libuv's own number for the code that has the name of `errno`: what `-UV_ENOENT` is on Windows. (One that is libuv's number already stays.)
pub(crate) fn number_of_uv(errno: c_int) -> c_int {
    let found = NUMBERS.iter().find(|(e, _)| *e == errno);
    found.map_or(errno, |(_, number)| *number)
}

/// The `errno` of the name that libuv's `number` has, [`number_of_uv`] the other way round.
pub(crate) fn errno_of_uv(number: c_int) -> c_int {
    let found = NUMBERS.iter().find(|(_, n)| *n == number);
    found.map_or(number, |(errno, _)| *errno)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR11: what libuv makes of each of Windows' errors is ours, as official Lean's own library said it (tests/windows_errors.tsv), and it says no more.
    #[test]
    fn each_windows_error_is_libuvs() {
        let said = include_str!("../tests/windows_errors.tsv");
        let theirs: std::collections::HashMap<u32, c_int> = said
            .lines()
            .filter_map(|line| line.strip_prefix("system\t")?.split_once('\t'))
            .map(|(code, number)| (code.parse().unwrap(), number.parse().unwrap()))
            .collect();
        assert_eq!(theirs.len(), 100);
        assert_eq!(uv_errno(0), 0);
        for code in 1..20_000 {
            let number = theirs.get(&code).copied().unwrap_or(UV_UNKNOWN);
            assert_eq!(number_of_uv(uv_errno(code)), number, "{code}");
        }
    }

    /// spec 035 FR11: what the C library makes of them is ours, by its table as MySQL has it (`mysys/my_winerr.cc`), in its order, and by its two ranges. (Wine's
    /// `msvcrt/errno.c` has the same lines, and four more that Microsoft's has not.)
    #[test]
    fn each_windows_error_is_the_c_librarys() {
        #[rustfmt::skip]
        let theirs = [
            (1, EINVAL), (2, ENOENT), (3, ENOENT), (4, EMFILE), (5, EACCES), (6, EBADF), (7, ENOMEM), (8, ENOMEM), (9, ENOMEM), (10, E2BIG), (11, ENOEXEC),
            (12, EINVAL), (13, EINVAL), (15, ENOENT), (16, EACCES), (17, EXDEV), (18, ENOENT), (33, EACCES), (53, ENOENT), (65, EACCES), (67, ENOENT), (80, EEXIST),
            (82, EACCES), (83, EACCES), (87, EINVAL), (89, EAGAIN), (108, EACCES), (109, EPIPE), (112, ENOSPC), (114, EBADF), (128, ECHILD), (129, ECHILD),
            (130, EBADF), (131, EINVAL), (132, EACCES), (145, ENOTEMPTY), (158, EACCES), (161, ENOENT), (164, EAGAIN), (167, EACCES), (183, EEXIST),
            (206, ENOENT), (215, EAGAIN), (1113, EILSEQ), (1816, ENOMEM),
        ];
        assert_eq!(crt_errno(0), 0);
        for code in 1..20_000 {
            let line = theirs.iter().find(|(of, _)| *of == code);
            let is = line.map_or_else(
                || match code {
                    19..=36 => EACCES,
                    188..=202 => ENOEXEC,
                    _ => EINVAL,
                },
                |(_, errno)| *errno,
            );
            assert_eq!(crt_errno(code), is, "{code}");
        }
    }

    /// spec 035 FR11: libuv's codes on Windows are its own numbers, each once, and lead back to the `errno` of the name.
    #[test]
    fn libuvs_codes_on_windows_are_its_own() {
        for (errno, number) in [(ENOENT, 4058), (EPERM, 4048), (ESPIPE, 4041)] {
            assert_eq!(number_of_uv(errno), number);
        }
        for (errno, number) in NUMBERS {
            assert_eq!(
                (number_of_uv(*errno), errno_of_uv(*number)),
                (*number, *errno)
            );
        }
        // what has no `errno` is a number of libuv's already
        for number in [
            UV_UNKNOWN,
            UV_EOF,
            UV_ECHARSET,
            UV_EFTYPE,
            UV_ESOCKTNOSUPPORT,
        ] {
            assert_eq!(
                (number_of_uv(number), errno_of_uv(number)),
                (number, number)
            );
        }
    }
}

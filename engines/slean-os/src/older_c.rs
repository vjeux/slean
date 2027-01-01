//! spec 035 FR51: what a program with a part of slean's library in it has in the place of the names that the C library got after its version 2.26,
//! so that it links with any from there on: stock Lean's own `clang` brings that version's. slean-ir's `parts` puts each where the library's code
//! has the C library's name; slean's own programs call the C library. (Only `memfd_create` is Rust's alone: slean's code calls it here itself.)

use core::ffi::{CStr, c_char, c_int, c_uint, c_ulong};

/// `memfd_create`, of 2.27: a new file in memory, which `/proc` calls `name`. The runtime has such files, so every program has this function, one that's linked with stock Lean's
/// `clang` and its C library of 2.26 as well: nothing of slean's asks the C library for it (spec 035 FR10).
pub fn memfd_create(name: &CStr, flags: c_uint) -> c_int {
    // SAFETY: the system call that the C library makes for it. The name ends in a null, and nobody else has the new descriptor.
    unsafe { libc::syscall(libc::SYS_memfd_create, name.as_ptr(), flags) as c_int }
}

/// `closefrom`, of 2.34: CaDiCaL calls it in a new process, before that runs another program.
///
/// # Safety
/// As the C library's: nobody uses the descriptors from `first` on any more.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_closefrom(first: c_int) {
    // SAFETY: descriptors alone, by this function's contract.
    unsafe {
        if libc::syscall(libc::SYS_close_range, first, c_uint::MAX, 0) != 0 {
            // (Linux before 5.9 has no such call)
            for fd in first..65536 {
                libc::close(fd);
            }
        }
    }
}

/// `__libc_single_threaded`, of 2.32, by which the C++ library counts without atomic instructions while there's one thread: here never.
#[unsafe(no_mangle)]
#[allow(non_upper_case_globals)]
pub static slean_single_threaded: c_char = 0;

/// `__isoc23_strtoul`, of 2.38: `strtoul`, which reads no `0b`.
///
/// # Safety
/// As the C library's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_strtoul(
    text: *const c_char,
    end: *mut *mut c_char,
    base: c_int,
) -> c_ulong {
    // SAFETY: the C library's own, by the same contract.
    unsafe { libc::strtoul(text, end, base) }
}

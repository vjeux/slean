//! What a process has that came out of another one by a `fork` and goes on.

/// Has the C library call these around each `fork` of the process: the first one before it, the second one after it, and the third one in the new process. Whether it does. (Some versions of glibc hold
/// a lock of their own while they call them, and for this: so nobody who calls this may have a lock that one of them takes.)
#[cfg(unix)]
pub fn around(
    before: extern "C" fn(),
    after: extern "C" fn(),
    in_the_new_one: extern "C" fn(),
) -> bool {
    // SAFETY: three functions without a contract, which stay.
    unsafe { libc::pthread_atfork(Some(before), Some(after), Some(in_the_new_one)) == 0 }
}

/// No process comes out of another one there.
#[cfg(windows)]
pub fn around(_: extern "C" fn(), _: extern "C" fn(), _: extern "C" fn()) -> bool {
    true
}

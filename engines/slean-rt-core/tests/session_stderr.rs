//! A session's captured standard error (spec 044 FR7) is unbuffered, as a process's is: this
//! binary links slean-rt-core and prints through the runtime's own `IO.eprintln`.
#![cfg(all(unix, feature = "abi"))]

use slean_rt_core::frame::Owned;
use slean_rt_core::session::Session;
use std::io::Read;
use std::os::fd::FromRawFd as _;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// spec 044 FR7: what a session prints on its standard error (`dbg_trace`, `IO.eprintln`) reaches
/// the descriptor it captured at once, with nothing flushed: the language server's tests read a
/// worker's `dbg_trace` before the diagnostics it publishes next, as from stock Lean's worker.
#[test]
fn a_session_s_standard_error_is_unbuffered() {
    // SAFETY: once per process: the runtime's handle class and default streams.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let mut fds = [0; 2];
    // SAFETY: a fresh pipe, whose two descriptors this test owns.
    assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0);
    // SAFETY: the pipe's descriptors, each owned once: the read end here, the write end by the
    // session's captured stream.
    let (mut read, write) = unsafe {
        (
            std::fs::File::from_raw_fd(fds[0]),
            std::os::fd::OwnedFd::from_raw_fd(fds[1]),
        )
    };
    let s = Session::new();
    s.capture(2, write).unwrap();
    assert_eq!(
        s.run(|| slean_rt_core::io::eprintln(Owned::string(b"blocked!"))),
        Ok(())
    );
    // SAFETY: the read end, made non-blocking: a read finds what was written, or nothing.
    unsafe { libc::fcntl(fds[0], libc::F_SETFL, libc::O_NONBLOCK) };
    let mut got = [0u8; 64];
    let n = read.read(&mut got).unwrap_or(0);
    assert_eq!(&got[..n], b"blocked!\n");
}

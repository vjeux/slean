//! spec 003 FR17: a session's end after a program has freed a region. (Each binary is a process: how many regions were freed is the process's.)

// the `IO.Error` constructors that a session's streams call (slean-init's ports of `Init`'s), and slean-rt-std's C entries which those ports call
use slean_init as _;
use slean_rt as _;

use slean_base::regions::count_freed;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session};
use std::time::Duration;

/// The time that the test gives what should happen at once.
const SOON: Duration = Duration::from_secs(20);

/// What a session held is let go of when it ends. Where a region was freed since it began, that's forgotten: what it leads to may lie there, and be another file's bytes by now.
#[test]
fn what_a_session_held_is_forgotten_once_a_region_was_freed() {
    session::enable();
    // SAFETY: once, before any Lean object is made. (The class of open files is made there.)
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    session::freeze();
    // SAFETY: a string that this test holds, marked for threads.
    let o = unsafe {
        let o = lean_mk_string(c"held".as_ptr());
        lean_mark_mt(o);
        o
    };
    // SAFETY: as above; the count of an object for threads is below 0.
    let refs = || unsafe { -lean_rc_atomic(o).load(std::sync::atomic::Ordering::SeqCst) };
    // A session is handed `o`, and does `then` before it ends. The number of the file that it writes its output into.
    let holds = |then: fn()| {
        let s = Session::new();
        #[cfg(unix)]
        let output = {
            use std::os::fd::{AsRawFd as _, OwnedFd};
            let file = OwnedFd::from(std::fs::File::create("/dev/null").unwrap());
            let number = file.as_raw_fd();
            s.capture(1, file).unwrap();
            number
        };
        #[cfg(not(unix))]
        let output = ();
        s.run(|| {
            // SAFETY: a reference of its own.
            unsafe {
                lean_inc(o);
                session::hold(o as usize);
            }
            then();
        })
        .unwrap();
        s.end();
        assert!(s.wait_idle(Some(SOON)));
        output
    };
    // (they're freed one after the other, the first to end first)
    let comes_to = |n: i32| {
        for _ in 0..2000 {
            if refs() == n {
                return;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        panic!("{n} references should be left, {} are", refs());
    };
    holds(|| ());
    comes_to(1);
    let its_output = holds(count_freed);
    holds(|| ());
    comes_to(2);
    std::thread::sleep(Duration::from_millis(50));
    assert_eq!(refs(), 2);
    // Its streams go all the same: they lead to nothing of a file's, and each has one open. (Red first: a build whose modules free regions had three more for each of them, until the
    // system gave no more.)
    #[cfg(unix)]
    // SAFETY: a question about a number.
    assert_eq!(
        unsafe { libc::fcntl(its_output, libc::F_GETFD) },
        -1,
        "its output is still open"
    );
    #[cfg(not(unix))]
    let () = its_output;
}

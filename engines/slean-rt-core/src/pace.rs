//! spec 044 FR52: while little memory is left, only some of the sessions take more of it.
//!
//! What a session needs is known once it ends. When those a process runs at once need more than the machine
//! has, some wait, holding what they have, until others have ended ([`hold_back`]). Each waits where its
//! memory grows: before it takes 4 MiB more for its small blocks, and before a block of its own of a MiB or
//! more ([`before_taking`]). That stops code that never looks whether it should end too, an evaluation that
//! only computes.

use crate::session::Session;
use core::sync::atomic::{AtomicU32, Ordering};
use std::time::{Duration, Instant};

/// How many threads wait now.
static WAITING: AtomicU32 = AtomicU32::new(0);

/// How long a thread waits at most, each time. (It may hold what a session that isn't held back
/// waits for: who holds sessions back lets them all go on then.)
const AT_MOST: Duration = Duration::from_secs(10);
const LOOK: Duration = Duration::from_millis(5);
/// How long a session that left isn't held back: it is about to end.
const ENDS: Duration = Duration::from_millis(100);

/// From now on each of `sessions` waits before it takes more memory, and its queued tasks don't start, or it goes on,
/// as is said of it.
pub fn hold_back<'a>(sessions: impl IntoIterator<Item = (&'a Session, bool)>) {
    let mut goes_on = false;
    for (session, waits) in sessions {
        goes_on |= session.is_to_wait(waits) && !waits;
    }
    if goes_on {
        crate::task::take_up();
    }
}

/// Whether the tasks of `session` don't start for now. (Those of one that left do: it ends once they have.)
pub(crate) fn holds(session: &Session) -> bool {
    session.waits() && session.left_since().is_none()
}

/// How many threads wait before they take more memory.
pub fn waiting() -> u32 {
    WAITING.load(Ordering::Relaxed)
}

/// The processor time this process took so far.
pub fn cpu_time() -> Duration {
    #[cfg(unix)]
    {
        let mut t = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: writes a local.
        unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) };
        // fits: a time that passed
        Duration::new(t.tv_sec as u64, t.tv_nsec as u32)
    }
    #[cfg(not(unix))]
    Duration::ZERO
}

/// The calling thread is about to take more of the machine's memory for its session: `bytes` that count as the
/// session's ([`crate::session::Session::taken`]).
pub(crate) fn before_taking(bytes: usize) {
    let Some(session) = crate::stop::session_here() else {
        return;
    };
    session.takes(bytes as u64);
    if session.waits() {
        wait(session);
    }
}

#[cold]
#[inline(never)]
fn wait(session: &Session) {
    let held = || session.waits() && session.left_since().is_none_or(|t| t > ENDS);
    if !held() {
        return;
    }
    WAITING.fetch_add(1, Ordering::Relaxed);
    let start = Instant::now();
    while held() && start.elapsed() < AT_MOST {
        std::thread::sleep(LOOK);
    }
    WAITING.fetch_sub(1, Ordering::Relaxed);
}

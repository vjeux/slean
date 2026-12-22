//! spec 044 FR46: what a session has open: its files, the pipes to the programs it started, its
//! sockets. The system lets go of them when a process ends, and others may wait for that: another
//! module for the lock of a file, a program for the end of its input, whoever connected for an
//! answer. In a process that runs sessions the thread that ends one lets go of them ([`let_go`]),
//! whatever the session's own threads still do with them: each descriptor is pointed at
//! `/dev/null`, its number staying taken until its owner closes it.
//!
//! Only a session that ends as a process does is noted ([`crate::stop::run_apart`]): what the
//! process's own command opens (Lake) is on no list.

use crate::session::Session;
use core::ffi::c_int;
use core::sync::atomic::{AtomicUsize, Ordering};
use slean_base::sync::{Mutex, MutexGuard, OnceLock};
use std::collections::BTreeMap;

struct Open {
    session: u64,
    /// The C stream over the descriptor, 0 for none.
    file: usize,
    /// Whether it was let go of: the descriptor is `/dev/null`'s.
    gone: bool,
}

/// What the sessions have open, by descriptor.
static OPEN: Mutex<BTreeMap<c_int, Open>> = Mutex::new(BTreeMap::new());
/// How many entries [`OPEN`] has.
static COUNT: AtomicUsize = AtomicUsize::new(0);
/// `/dev/null`, opened before anything runs: a process at its limit of open files could not later.
static NULL: OnceLock<Option<std::fs::File>> = OnceLock::new();

fn null() -> Option<&'static std::fs::File> {
    let open = || {
        std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open("/dev/null")
    };
    NULL.get_or_init(|| open().ok()).as_ref()
}

/// Sets up a process that will run sessions.
pub(crate) fn prepare() {
    null();
}

fn open() -> MutexGuard<'static, BTreeMap<c_int, Open>> {
    OPEN.lock().unwrap_or_else(|e| e.into_inner())
}

/// Points the descriptor `fd` at `/dev/null`; what it was open on is closed, unless another
/// descriptor is open on it too.
pub(crate) fn point_at_null(fd: c_int) {
    use std::os::fd::AsRawFd as _;
    let Some(null) = null() else { return };
    // SAFETY: `fd` is replaced atomically with a descriptor of the same number, which its owner
    // goes on using and closes.
    #[cfg(target_os = "linux")]
    unsafe {
        libc::dup3(null.as_raw_fd(), fd, libc::O_CLOEXEC)
    };
    // SAFETY: as above.
    #[cfg(not(target_os = "linux"))]
    unsafe {
        libc::dup2(null.as_raw_fd(), fd);
        libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC)
    };
}

fn insert(fd: c_int, entry: Open) {
    if entry.gone {
        point_at_null(fd);
    }
    if open().insert(fd, entry).is_none() {
        COUNT.fetch_add(1, Ordering::Release);
    }
}

/// The session bound to this thread opened `fd`, with the C stream `file` over it or none.
pub(crate) fn note(fd: c_int, file: *mut libc::FILE) {
    let Some(s) = crate::stop::session_here().filter(|s| s.stop().ends_alone()) else {
        return;
    };
    let entry = |gone| Open {
        session: s.id(),
        file: file as usize,
        gone,
    };
    insert(fd, entry(false));
    // (a session that ended meanwhile let go of what was noted then)
    if s.stop().gone() {
        insert(fd, entry(true));
    }
}

/// A connection to the socket `server` was accepted as `fd`: it is the same session's.
pub(crate) fn note_accepted(server: c_int, fd: c_int) {
    let of = open().get(&server).map(|o| (o.session, o.gone));
    if let Some((session, gone)) = of {
        let file = 0;
        insert(
            fd,
            Open {
                session,
                file,
                gone,
            },
        );
    }
}

/// The descriptor `fd` is about to be closed.
pub(crate) fn forget(fd: c_int) {
    if COUNT.load(Ordering::Acquire) != 0 && open().remove(&fd).is_some() {
        COUNT.fetch_sub(1, Ordering::Release);
    }
}

/// The C stream `file` is about to be closed.
///
/// # Safety
/// `file` is an open C stream.
pub(crate) unsafe fn forget_file(file: *mut libc::FILE) {
    if COUNT.load(Ordering::Acquire) != 0 {
        // SAFETY: an open C stream (the caller's contract).
        forget(unsafe { libc::fileno(file) });
    }
}

/// spec 044 FR46: the session `s` ended: lets go of what it has open. What its C streams buffer is
/// written first (`flush`), as `exit` writes it and an abort does not, but for a stream one of
/// its threads holds.
pub(crate) fn let_go(s: &Session, flush: bool) {
    if COUNT.load(Ordering::Acquire) == 0 {
        return;
    }
    for (&fd, o) in open().iter_mut() {
        if o.session == s.id() && !o.gone {
            if flush && o.file != 0 {
                // SAFETY: a C stream noted here is open: its owner takes it out before it
                // closes it, for which it needs the lock this holds.
                unsafe { crate::io::flush_without_waiting(o.file as *mut libc::FILE) };
            }
            point_at_null(fd);
            o.gone = true;
        }
    }
}

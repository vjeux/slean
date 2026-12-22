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
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

/// One descriptor a session has open.
struct Open {
    /// The C stream over the descriptor, 0 for none.
    file: usize,
    /// Whether it was let go of: the descriptor is `/dev/null`'s.
    gone: bool,
    /// Whether what the stream buffers is being written, to a program that may read it late: the
    /// stream isn't closed meanwhile.
    writing: bool,
}

/// What one session has open, by descriptor.
#[derive(Default)]
pub(crate) struct OpenFiles(Mutex<BTreeMap<c_int, Open>>);

impl OpenFiles {
    fn lock(&self) -> MutexGuard<'_, BTreeMap<c_int, Open>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

/// Whose each noted descriptor is. Its lock is held for a look and no longer, by no one who holds
/// a session's.
static OWNERS: Mutex<Option<HashMap<c_int, Arc<Session>>>> = Mutex::new(None);
/// How many entries [`OWNERS`] has.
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

/// `f` on whose each descriptor is.
fn owners<R>(f: impl FnOnce(&mut HashMap<c_int, Arc<Session>>) -> R) -> R {
    let mut owners = OWNERS.lock().unwrap_or_else(|e| e.into_inner());
    f(owners.get_or_insert_default())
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

/// The descriptor `fd` is the session `s`'s, with the C stream `file` over it or 0.
fn insert(s: &Arc<Session>, fd: c_int, file: usize) {
    if owners(|o| o.insert(fd, s.clone())).is_none() {
        COUNT.fetch_add(1, Ordering::Release);
    }
    let mut files = s.open_files().lock();
    // (a session that ended meanwhile let go of what was noted then)
    let gone = s.stop().gone();
    if gone {
        point_at_null(fd);
    }
    let writing = false;
    files.insert(
        fd,
        Open {
            file,
            gone,
            writing,
        },
    );
}

/// The session bound to this thread opened `fd`, with the C stream `file` over it or none.
pub(crate) fn note(fd: c_int, file: *mut libc::FILE) {
    if let Some(s) = crate::session::current().filter(|s| s.stop().ends_alone()) {
        insert(&s, fd, file as usize);
    }
}

/// A connection to the socket `server` was accepted as `fd`: it is the same session's.
pub(crate) fn note_accepted(server: c_int, fd: c_int) {
    if let Some(s) = owners(|o| o.get(&server).cloned()) {
        insert(&s, fd, 0);
    }
}

/// The descriptor `fd` is about to be closed.
pub(crate) fn forget(fd: c_int) {
    if COUNT.load(Ordering::Acquire) != 0
        && let Some(s) = owners(|o| o.remove(&fd))
    {
        COUNT.fetch_sub(1, Ordering::Release);
        // (not a wait for a lock: the program may take its time, FR42)
        while s.open_files().lock().get(&fd).is_some_and(|o| o.writing) {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        s.open_files().lock().remove(&fd);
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
    let mut streams = Vec::new();
    if flush {
        for (&fd, o) in s.open_files().lock().iter_mut() {
            if !o.gone && o.file != 0 {
                o.writing = true;
                streams.push((fd, o.file));
            }
        }
    }
    for (fd, file) in streams {
        // SAFETY: a C stream noted here is open: its owner takes it out before it closes it, and waits
        // while it is written.
        unsafe { crate::io::flush_without_waiting(file as *mut libc::FILE) };
        if let Some(o) = s.open_files().lock().get_mut(&fd) {
            o.writing = false;
        }
    }
    for (&fd, o) in s.open_files().lock().iter_mut() {
        if !o.gone {
            point_at_null(fd);
            o.gone = true;
        }
    }
}

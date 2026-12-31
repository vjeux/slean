//! spec 044 FR46: which files a session has open, and which pipes to the programs that it started. The system lets go of them when a process ends, and others may wait for that: another
//! module for the lock of a file, a program for the end of its input. In a process that runs sessions the thread that ends one lets go of them
//! ([`OpenFiles::let_go`]), whatever the session's own threads still do with them: each descriptor
//! is pointed at the null device ([`slean_os::descriptors`]), its number staying taken until its owner closes it. (Its sockets are the event loop's: [`crate::uv::event_loop::lets_go_of`].)
//!
//! Only a session that ends as a process does is noted ([`crate::stop::run_apart`]): what the
//! process's own command opens (Lake) is on no list.

use core::ffi::{c_int, c_void};
use core::sync::atomic::{AtomicUsize, Ordering};
use slean_base::sync::{Mutex, MutexGuard};
use slean_os::descriptors::{flush, point_at_null};
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

/// One descriptor a session has open.
struct Open {
    /// The C stream over the descriptor, 0 for none.
    file: usize,
    /// Whether what the stream buffers is being written, to a program that may read it late: the
    /// stream isn't closed meanwhile.
    writing: bool,
}

/// What one session has open, by descriptor.
#[derive(Default)]
struct Held {
    open: BTreeMap<c_int, Open>,
    /// Whether the session let go of it: every descriptor here is the null device's.
    gone: bool,
}

/// What one session has open. ([`OWNERS`] keeps it, and not the session: a handle may be what the session
/// itself holds, and then goes with it.)
#[derive(Default)]
pub(crate) struct OpenFiles(Mutex<Held>);

impl OpenFiles {
    fn lock(&self) -> MutexGuard<'_, Held> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The session opened `fd`, with the C stream `file` over it or 0.
    fn insert(self: &Arc<Self>, fd: c_int, file: usize) {
        if owners(|o| o.insert(fd, self.clone())).is_none() {
            COUNT.fetch_add(1, Ordering::Release);
        }
        let mut held = self.lock();
        if held.gone {
            point_at_null(fd);
        }
        let writing = false;
        held.open.insert(fd, Open { file, writing });
    }

    /// Takes `fd`, about to be closed, off the list, once nothing is written to its stream any more.
    fn remove(&self, fd: c_int) {
        loop {
            // (under one lock with the look: nobody starts to write it in between)
            let mut held = self.lock();
            if !held.open.get(&fd).is_some_and(|o| o.writing) {
                held.open.remove(&fd);
                return;
            }
            drop(held);
            // (not a wait for a lock: the program may take its time, FR42)
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    }

    /// spec 044 FR46: the session ended: lets go of what it has open. What its C streams buffer is
    /// written first (`written`), as `exit` writes it ([`crate::stop::Stop::writes_streams`]), but for a stream one of
    /// its threads holds.
    pub(crate) fn let_go(&self, written: bool) {
        let mut streams = Vec::new();
        if written {
            let mut held = self.lock();
            for (&fd, o) in &mut held.open {
                if o.file != 0 && !o.writing {
                    o.writing = true;
                    streams.push((fd, o.file));
                }
            }
        }
        for (fd, file) in streams {
            // SAFETY: a C stream noted here is open: its owner takes it out before it closes it, and
            // not while it is written.
            unsafe { flush(file as *mut c_void) };
            if let Some(o) = self.lock().open.get_mut(&fd) {
                o.writing = false;
            }
        }
        let mut held = self.lock();
        if !std::mem::replace(&mut held.gone, true) {
            held.open.keys().for_each(|&fd| point_at_null(fd));
        }
    }
}

/// Whose each noted descriptor is. Its lock is held for a look and no longer, by no one who holds
/// a session's.
static OWNERS: Mutex<Option<HashMap<c_int, Arc<OpenFiles>>>> = Mutex::new(None);
/// How many entries [`OWNERS`] has.
static COUNT: AtomicUsize = AtomicUsize::new(0);

/// Sets up a process that will run sessions.
pub(crate) use slean_os::descriptors::prepare;

/// `f` on whose each descriptor is.
fn owners<R>(f: impl FnOnce(&mut HashMap<c_int, Arc<OpenFiles>>) -> R) -> R {
    let mut owners = OWNERS.lock().unwrap_or_else(|e| e.into_inner());
    f(owners.get_or_insert_default())
}

/// The session bound to this thread opened `fd`, with the C stream `file` over it or none.
pub(crate) fn note(fd: c_int, file: *mut libc::FILE) {
    if let Some(s) = crate::session::current().filter(|s| s.stop().ends_alone()) {
        s.open_files().insert(fd, file as usize);
    }
}

/// The descriptor `fd` is about to be closed.
pub(crate) fn forget(fd: c_int) {
    if COUNT.load(Ordering::Acquire) != 0
        && let Some(files) = owners(|o| o.remove(&fd))
    {
        COUNT.fetch_sub(1, Ordering::Release);
        files.remove(fd);
    }
}

/// The C stream `file` is about to be closed.
///
/// # Safety
/// `file` is an open C stream.
pub(crate) unsafe fn forget_file(file: *mut libc::FILE) {
    if COUNT.load(Ordering::Acquire) != 0 {
        // SAFETY: an open C stream (the caller's contract).
        forget(unsafe { crate::io::fd_of(file) });
    }
}

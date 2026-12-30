//! Whether a process is the one that began something, or came out of that one by a `fork` and goes on: it has the same memory, the same open files, and none of the other threads. A
//! process's number doesn't tell: a new namespace gives out the same ones again, and a number is another process's once its own has ended.

/// Something that a process has and that isn't there in one that comes out of it.
pub struct Mark(imp::Mark);

impl Mark {
    /// The calling process's. `None` where the system can't say it.
    pub fn new() -> Option<Mark> {
        imp::Mark::new().map(Mark)
    }

    /// Whether this is the process that made it. For a signal's handler, too.
    pub fn is_there(&self) -> bool {
        self.0.is_there()
    }
}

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

/// A page of memory that's zeros in each process that comes out of this one, however it was made (`MADV_WIPEONFORK`, Linux 4.14).
#[cfg(target_os = "linux")]
mod imp {
    use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

    pub struct Mark(usize);

    impl Mark {
        pub fn new() -> Option<Mark> {
            let len = crate::page_size();
            let mark = Mark(crate::pages::new(len)?);
            // SAFETY: the page is its own. Nothing changes in this process.
            let is_told =
                unsafe { libc::madvise(mark.0 as *mut _, len, libc::MADV_WIPEONFORK) == 0 };
            mark.word().store(1, Relaxed);
            is_told.then_some(mark)
        }

        fn word(&self) -> &AtomicU8 {
            // SAFETY: the page is this one's until it's dropped.
            unsafe { &*(self.0 as *const AtomicU8) }
        }

        pub fn is_there(&self) -> bool {
            self.word().load(Relaxed) == 1
        }
    }

    impl Drop for Mark {
        fn drop(&mut self) {
            // SAFETY: the page is its own, and nobody has it any more.
            unsafe { crate::pages::free(self.0, crate::page_size()) };
        }
    }
}

/// How many times `fork` was called on the way from the process that began to this one: the C library calls a function of this in each new process. (macOS has no other way to start one that goes on.)
#[cfg(target_os = "macos")]
mod imp {
    use core::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    static FORKS: AtomicUsize = AtomicUsize::new(0);

    unsafe extern "C" fn in_the_new_one() {
        FORKS.fetch_add(1, SeqCst);
    }

    pub struct Mark(usize);

    impl Mark {
        pub fn new() -> Option<Mark> {
            // (two that ask at once may both say it: it's counted twice then, at each `fork`)
            static NOTED: crate::objects::Kept<bool> = crate::objects::Kept::new();
            // SAFETY: a function that adds to a number.
            let noted = *NOTED
                .get(|| unsafe { libc::pthread_atfork(None, None, Some(in_the_new_one)) == 0 });
            noted.then(|| Mark(FORKS.load(SeqCst)))
        }

        pub fn is_there(&self) -> bool {
            self.0 == FORKS.load(SeqCst)
        }
    }
}

/// No process comes out of another one there.
#[cfg(windows)]
mod imp {
    pub struct Mark;

    impl Mark {
        pub fn new() -> Option<Mark> {
            Some(Mark)
        }

        pub fn is_there(&self) -> bool {
            true
        }
    }
}

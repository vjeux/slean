//! What a process that comes out of this one by a `fork` finds, and goes on with (spec 010 FR126, spec 003 FR33): the same memory, and of all threads the one alone that forked. A lock that another one had at that
//! moment would stay locked there for good, and what another one was in the middle of changing would stay as it was. So whoever forks takes the locks of the heap, and of what's made to stay, before, and each of
//! the two processes gives them back, as the C library does with those of its own heap.
//!
//! **One order for all of them,** the one in [`before`]: nobody waits for one of these locks while he has one that comes later. (Of the heap's: [`crate::alloc::before_a_fork`].) So it's one call for all, where
//! else the C library would go by who asked first.
//!
//! **Whoever else has something called around each `fork`** may use the heap for it, if he said so once there was one: the C library calls what's there before a `fork` in the other order than it was told of it,
//! and is told of this as the first heap begins. So this comes last before the `fork`, and first after it.

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

/// Whether the C library calls these. (No `Once`: a process that comes out of this one while another thread is in there would wait for that one for ever.)
static ARE_CALLED: AtomicBool = AtomicBool::new(false);

/// Has the C library call these around each `fork` from now on. Before anybody has one of the locks, and nobody who has one is the first here ([`slean_os::fork::around`]).
pub(crate) fn are_known() {
    if !ARE_CALLED.load(SeqCst) && slean_os::fork::around(before, after, in_the_new_process) {
        ARE_CALLED.store(true, SeqCst);
    }
}

thread_local! {
    /// Whether the calling thread forks the process now, with all of these locks.
    static FORKS: Cell<bool> = const { Cell::new(false) };
}

extern "C" fn before() {
    // (Each of the three may be called twice, one after the other: two threads that begin at once both ask for them. And a signal's handler may have come in the middle of the heap: what it forks can only become
    // another program, and nothing here is asked for that.)
    if crate::alloc::locked_here() || FORKS.replace(true) {
        return;
    }
    // (whoever asked for this may not have said so yet, and this thread may begin a heap here: some C libraries would wait for this very `fork`, if they were asked again)
    ARE_CALLED.store(true, SeqCst);
    // (what's read once is read by then: whoever finds another thread at it waits for that one)
    crate::alloc::read_settings();
    #[cfg(feature = "runtime")]
    crate::given::before_a_fork();
    crate::making::before_a_fork();
    // (last, and given back first: the others take memory)
    crate::alloc::before_a_fork();
}

extern "C" fn after() {
    if FORKS.replace(false) {
        crate::alloc::after_a_fork();
        crate::making::after_a_fork();
        #[cfg(feature = "runtime")]
        crate::given::after_a_fork();
    }
}

extern "C" fn in_the_new_process() {
    if FORKS.replace(false) {
        crate::alloc::after_a_fork();
        crate::making::in_the_new_process();
        #[cfg(feature = "runtime")]
        crate::given::in_the_new_process();
    }
}

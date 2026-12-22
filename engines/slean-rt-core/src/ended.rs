//! spec 044 FR47: what the sessions that ended leave, until it is freed.
//!
//! A session is freed where its last task ends, under the task manager's lock. What it leaves is a module's
//! whole environment: freeing it there would hold up every task of the process, and for good where it frees
//! a promise, which takes that lock. A thread of its own frees it, and the threads that run modules
//! help it ([`free_one`]) when more sessions end than it can free.

use crate::lean::{lean_dec, lean_object};
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use slean_base::sync::{Arc, Condvar, Mutex, OnceLock};
use std::any::Any;
use std::collections::{HashMap, VecDeque};

/// What a session held when it was freed.
pub(crate) struct Left {
    pub(crate) id: u64,
    /// References to objects: its own cells, what was handed to it, its streams.
    pub(crate) objects: Vec<usize>,
    /// What its locals keep.
    pub(crate) locals: HashMap<usize, Arc<dyn Any + Send + Sync>>,
    /// spec 044 FR51: where its memory came from.
    pub(crate) heaps: crate::alloc::SessionHeaps,
    /// [`crate::session::Session::freed`].
    pub(crate) freed: Arc<AtomicU64>,
}

impl Left {
    /// Frees it, and what other crates keep for the session ([`on_session_end`]).
    fn free(self) {
        let held = self.heaps.held() as u64;
        {
            let mut last = HELD.lock().unwrap_or_else(|e| e.into_inner());
            if last.len() == HELD_BY_LAST {
                last.pop_front();
            }
            last.push_back(held);
        }
        if let Some(forget) = FORGET.get() {
            forget(self.id);
        }
        release(self.objects);
        drop(self.locals);
        // (after all that is in them)
        drop(self.heaps);
        self.freed.store(held + 1, Ordering::Release);
        TO_FREE.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Releases references that a session held.
pub(crate) fn release(objects: Vec<usize>) {
    for o in objects.into_iter().filter(|&o| o != 0) {
        // SAFETY: a reference that the session held, taken out of it once and released once.
        unsafe { lean_dec(o as *mut lean_object) };
    }
}

/// What each of the last [`HELD_BY_LAST`] sessions that ended held at its end, in bytes ([`last_sizes`]).
static HELD: Mutex<VecDeque<u64>> = Mutex::new(VecDeque::new());
const HELD_BY_LAST: usize = 64;

/// spec 044 FR52: what the last sessions that ended held at their end, in bytes of small blocks.
pub fn last_sizes() -> Vec<u64> {
    let held = HELD.lock().unwrap_or_else(|e| e.into_inner());
    held.iter().copied().collect()
}

/// The sessions to free, the first to end first.
static ENDED: Mutex<VecDeque<Left>> = Mutex::new(VecDeque::new());
static ONE_ENDED: Condvar = Condvar::new();

/// How many ended and aren't freed yet ([`to_free`]).
static TO_FREE: AtomicUsize = AtomicUsize::new(0);

/// spec 044 FR47: how many of the process's sessions ended and aren't freed yet.
pub fn to_free() -> usize {
    TO_FREE.load(Ordering::Acquire)
}

/// How many wait for the thread that frees them before others help it.
const WAITING: usize = 2;

/// What other crates forget of a session when it is freed ([`on_session_end`]).
static FORGET: OnceLock<fn(u64)> = OnceLock::new();

/// spec 044 OQ2: `forget` runs with a session's id once nothing runs its work any more: its runner dropped it
/// and its last task ended (the IR interpreter's values and environment kept for the session,
/// `slean_ir::interp::forget_session`). Set once, before any session runs.
pub fn on_session_end(forget: fn(u64)) {
    let _ = FORGET.set(forget);
}

/// A session was freed: what it left is freed soon.
pub(crate) fn keep(left: Left) {
    static FREEING: OnceLock<()> = OnceLock::new();
    FREEING.get_or_init(|| {
        let _ = std::thread::Builder::new()
            .name("session-forget".into())
            .spawn(|| {
                // (freeing wants no memory of a machine that has none left)
                crate::alloc::settle();
                loop {
                    let mut ended = ENDED.lock().unwrap_or_else(|e| e.into_inner());
                    let left = loop {
                        match ended.pop_front() {
                            Some(left) => break left,
                            None => {
                                ended = ONE_ENDED.wait(ended).unwrap_or_else(|e| e.into_inner())
                            }
                        }
                    };
                    drop(ended);
                    left.free();
                }
            });
    });
    TO_FREE.fetch_add(1, Ordering::AcqRel);
    let mut ended = ENDED.lock().unwrap_or_else(|e| e.into_inner());
    ended.push_back(left);
    drop(ended);
    ONE_ENDED.notify_one();
}

/// spec 044 FR47: frees a session that ended when more than [`WAITING`] of them wait: whether it did. What a
/// thread that ran a module does, bound to no session, while there are any, once the module's
/// answer is given and before it runs another. One thread freed them all: a cold build of Mathlib on
/// 176 cores ended modules faster than that, and after 80 s held 40 GB of 1,100 of them.
pub fn free_one() -> bool {
    let mut ended = ENDED.lock().unwrap_or_else(|e| e.into_inner());
    let left = if ended.len() > WAITING {
        ended.pop_front()
    } else {
        None
    };
    drop(ended);
    left.map(Left::free).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::session::{Session, SessionLocal, bound};

    /// spec 044 FR47: the sessions that end while the thread that frees them is busy don't pile up: the
    /// threads that ran them help, and hold no session while they do.
    #[test]
    fn ended_sessions_are_freed_as_fast_as_they_end() {
        static FREED: AtomicUsize = AtomicUsize::new(0);
        static BOUND: AtomicUsize = AtomicUsize::new(0);
        /// The first one freed takes until this is let go.
        static BUSY: Mutex<()> = Mutex::new(());
        #[derive(Default)]
        struct Counted;
        impl Drop for Counted {
            fn drop(&mut self) {
                BOUND.fetch_add(usize::from(bound()), Ordering::SeqCst);
                if FREED.fetch_add(1, Ordering::SeqCst) == 0 {
                    drop(BUSY.lock());
                }
            }
        }
        static KEEPS: SessionLocal<Counted> = SessionLocal::new();
        let run = || drop(Session::new().run(|| KEEPS.get()));
        let freed = |n: usize| {
            for _ in 0..2000 {
                if FREED.load(Ordering::SeqCst) == n {
                    return;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            panic!("{n} sessions should be freed, {FREED:?} are");
        };
        let busy = BUSY.lock();
        run();
        freed(1);
        for _ in 0..10 {
            run();
        }
        while free_one() {}
        // (another test's session may wait too)
        assert!(FREED.load(Ordering::SeqCst) >= 1 + 10 - WAITING);
        drop(busy);
        freed(1 + 10);
        assert_eq!(BOUND.load(Ordering::SeqCst), 0, "freed in a session");
    }
}

//! spec 044 FR47: what the sessions that ended leave, until it is freed.
//!
//! A session is freed where its last task ends, under the task manager's lock. What it leaves is a module's
//! whole environment: freeing it there would hold up every task of the process, and for good where it frees
//! a promise, which takes that lock. And it lets go of most of it before that, once its run is over
//! (`Session::release`), which whoever waits for the module's answer would wait for. A thread of its own frees
//! it all, and the threads that run modules help it ([`free_one`]) when more sessions end than it can free.

use crate::lean::{lean_dec, lean_object};
use slean_base::regions::Kept;
use slean_base::sync::{Arc, Condvar, Mutex, OnceLock, PoisonError};
use std::any::Any;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};

/// What a session held when it let go of it, or was freed.
#[derive(Default)]
pub(crate) struct Left {
    /// The session, if it was freed.
    pub(crate) id: Option<u64>,
    /// Its own cells, what was handed to it, and what its tasks held.
    pub(crate) objects: Vec<Kept<Objects>>,
    /// Its streams, which the runtime made itself: nothing that they lead to lies in a region. So they always go, and with each of them an open file: a build whose modules
    /// free regions would have three more for each module else, until the system gives no more.
    pub(crate) streams: Vec<Objects>,
    /// What its locals keep.
    pub(crate) locals: HashMap<usize, Arc<dyn Any + Send + Sync>>,
    /// spec 044 FR58: the threads that ran something of it: what's freed here lies in their heaps.
    pub(crate) workers: RanOn,
}

/// References to objects of Lean's, 0 for none. All that these lead to is read as they go, the names in a module's file, too: so they're [`Kept`], and forgotten where a region was freed since
/// their session began (spec 003 FR17).
pub(crate) struct Objects(pub(crate) Vec<usize>);

impl Drop for Objects {
    fn drop(&mut self) {
        for o in self.0.drain(..).filter(|&o| o != 0) {
            // SAFETY: a reference that the session held, taken out of it once and released once.
            unsafe { lean_dec(o as *mut lean_object) };
        }
    }
}

/// spec 044 FR58: who did something of a run: the task manager's workers, by number, and the threads of the desks (spec 010 FR116).
#[derive(Clone, Default)]
pub(crate) struct RanOn {
    pub(crate) of_tasks: BTreeSet<usize>,
    pub(crate) of_desks: BTreeSet<slean_base::desks::Told>,
}

/// spec 044 FR58: a run, as those have it who remember some of it: itself until it's over, and each worker of the task manager that ran something of
/// it last, until that lets go. Whoever does so last hands in what the run left: so all of it is freed when the workers are told to give it back.
#[derive(Default)]
pub(crate) struct Share {
    is_over: AtomicBool,
    left: Mutex<Left>,
}

impl Share {
    pub(crate) fn is_over(&self) -> bool {
        self.is_over.load(Ordering::Acquire)
    }
    /// The run is over.
    pub(crate) fn ends(&self) {
        self.is_over.store(true, Ordering::Release);
    }
    /// The run left this, too.
    pub(crate) fn takes(&self, left: Left) {
        let mut all = self.left.lock().unwrap_or_else(PoisonError::into_inner);
        all.id = all.id.or(left.id);
        all.objects.extend(left.objects);
        all.streams.extend(left.streams);
        all.locals.extend(left.locals);
        all.workers.of_tasks.extend(left.workers.of_tasks);
        all.workers.of_desks.extend(left.workers.of_desks);
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        let left = self.left.get_mut().unwrap_or_else(PoisonError::into_inner);
        keep(std::mem::take(left));
    }
}

impl Left {
    /// Frees it, and what other crates keep for the session ([`on_session_end`]).
    fn free(self) {
        drop(self.objects);
        drop(self.streams);
        drop(self.locals);
        if let Some(forget) = FORGET.get() {
            forget(self.id);
        }
        crate::task::tell_workers(&self.workers.of_tasks, crate::task::GIVES_BACK);
        self.workers.of_desks.iter().for_each(|t| t.lets_go());
    }
}

/// What is to be freed, the first to end first.
static ENDED: Mutex<VecDeque<Left>> = Mutex::new(VecDeque::new());
static ONE_ENDED: Condvar = Condvar::new();

/// How many wait for the thread that frees them before others help it.
const WAITING: usize = 2;

/// What other crates forget of a session when it is freed ([`on_session_end`]).
static FORGET: OnceLock<fn(Option<u64>)> = OnceLock::new();

/// spec 044 OQ2, FR47: `forget` runs each time that something which a session left has been freed: with the session's id once nothing runs its
/// work any more (its runner dropped it, and its last task ended), and what it held itself is gone; without one after that of a run that's over, or
/// something of a session's that others had longer ([`free_elsewhere`]). So whoever keeps something for as long as somebody else has it looks once
/// more then (the IR interpreter's values and environments; what the kernel knows of these; the maps of imports, spec 012 FR18). Set once, before any
/// session runs.
pub fn on_session_end(forget: fn(Option<u64>)) {
    let _ = FORGET.set(forget);
}

/// A session ended: what it left is freed soon.
pub(crate) fn keep(left: Left) {
    static FREEING: OnceLock<()> = OnceLock::new();
    FREEING.get_or_init(|| {
        let _ = slean_base::thread::Builder::new()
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
    let mut ended = ENDED.lock().unwrap_or_else(|e| e.into_inner());
    ended.push_back(left);
    drop(ended);
    ONE_ENDED.notify_one();
}

/// `what`, which holds objects of Lean's, is freed soon, by another thread: for one that has something to do that others may wait for. (Freeing
/// a promise can run Lean code.)
pub fn free_elsewhere(what: Arc<dyn Any + Send + Sync>) {
    keep(Left {
        locals: HashMap::from([(0, what)]),
        ..Left::default()
    });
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
    use core::sync::atomic::{AtomicUsize, Ordering};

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

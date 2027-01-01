//! spec 010 FR101: what a `lean` has to say of the commands that are done is said before it ends.
//!
//! One thread says what the commands have to say, each once it's done, and others elaborate those below meanwhile. A command
//! that ends the process (`IO.Process.exit`, a number that no machine holds) may do so before that thread has woken up for
//! the one above, whose messages were lost then: in a few of a hundred runs on a busy machine. So whoever ends the process or
//! a session tells that thread first, and waits until it says that all is said, a second at most: it alone knows what's still to be said.

use crate::frame::{Borrowed, FromC as _};
use crate::lean::b_lean_obj_arg;
use crate::mutex::thread_token;
use crate::session::Session;
use crate::task_queue::Queue;
use slean_base::sync::{Arc, Mutex, MutexGuard, TryLockError};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// How long an end waits at most: the thread that reports may wait for what the one that ends the process holds, or for
/// whoever reads the output.
const AT_MOST: Duration = Duration::from_secs(1);
/// How long it waits before it looks again.
const A_WHILE: Duration = Duration::from_micros(50);

/// A thread that reports.
struct One {
    /// Which one it is ([`thread_token`]).
    token: u64,
    thread: std::thread::Thread,
    /// Whether the end comes: it's to wait for nothing any more.
    told: AtomicBool,
    /// The queue in which it's counted for it how often a task comes to rest, once it has asked whether any goes on.
    counts: Mutex<Option<Arc<Queue>>>,
}

/// The threads that report for the process, or for a session.
#[derive(Default)]
pub(crate) struct Reports {
    threads: Mutex<Vec<Arc<One>>>,
    /// How many of its tasks end it, a worker's or one with a thread of its own: they give nobody a value any more.
    ending: AtomicUsize,
}

static OF_THE_PROCESS: Reports = Reports {
    threads: Mutex::new(Vec::new()),
    ending: AtomicUsize::new(0),
};

/// Those of `session`, or of the process.
fn of(session: Option<&Session>) -> &Reports {
    session.map_or(&OF_THE_PROCESS, Session::reports)
}

impl Reports {
    fn with<R>(&self, f: impl FnOnce(&mut Vec<Arc<One>>) -> R) -> R {
        f(&mut self.threads.lock().unwrap_or_else(|e| e.into_inner()))
    }

    /// Tells the others than the calling thread that the end comes: whether there's one. (It waits for nothing and allocates nothing:
    /// this may run in a signal handler, or with a lock held that others come for. Where the lock is taken, somebody begins or is
    /// done.)
    fn tells(&self) -> bool {
        let all = match self.threads.try_lock() {
            Ok(all) => all,
            Err(TryLockError::Poisoned(e)) => e.into_inner(),
            Err(TryLockError::WouldBlock) => return true,
        };
        let me = thread_token();
        let mut others = all.iter().filter(|one| one.token != me).peekable();
        let is_one = others.peek().is_some();
        for one in others {
            if !one.told.swap(true, Ordering::AcqRel) {
                one.thread.unpark();
            }
        }
        is_one
    }
}

/// The calling thread reports what a `lean` has to say until this is dropped: whoever ends the process, or the session that's
/// bound here, waits for it.
pub struct Reporting {
    session: Option<Arc<Session>>,
    one: Arc<One>,
    /// How many tasks had come to rest as it was told last that none goes on.
    rest: Cell<Option<u64>>,
    _if_left: slean_base::scoped::IfLeft,
}

impl Reporting {
    pub fn begins() -> Reporting {
        let session = crate::session::current();
        let one = Arc::new(One {
            token: thread_token(),
            thread: std::thread::current(),
            told: AtomicBool::new(false),
            counts: Mutex::default(),
        });
        of(session.as_deref()).with(|all| all.push(one.clone()));
        let (s, left) = (session.clone(), one.clone());
        Reporting {
            session,
            one,
            rest: Cell::new(None),
            _if_left: slean_base::scoped::if_left(move || is_done(s.as_deref(), &left)),
        }
    }

    /// Waits for the task `t`, whose value is the next to be said: whether it has one. `false` when the end comes before.
    ///
    /// # Safety
    /// `t` is a live task object.
    pub unsafe fn has_more(&self, t: b_lean_obj_arg) -> bool {
        // SAFETY: a live task (the caller's contract), borrowed for the call.
        unsafe { Borrowed::from_c(t) }.has_a_value_unless(&[&self.one.told])
    }

    /// [`Reporting::has_more`], which returns `None` where the task has no value and nobody goes on who could give it one (spec 010 FR128): each task of the session has ended, or sleeps until another one wakes it.
    ///
    /// # Safety
    /// `t` is a live task object.
    pub unsafe fn has_more_while_somebody_goes_on(&self, t: b_lean_obj_arg) -> Option<bool> {
        // SAFETY: the caller's contract.
        unsafe { self.has_more_until_a_rest(t, None) }
    }

    /// The same where it was told `None` and could do nothing about that: so it isn't told once more of what was so then, but waits until the task has its value, or another one has come to rest
    /// since then (or the same one again) and nobody goes on. None that did meanwhile is missed, whatever this thread was at.
    ///
    /// # Safety
    /// `t` is a live task object.
    pub unsafe fn has_more_at_the_next_rest(&self, t: b_lean_obj_arg) -> Option<bool> {
        // SAFETY: the caller's contract.
        unsafe { self.has_more_until_a_rest(t, self.rest.get()) }
    }

    /// # Safety
    /// `t` is a live task object.
    unsafe fn has_more_until_a_rest(&self, t: b_lean_obj_arg, after: Option<u64>) -> Option<bool> {
        // SAFETY: a live task (the caller's contract), borrowed for the call.
        let task = unsafe { Borrowed::from_c(t) };
        let Some(queue) = crate::task::queue_of(self.session.as_ref()) else {
            // (each task runs as it's made: what has no value now has none until this thread gives it one)
            return task.has_its_value().then_some(true);
        };
        self.one.counts_rests(&queue);
        let (has_one, rest) =
            task.has_a_value_while_somebody_goes_on(&self.one.told, &queue, after);
        if has_one || self.one.told.load(Ordering::Acquire) || queue.is_left() {
            return Some(has_one);
        }
        self.rest.set(rest);
        None
    }

    /// The end comes, and what stands behind the task `t` was there before it: waits for `t`, too, a linter's of a command further up, as
    /// long as somebody works who may give it its value, and until the session has ended (whoever ends it doesn't wait for ever): whether it has one.
    ///
    /// # Safety
    /// `t` is a live task object.
    pub unsafe fn has_this_yet(&self, t: b_lean_obj_arg) -> bool {
        // SAFETY: a live task (the caller's contract), borrowed for the call.
        let task = unsafe { Borrowed::from_c(t) };
        loop {
            if self.has_ended() {
                return false;
            }
            // (in this order: a task gives its value before it's done)
            let ending = of(self.session.as_deref()).ending.load(Ordering::Acquire);
            let work = crate::task::at_work(self.session.as_ref()) > ending;
            if task.has_its_value() || !work {
                return task.has_its_value();
            }
            std::thread::sleep(A_WHILE);
        }
    }

    /// All is said that is to be said before the end: returns once the session has ended. Where it's the process
    /// that ends, it never does.
    pub fn the_end_comes(self) {
        // (whoever ends it needn't wait any more)
        is_done(self.session.as_deref(), &self.one);
        while !self.has_ended() {
            std::thread::sleep(A_WHILE);
        }
    }

    /// Whether the session that it's for has ended: what's said from now on goes nowhere.
    fn has_ended(&self) -> bool {
        let of = self.session.as_ref();
        of.is_some_and(|s| s.stop().gone())
    }
}

/// Nobody waits for `one` any more.
fn is_done(session: Option<&Session>, one: &Arc<One>) {
    of(session).with(|all| all.retain(|o| !Arc::ptr_eq(o, one)));
    if let Some(queue) = one.counts().take() {
        queue.counts_no_rests();
    }
}

impl One {
    fn counts(&self) -> MutexGuard<'_, Option<Arc<Queue>>> {
        self.counts.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// From now on it's counted in the queue how often a task comes to rest, until this one is done.
    fn counts_rests(&self, queue: &Arc<Queue>) {
        let mut counts = self.counts();
        if counts.is_none() {
            queue.counts_rests();
            *counts = Some(queue.clone());
        }
    }
}

impl Drop for Reporting {
    fn drop(&mut self) {
        is_done(self.session.as_deref(), &self.one);
    }
}

/// Called before the calling thread ends the process or its session, or says why it does: waits until what the commands above
/// have to say is said, [`AT_MOST`] so long. For a signal handler too.
pub(crate) fn before_the_end() {
    let reports = of(crate::stop::session_here());
    if crate::task::runs_one() {
        reports.ending.fetch_add(1, Ordering::AcqRel);
    }
    let begun = Instant::now();
    while reports.tells() && begun.elapsed() < AT_MOST {
        std::thread::sleep(A_WHILE);
    }
}

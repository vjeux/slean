//! Tasks and promises: Lean's task manager (a priority queue of tasks run by a pool of worker
//! threads, plus dedicated threads for priorities above `LEAN_MAX_PRIO`), ported from the
//! `task_manager` of `src/runtime/object.cpp` (Lean 4, Apache 2.0). Without a task manager
//! (`lean_init_task_manager_using(0)`), tasks run immediately, as in Lean.

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::lean::*;
use crate::session::Session;
use core::cell::{Cell, RefCell, UnsafeCell};
use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU32, Ordering, fence};
use slean_base::hash::table::{FxBuildHasher, FxHashMap};
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::{Duration, Instant};

/// See `Task.Priority.max`.
const LEAN_MAX_PRIO: u32 = 8;
const LEAN_SYNC_PRIO: u32 = u32::MAX;

// What an unfinished task's `m_deleted` says (0: it is alive).
/// It is dead (its last reference gone); the queue or list it is in frees it.
const DELETED: u8 = 1;
/// spec 044 FR39: its session ended and it never runs ([`abandon_tasks`]); it is still in the list of
/// the task it waits for.
const ABANDONED: u8 = 2;
/// As [`ABANDONED`], and in no list any more: its last owner frees it.
const UNLINKED: u8 = 3;

/// spec 044 FR39: how many of the tasks left by sessions that ended run at once. Each has a thread to itself, which is
/// no part of the budget for work: nobody waits for the task, and it may never end.
const LEFT_OVER_AT_ONCE: u32 = 64;

/// spec 010 FR104: the names of the threads that run tasks, which a debugger, `top` and a panic's report say: a standard worker's, a
/// dedicated worker's, that of one for the tasks a session left, and that of one for what the event loop has for a session. (Linux keeps
/// 15 bytes of a name.)
const WORKER_S_NAME: &str = "lean-worker";
const DEDICATED_S_NAME: &str = "lean-dedicated";
const LEFT_OVER_S_NAME: &str = "lean-left-over";
const BESIDE_THE_LOOP_S_NAME: &str = "lean-uv-beside";

thread_local! {
    static CURRENT_TASK: Cell<*mut lean_task_object> = const { Cell::new(null_mut()) };
    /// The place of this thread among the task manager's standard workers ([`State::running`]), if it is one.
    static WORKER: Cell<usize> = const { Cell::new(usize::MAX) };
    /// spec 010 FR54: the continuation a `Task.bind` closure running on this thread returned null
    /// for (`task_bind_fn1`: its nested task is unfinished), which `run_task` takes under the
    /// manager's lock (owned).
    static BIND_CONT: Cell<*mut lean_object> = const { Cell::new(null_mut()) };
    /// spec 010 FR96: the task that this thread, a standard worker, took off the queue; null while it runs none.
    static TAKEN: Cell<*mut lean_task_object> = const { Cell::new(null_mut()) };
    /// spec 010 FR96: whether that task has ended, and this thread hands on what waited for it, after which it looks at the queue.
    static AT_THE_END: Cell<bool> = const { Cell::new(false) };
    /// spec 010 FR96: what it has handed on so, which it queues when it looks there.
    static KEPT: RefCell<Vec<Kept>> = const { RefCell::new(Vec::new()) };
}

/// A task that can run, with its session.
type Kept = (*mut lean_task_object, Option<Arc<Session>>);

/// spec 010 FR100: a standard worker that has run a task rests, though something is queued, where that many others wait for the
/// manager's lock, which look there next: more of them only wait for each other. With 100 connections of `Std.Http` and 176
/// processors two do 14,500 requests a second and take 470 µs of processor time for each, four 16,300 and 520, eight 17,900 and
/// 620, any number 17,600 and 1,400.
const AT_THE_LOCK: u32 = 4;

/// spec 010 FR96: how long a standard worker that has just run a task, and finds none, looks on before it waits: the next one often
/// comes from the event loop or another worker within microseconds, and waking a thread takes longer. One worker at a time does.
const LOOKS_ON: Duration = Duration::from_micros(20);

/// Whether this thread is running a task's closure (a C++ exception thrown there escapes the
/// task manager's worker: `std::terminate`).
pub(crate) fn in_task() -> bool {
    CURRENT_TASK.with(|c| !c.get().is_null())
}

// The `unsafe` blocks of this file rely on these invariants, cited as T1-T5, and on `lean.h`'s
// object model (object.rs's O1-O4):
// T1. `TaskManager::state` is read and written only while `mutex` is held: `st()`'s `&mut State`
//     lives within such a span, never across an unlock. A function taking a `&mut Lock` is
//     called with it held and returns with it held.
// T2. `TASK_MANAGER` is set once, by `lean_init_task_manager_using` before any task exists, and
//     cleared by `lean_finalize_task_manager` after the workers exited. The manager itself is
//     never freed, so `tm()`'s `&'static` stays valid.
// T3. An unfinished task's `m_imp` belongs to whoever holds the task's lock ([`lock_of`]): its closure, its list of
//     dependents and `m_deleted` are read and written only under it, and so is `m_value`'s store: the end of a task
//     clears `m_imp`, then stores the value (Release), and writes nothing to the task after that. What is constant
//     (`m_prio`, `m_keep_alive`) and the atomic `m_canceled` are read without. `m_next_dep` belongs to the list that
//     the task is in: to whoever holds the lock of the task whose list it is, and to the thread that took the list when
//     that one ended or died. A task is in one list or one queue at most, or on the one thread that runs it, and that
//     one frees it if it's dead (`DELETED`). Readers load `m_value` with Acquire. A task holding its value is its
//     last owner's to free. One without is in its session's table, whose tasks [`abandon_tasks`] reads with all locks held:
//     it leaves the table with its lock held too, or while its session counts it among those that run, before it
//     is freed ([`free_dead`]).
// T4. Task, imp and promise cells are small objects of their `lean.h` layouts, each freed once
//     (`free_task`, `free_task_imp`, `deactivate_promise`).
// T5. A running task's imp stays live while its closure runs; `CURRENT_TASK` names that task on
//     the thread running it.
// T6. A thread that holds a task's lock takes neither another task's nor the manager's, and one that holds the manager's
//     takes no task's ([`abandon_tasks`] takes all tasks' locks, in their order). Neither is held where Lean code runs
//     or an object is released.
// That T3 and T4 hold for every order of the threads' steps is proved in proofs/TaskOwnership.lean, whose table names the
// functions here: a change of what a lock covers, or of who frees a task, is one of that table, too.

slean_base::noted! {
    pub(crate) fn note { task: cell(CURRENT_TASK), continuation: cell(BIND_CONT) }
}

/// spec 010 FR86: the locks of the unfinished tasks. Each task has one of them, by its address ([`lock_of`]).
static LOCKS: [OfTasks; LOCKS_OF_TASKS] =
    [const { OfTasks(Mutex::new(FxHashMap::with_hasher(FxBuildHasher))) }; LOCKS_OF_TASKS];
const LOCKS_OF_TASKS: usize = 256;

/// The lock of some tasks, with the threads that wait for one of them in [`TaskManager::wait_for`], by the task (its
/// address): a task's end wakes its own waiters only. Lean's C++ wakes every waiter at every task's end
/// (`m_task_finished_cv.notify_all()`), and slean's frontend finishes many small tasks: a main thread waiting for one
/// snapshot woke, took the lock and slept again for each of them.
#[repr(align(64))]
struct OfTasks(Mutex<Waiters>);
type Waiters = FxHashMap<usize, Vec<Arc<Waiter>>>;

/// The lock of the task `t`, taken.
fn lock_of(t: *mut lean_task_object) -> TaskLock {
    // (by all of the address: threads that do the same have their tasks at the same places of their pages)
    let hash = (t as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    // fits: its highest eight bits
    let of = &LOCKS[(hash >> 56) as usize % LOCKS_OF_TASKS];
    one_at_a_time(true);
    TaskLock(of.0.lock().unwrap_or_else(PoisonError::into_inner))
}

/// A task's lock, held, with those that wait for one of its tasks.
struct TaskLock(MutexGuard<'static, Waiters>);

impl Drop for TaskLock {
    fn drop(&mut self) {
        one_at_a_time(false);
    }
}

/// The calling thread takes a task's lock or the manager's, or gives it back: in debug builds, whether it has no other
/// (T6).
#[inline(always)]
fn one_at_a_time(takes: bool) {
    #[cfg(debug_assertions)]
    {
        thread_local!(static HOLDS: Cell<bool> = const { Cell::new(false) });
        assert!(HOLDS.replace(takes) != takes, "two locks at once (T6)");
    }
    let _ = takes;
}

struct TaskPtr(*mut lean_task_object);
// SAFETY: hands a queued task to the dedicated thread that runs it; T3 governs its fields.
unsafe impl Send for TaskPtr {}

struct State {
    std_workers: Vec<slean_base::thread::JoinHandle<()>>,
    /// How many of them are past their last task.
    std_workers_past: usize,
    /// What each standard worker runs.
    running: Vec<Option<Running>>,
    /// Those started whose thread doesn't run yet.
    starting_std_workers: u32,
    /// spec 010 FR96: how many standard workers look at the queue next, besides those that start: those woken that haven't the lock
    /// yet, and one that looks on. While there's one, nobody is woken for what is queued; that none of it is left lying so is
    /// proved (proofs/TaskWakeups.lean).
    coming: u32,
    /// Whether one of them looks on ([`LOOKS_ON`]).
    looks_on: bool,
    /// The worker woken with the lock held now: it's told when that is given back ([`Lock::unlock`]).
    woken: Option<Arc<Park>>,
    idle_std_workers: u32,
    /// The standard workers the manager was made with (`LEAN_NUM_THREADS`), and how many of the running tasks
    /// count among those ([`Seat::Taken`]).
    seats: u32,
    seats_taken: u32,
    num_dedicated_workers: u32,
    /// How many tasks are queued ([`OfSession::lines`]).
    queues_size: u32,
    /// spec 010 FR83: by priority, the lines of all sessions that one more task may run of, by whose turn it is: the first one's first
    /// task is the next to run. Where a line stands goes by what its session's tasks do, so it's kept as that changes
    /// ([`State::change`]): looked for among a hundred modules' for each task, it was half of the time that the manager's lock was held.
    turns: [BTreeMap<Turn, Whose>; LEAN_MAX_PRIO as usize + 1],
    /// The modules' tasks that have a seat, by since when: the first one has run the longest ([`State::next`]).
    seated: BTreeSet<(Instant, usize)>,
    /// How many of the modules' tasks run without a seat because they took too long ([`Seat::Long`]).
    long: u32,
    /// How many tasks were ever queued.
    queued: u64,
    /// spec 010 FR83: the round of the task taken last.
    round: u64,
    /// What the tasks of each session do that has any running or queued, by its number.
    of_sessions: hashbrown::HashMap<u64, OfSession>,
    /// The idle standard worker that waits on `queue_cv` for what is queued to become runnable, if there is one. The others
    /// that may take none are on the idle stack.
    looker: Option<Looker>,
    /// spec 010 FR37: the idle standard workers waiting for a task, the most recently idle last
    /// (by their parks' `rank`).
    idle_stack: VecDeque<Arc<Park>>,
    /// spec 010 FR37: the ranks of the hottest and of the coldest worker that ever went idle ([`Park::rank`]).
    idle_ranks: (i64, i64),
    /// spec 010 FR47: the tasks that wait in [`blocking`] without a seat, at most `seats`.
    lent: u32,
    /// spec 010 FR77: how many workers stock Lean has for the tasks of no session, when they are a `lean`'s.
    own_workers: Option<u32>,
    /// Since when what runs holds back the queued tasks: since the last one was taken, or the first one queued.
    held_back_since: Instant,
    /// spec 044 FR39: the queued tasks of sessions that ended, which `leftover_threads` threads of their
    /// own run ([`TaskManager::leave_over`]).
    leftovers: VecDeque<*mut lean_task_object>,
    leftover_threads: u32,
    /// spec 044 FR44: what each session, by its number, still has to run in place of the event loop's
    /// thread, and what the process's own code has, by 0; a thread for each does
    /// ([`TaskManager::run_beside_the_loop`]).
    beside_the_loop: Vec<(u64, VecDeque<*mut lean_task_object>)>,
}

/// How long the standard worker that looks after the queue waits before it looks again by itself.
struct Looker {
    /// Whether the clock allows one more task then ([`State::next`]).
    timed: bool,
    /// Whether it was told to look now.
    told: bool,
    until: Option<Instant>,
}

/// A thread that waits for a task ([`TaskManager::wait_for`]).
struct Waiter {
    thread: std::thread::Thread,
    /// The standard worker that it is, if its task gave up its seat for the wait, and how that ran before.
    before: Option<(usize, Seat)>,
    /// The task it waited for is done, and its own runs as before: whoever ended that one said so for it ([`State::back`]).
    over: AtomicBool,
}

/// A task that a standard worker runs.
struct Running {
    whose: Whose,
    seat: Seat,
    /// Since when it has its seat.
    since: Instant,
}

/// Whose a task is: the number of its session, 0 for none; and how many workers stock Lean has for the tasks of
/// that session, when it is a module's: the module's `lean` is a process of its own there, with a
/// worker for each processor of the machine, or as many as `-j` says. None for a program's tasks and
/// Lake's own, which the process's workers run in stock Lean too.
#[derive(Clone, Copy)]
struct Whose {
    session: u64,
    workers: Option<u32>,
}

/// Whether a running task counts among the `seats` that may run at once.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seat {
    Taken,
    /// It waits for another task (`Task.get`): stock Lean has one more worker for that time.
    Gets,
    /// It waits for something else ([`waiting`], [`blocking`]).
    Waits,
    /// spec 010 FR77: it held back the queued ones for too long ([`State::next`]).
    Long,
    /// spec 044 FR39: its session ended.
    Over,
}

/// What a session's tasks do, on standard workers and in the queues. (Changed by [`State::change`].)
#[derive(Default)]
struct OfSession {
    /// Those that run and that stock Lean counts against the session's workers: all but those that wait for another task.
    workers: u32,
    /// Those that compute: they have a seat, or none as they took too long.
    compute: u32,
    /// The first round that none of its queued tasks has.
    next_round: u64,
    /// Since when none of a module's tasks computes, which one did before ([`KEPT_FOR`]).
    idle_since: Option<Instant>,
    /// Those that are queued.
    lines: Vec<Line>,
}

impl OfSession {
    /// spec 010 FR77: whether stock Lean, which has `workers` for these tasks, would have one for one more of them.
    fn has_worker_left(&self, workers: Option<u32>) -> bool {
        // (the worker that asks runs none)
        workers.is_none_or(|n| self.workers < n)
    }

    /// When it's the turn of its line `l`, if one more of that may run.
    fn turn(&self, l: &Line) -> Option<Turn> {
        let first = l.tasks.front()?;
        self.has_worker_left(l.workers).then_some(Turn {
            compute: self.compute,
            round: first.round,
            number: first.number,
        })
    }
}

/// spec 010 FR83: when it's a line's turn: that of the session with the fewest tasks that compute comes first, and among those the one whose
/// first task has the lowest round, and was queued first. (No two tasks have one number, so no two lines have one turn.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Turn {
    compute: u32,
    round: u64,
    number: u64,
}

/// A task in a queue.
struct Queued {
    task: *mut lean_task_object,
    /// spec 010 FR83: when it's its turn. A session has one task in each round.
    round: u64,
    /// Its number among all that were ever queued.
    number: u64,
}

/// The queued tasks of a session, of one priority, in order, with how many workers stock Lean had for them when they were queued
/// ([`Whose`]): a module's shell starts before its code queues any, so that number doesn't change while they wait.
struct Line {
    prio: usize,
    workers: Option<u32>,
    /// (never none)
    tasks: VecDeque<Queued>,
}

/// A queued task: the first of a line, by its priority and whose it is.
struct Next {
    prio: usize,
    whose: Whose,
}

/// spec 010 FR83: how long a seat is kept for a module none of whose tasks computes any more.
const KEPT_FOR: Duration = Duration::from_millis(100);

/// spec 010 FR77: how long the queued tasks are held back until one more runs than there are seats, at first and at
/// most.
const HELD_BACK: Duration = Duration::from_secs(1);
const HELD_BACK_AT_MOST: Duration = Duration::from_secs(60);

impl State {
    /// One with `seats` for tasks, and none yet.
    fn new(seats: u32) -> State {
        State {
            std_workers: Vec::new(),
            std_workers_past: 0,
            running: Vec::new(),
            starting_std_workers: 0,
            coming: 0,
            looks_on: false,
            woken: None,
            idle_std_workers: 0,
            seats,
            seats_taken: 0,
            num_dedicated_workers: 0,
            queues_size: 0,
            turns: Default::default(),
            seated: Default::default(),
            long: 0,
            queued: 0,
            round: 0,
            of_sessions: hashbrown::HashMap::new(),
            looker: None,
            idle_stack: VecDeque::new(),
            idle_ranks: (0, 0),
            lent: 0,
            own_workers: None,
            held_back_since: Instant::now(),
            leftovers: VecDeque::new(),
            beside_the_loop: Vec::new(),
            leftover_threads: 0,
        }
    }

    /// `f` changes what the tasks of `session` do, and its lines go where they stand by that ([`State::turns`]).
    fn change<R>(&mut self, session: u64, f: impl FnOnce(&mut OfSession) -> R) -> R {
        let its = self.of_sessions.entry(session).or_default();
        for l in &its.lines {
            if let Some(turn) = its.turn(l) {
                self.turns[l.prio].remove(&turn);
            }
        }
        let r = f(its);
        for l in &its.lines {
            if let Some(turn) = its.turn(l) {
                let workers = l.workers;
                self.turns[l.prio].insert(turn, Whose { session, workers });
            }
        }
        r
    }

    /// `task`, of `whose`, is queued behind the others of its session's: in the round after theirs, or in this one.
    fn queue(&mut self, prio: usize, whose: Whose, task: *mut lean_task_object) {
        let Whose { session, workers } = whose;
        let its = self.of_sessions.entry(session).or_default();
        let round = its.next_round.max(self.round);
        its.next_round = round + 1;
        let queued = Queued {
            task,
            round,
            number: self.queued,
        };
        self.queued += 1;
        self.queues_size += 1;
        let is_its = |l: &&mut Line| l.prio == prio && l.workers == workers;
        match its.lines.iter_mut().find(is_its) {
            // (the line's turn goes by its first)
            Some(line) => line.tasks.push_back(queued),
            None => self.change(session, |its| {
                its.lines.push(Line {
                    prio,
                    workers,
                    tasks: VecDeque::from([queued]),
                });
            }),
        }
    }

    /// spec 010 FR77: whether stock Lean would have a worker for one more task of `whose`.
    fn has_worker_left(&self, whose: Whose) -> bool {
        let its = self.of_sessions.get(&whose.session);
        its.is_none_or(|its| its.has_worker_left(whose.workers))
    }

    /// spec 010 FR83: whether there's a seat for one more task of `session`. If not, how long until there is one, though
    /// nothing changes. A module one of whose tasks computes leaves a seat for each other one whose last task has just
    /// ended: that one may be about to queue the next, and what computes now may do so for minutes.
    fn has_seat(&self, session: u64) -> Result<(), Option<Duration>> {
        let taken = self.seats_taken;
        if taken >= self.seats {
            return Err(None);
        }
        // fits: the sessions of a process
        if taken + (self.of_sessions.len() as u32) < self.seats {
            return Ok(());
        }
        if self
            .of_sessions
            .get(&session)
            .is_none_or(|its| its.compute == 0)
        {
            return Ok(());
        }
        let now = Instant::now();
        let kept_for = |its: &OfSession| {
            let left = KEPT_FOR.checked_sub(now.saturating_duration_since(its.idle_since?))?;
            (!left.is_zero()).then_some(left)
        };
        let kept = self.of_sessions.values().filter_map(kept_for);
        let (kept, first) = kept.fold((0, None), |(n, first), left| {
            (n + 1, Some(first.map_or(left, |f: Duration| f.min(left))))
        });
        match taken + kept < self.seats {
            true => Ok(()),
            false => Err(first),
        }
    }

    /// Whether the worker that looks after the queue looks again, by itself, later than in `within`, when a queued task may
    /// run.
    fn looks_later(&self, within: Option<Duration>) -> bool {
        let at = within.map(|d| Instant::now() + d);
        let looks = self.looker.as_ref().map(|l| l.until);
        at.zip(looks)
            .is_some_and(|(at, until)| until.is_none_or(|until| until > at))
    }

    /// The queued task that a standard worker runs next, by priority, among those that stock Lean would have a worker for.
    /// One whose module has its workers already waits where it is: in stock Lean it holds up no other module's tasks, and
    /// none of Lake's.
    ///
    /// spec 010 FR83: of one priority, one of the session that has the fewest computing, and among those the one whose round
    /// comes first. In stock Lean each module has a queue and workers of its own, and what one queues doesn't keep the
    /// others' next tasks. In order, a chain of small tasks, each queued when the last one ends, waited behind all that
    /// the other modules had queued, each time.
    fn first(&self) -> Option<Next> {
        self.first_of(false)
    }

    /// [`State::first`], of a module's tasks alone when `modules` is true.
    fn first_of(&self, modules: bool) -> Option<Next> {
        let first_at = |prio: usize| {
            let mut whose = self.turns[prio].values();
            let whose = *whose.find(|w| !modules || w.workers.is_some())?;
            Some(Next { prio, whose })
        };
        (0..self.turns.len()).rev().find_map(first_at)
    }

    /// spec 010 FR77: the task that a standard worker runs now. If none, how long it waits before it asks again
    /// (none: until something changes). As many run at once as there are seats, besides those that
    /// wait. But a module's task may never end, and what is queued has to run all the same: when none was
    /// taken for some time, the module's task that has run the longest has no seat any more, or,
    /// where Lake's own tasks hold them all, a module's task runs beside those. That time doubles
    /// for each such task: what computes without an end holds up the others for a moment, and a
    /// build whose tasks take minutes each doesn't run ever more of them, each with its memory.
    fn next(&mut self) -> Result<Next, Option<Duration>> {
        let next = self.first().ok_or(None)?;
        let kept_for = match self.has_seat(next.whose.session) {
            Ok(()) => return Ok(next),
            Err(kept_for) => kept_for,
        };
        let longest = self.seated.first().map(|&(_, w)| w);
        // (Lake's own tasks keep their seats, as its process's workers in stock Lean: a module's
        // task runs beside them in the end, where its own process would have run it all along)
        let next = match longest {
            Some(_) => next,
            None => self.first_of(true).ok_or(kept_for)?,
        };
        let times = 2u32.saturating_pow(self.long);
        let after = HELD_BACK.saturating_mul(times).min(HELD_BACK_AT_MOST);
        match after.checked_sub(self.held_back_since.elapsed()) {
            Some(left) if !left.is_zero() => Err(Some(kept_for.map_or(left, |k| k.min(left)))),
            _ => {
                // (one that is kept for a module is free)
                if let Some(longest) = longest.filter(|_| self.seats_taken >= self.seats) {
                    self.leave_seat(longest, Seat::Long);
                }
                Ok(next)
            }
        }
    }

    /// The standard worker `w`, idle until now, runs the queued task `next`.
    fn take(&mut self, w: usize, next: Next) -> *mut lean_task_object {
        let Next { prio, whose } = next;
        let first = |its: &mut OfSession| {
            let is_its = |l: &Line| l.prio == prio && l.workers == whose.workers;
            let at = its.lines.iter().position(is_its).expect("its line");
            let first = its.lines[at].tasks.pop_front();
            if its.lines[at].tasks.is_empty() {
                its.lines.swap_remove(at);
            }
            first.expect("a queued task")
        };
        let queued = self.count(whose, None, Some(Seat::Taken), first);
        self.queues_size -= 1;
        self.round = self.round.max(queued.round);
        self.idle_std_workers -= 1;
        let since = Instant::now();
        self.held_back_since = since;
        self.running[w] = Some(Running {
            whose,
            seat: Seat::Taken,
            since,
        });
        if whose.workers.is_some() {
            self.seated.insert((since, w));
        }
        queued.task
    }

    /// A task of `whose` that ran with the seat `from` (none: it didn't run) runs with the seat `to` now, or ended. `f` does what else that
    /// changes of its session.
    fn count<R>(
        &mut self,
        whose: Whose,
        from: Option<Seat>,
        to: Option<Seat>,
        f: impl FnOnce(&mut OfSession) -> R,
    ) -> R {
        let change = |n: &mut u32, had: bool, has: bool| *n = *n - u32::from(had) + u32::from(has);
        let takes = |s: Option<Seat>| s == Some(Seat::Taken);
        change(&mut self.seats_taken, takes(from), takes(to));
        let long = |s: Option<Seat>| s == Some(Seat::Long) && whose.workers.is_some();
        change(&mut self.long, long(from), long(to));
        let round = self.round;
        let (r, over) = self.change(whose.session, |its| {
            let works = |s: Option<Seat>| s.is_some_and(|s| s != Seat::Gets);
            change(&mut its.workers, works(from), works(to));
            let computes = |s: Option<Seat>| matches!(s, Some(Seat::Taken | Seat::Long));
            let computed = its.compute;
            change(&mut its.compute, computes(from), computes(to));
            if its.compute > 0 {
                its.idle_since = None;
            } else if computed > 0 && whose.workers.is_some() && to != Some(Seat::Over) {
                its.idle_since = Some(Instant::now());
            }
            // (none runs, and if one is queued now, it's as if it were the session's first)
            let is_new =
                its.workers == 0 && its.idle_since.is_none() && its.next_round <= round + 1;
            if is_new {
                its.next_round = 0;
            }
            (f(its), is_new && its.lines.is_empty())
        });
        if over {
            self.of_sessions.remove(&whose.session);
        }
        r
    }

    /// The task of the standard worker `w` runs with the seat `to` from now on. How it ran before; none when `w` runs none.
    fn sits(&mut self, w: usize, to: Seat) -> Option<Seat> {
        let r = self.running.get_mut(w).and_then(Option::as_mut)?;
        let (whose, from) = (r.whose, core::mem::replace(&mut r.seat, to));
        if from == Seat::Taken {
            self.seated.remove(&(r.since, w));
        }
        if to == Seat::Taken && whose.workers.is_some() {
            r.since = Instant::now();
            self.seated.insert((r.since, w));
        }
        self.count(whose, Some(from), Some(to), |_| ());
        Some(from)
    }

    /// How the task of the standard worker `w` runs, if it runs one.
    fn seat(&self, w: usize) -> Option<Seat> {
        Some(self.running.get(w)?.as_ref()?.seat)
    }

    /// The task of the standard worker `w` gives up its seat, as `seat` says. Whether it had one:
    /// one that runs without a seat keeps the reason it has none, whatever it waits for next.
    fn leave_seat(&mut self, w: usize, seat: Seat) -> bool {
        self.seat(w) == Some(Seat::Taken) && self.sits(w, seat).is_some()
    }

    /// The task of the standard worker `w` waits for another task (`Task.get`): stock Lean counts
    /// it against neither the seats nor its module's workers, however it ran until now. How it
    /// ran, for [`State::back`]; none when this thread runs no standard task, or its session
    /// ended.
    fn gets(&mut self, w: usize) -> Option<Seat> {
        match self.seat(w)? {
            Seat::Gets | Seat::Over => None,
            _ => self.sits(w, Seat::Gets),
        }
    }

    /// The task of the standard worker `w`, whose wait is over, goes on as it ran before it
    /// (`before`), unless its session ended meanwhile. More seats may be taken than there are,
    /// until tasks end, as in stock Lean.
    fn back(&mut self, w: usize, before: Seat) {
        if self.seat(w).is_some_and(|s| s != Seat::Over) {
            self.sits(w, before);
        }
    }

    /// The task of the standard worker `w` ended.
    fn ends(&mut self, w: usize) {
        if let Some(r) = self.running[w].take() {
            self.seated.remove(&(r.since, w));
            self.count(r.whose, Some(r.seat), None, |_| ());
        }
        self.idle_std_workers += 1;
    }

    /// spec 044 FR39: takes out what is queued of the session `id`, which has ended: its tasks, by priority and in order.
    fn end_lines(&mut self, id: u64) -> Vec<*mut lean_task_object> {
        let mut lines = self.change(id, |its| core::mem::take(&mut its.lines));
        lines.sort_by_key(|l| l.prio);
        let tasks = lines.into_iter().flat_map(|l| l.tasks);
        let tasks: Vec<_> = tasks.map(|q| q.task).collect();
        // fits: a part of `queues_size`
        self.queues_size -= tasks.len() as u32;
        tasks
    }

    /// spec 044 FR39: the session `id` ended, and has none queued: its tasks go on without seats.
    fn session_ends(&mut self, id: u64) {
        if let Some(its) = self.of_sessions.get_mut(&id) {
            (its.next_round, its.idle_since) = (0, None);
            if its.workers == 0 {
                self.of_sessions.remove(&id);
            }
        }
        for w in 0..self.running.len() {
            if self.running[w]
                .as_ref()
                .is_some_and(|r| r.whose.session == id)
            {
                self.sits(w, Seat::Over);
            }
        }
    }
}

/// spec 010 FR37: an idle standard worker's own wait: the task that wakes it sets `woken` (under
/// the manager's lock) and signals `cv`.
struct Park {
    cv: Condvar,
    woken: AtomicBool,
    /// Its place on the idle stack (under the manager's lock), which no other has: above 0 for those that went idle after
    /// a task, the last one highest, and below for those that came back from giving their memory back, the last one lowest.
    rank: core::sync::atomic::AtomicI64,
}

/// spec 010 FR37: where an idle worker waits on the idle stack.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// On top: it has just run a task.
    Warm,
    /// Where it was: woken only to collect for `collect_all`.
    Keep,
    /// At the bottom: back from giving its memory back after an idle timeout.
    Cold,
}

pub(crate) struct TaskManager {
    mutex: Mutex<()>,
    state: UnsafeCell<State>,
    /// Set under the lock at shutdown; read anywhere (`IO.checkCanceled` reads it without the
    /// lock).
    shutting_down: AtomicBool,
    /// spec 010 FR77: whether a `lean` runs here, a module's or a plain one, whose tasks give up their seats.
    lean_runs: AtomicBool,
    queue_cv: Condvar,
    /// spec 010 FR96: whether a task was queued since a worker that looks on began to.
    queued_now: AtomicBool,
    /// spec 010 FR100: how many standard workers that have run a task wait for the lock, and look at the queue next. Each counts
    /// itself before it waits, and is off the count once it has the lock: so whoever has it and finds others here goes before them.
    back: AtomicU32,
    /// How many threads are blocked in `wait_any`, on `task_finished_cv` and with the manager's lock, woken at every
    /// task's end.
    any_waiters: AtomicU32,
    task_finished_cv: Condvar,
    dedicated_finished_cv: Condvar,
}

// SAFETY: T1: the only non-`Sync` field, `state`, is accessed only under `mutex`.
unsafe impl Sync for TaskManager {}

/// A held (or temporarily released) task manager lock, like C++'s `unique_lock`.
struct Lock<'a> {
    m: &'a TaskManager,
    g: Option<MutexGuard<'a, ()>>,
}

impl<'a> Lock<'a> {
    fn new(m: &'a TaskManager) -> Lock<'a> {
        let mut lock = Lock { m, g: None };
        lock.lock();
        lock
    }
    /// The worker that was woken, if one was: it's told when the lock is free, for which it would wait otherwise.
    fn woken(&mut self) -> Option<Arc<Park>> {
        // SAFETY: T1: the lock is held.
        self.g
            .as_ref()
            .and_then(|_| unsafe { self.m.st() }.woken.take())
    }
    fn unlock(&mut self) {
        let woken = self.woken();
        if self.g.take().is_some() {
            one_at_a_time(false);
        }
        if let Some(p) = woken {
            p.cv.notify_one();
        }
    }
    fn lock(&mut self) {
        one_at_a_time(true);
        self.g = Some(self.m.mutex.lock().unwrap_or_else(|e| e.into_inner()));
    }
    fn wait(&mut self, cv: &Condvar) {
        if let Some(p) = self.woken() {
            p.cv.notify_one();
        }
        let g = self.g.take().unwrap();
        self.g = Some(cv.wait(g).unwrap_or_else(|e| e.into_inner()));
    }
    /// [`Lock::wait`] for at most `d`: whether it timed out.
    fn wait_timeout(&mut self, cv: &Condvar, d: Duration) -> bool {
        if let Some(p) = self.woken() {
            p.cv.notify_one();
        }
        let g = self.g.take().unwrap();
        let (g, r) = cv.wait_timeout(g, d).unwrap_or_else(|e| e.into_inner());
        self.g = Some(g);
        r.timed_out()
    }
}

impl Drop for Lock<'_> {
    fn drop(&mut self) {
        self.unlock();
    }
}

static TASK_MANAGER: AtomicPtr<TaskManager> = AtomicPtr::new(null_mut());

/// Bumped by [`collect_all`]: each standard worker that sees a new value collects its heap.
static COLLECT_EPOCH: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// spec 010 FR16: gives back what the heaps of the calling thread and of every standard task manager
/// worker no longer use (`alloc::collect_all_free`: with FR18, every free page's memory now, not
/// after the purge delay): this thread at once, each idle worker as it wakes, and each busy one
/// between its tasks. For a long-lived process between requests (a build daemon
/// after a reply): its workers collect by themselves only after 100 ms without tasks, which
/// back-to-back requests may never give them.
///
/// spec 010 FR19: then gives the C library's free heap memory back too ([`crate::alloc::trim_system_heap`]),
/// once per call here rather than in each worker's collection, which would make every worker walk
/// every arena under its lock.
pub fn collect_all() {
    // spec 010 FR56: what Rust's allocations hold, by site, before the collection
    crate::heap_sites::report("collect_all");
    run_idle_hooks();
    crate::alloc::collect_all_free();
    COLLECT_EPOCH.fetch_add(1, Ordering::AcqRel);
    if let Some(m) = tm() {
        let mut lock = Lock::new(m);
        TaskManager::wake_all(m.locked(&mut lock), &m.queue_cv);
    }
    crate::alloc::trim_system_heap();
}

/// The manager that a task made now goes to: none in a module whose shell asked for `-j0`, whose
/// `lean` has no task manager in stock Lean either, so its tasks run where they are made and a
/// promise is the internal panic stock Lean gives.
fn manager() -> Option<&'static TaskManager> {
    let none = crate::session::current().is_some_and(|s| s.workers() == Some(0));
    (!none).then(tm).flatten()
}

#[inline(always)]
fn tm() -> Option<&'static TaskManager> {
    let p = TASK_MANAGER.load(Ordering::Acquire);
    // SAFETY: T2: a non-null manager was fully built before its Release store and is never freed.
    unsafe { p.as_ref() }
}

unsafe fn alloc_task_imp(c: lean_obj_arg, prio: u32, keep_alive: bool) -> *mut lean_task_imp {
    // SAFETY: T4: a fresh small object of the imp's size, fully written before use; it takes the
    // owned closure `c` (null for a promise's task).
    unsafe {
        let imp = lean_alloc_small_object(core::mem::size_of::<lean_task_imp>() as u32)
            as *mut lean_task_imp;
        imp.write(lean_task_imp {
            m_closure: c,
            m_head_dep: null_mut(),
            m_next_dep: null_mut(),
            m_prio: prio,
            m_canceled: AtomicU8::new(0),
            m_keep_alive: keep_alive as u8,
            m_deleted: 0,
        });
        imp
    }
}

unsafe fn free_task_imp(imp: *mut lean_task_imp) {
    // SAFETY: T4: an imp no task points to any more (its task finished or is being freed).
    unsafe { lean_free_small_object(imp as *mut lean_object) }
}

/// Frees the dead task `t`, which has no value (T3: called with its lock held, or by the thread that ran it).
unsafe fn free_dead(t: *mut lean_task_object) {
    crate::session::task_finished(t as usize);
    // SAFETY: T3: nobody else has it.
    unsafe { free_task(t) }
}

unsafe fn free_task(t: *mut lean_task_object) {
    debug_assert!(
        crate::session::of_task(t as usize).is_none(),
        "a session that ends would read it (T3)"
    );
    crate::task_context::finished(t as usize);
    // SAFETY: T3, T4: the task's last owner frees it once, with the imp it still has.
    unsafe {
        let imp = (*t).m_imp.load(Ordering::Relaxed);
        if !imp.is_null() {
            free_task_imp(imp);
        }
        lean_free_small_object(t as *mut lean_object);
    }
}

#[inline(always)]
unsafe fn imp_of(t: *mut lean_task_object) -> *mut lean_task_imp {
    // SAFETY: O1: `t` is a live task (the caller's contract); T3 governs what its imp may be used
    // for.
    unsafe { (*t).m_imp.load(Ordering::Relaxed) }
}

impl TaskManager {
    #[allow(clippy::mut_from_ref)]
    unsafe fn st(&self) -> &mut State {
        // SAFETY: T1: the caller holds the lock and keeps the borrow within that span.
        unsafe { &mut *self.state.get() }
    }

    /// spec 010 FR96: whether nobody has to be woken for what is queued: nothing is, or a standard worker looks at the queue next,
    /// which wakes another one if it leaves something there that may run.
    fn somebody_comes(&self, st: &State) -> bool {
        let told = st.looker.as_ref().is_some_and(|l| l.told);
        let coming = st.coming + st.starting_std_workers + self.back.load(Ordering::Relaxed);
        st.queues_size == 0 || told || coming > 0
    }

    /// The unfinished task `t`, new or taken out of the list of the one it waited for, can run now.
    unsafe fn hand_on(&'static self, t: *mut lean_task_object) {
        // SAFETY: T3: `t` is in no list and no queue: this thread's, which frees it if it's dead. Its imp is read and
        // written with its lock held.
        unsafe {
            let its = lock_of(t);
            let imp = imp_of(t);
            match (*imp).m_deleted {
                0 => {}
                ABANDONED => {
                    (*imp).m_deleted = UNLINKED;
                    return;
                }
                _ => {
                    free_dead(t);
                    return;
                }
            }
            let session = crate::session::of_task(t as usize);
            if let Some(s) = &session {
                // (with the lock held: `abandon_tasks` finds it alive and its session with work, or neither)
                s.task_queued();
            }
            drop(its);
            self.start(t, session);
        }
    }

    /// `t`, a task of `session` that can run, runs: a `sync` one here and now, one above the highest priority on a thread
    /// of its own, the others when a standard worker takes them.
    unsafe fn start(&'static self, t: *mut lean_task_object, session: Option<Arc<Session>>) {
        // SAFETY: T3: this thread's task, whose priority never changes; T1: the state is used with the lock held.
        unsafe {
            let prio = (*imp_of(t)).m_prio;
            let at_the_loop = crate::session::enabled() && crate::uv::event_loop::here();
            if prio == LEAN_SYNC_PRIO && !at_the_loop {
                // (in the middle of what this thread hands on, maybe)
                self.comes_later();
                let at_the_end = AT_THE_END.replace(false);
                self.run_task(t, session);
                AT_THE_END.set(at_the_end);
                return;
            }
            if AT_THE_END.get() && prio <= LEAN_MAX_PRIO {
                KEPT.with_borrow_mut(|kept| kept.push((t, session)));
                return;
            }
            let _lock = Lock::new(self);
            // (spec 010 FR91: where the system refuses that thread, the task takes its turn before the others)
            let has_a_thread = match prio {
                LEAN_SYNC_PRIO => {
                    self.run_beside_the_loop(session.as_ref().map_or(0, |s| s.id()), t)
                }
                _ => prio > LEAN_MAX_PRIO && self.spawn_dedicated_worker(t),
            };
            if has_a_thread {
                return;
            }
            self.queue_and_wake(t, session);
        }
    }

    /// `t`, a task of `session` that can run, is queued, or goes to those that are left over if its session has ended. Whose it is,
    /// if it's queued.
    unsafe fn queue(
        &'static self,
        t: *mut lean_task_object,
        session: Option<Arc<Session>>,
    ) -> Option<Whose> {
        // SAFETY: T1: called with the lock held; T3: this thread's task, whose priority never changes.
        unsafe {
            let prio = (*imp_of(t)).m_prio.min(LEAN_MAX_PRIO);
            // (its end takes out what is queued, with the lock held)
            if session.as_ref().is_some_and(|s| s.has_ended()) {
                self.leave_over(t);
                return None;
            }
            let st = self.st();
            if st.queues_size == 0 {
                st.held_back_since = Instant::now();
            }
            let whose = session.map_or(
                Whose {
                    session: 0,
                    workers: st.own_workers,
                },
                |s| Whose {
                    session: s.id(),
                    workers: s.workers(),
                },
            );
            st.queue(prio as usize, whose, t);
            self.queued_now.store(true, Ordering::Release);
            Some(whose)
        }
    }

    /// [`TaskManager::queue`], and a standard worker looks at the queue if none does so next anyway.
    unsafe fn queue_and_wake(
        &'static self,
        t: *mut lean_task_object,
        session: Option<Arc<Session>>,
    ) {
        // SAFETY: T1: called with the lock held; T3: this thread's task.
        unsafe {
            let Some(whose) = self.queue(t, session) else {
                return;
            };
            let st = self.st();
            if self.somebody_comes(st) {
                return;
            }
            let kept_for = match st.has_seat(whose.session) {
                Ok(()) => return self.wake_or_spawn(),
                Err(kept_for) => kept_for,
            };
            // (a worker that ends its task takes it, or, where a `lean` runs, the one looking after the queue does, which has to
            // look by the time that a seat isn't kept for another module any more; a task whose module is full wakes nobody,
            // however many of them are queued)
            if !self.lean_runs.load(Ordering::Relaxed) {
                return;
            }
            let told = st.has_worker_left(whose) && self.wake_looker(st, st.looks_later(kept_for));
            if !told {
                self.keep_watch();
            }
        }
    }

    /// spec 010 FR96: the calling thread hands on what waited for its task `t`. If that's the one that it took off the queue, it looks
    /// there again right after, and queues them then: it takes one of them itself, or one that's before them, so nobody is woken
    /// for that one, and the manager's lock is taken once.
    fn at_the_end(t: *mut lean_task_object) {
        if TAKEN.get() == t {
            AT_THE_END.set(true);
        }
    }

    /// spec 010 FR96: the calling thread is about to do something that may take long. If it's at the end of a task, what it kept
    /// ([`KEPT`]) is queued before that, for others.
    fn comes_later(&'static self) {
        if !AT_THE_END.get() {
            return;
        }
        let kept = KEPT.take();
        if kept.is_empty() {
            return;
        }
        let _lock = Lock::new(self);
        for (t, session) in kept {
            // SAFETY: T1: with the lock held; T3: a task that can run, in this thread's hands.
            unsafe { self.queue_and_wake(t, session) };
        }
    }

    /// spec 044 FR44: `t`, a `sync` task that the event loop's thread would run here and now, of the
    /// session `id` or, for 0, of the process's own code (a lakefile's): that thread is every session's,
    /// so another one runs what the loop has for `id`, one after the other. Whether the system gave that thread.
    unsafe fn run_beside_the_loop(&'static self, id: u64, t: *mut lean_task_object) -> bool {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        if let Some((_, tasks)) = st.beside_the_loop.iter_mut().find(|(of, _)| *of == id) {
            tasks.push_back(t);
            return true;
        }
        st.beside_the_loop.push((id, VecDeque::from([t])));
        let run = move || {
            crate::uv::event_loop::stands_for_the_loop();
            let mut lock = Lock::new(self);
            loop {
                let its = &mut self.locked(&mut lock).beside_the_loop;
                let Some(i) = its.iter().position(|(of, _)| *of == id) else {
                    break;
                };
                match its[i].1.pop_front() {
                    Some(t) => {
                        lock.unlock();
                        // (each of them a callback of its own)
                        crate::uv::event_loop::notice_ends();
                        // SAFETY: T3: a task that can run, taken off the one queue it was in.
                        unsafe { self.run_task(t, crate::session::of_task(t as usize)) };
                        lock.lock();
                    }
                    None => {
                        its.swap_remove(i);
                    }
                }
            }
            lock.unlock();
            crate::init::lean_finalize_thread();
        };
        let started =
            crate::init::spawn_or_wait(Some(BESIDE_THE_LOOP_S_NAME), None, run, false).is_ok();
        if !started {
            st.beside_the_loop.retain(|(of, _)| *of != id);
        }
        started
    }

    /// The unfinished task `t`, whose lock `its` holds, is dead: it gives up its closure, the caller's to release, and its
    /// dependents, and is marked for the thread that runs it, or whoever has the list or the queue it is in.
    unsafe fn deactivate_task_core(its: TaskLock, t: *mut lean_task_object) -> *mut lean_object {
        // SAFETY: T3: the imp is read and written with the lock held; the closure and the list are this thread's then. `t`
        // isn't touched once the lock is given back, unless nobody else has it (`UNLINKED`). Each dependent is
        // looked at with its own lock held.
        unsafe {
            let imp = imp_of(t);
            let c = core::mem::replace(&mut (*imp).m_closure, null_mut());
            let mut it = core::mem::replace(&mut (*imp).m_head_dep, null_mut());
            let unlinked = (*imp).m_deleted == UNLINKED;
            (*imp).m_deleted = DELETED;
            (*imp).m_canceled.store(1, Ordering::Relaxed);
            drop(its);
            // Its dependents died with it, their closures holding it, but for those an ended session
            // abandoned, whose owners free them.
            while !it.is_null() {
                let dep = imp_of(it);
                let next = core::mem::replace(&mut (*dep).m_next_dep, null_mut());
                let its = lock_of(it);
                if (*dep).m_deleted == ABANDONED {
                    (*dep).m_deleted = UNLINKED;
                } else {
                    free_dead(it);
                }
                drop(its);
                it = next;
            }
            if unlinked {
                free_task(t);
            }
            c
        }
    }

    /// The state, the lock `lock` holds standing for T1 (checked: held, and this manager's).
    fn locked<'a>(&'a self, lock: &'a mut Lock<'_>) -> &'a mut State {
        assert!(lock.g.is_some() && core::ptr::eq(lock.m, self));
        // SAFETY: T1: the manager's lock is held (checked above) and borrowed mutably for as long as
        // the state is.
        unsafe { &mut *self.state.get() }
    }

    /// spec 010 FR37: wakes the most recently idle standard worker for a queued task (last in, first
    /// out): a burst of tasks goes to the workers that just ran tasks, whose heaps are warm, while
    /// the others stay idle long enough to give their memory back (FR16, FR18). Waking the
    /// longest idle one instead spread each LSP edit's temporaries over every worker's heap
    /// (perf-snapshot, Dec 15: 16 MiB live across 85 MiB of assigned pages). With no idle worker
    /// waiting, a worker held back by the limit (on `queue_cv`) is signalled; without that one either, those that are
    /// idle give their memory back just now, and look at the queue after that. `st` is borrowed under the lock.
    fn wake_one(st: &mut State, queue_cv: &Condvar) {
        match st.idle_stack.pop_back() {
            Some(p) => {
                p.woken.store(true, Ordering::Relaxed);
                st.coming += 1;
                if let Some(before) = st.woken.replace(p) {
                    before.cv.notify_one();
                }
            }
            None => Self::tell_looker(st, queue_cv),
        }
    }

    /// The worker that looks after the queue, if there is one, looks now.
    fn tell_looker(st: &mut State, queue_cv: &Condvar) {
        if let Some(l) = st.looker.as_mut().filter(|l| !l.told) {
            l.told = true;
            queue_cv.notify_one();
        }
    }

    /// spec 010 FR37: wakes every idle standard worker (shutdown, `collect_all`); `st` is borrowed
    /// under the lock.
    fn wake_all(st: &mut State, queue_cv: &Condvar) {
        for p in st.idle_stack.drain(..) {
            p.woken.store(true, Ordering::Relaxed);
            st.coming += 1;
            p.cv.notify_one();
        }
        Self::tell_looker(st, queue_cv);
    }

    /// spec 010 FR37: an idle standard worker waits on its own `park` until a task wakes it or `timeout`
    /// passes: whether it timed out without being woken. It waits on top of the idle stack when it
    /// has just run a task ([`Place::Warm`]), where it was when woken only to collect for
    /// `collect_all` ([`Place::Keep`]), at the bottom otherwise (back from giving its memory back
    /// after a timeout, its heap is the coldest). Taken off the stack when it wakes for another
    /// reason.
    fn park_idle(
        &self,
        lock: &mut Lock,
        park: &Arc<Park>,
        timeout: Option<Duration>,
        place: Place,
    ) -> bool {
        park.woken.store(false, Ordering::Relaxed);
        let st = self.locked(lock);
        let rank = |p: &Arc<Park>| p.rank.load(Ordering::Relaxed);
        match place {
            Place::Warm => {
                st.idle_ranks.0 += 1;
                park.rank.store(st.idle_ranks.0, Ordering::Relaxed);
                st.idle_stack.push_back(park.clone());
            }
            Place::Keep => {
                let r = rank(park);
                let i = st.idle_stack.partition_point(|p| rank(p) <= r);
                st.idle_stack.insert(i, park.clone());
            }
            Place::Cold => {
                st.idle_ranks.1 -= 1;
                park.rank.store(st.idle_ranks.1, Ordering::Relaxed);
                st.idle_stack.push_front(park.clone());
            }
        }
        let timed_out = match timeout {
            Some(d) => lock.wait_timeout(&park.cv, d),
            None => {
                lock.wait(&park.cv);
                false
            }
        };
        if park.woken.load(Ordering::Relaxed) {
            self.locked(lock).coming -= 1;
            return false;
        }
        let stack = &mut self.locked(lock).idle_stack;
        if let Ok(i) = stack.binary_search_by_key(&rank(park), rank) {
            stack.remove(i);
        }
        timed_out
    }

    unsafe fn spawn_worker(&'static self) {
        if self.shutting_down.load(Ordering::Relaxed) {
            return;
        }
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        let me = st.running.len();
        let alone = st.seats_taken + st.long + st.starting_std_workers == 0;
        st.running.push(None);
        st.starting_std_workers += 1;
        // spec 010 FR91: when the system refuses a thread, the queued task has to wait for a worker that computes. With none
        // of those it's waited for, and if there's none in the end, that's an error, as in stock Lean.
        let run = move || self.worker_main(me);
        match crate::init::spawn_or_wait(Some(WORKER_S_NAME), None, run, alone) {
            Ok(h) => st.std_workers.push(h),
            Err(e) => {
                st.running.truncate(me);
                st.starting_std_workers -= 1;
                if alone {
                    crate::stop::no_thread(&e);
                }
            }
        }
    }

    /// A standard worker looks at the queue: an idle one, else a new one.
    unsafe fn wake_or_spawn(&'static self) {
        // SAFETY: T1: called with the lock held.
        unsafe {
            let st = self.st();
            if st.idle_std_workers == 0 {
                self.spawn_worker();
            } else {
                Self::wake_one(st, &self.queue_cv);
            }
        }
    }

    /// spec 010 FR77: where a `lean` runs, a standard worker looks after what is queued: it takes the next task when
    /// it may ([`State::next`]). One that is parked doesn't look.
    unsafe fn keep_watch(&'static self) {
        // SAFETY: T1: called with the lock held.
        unsafe {
            let st = self.st();
            // fits: the pool's threads
            let looking = st.idle_std_workers - st.idle_stack.len() as u32;
            if self.lean_runs.load(Ordering::Relaxed) && !self.somebody_comes(st) && looking == 0 {
                self.wake_or_spawn();
            }
        }
    }

    /// What is queued may run now, though no seat is free (a task of another module was queued
    /// behind ones whose module is full, say): a worker that waits for that looks again. Whether
    /// there was one. One with a time of its own looks again then, which is when the clock allows
    /// one more, so a queued task doesn't wake it (`timed_too` false); what ended a long task or
    /// a session may have brought that time nearer, and does.
    fn wake_looker(&self, st: &mut State, timed_too: bool) -> bool {
        let looking = st.looker.as_ref().is_some_and(|l| timed_too || !l.timed);
        if looking {
            Self::tell_looker(st, &self.queue_cv);
        }
        looking
    }

    /// spec 010 FR96: if there's a seat for the queued task whose turn it is, a worker looks at the queue next. Whether one
    /// does.
    unsafe fn see_to_the_next(&'static self) -> bool {
        // SAFETY: T1: called with the lock held.
        unsafe {
            let st = self.st();
            if self.somebody_comes(st) {
                return true;
            }
            let next = st.first();
            let may_run = next.is_some_and(|n| st.has_seat(n.whose.session).is_ok());
            if may_run {
                self.wake_or_spawn();
            }
            may_run
        }
    }

    /// A task gave up its seat, or stopped counting against its module's workers: another one
    /// runs, if any is queued and a seat is there for it.
    unsafe fn one_more_may_run(&'static self) {
        // SAFETY: T1: called with the lock held.
        unsafe {
            if !self.see_to_the_next() && !self.wake_looker(self.st(), true) {
                // (a seat that is kept for a module isn't for long)
                self.keep_watch();
            }
        }
    }

    fn worker_main(&'static self, me: usize) {
        WORKER.with(|w| w.set(me));
        let mut lock = Lock::new(self);
        // (a rank that no other worker has, below all: it has run no task)
        let ranks = &mut self.locked(&mut lock).idle_ranks;
        ranks.1 -= 1;
        let park = Arc::new(Park {
            cv: Condvar::new(),
            woken: AtomicBool::new(false),
            rank: core::sync::atomic::AtomicI64::new(ranks.1),
        });
        // SAFETY: T1: the state is read and written with `lock` held (`wait` releases and takes
        // it back); each `st()` borrow ends before that. T3: a task taken off the queue is this thread's.
        unsafe {
            let st = self.st();
            st.starting_std_workers -= 1;
            st.idle_std_workers += 1;
            // spec 010 FR16: a worker idle for `COLLECT_AFTER` after running tasks gives back what its
            // heap no longer uses (blocks other threads freed into it, empty pages and segments),
            // once per idle spell: otherwise each worker kept the memory of the heaviest work it had
            // ever done (a server or daemon with many workers grew with every request). spec 010
            // FR18: what was freed too recently to go back to the system then goes back after the
            // purge delay, if the worker is still idle.
            const COLLECT_AFTER: Duration = Duration::from_millis(100);
            // and at most once a second: a worker of a busy process (sessions' tasks in bursts)
            // went idle for 100 ms many times a second, and each collect swept its whole heap
            // (`sweep_heap`: 0.9% of a cold Mathlib cone's cycles in a lake worker of 8 sessions)
            const COLLECT_EVERY: Duration = Duration::from_secs(1);
            let mut collected = Instant::now();
            let purge_after = Duration::from_millis(crate::alloc::purge_delay_ms() as u64 + 50);
            // how long to stay idle before collecting (none: nothing to collect)
            let mut collect_in: Option<Duration> = None;
            // and on `collect_all`: once per request, between tasks
            let mut collect_epoch = COLLECT_EPOCH.load(Ordering::Acquire);
            // spec 010 FR37: whether it ran a task since it last waited (it then waits on top), or
            // was woken only to collect for `collect_all` (it then waits where it was: the worker
            // that ran the last request's heaviest work, whose heap takes the longest to sweep,
            // went back last, under every other worker, and the next request's work went to
            // another worker's heap: a language server's file worker left about 10 MiB of sparse
            // pages behind in a different worker's heap at each document version)
            let mut ran_task = false;
            let mut collected_for_all = false;
            let place = |ran_task: &mut bool, collected_for_all: &mut bool| match (
                core::mem::take(ran_task),
                core::mem::take(collected_for_all),
            ) {
                (true, _) => Place::Warm,
                (false, true) => Place::Keep,
                (false, false) => Place::Cold,
            };
            loop {
                let epoch = COLLECT_EPOCH.load(Ordering::Acquire);
                if epoch != collect_epoch {
                    collect_epoch = epoch;
                    // (whoever queued a task may have relied on this one, which has something else to do first)
                    self.one_more_may_run();
                    lock.unlock();
                    run_idle_hooks();
                    // (`collect_all`: every free page's memory goes back now)
                    let pending = crate::alloc::collect_all_free();
                    collected = Instant::now();
                    lock.lock();
                    collect_in = pending.then_some(purge_after);
                    collected_for_all = true;
                    continue;
                }
                let st = self.st();
                // spec 010 FR96: the next task often comes within microseconds, from the event loop or another task, and waking
                // a worker that sleeps takes longer than that: one of those that have just run a task looks a little longer
                if st.queues_size == 0
                    && ran_task
                    && !st.looks_on
                    && !self.shutting_down.load(Ordering::Relaxed)
                {
                    st.looks_on = true;
                    st.coming += 1;
                    self.queued_now.store(false, Ordering::Relaxed);
                    lock.unlock();
                    let since = Instant::now();
                    while !self.queued_now.load(Ordering::Acquire) && since.elapsed() < LOOKS_ON {
                        for _ in 0..16 {
                            core::hint::spin_loop();
                        }
                    }
                    lock.lock();
                    let st = self.st();
                    st.looks_on = false;
                    st.coming -= 1;
                }
                let st = self.st();
                // spec 010 FR100: enough others come for what is queued
                let rests = ran_task
                    && self.back.load(Ordering::Relaxed) >= AT_THE_LOCK
                    && !self.shutting_down.load(Ordering::Relaxed);
                if st.queues_size == 0 || rests {
                    if self.shutting_down.load(Ordering::Relaxed) {
                        // (one that could take none of those that were queued waits for this)
                        Self::wake_all(st, &self.queue_cv);
                        break;
                    }
                    if let Some(after) = collect_in {
                        let after = after.max(COLLECT_EVERY.saturating_sub(collected.elapsed()));
                        let at = place(&mut ran_task, &mut collected_for_all);
                        if self.park_idle(&mut lock, &park, Some(after), at)
                            && self.st().queues_size == 0
                        {
                            lock.unlock();
                            run_idle_hooks();
                            let pending = crate::alloc::collect();
                            collected = Instant::now();
                            lock.lock();
                            collect_in = pending.then_some(purge_after);
                        }
                        continue;
                    }
                    let at = place(&mut ran_task, &mut collected_for_all);
                    self.park_idle(&mut lock, &park, None, at);
                    continue;
                }
                // (at shutdown whoever is there runs what is left)
                let next = match self.shutting_down.load(Ordering::Relaxed) {
                    true => st.first().ok_or(None),
                    false => st.next(),
                };
                let next = match next {
                    Ok(next) => next,
                    // spec 010 FR85: somebody looks after the queue already: this one is as good as idle. That one looks again
                    // now if it would do so later than this one: a task that ended may have brought the time nearer.
                    Err(at_most) if st.looker.is_some() => {
                        if st.looks_later(at_most) {
                            Self::tell_looker(st, &self.queue_cv);
                        }
                        let after = collect_in.map(|after| {
                            after.max(COLLECT_EVERY.saturating_sub(collected.elapsed()))
                        });
                        let at = place(&mut ran_task, &mut collected_for_all);
                        if self.park_idle(&mut lock, &park, after, at)
                            && !self.shutting_down.load(Ordering::Relaxed)
                        {
                            lock.unlock();
                            run_idle_hooks();
                            let pending = crate::alloc::collect();
                            collected = Instant::now();
                            lock.lock();
                            collect_in = pending.then_some(purge_after);
                        }
                        continue;
                    }
                    Err(at_most) => {
                        // spec 010 FR16, FR18: a worker held back gives back what its heap no
                        // longer uses, on the same delays as an idle one, and without the lock.
                        // Tasks waiting in the queue are not work this worker may run, and in a
                        // build they kept every worker past the seats from ever collecting: a cold
                        // Mathlib with sixteen files at once held 28.5 GB at its peak, and 19.9 to
                        // 21.1 GB with the held-back workers collecting. It waits no longer than
                        // whichever comes first, the clock that lets one more task run or its
                        // collect, and the wait's end is not its reason, so the queue and shutdown
                        // are asked again before it collects; a worker that collected is no longer
                        // warm (FR37). It stops counting as looking after the queue first: a
                        // notification sent while it collects would find nobody waiting.
                        let collect_after = collect_in.map(|after| {
                            after.max(COLLECT_EVERY.saturating_sub(collected.elapsed()))
                        });
                        let wait = match (at_most, collect_after) {
                            (Some(a), Some(c)) => Some(a.min(c)),
                            (a, c) => a.or(c),
                        };
                        st.looker = Some(Looker {
                            timed: at_most.is_some(),
                            told: false,
                            until: wait.map(|d| Instant::now() + d),
                        });
                        let timed_out = match wait {
                            Some(d) => lock.wait_timeout(&self.queue_cv, d),
                            None => {
                                lock.wait(&self.queue_cv);
                                false
                            }
                        };
                        let st = self.st();
                        st.looker = None;
                        let due = collect_after.is_some_and(|c| wait == Some(c));
                        if timed_out
                            && due
                            && st.queues_size != 0
                            && !self.shutting_down.load(Ordering::Relaxed)
                            && st.next().is_err()
                        {
                            lock.unlock();
                            run_idle_hooks();
                            let pending = crate::alloc::collect();
                            collected = Instant::now();
                            lock.lock();
                            collect_in = pending.then_some(purge_after);
                            ran_task = false;
                        }
                        continue;
                    }
                };
                let t = st.take(me, next);
                self.see_to_the_next();
                self.keep_watch();
                lock.unlock();
                TAKEN.set(t);
                self.run_task(t, crate::session::of_task(t as usize));
                TAKEN.set(null_mut());
                // spec 010 FR18: a worker that's never idle gives back what it freed, too
                if crate::alloc::collect_is_due() {
                    self.comes_later();
                    crate::alloc::collect_if_due();
                }
                AT_THE_END.set(false);
                self.back.fetch_add(1, Ordering::Relaxed);
                lock.lock();
                self.back.fetch_sub(1, Ordering::Relaxed);
                KEPT.with_borrow_mut(|kept| {
                    for (t, session) in kept.drain(..) {
                        self.queue(t, session);
                    }
                });
                self.st().ends(me);
                if !self.shutting_down.load(Ordering::Relaxed)
                    && crate::init::would_get_more_stack()
                {
                    // (spec 010 FR21: there is room now for the stack that a task expects: it ends, and the next task
                    // gets a worker that has one)
                    break;
                }
                collect_in = Some(COLLECT_AFTER);
                ran_task = true;
                crate::init::reset_heartbeat();
            }
            self.st().idle_std_workers -= 1;
            self.st().std_workers_past += 1;
            self.dedicated_finished_cv.notify_all();
            // (what is queued when a worker ends for its small stack)
            self.one_more_may_run();
            // The thread's end (`thread_main` in thread.cpp); shutdown joins it without the lock.
            lock.unlock();
            crate::init::lean_finalize_thread();
        }
    }

    /// Runs `t` on a thread of its own. Whether the system gave one.
    unsafe fn spawn_dedicated_worker(&'static self, t: *mut lean_task_object) -> bool {
        // SAFETY: T1: called with the lock held; the thread takes it before it touches the state again. T3: the task is
        // that thread's.
        unsafe {
            self.st().num_dedicated_workers += 1;
            let tp = TaskPtr(t);
            let run = move || {
                let tp = tp;
                self.run_task(tp.0, crate::session::of_task(tp.0 as usize));
                // The thread's end (`thread_main` in thread.cpp), before shutdown may go on.
                crate::init::lean_finalize_thread();
                let _lock = Lock::new(self);
                self.st().num_dedicated_workers -= 1;
                self.dedicated_finished_cv.notify_all();
            };
            let started =
                crate::init::spawn_or_wait(Some(DEDICATED_S_NAME), None, run, false).is_ok();
            if !started {
                self.st().num_dedicated_workers -= 1;
            }
            started
        }
    }

    /// Runs `t`, a task of `session` that can run.
    unsafe fn run_task(&'static self, t: *mut lean_task_object, session: Option<Arc<Session>>) {
        // SAFETY: T3, T5: this thread's task. The closure moves out of the imp with the task's lock held and runs without
        // it (the imp stays live: the task is unfinished and only `deactivate_task_core` marks it deleted). With
        // the lock held again it gets its value, or the continuation of a `bind` whose inner task has not finished.
        unsafe {
            let imp = imp_of(t);
            // spec 044 FR10: its process would be gone: it never runs, nor what waits for it
            let stuck = session.as_ref().is_some_and(|s| s.stop().stuck());
            let (dead, c) = {
                let _its = lock_of(t);
                let dead = (*imp).m_deleted != 0;
                let c = match dead || stuck {
                    true => null_mut(),
                    false => core::mem::replace(&mut (*imp).m_closure, null_mut()),
                };
                (dead, c)
            };
            if dead {
                free_dead(t);
            }
            if dead || stuck {
                Self::task_ran(session);
                return;
            }
            crate::init::reset_heartbeat();
            let prev = CURRENT_TASK.with(|c| c.replace(t));
            // (a task that runs in the middle of an evaluation: left with it, the task has ended, without a
            // value)
            let if_left = crate::second_stack::evaluates().then(|| {
                let session = session.clone();
                slean_base::scoped::if_left(move || Self::task_ran(session))
            });
            let ctx = crate::task_context::enter(t as usize);
            let bound = crate::session::task_enter(session.as_ref());
            let its_own = crate::runs::of_a_task();
            let v = lean_apply_1(c, lean_box(0));
            drop(its_own);
            if !v.is_null() {
                // spec 043 FR19: a reference in the task's answer becomes shared as the work of whoever is
                // recorded, not of nobody
                lean_mark_mt(v);
            }
            drop(bound);
            drop(if_left);
            crate::task_context::exit(ctx);
            // If deactivation was delayed by `m_keep_alive`, deactivate after the final execution.
            if !v.is_null() && (*imp).m_keep_alive != 0 {
                lean_dec_ref(t as *mut lean_object);
            }
            CURRENT_TASK.with(|cur| cur.set(prev));
            // spec 010 FR54: a `bind` whose nested task is unfinished left its continuation here,
            // not in the imp: written there unlocked, a deactivation meanwhile (the task's last
            // owner gone) would find no closure to release, and the continuation, with the nested
            // task it holds, leaked once the task was freed as deleted.
            let cont = BIND_CONT.with(|b| b.replace(null_mut()));
            let its = lock_of(t);
            if (*imp).m_deleted != 0 {
                drop(its);
                if !v.is_null() {
                    lean_dec(v);
                }
                if !cont.is_null() {
                    lean_dec_ref(cont);
                }
                free_dead(t);
            } else if !v.is_null() {
                debug_assert!(cont.is_null());
                Self::at_the_end(t);
                self.resolve_core(its, t, v);
            } else {
                // `bind` task has not finished yet, re-added as a dependency of the nested task. Once the lock is
                // given back, a deactivation may take the continuation from the imp and free it, with the
                // nested task it names, which is held here for that long.
                let nested = *lean_closure_arg_cptr(cont);
                lean_inc_ref(nested);
                (*imp).m_closure = cont;
                drop(its);
                Self::at_the_end(t);
                self.add_dep(lean_to_task(nested), t);
                lean_dec_ref(nested);
            }
            Self::task_ran(session);
        }
    }

    /// spec 044 FR39: a task of `session` ran: the last one of a session that ended releases what the session holds.
    fn task_ran(session: Option<Arc<Session>>) {
        if let Some(s) = session
            && s.task_ran()
        {
            if let Some(m) = tm() {
                m.comes_later();
            }
            s.release();
        }
    }

    /// spec 044 FR39: `t`, a task that can run of a session that has ended, runs on a thread for such
    /// tasks: nobody waits for it, it may never end, and the standard workers are the other
    /// sessions'. (Where the system refuses that thread, it runs beside the next one that is left over.)
    unsafe fn leave_over(&'static self, t: *mut lean_task_object) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        st.leftovers.push_back(t);
        if st.leftover_threads < LEFT_OVER_AT_ONCE && !self.shutting_down() {
            st.leftover_threads += 1;
            let run = move || self.leftover_main();
            if crate::init::spawn_or_wait(Some(LEFT_OVER_S_NAME), None, run, false).is_err() {
                st.leftover_threads -= 1;
            }
        }
    }

    /// A thread of [`TaskManager::leave_over`]: runs the tasks left over while there are any.
    fn leftover_main(&'static self) {
        let mut lock = Lock::new(self);
        loop {
            let st = self.locked(&mut lock);
            let Some(t) = st.leftovers.pop_front() else {
                st.leftover_threads -= 1;
                break;
            };
            lock.unlock();
            // SAFETY: T3: a task that can run, taken off the one queue it was in.
            unsafe { self.run_task(t, crate::session::of_task(t as usize)) };
            lock.lock();
        }
        lock.unlock();
        crate::init::lean_finalize_thread();
    }

    /// The unfinished task `t`, whose lock `its` holds, has the value `v` (owned, marked multi-threaded) now. Those that
    /// waited for that can run, and go on.
    unsafe fn resolve_core(
        &'static self,
        mut its: TaskLock,
        t: *mut lean_task_object,
        v: lean_obj_arg,
    ) {
        // SAFETY: T3: with the lock held `m_imp` is cleared and the value published last. The imp and the list of
        // dependents are this thread's then: each is handed on, and the imp freed (T4).
        unsafe {
            // `t`'s last writes come before its value: a finished task is its last owner's to free without its lock
            // (`deactivate_task`), and its memory may be another task's as soon as that is there.
            let imp = (*t).m_imp.swap(null_mut(), Ordering::Relaxed);
            crate::task_context::finished(t as usize);
            crate::session::task_finished(t as usize);
            // (with the lock held: a new task at the same address has the same key)
            let waiters = its.0.remove(&(t as usize)).unwrap_or_default();
            (*t).m_value.store(v, Ordering::Release);
            drop(its);
            // After the value: a `sync` dependent runs right here and reads it.
            let mut it = core::mem::replace(&mut (*imp).m_head_dep, null_mut());
            let canceled = (*imp).m_canceled.load(Ordering::Relaxed) != 0;
            free_task_imp(imp);
            while !it.is_null() {
                let dep = imp_of(it);
                if canceled {
                    (*dep).m_canceled.store(1, Ordering::Relaxed);
                }
                let next = core::mem::replace(&mut (*dep).m_next_dep, null_mut());
                self.hand_on(it);
                it = next;
            }
            self.wake(waiters);
            // (between the value's store and this load: `wait_any` adds itself, and then looks at the values)
            fence(Ordering::SeqCst);
            if self.any_waiters.load(Ordering::Relaxed) != 0 {
                let _lock = Lock::new(self);
                self.task_finished_cv.notify_all();
            }
        }
    }

    /// The task that the threads `waiters` waited for has its value: they go on. Each does so without the manager's lock,
    /// for which many would come at once: what it would do there is done here.
    fn wake(&self, waiters: Vec<Arc<Waiter>>) {
        if waiters.iter().any(|w| w.before.is_some()) {
            let mut lock = Lock::new(self);
            let st = self.locked(&mut lock);
            for (w, before) in waiters.iter().filter_map(|w| w.before) {
                st.back(w, before);
            }
        }
        for waiter in waiters {
            waiter.over.store(true, Ordering::Release);
            waiter.thread.unpark();
        }
    }

    unsafe fn wait_any_check(task_list: lean_obj_arg) -> *mut lean_object {
        // SAFETY: O1: a borrowed `List (Task α)`: cons cells of a task and the rest; each task's
        // value is read atomically (T3).
        unsafe {
            let mut it = task_list;
            while !lean_is_scalar(it) {
                let head = lean_ctor_get(it, 0);
                if !(*lean_to_task(head))
                    .m_value
                    .load(Ordering::Acquire)
                    .is_null()
                {
                    return head;
                }
                it = lean_ctor_get(it, 1);
            }
            null_mut()
        }
    }

    unsafe fn resolve(&'static self, t: *mut lean_task_object, v: lean_obj_arg) {
        // SAFETY: T3: a task resolves once: a value already there (checked again under the lock)
        // means the owned `v` is released instead.
        unsafe {
            let resolved = || !(*t).m_value.load(Ordering::Acquire).is_null();
            if resolved() {
                lean_dec(v);
                return;
            }
            lean_mark_mt(v);
            let its = lock_of(t);
            if resolved() {
                drop(its);
                lean_dec(v);
                return;
            }
            self.resolve_core(its, t, v);
        }
    }

    /// The unfinished task `t2`, which is in no list and no queue, waits for `t1`, which the caller holds.
    unsafe fn add_dep(&'static self, t1: *mut lean_task_object, t2: *mut lean_task_object) {
        // SAFETY: T3: `t2` goes into `t1`'s dependency list with `t1`'s lock held while `t1` is unfinished (its value
        // checked again there), else it can run.
        unsafe {
            if (*t1).m_value.load(Ordering::Acquire).is_null() {
                let _its = lock_of(t1);
                if (*t1).m_value.load(Ordering::Acquire).is_null() {
                    let imp = imp_of(t1);
                    (*imp_of(t2)).m_next_dep = core::mem::replace(&mut (*imp).m_head_dep, t2);
                    return;
                }
            }
            self.hand_on(t2);
        }
    }

    /// Waits until `t` has its value, or `told` says to go on without it, whose thread is unparked then: whether it has one.
    unsafe fn wait_for(&'static self, t: *mut lean_task_object, told: Option<&AtomicBool>) -> bool {
        // SAFETY: T1, T3, T5: the value is read atomically; the state (worker count) is touched with the manager's lock
        // held, the waiters with the task's; the current task's imp is live while it runs.
        unsafe {
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return true;
            }
            // see `Task.get`
            let cur = CURRENT_TASK.with(|c| c.get());
            if !cur.is_null() && (*imp_of(cur)).m_prio == LEAN_SYNC_PRIO {
                crate::object::lean_panic(
                    c"`Task.get` called from a `(sync := true)` task".as_ptr(),
                    false,
                );
            }
            let w = WORKER.with(Cell::get);
            let mut before = None;
            if w != usize::MAX {
                let _lock = Lock::new(self);
                before = self.st().gets(w).map(|before| (w, before));
                if before.is_some() {
                    self.one_more_may_run();
                }
            }
            // Registered under the task's lock and parked without it: the resolution (under that lock, after
            // the value is stored) unparks this thread, and an unpark before the park only makes
            // the park return at once.
            let me = Arc::new(Waiter {
                thread: std::thread::current(),
                before,
                over: AtomicBool::new(false),
            });
            {
                let mut its = lock_of(t);
                if (*t).m_value.load(Ordering::Acquire).is_null() {
                    its.0.entry(t as usize).or_default().push(me.clone());
                } else {
                    drop(its);
                    self.wake(vec![me]);
                    return true;
                }
            }
            while !me.over.load(Ordering::Acquire) {
                let is_told = told.is_some_and(|told| told.load(Ordering::Acquire));
                if is_told && self.waits_no_longer(t, &me) {
                    return false;
                }
                std::thread::park();
            }
            true
        }
    }

    /// The thread of `me` doesn't wait for the live task `t` any more, and goes on as it ran before. `false` where `t` has just ended,
    /// and whoever ended it is about to say so.
    fn waits_no_longer(&self, t: *mut lean_task_object, me: &Arc<Waiter>) -> bool {
        let mut its = lock_of(t);
        let mut waits = false;
        if let Some(all) = its.0.get_mut(&(t as usize)) {
            all.retain(|w| {
                let is_it = Arc::ptr_eq(w, me);
                waits |= is_it;
                !is_it
            });
            if all.is_empty() {
                its.0.remove(&(t as usize));
            }
        }
        drop(its);
        if waits {
            self.wake(vec![me.clone()]);
        }
        waits
    }

    unsafe fn wait_any(&'static self, task_list: lean_obj_arg) -> *mut lean_object {
        // SAFETY: `wait_any_check` reads the borrowed list (the caller's).
        unsafe {
            let t = Self::wait_any_check(task_list);
            if !t.is_null() {
                return t;
            }
            let mut lock = Lock::new(self);
            self.any_waiters.fetch_add(1, Ordering::Relaxed);
            let t = loop {
                // (a task that ends from now on finds this thread among the waiters, or this thread its value)
                fence(Ordering::SeqCst);
                let t = Self::wait_any_check(task_list);
                if !t.is_null() {
                    break t;
                }
                lock.wait(&self.task_finished_cv);
            };
            self.any_waiters.fetch_sub(1, Ordering::Relaxed);
            t
        }
    }

    unsafe fn deactivate_task(t: *mut lean_task_object) -> *mut lean_object {
        // SAFETY: T3: the dead task (its last reference gone) with a value is freed without its
        // lock (its resolution writes nothing to it after the value); one without is checked
        // again under the lock, then deactivated there.
        unsafe {
            // A finished task is freed without a lock (which every freed task took,
            // as in Lean's C++: up to 4% of the cycles of a parallel `exact?`): its resolution
            // writes nothing to the task after its value (`resolve_core`).
            let mut v = (*t).m_value.load(Ordering::Acquire);
            if v.is_null() {
                let its = lock_of(t);
                v = (*t).m_value.load(Ordering::Acquire);
                if v.is_null() {
                    return Self::deactivate_task_core(its, t);
                }
            }
            free_task(t);
            v
        }
    }

    unsafe fn cancel(t: *mut lean_task_object) {
        let _its = lock_of(t);
        // SAFETY: T3: under the lock, the imp of a task not yet resolved is live (the resolution
        // clears `m_imp` under this lock); `m_canceled` is atomic.
        unsafe {
            let imp = imp_of(t);
            if !imp.is_null() {
                (*imp).m_canceled.store(1, Ordering::Relaxed);
            }
        }
    }

    fn shutting_down(&self) -> bool {
        self.shutting_down.load(Ordering::Relaxed)
    }

    unsafe fn get_task_state(t: *mut lean_task_object) -> u8 {
        let _its = lock_of(t);
        // SAFETY: as `cancel`; the closure field is read under the lock (T3).
        unsafe {
            let imp = imp_of(t);
            if imp.is_null() {
                LEAN_TASK_STATE_FINISHED
            } else if !(*imp).m_closure.is_null() {
                LEAN_TASK_STATE_WAITING
            } else {
                LEAN_TASK_STATE_RUNNING
            }
        }
    }

    /// Ends the workers once the queues are empty, and waits for them and the dedicated threads.
    /// spec 044 FR39: `false`, without waiting, while tasks of a session that ended still run: nobody
    /// waits for those, and the process's end ends them, as it ends a `lean` process's.
    fn shutdown(&self) -> bool {
        {
            // under the lock: a worker checks the flag with the lock held before it waits
            let mut lock = Lock::new(self);
            self.shutting_down.store(true, Ordering::Relaxed);
            Self::wake_all(self.locked(&mut lock), &self.queue_cv);
        }
        if crate::session::left_over() {
            return false;
        }
        let workers = {
            let mut lock = Lock::new(self);
            core::mem::take(&mut self.locked(&mut lock).std_workers)
        };
        if crate::ending::is_work_done() {
            // (they end their tasks, but what their thread-locals hold, a module's whole environment for one, goes with the process)
            let mut lock = Lock::new(self);
            while self.locked(&mut lock).std_workers_past < workers.len() {
                lock.wait(&self.dedicated_finished_cv);
            }
            // (a handle that is dropped waits for a thread past its work)
            core::mem::forget(workers);
        } else {
            for w in workers {
                let _ = w.join();
            }
        }
        let mut lock = Lock::new(self);
        // SAFETY: T1: with the lock held (`wait` gives it back before returning).
        while unsafe { self.st().num_dedicated_workers } != 0 {
            lock.wait(&self.dedicated_finished_cv);
        }
        true
    }
}

#[abi]
pub extern "C-unwind" fn lean_init_task_manager_using(num_workers: u32) {
    slean_base::concurrency::set_budget(num_workers as usize);
    start_task_manager(num_workers);
}

/// The process's task manager, with `num_workers` workers; none for 0, where a task runs as it is made.
fn start_task_manager(num_workers: u32) {
    if num_workers == 0 {
        return;
    }
    let m = Box::new(TaskManager {
        mutex: Mutex::new(()),
        state: UnsafeCell::new(State::new(num_workers)),
        shutting_down: AtomicBool::new(false),
        lean_runs: AtomicBool::new(false),
        queue_cv: Condvar::new(),
        queued_now: AtomicBool::new(false),
        back: AtomicU32::new(0),
        any_waiters: AtomicU32::new(0),
        task_finished_cv: Condvar::new(),
        dedicated_finished_cv: Condvar::new(),
    });
    TASK_MANAGER.store(Box::into_raw(m), Ordering::Release);
}

/// spec 010 FR33: the task manager of a `lean`'s shell. One that the process runs already (Lake's, for a module) keeps
/// its number of workers: every module's shell set it to the machine's processors when nothing ran at
/// that moment, so that `LEAN_NUM_THREADS=16 lake build` ran up to 176 tasks at once. Otherwise one with
/// `num_workers` is made.
///
/// spec 010 FR77: the tasks of the bound session, or those of none, are a `lean`'s from now on ([`Whose`]).
/// `asked` says whether the command line gave `-j` or `--threads`: its number is the module's
/// then, `-j0` included, and without one the module has a worker for each processor of the
/// machine. The number alone doesn't say which, since `-j` may name the processors this process
/// may use, which is what a shell without it asks for.
pub fn keep_or_init_task_manager(num_workers: u32, asked: bool) {
    let threads = num_workers.max(1) as usize;
    match crate::session::current() {
        Some(s) if asked => s.set_threads(threads),
        None if asked => slean_base::concurrency::set_budget(threads),
        _ => {}
    }
    if tm().is_none() {
        // (without `-j` the processors that this process may use, of the machine's that the option stands for)
        start_task_manager(match asked {
            true => num_workers,
            false => slean_base::concurrency::processors() as u32,
        });
    }
    let Some(m) = tm() else {
        return; // `-j0` outside a session: no manager
    };
    let workers = if asked {
        num_workers
    } else {
        slean_base::concurrency::machine_processors() as u32
    };
    match crate::session::current() {
        Some(s) => s.set_workers(workers),
        None => m.locked(&mut Lock::new(m)).own_workers = Some(workers),
    }
    let mut lock = Lock::new(m);
    m.lean_runs.store(true, Ordering::Relaxed);
    if !m.wake_looker(m.locked(&mut lock), true) {
        // SAFETY: T1: with the lock held.
        unsafe { m.keep_watch() };
    }
}

#[abi]
pub extern "C-unwind" fn lean_init_task_manager() {
    lean_init_task_manager_using(slean_base::concurrency::lean_num_threads());
}

#[abi]
pub extern "C-unwind" fn lean_finalize_task_manager() {
    if let Some(m) = tm() {
        if !m.shutdown() {
            return;
        }
        // Workers have exited; the manager itself stays allocated (late frees of tasks may
        // still reach `deactivate_task`, which then finds no manager).
        TASK_MANAGER.store(null_mut(), Ordering::Release);
    }
}

/// spec 044 FR39: the session `s` ended ([`crate::session::Session::end`]). Its queued tasks go to
/// threads of their own ([`TaskManager::leave_over`]), and those that standard workers run go on without
/// seats. With none queued or running, it lets go of what it holds.
pub(crate) fn end_session(s: &Arc<Session>) {
    let Some(m) = tm() else {
        if s.set_ended().is_some() && s.all_over() {
            s.release();
        }
        return;
    };
    let mut lock = Lock::new(m);
    let Some(active) = s.set_ended() else {
        return;
    };
    if active == 0 {
        m.locked(&mut lock).session_ends(s.id());
        lock.unlock();
        if s.all_over() {
            s.release();
        }
        return;
    }
    // SAFETY: T1, T3: the queues and the workers' counts are read and written with the lock held; the queued
    // tasks are unfinished.
    unsafe {
        let its = m.st().end_lines(s.id());
        for t in its {
            if s.stop().stuck() {
                s.task_ran(); // it never runs
            } else {
                m.leave_over(t);
            }
        }
        m.st().session_ends(s.id());
        m.one_more_may_run();
    }
    lock.unlock();
    // one that still runs may stop, holding what others wait for
    crate::stop::watch();
}

/// spec 044 FR39: the unfinished tasks of the session `s`, which ended and has none queued or running:
/// each waits for a promise, or for another of them. None will ever run, whatever becomes of the promise
/// (a `lean` process's would be gone): each gives up its closure, with what that holds, and is freed with
/// its last reference. The references that they held, the caller's to release now; none, and nothing done, when one can
/// run after all (its end comes back here).
pub(crate) fn abandon_tasks(s: &Arc<Session>) -> Option<Vec<usize>> {
    let mut held: Vec<usize> = Vec::new();
    {
        // (none of its tasks can become one that runs meanwhile: `hand_on`)
        let of = |l: &'static OfTasks| l.0.lock().unwrap_or_else(PoisonError::into_inner);
        let _all: Vec<MutexGuard<'static, Waiters>> = LOCKS.iter().map(of).collect();
        if s.active() {
            return None;
        }
        for t in crate::session::take_tasks(s) {
            let t = t as *mut lean_task_object;
            // SAFETY: T3: with all tasks' locks held, a task of the table is unfinished (its resolution and its
            // end take it out), and its imp this thread's.
            unsafe {
                let imp = imp_of(t);
                if (*imp).m_deleted != 0 {
                    continue; // dead: the list it is in frees it
                }
                (*imp).m_deleted = ABANDONED;
                let c = core::mem::replace(&mut (*imp).m_closure, null_mut());
                // (the closure's one reference, or the task's own to itself, which its run would release)
                if !c.is_null() {
                    held.push(c as usize);
                }
                if (*imp).m_keep_alive != 0 {
                    held.push(t as usize);
                }
            }
        }
    }
    Some(held)
}

/// The dead task `t` is freed, or whoever has it frees it. What it alone kept, its value or the closure that it hasn't run, is
/// the caller's to release, null if there's none: freed from here, each task of a chain would be freed by the one before it,
/// a call deeper (spec 010 FR102).
#[must_use]
pub(crate) unsafe fn deactivate_task(t: *mut lean_task_object) -> *mut lean_object {
    // SAFETY: T3: the dead task (its last reference gone) goes to the manager, or, without one
    // (no task ever ran on a worker), is freed.
    unsafe {
        match tm() {
            Some(_) => TaskManager::deactivate_task(t),
            None => {
                let v = (*t).m_value.load(Ordering::Acquire);
                free_dead(t);
                v
            }
        }
    }
}

#[inline(always)]
unsafe fn set_task_header(o: *mut lean_object) {
    // SAFETY: O1: `o` is a fresh small object of a task's size (the callers'); its header says
    // task, multi-threaded count 1.
    unsafe {
        lean_internal_set_rc(o, -1);
        (*o).m_tag = LeanTask;
        (*o).m_other = 0;
        (*o).m_cs_sz = 0;
    }
}

unsafe fn alloc_task(c: lean_obj_arg, prio: u32, keep_alive: bool) -> *mut lean_task_object {
    // SAFETY: T4: a fresh task cell, its fields written before it is shared; the owned closure,
    // marked multi-threaded (workers run it), moves into its fresh imp.
    unsafe {
        lean_mark_mt(c);
        let o = lean_alloc_small_object(core::mem::size_of::<lean_task_object>() as u32);
        set_task_header(o);
        let t = lean_to_task(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(null_mut()));
        (&raw mut (*t).m_imp).write(AtomicPtr::new(alloc_task_imp(c, prio, keep_alive)));
        if keep_alive {
            lean_inc_ref(o);
        }
        crate::task_context::created(t as usize);
        crate::session::task_created(t as usize);
        t
    }
}

unsafe fn alloc_task_value(v: lean_obj_arg) -> *mut lean_task_object {
    // SAFETY: T4: a fresh, finished task cell (no imp) holding the owned value.
    unsafe {
        let o = lean_alloc_small_object(core::mem::size_of::<lean_task_object>() as u32);
        lean_set_st_header(o, LeanTask as u32, 0);
        let t = lean_to_task(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(v));
        (&raw mut (*t).m_imp).write(AtomicPtr::new(null_mut()));
        t
    }
}

unsafe fn mk_closure_2_1(f: *mut c_void, a: lean_obj_arg) -> lean_obj_res {
    // SAFETY: a fresh closure of arity 2 with room for its one fixed argument, set to the owned
    // `a`; `f` is code of that arity (the callers').
    unsafe {
        let c = lean_alloc_closure(f, 2, 1);
        lean_closure_set(c, 0, a);
        c
    }
}

unsafe fn mk_closure_3_2(f: *mut c_void, a1: lean_obj_arg, a2: lean_obj_arg) -> lean_obj_res {
    // SAFETY: as `mk_closure_2_1`, arity 3 with two fixed arguments.
    unsafe {
        let c = lean_alloc_closure(f, 3, 2);
        lean_closure_set(c, 0, a1);
        lean_closure_set(c, 1, a2);
        c
    }
}

/// [`lean_task_get`] for slean's own code: the value of the task `t`, waited for, borrowed from it and
/// told to no one ([`crate::task_reads`]).
///
/// # Safety
/// `t` is a live task object.
#[inline]
pub unsafe fn task_value(t: b_lean_obj_arg) -> b_lean_obj_res {
    // SAFETY: a live task (the caller's contract), borrowed for the call.
    unsafe { <Borrowed<'_> as crate::frame::FromC>::from_c(t) }
        .task_get()
        .obj()
}

/// Whether this thread is one that runs the queued tasks.
pub(crate) fn on_a_worker() -> bool {
    WORKER.with(Cell::get) != usize::MAX
}

/// How many tasks of the session `session` (0: of none) are queued, or run and don't wait for another one. (A task's worker counts until
/// those that waited for the task are queued or go on.)
pub(crate) fn at_work(session: u64) -> usize {
    let Some(m) = tm() else { return 0 };
    let mut lock = Lock::new(m);
    let st = m.locked(&mut lock);
    st.of_sessions.get(&session).map_or(0, |its| {
        let queued = its.lines.iter().map(|l| l.tasks.len());
        queued.sum::<usize>() + its.workers as usize
    })
}

/// The value of the finished task `t` (owned, released), with a reference of its own, for the
/// closure of a map or bind; told ([`crate::task_reads`]) when that closure is compiled code's.
///
/// # Safety
/// `t` is an owned task that has its value.
unsafe fn take_value(t: lean_obj_arg, tell: bool) -> lean_obj_res {
    // SAFETY: T3 (the caller's contract): the value gets its own reference before `t` is released.
    unsafe {
        let v = (*lean_to_task(t)).m_value.load(Ordering::Acquire);
        if tell {
            crate::task_reads::taken(v);
        }
        lean_inc(v);
        lean_dec_ref(t);
        v
    }
}

unsafe extern "C-unwind" fn task_map_fn<const TELL: bool>(
    f: lean_obj_arg,
    t: lean_obj_arg,
    _w: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: T3: runs once `t` (owned) has its value, to which the owned `f` is applied once.
    unsafe { lean_apply_1(f, take_value(t, TELL)) }
}

#[inline(always)]
unsafe fn task_map_core_raw(
    f: lean_obj_arg,
    t: lean_obj_arg,
    prio: u32,
    sync: bool,
    keep_alive: bool,
) -> lean_obj_res {
    let tell = crate::task_reads::telling();
    // SAFETY: O2, T3: the owned `f` and `t` move into a fresh task depending on `t`, or, without
    // a manager or for a `sync` map of a finished task, `f` is applied to `t`'s value at once.
    unsafe {
        match manager() {
            Some(m) if !(sync && !(*lean_to_task(t)).m_value.load(Ordering::Acquire).is_null()) => {
                let run = if tell {
                    task_map_fn::<true> as *mut c_void
                } else {
                    task_map_fn::<false> as *mut c_void
                };
                let c = mk_closure_3_2(run, f, t);
                let nt = alloc_task(c, if sync { LEAN_SYNC_PRIO } else { prio }, keep_alive);
                m.add_dep(lean_to_task(t), nt);
                nt as lean_obj_res
            }
            _ => {
                task_value(t);
                lean_task_pure(lean_apply_1(f, take_value(t, tell)))
            }
        }
    }
}

unsafe extern "C-unwind" fn task_bind_fn2(t: lean_obj_arg, _w: lean_obj_arg) -> lean_obj_res {
    // SAFETY: as `task_map_fn`: `t` (owned) has its value.
    unsafe { take_value(t, false) }
}

unsafe extern "C-unwind" fn task_bind_fn1<const TELL: bool>(
    x: lean_obj_arg,
    f: lean_obj_arg,
    _w: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: T3, T5: `x` (owned) has its value; the owned `f` gives a task, whose value is
    // returned when there, else the running task's imp (live while it runs) gets a closure that
    // waits for it, and null tells `run_task` the task goes on.
    unsafe {
        let new_task = lean_apply_1(f, take_value(x, TELL));
        let v = (*lean_to_task(new_task)).m_value.load(Ordering::Acquire);
        if !v.is_null() {
            lean_inc(v);
            lean_dec_ref(new_task);
            v
        } else {
            let c = mk_closure_2_1(task_bind_fn2 as *mut c_void, new_task);
            lean_mark_mt(c);
            // `run_task` takes it under the lock (spec 010 FR54)
            BIND_CONT.with(|b| {
                debug_assert!(b.get().is_null());
                b.set(c)
            });
            // notify the queue that the task did not finish yet
            null_mut()
        }
    }
}

#[inline(always)]
unsafe fn task_bind_core_raw(
    x: lean_obj_arg,
    f: lean_obj_arg,
    prio: u32,
    sync: bool,
    keep_alive: bool,
) -> lean_obj_res {
    let tell = crate::task_reads::telling();
    // SAFETY: as `lean_task_map_core`, with `bind`'s closure.
    unsafe {
        match manager() {
            Some(m) if !(sync && !(*lean_to_task(x)).m_value.load(Ordering::Acquire).is_null()) => {
                let run = if tell {
                    task_bind_fn1::<true> as *mut c_void
                } else {
                    task_bind_fn1::<false> as *mut c_void
                };
                let c = mk_closure_3_2(run, x, f);
                let nt = alloc_task(c, if sync { LEAN_SYNC_PRIO } else { prio }, keep_alive);
                m.add_dep(lean_to_task(x), nt);
                nt as lean_obj_res
            }
            _ => {
                task_value(x);
                lean_apply_1(f, take_value(x, tell))
            }
        }
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_check_canceled_core() -> bool {
    // spec 044 FR9: a session whose client went away is canceled, its tasks and its own thread
    if crate::session::interrupted() {
        return true;
    }
    let t = CURRENT_TASK.with(|c| c.get());
    if t.is_null() {
        return false;
    }
    // SAFETY: T5: the running task's imp is live while it runs; `m_canceled` is atomic.
    unsafe {
        (*imp_of(t)).m_canceled.load(Ordering::Relaxed) != 0
            || tm().is_some_and(|m| m.shutting_down())
    }
}

#[abi(frame)]
pub fn lean_io_cancel_core(t: Borrowed<'_>) {
    t.io_cancel_core()
}

// ---------------------------------------------------------------------------------------------
// Promises

unsafe fn mk_option_some(v: lean_obj_arg) -> lean_obj_res {
    // SAFETY: a fresh one-field constructor, which takes the owned `v`.
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

#[inline(always)]
unsafe fn io_promise_new_raw() -> lean_obj_res {
    // SAFETY: T4: a fresh unfinished task cell (an imp without closure) and a fresh promise cell
    // owning that task's one reference.
    unsafe {
        if manager().is_none() {
            crate::object::internal_panic(
                b"`IO.Promise.new` called before the task manager is running; this typically happens when called (directly or transitively, e.g. via `IO.CancelToken.new`) from an `initialize` block. Construct lazily on first use instead.",
            );
        }
        let o = lean_alloc_small_object(core::mem::size_of::<lean_task_object>() as u32);
        set_task_header(o);
        let t = lean_to_task(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(null_mut()));
        (&raw mut (*t).m_imp).write(AtomicPtr::new(alloc_task_imp(null_mut(), 0, false)));
        let p = lean_alloc_small_object(core::mem::size_of::<lean_promise_object>() as u32);
        lean_set_st_header(p, LeanPromise as u32, 0);
        // the promise owns one task token
        (*lean_to_promise(p)).m_result = t;
        crate::cell_reads::made(<Borrowed<'_> as crate::frame::FromC>::from_c(o));
        p
    }
}

/// The dead promise `p` is freed. Its reference to its task is the caller's to release, as what [`deactivate_task`] gives.
#[must_use]
pub(crate) unsafe fn deactivate_promise(p: *mut lean_promise_object) -> *mut lean_object {
    // SAFETY: O4, T4: the dead promise resolves its task with `none` (a no-op when resolved
    // already), gives up its reference to it and is freed once.
    unsafe {
        let t = (*p).m_result;
        if let Some(m) = tm() {
            m.resolve(t, lean_box(0));
        }
        lean_free_small_object(p as *mut lean_object);
        t as *mut lean_object
    }
}

// ---------------------------------------------------------------------------------------------
// IO wrappers (`src/runtime/io.cpp`)

unsafe extern "C-unwind" fn io_as_task_fn(act: lean_obj_arg, _w: lean_obj_arg) -> lean_obj_res {
    // SAFETY: O2: the owned action is applied once, to the world token.
    unsafe { lean_apply_1(act, lean_io_mk_world()) }
}

unsafe extern "C-unwind" fn io_bind_task_fn(f: lean_obj_arg, a: lean_obj_arg) -> lean_obj_res {
    // SAFETY: O2: the owned `f` is applied once to the owned `a` and the world token.
    unsafe { lean_apply_2(f, a, lean_io_mk_world()) }
}

/// `mapTask (f : α → BaseIO β) (t : Task α) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[inline(always)]
unsafe fn io_map_task_raw(
    f: lean_obj_arg,
    t: lean_obj_arg,
    prio: lean_obj_arg,
    sync: u8,
) -> lean_obj_res {
    // SAFETY: as `lean_io_as_task`, with the owned task passed on owned.
    unsafe {
        let c = lean_alloc_closure(io_bind_task_fn as *mut c_void, 2, 1);
        lean_closure_set(c, 0, f);
        lean_task_map_core(c, t, lean_task_prio_of_nat(prio), sync != 0, true)
    }
}

/// `bindTask (t : Task α) (f : α → BaseIO (Task β)) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[inline(always)]
unsafe fn io_bind_task_raw(
    t: lean_obj_arg,
    f: lean_obj_arg,
    prio: lean_obj_arg,
    sync: u8,
) -> lean_obj_res {
    // SAFETY: as `lean_io_map_task`.
    unsafe {
        let c = lean_alloc_closure(io_bind_task_fn as *mut c_void, 2, 1);
        lean_closure_set(c, 0, f);
        lean_task_bind_core(t, c, lean_task_prio_of_nat(prio), sync != 0, true)
    }
}

#[abi]
pub extern "C-unwind" fn lean_io_check_canceled() -> u8 {
    lean_io_check_canceled_core() as u8
}

/// spec 010 FR47: runs `f`, which waits outside the task manager (for a child process, a pipe, a
/// lock), on this thread. When this thread runs one of the manager's pool tasks, another standard
/// worker runs the queued tasks meanwhile, as while a pool task waits for another task
/// (`Task.get`): otherwise `f` holds one of the `LEAN_NUM_THREADS` workers the queued tasks need.
/// At most `LEAN_NUM_THREADS` workers are lent at once: past that, `f` holds its worker (a worker
/// lent to every waiting task made a thread for each: slean's Lake, its jobs waiting for process
/// slots, reached 24,000 threads and 19 GB in 3 s on a package of 24,000 jobs). Elsewhere (no task
/// manager, the main thread, a dedicated task), `f` just runs.
pub fn blocking<R>(f: impl FnOnce() -> R) -> R {
    blocking_told(|_| f())
}

/// spec 010 FR47: [`blocking`], `f` told whether it holds one of the workers the queued tasks need
/// (as many were lent as may be): it must then not wait for anything that needs a queued task to
/// run.
pub fn blocking_told<R>(f: impl FnOnce(bool) -> R) -> R {
    lending(Lends::Some, f)
}

/// [`blocking`], another worker lent however many are: for a wait that few tasks ever have, and which
/// may need a queued task to run.
pub fn blocking_always<R>(f: impl FnOnce() -> R) -> R {
    lending(Lends::Always, |_| f())
}

/// spec 010 FR77: runs `f`, a wait that Lean's code asks for: asleep, for a child process, a pipe, a file's lock, a
/// mutex, the first of some tasks. A module's task gives up its seat meanwhile: in stock Lean it holds
/// one of the module's own workers. A program's task and Lake's own keep theirs, as there.
pub(crate) fn waiting<R>(f: impl FnOnce() -> R) -> R {
    match may_lend() {
        true => lending(Lends::Modules, |_| f()),
        false => f(),
    }
}

/// Whether tasks run beside the thread that starts them: without a task manager, each runs there and then.
pub fn has_workers() -> bool {
    tm().is_some()
}

/// Lean's `dbgSleep` and `IO.sleep` ([`waiting`]).
pub fn sleep(ms: u32) {
    let sleep = || std::thread::sleep(Duration::from_millis(u64::from(ms)));
    match ms {
        // (it gives its processor up, no more)
        0 => sleep(),
        _ => waiting(sleep),
    }
}

/// Whether the calling thread is a standard worker of a manager that a `lean` runs on: its task may give up its seat
/// for a wait ([`waiting`]).
pub(crate) fn may_lend() -> bool {
    on_a_worker() && tm().is_some_and(|m| m.lean_runs.load(Ordering::Relaxed))
}

/// Which tasks give up their seats for a wait.
#[derive(Clone, Copy, PartialEq)]
enum Lends {
    /// Each, but no more of them at once than there are seats ([`blocking`]).
    Some,
    /// A module's, however many ([`waiting`]).
    Modules,
    Always,
}

fn lending<R>(lends: Lends, f: impl FnOnce(bool) -> R) -> R {
    let me = WORKER.with(Cell::get);
    let Some(tm) = tm().filter(|_| me != usize::MAX) else {
        return f(false);
    };
    /// Takes a seat again when `f` returns or unwinds.
    struct Back {
        tm: &'static TaskManager,
        me: usize,
        lent: u32,
    }
    impl Drop for Back {
        fn drop(&mut self) {
            let mut lock = Lock::new(self.tm);
            let st = self.tm.locked(&mut lock);
            st.lent -= self.lent;
            st.back(self.me, Seat::Taken);
        }
    }
    let (back, holds) = {
        let mut lock = Lock::new(tm);
        let st = tm.locked(&mut lock);
        let its = |r: &Running| match lends {
            Lends::Some => st.lent < st.seats,
            Lends::Modules => r.whose.workers.is_some(),
            Lends::Always => true,
        };
        let left = st.running[me].as_ref().is_some_and(its) && st.leave_seat(me, Seat::Waits);
        let lent = u32::from(left && lends != Lends::Modules);
        st.lent += lent;
        let holds = st.running[me]
            .as_ref()
            .is_some_and(|r| r.seat == Seat::Taken);
        if left {
            // SAFETY: T1: with the lock held.
            unsafe { tm.one_more_may_run() };
        }
        (left.then(|| Back { tm, me, lent }), holds)
    };
    let r = f(holds);
    drop(back);
    r
}

/// spec 010 FR24: functions that release what the calling thread keeps for itself (per-thread
/// memos of lookups in environments, the last realization context): run on a task manager worker
/// as it goes idle, before it collects its heap, and by `collect_all`. A long-lived process (the
/// language server's file worker) otherwise kept, in every idle worker, the environment of the
/// document version that worker last elaborated, after an edit replaced it.
static IDLE_HOOKS: [slean_base::sync::OnceLock<fn()>; MAX_IDLE_HOOKS] =
    [const { slean_base::sync::OnceLock::new() }; MAX_IDLE_HOOKS];

/// The idle hooks a process can register ([`on_worker_idle`]; a dozen today).
const MAX_IDLE_HOOKS: usize = 64;

/// Serializes [`on_worker_idle`]'s registrations, which fill [`IDLE_HOOKS`] in order.
static IDLE_HOOKS_ADDED: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());

/// Registers `f` to run on each task manager worker as it goes idle (see [`IDLE_HOOKS`]); a
/// function registered twice runs once.
pub fn on_worker_idle(f: fn()) {
    let _added = IDLE_HOOKS_ADDED.lock().unwrap_or_else(|e| e.into_inner());
    for slot in &IDLE_HOOKS {
        match slot.get() {
            Some(g) if std::ptr::fn_addr_eq(*g, f) => return,
            Some(_) => {}
            None => {
                let _ = slot.set(f);
                return;
            }
        }
    }
    panic!("more than {MAX_IDLE_HOOKS} idle hooks");
}

/// Runs the idle hooks on the calling thread. spec 044 FR3: a lake worker runs them at every
/// session switch of a thread, so this takes no lock and allocates nothing: one load per hook.
pub fn run_idle_hooks() {
    for slot in &IDLE_HOOKS {
        match slot.get() {
            Some(f) => f(),
            None => break,
        }
    }
}

impl Owned {
    /// [`lean_task_spawn_core`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn task_spawn_core(self, prio: u32, keep_alive: bool) -> Owned {
        let Some(m) = manager() else {
            // no manager: the closure runs now
            return self.apply_unit().task_pure();
        };
        let c = self.into_raw();
        // SAFETY: the objects as `lean_task_spawn_core`'s Lean signature declares them (the
        // frame's contract); O2: the owned closure moves into a fresh queued task.
        unsafe {
            let t = alloc_task(c, prio, keep_alive);
            m.hand_on(t);
            Owned::from_raw(t as lean_obj_res)
        }
    }

    /// [`lean_task_pure`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn task_pure(self) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_task_pure`'s Lean signature declares them (the frame's
        // contract); O2: the owned value moves into a fresh finished task.
        unsafe { Owned::from_raw(alloc_task_value(a) as lean_obj_res) }
    }

    /// [`lean_task_map_core`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn task_map_core(self, t: Owned, prio: u32, sync: bool, keep_alive: bool) -> Owned {
        // SAFETY: the objects as `lean_task_map_core`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, an owned result owned, a borrowed one borrowed from the argument.
        unsafe {
            Owned::from_raw(task_map_core_raw(
                self.into_raw(),
                t.into_raw(),
                prio,
                sync,
                keep_alive,
            ))
        }
    }

    /// [`lean_task_bind_core`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn task_bind_core(self, f: Owned, prio: u32, sync: bool, keep_alive: bool) -> Owned {
        // SAFETY: the objects as `lean_task_bind_core`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, an owned result owned, a borrowed one borrowed from the argument.
        unsafe {
            Owned::from_raw(task_bind_core_raw(
                self.into_raw(),
                f.into_raw(),
                prio,
                sync,
                keep_alive,
            ))
        }
    }

    /// [`lean_io_promise_resolve`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_promise_resolve(self, promise: Borrowed<'_>) -> Owned {
        let m = tm().unwrap_or_else(|| {
            crate::object::internal_panic(b"promise resolved without a task manager")
        });
        let (value, promise) = (self.into_raw(), promise.obj());
        // SAFETY: the objects as `lean_io_promise_resolve`'s Lean signature declares them (the
        // frame's contract); O1, T3: the borrowed promise's task resolves with `some value`
        // (owned), once.
        unsafe { m.resolve((*lean_to_promise(promise)).m_result, mk_option_some(value)) };
        Owned::boxed(0)
    }

    /// [`lean_option_get_or_block`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn option_get_or_block(self) -> Owned {
        let o = self.into_raw();
        // SAFETY: the objects as `lean_option_get_or_block`'s Lean signature declares them (the
        // frame's contract); O1, O2: the owned `Option`'s payload gets its own reference before `o`
        // is released; `none` panics (a C string literal) and blocks forever.
        unsafe {
            Owned::from_raw('raw: {
                if !lean_is_scalar(o) {
                    let v = lean_ctor_get(o, 0);
                    lean_inc(v);
                    lean_dec(o);
                    break 'raw v;
                }
                crate::object::lean_panic(
                    c"PANIC: Promise.result!: promise has been dropped without ever being resolved"
                        .as_ptr(),
                    true,
                );
                loop {
                    std::thread::sleep(Duration::from_secs(u64::MAX));
                }
            })
        }
    }

    /// [`lean_io_as_task`] (spec 003 FR19).
    ///
    /// `asTask {α : Type} (act : BaseIO α) (prio : Nat) : BaseIO (Task α)`
    #[inline(always)]
    pub(crate) fn io_as_task(self, prio: Owned) -> Owned {
        let act = self.into_raw();
        let prio = prio.into_raw();
        // SAFETY: the objects as `lean_io_as_task`'s Lean signature declares them (the frame's
        // contract); O2: a fresh closure of arity 2 holding the owned action, passed on owned;
        // `prio` is a small `Nat`.
        unsafe {
            Owned::from_raw({
                let c = lean_alloc_closure(io_as_task_fn as *mut c_void, 2, 1);
                lean_closure_set(c, 0, act);
                lean_task_spawn_core(c, lean_task_prio_of_nat(prio), true)
            })
        }
    }

    /// [`lean_io_map_task`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_map_task(self, t: Owned, prio: Owned, sync: u8) -> Owned {
        // SAFETY: the objects as `lean_io_map_task`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, an owned result owned, a borrowed one borrowed from the argument.
        unsafe {
            Owned::from_raw(io_map_task_raw(
                self.into_raw(),
                t.into_raw(),
                prio.into_raw(),
                sync,
            ))
        }
    }

    /// [`lean_io_bind_task`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_bind_task(self, f: Owned, prio: Owned, sync: u8) -> Owned {
        // SAFETY: the objects as `lean_io_bind_task`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, an owned result owned, a borrowed one borrowed from the argument.
        unsafe {
            Owned::from_raw(io_bind_task_raw(
                self.into_raw(),
                f.into_raw(),
                prio.into_raw(),
                sync,
            ))
        }
    }

    /// [`lean_io_wait`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_wait(self) -> Owned {
        // the task's value with its own reference; the task released after
        let v = self.borrow().task_get();
        crate::task_reads::taken(v.obj());
        v.to_owned()
    }
}

impl<'a> Borrowed<'a> {
    /// Whether the task has its value.
    pub(crate) fn has_its_value(self) -> bool {
        // SAFETY: O1, T3: a live task's value, read atomically.
        let value = unsafe { &(*lean_to_task(self.obj())).m_value };
        !value.load(Ordering::Acquire).is_null()
    }

    /// Waits until the task has its value, or `told` says to go on without it ([`TaskManager::wait_for`]): whether it has one.
    pub(crate) fn has_a_value_unless(self, told: Option<&AtomicBool>) -> bool {
        // SAFETY: O1, T3: a live task, borrowed for the call.
        unsafe {
            let t = lean_to_task(self.obj());
            match tm() {
                Some(m)
                    if crate::time_task::PROFILING
                        .with(|p| p.report_blocked.load(Ordering::Relaxed)) =>
                {
                    let start = Instant::now();
                    let has_one = m.wait_for(t, told);
                    crate::time_task::report_task_get_blocked_time(start.elapsed());
                    has_one
                }
                Some(m) => m.wait_for(t, told),
                None if self.has_its_value() => true,
                None => crate::object::internal_panic(
                    b"Task.get on an unfinished task without a task manager",
                ),
            }
        }
    }

    /// [`lean_task_get`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn task_get(self) -> Borrowed<'a> {
        let t = self.obj();
        // SAFETY: the objects as `lean_task_get`'s Lean signature declares them (the frame's
        // contract); T3: the borrowed task's value is read atomically, after waiting for it when
        // there is a manager; it lives as long as the task.
        unsafe {
            <Borrowed<'a> as crate::frame::FromC>::from_c('raw: {
                let v = (*lean_to_task(t)).m_value.load(Ordering::Acquire);
                if !v.is_null() {
                    break 'raw v;
                }
                self.has_a_value_unless(None);
                (*lean_to_task(t)).m_value.load(Ordering::Acquire)
            })
        }
    }

    /// [`lean_io_get_task_state_core`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_get_task_state_core(self) -> u8 {
        let t = self.obj();
        // SAFETY: the objects as `lean_io_get_task_state_core`'s Lean signature declares them (the
        // frame's contract); T3: the borrowed task's value is read atomically; `get_task_state`
        // takes the lock.
        unsafe {
            'raw: {
                let o = lean_to_task(t);
                // the value, not `m_imp`: the resolution clears `m_imp` before it stores the value
                if !(*o).m_value.load(Ordering::Acquire).is_null() {
                    break 'raw LEAN_TASK_STATE_FINISHED;
                }
                match tm() {
                    Some(_) => TaskManager::get_task_state(o),
                    None => LEAN_TASK_STATE_FINISHED,
                }
            }
        }
    }

    /// [`lean_io_wait_any_core`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_wait_any_core(self) -> Borrowed<'a> {
        let task_list = self.obj();
        // SAFETY: the objects as `lean_io_wait_any_core`'s Lean signature declares them (the
        // frame's contract); the borrowed task list passes on borrowed.
        unsafe {
            <Borrowed<'a> as crate::frame::FromC>::from_c({
                match tm() {
                    Some(m) => waiting(|| m.wait_any(task_list)),
                    None => TaskManager::wait_any_check(task_list),
                }
            })
        }
    }

    /// [`lean_io_promise_result_opt`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_promise_result_opt(self) -> Owned {
        let promise = self.obj();
        // SAFETY: the objects as `lean_io_promise_result_opt`'s Lean signature declares them (the
        // frame's contract); O1: the borrowed promise's task gets a new reference for the caller.
        unsafe {
            Owned::from_raw({
                let t = (*lean_to_promise(promise)).m_result as lean_obj_res;
                lean_inc_ref(t);
                t
            })
        }
    }

    /// [`lean_io_cancel`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_cancel(self) -> Owned {
        self.io_cancel_core();
        Owned::boxed(0)
    }

    /// [`lean_io_cancel_core`] (spec 003 FR19): a task not yet finished is canceled.
    #[inline(always)]
    pub(crate) fn io_cancel_core(self) {
        // SAFETY: T3: a borrowed task (the frame's contract), whose value is read atomically;
        // `cancel` takes the lock.
        unsafe {
            let t = lean_to_task(self.obj());
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return;
            }
            crate::cell_reads::changed(self);
            if tm().is_some() {
                TaskManager::cancel(t);
            }
        }
    }

    /// [`lean_io_get_task_state`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_get_task_state(self) -> u8 {
        self.io_get_task_state_core()
    }

    /// [`lean_io_wait_any`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_wait_any(self) -> Owned {
        // the finished task's value, with a reference for the caller
        let v = self.io_wait_any_core().task_get();
        crate::task_reads::taken(v.obj());
        v.to_owned()
    }
}

#[abi(frame)]
pub fn lean_task_spawn_core(c: Owned, prio: u32, keep_alive: bool) -> Owned {
    c.task_spawn_core(prio, keep_alive)
}

#[abi(frame)]
pub fn lean_task_pure(a: Owned) -> Owned {
    a.task_pure()
}

#[abi(frame)]
pub fn lean_task_map_core(f: Owned, t: Owned, prio: u32, sync: bool, keep_alive: bool) -> Owned {
    f.task_map_core(t, prio, sync, keep_alive)
}

#[abi(frame)]
pub fn lean_task_get(t: Borrowed<'_>) -> Borrowed<'_> {
    let v = t.task_get();
    crate::task_reads::taken(v.obj());
    v
}

#[abi(frame)]
pub fn lean_task_bind_core(x: Owned, f: Owned, prio: u32, sync: bool, keep_alive: bool) -> Owned {
    x.task_bind_core(f, prio, sync, keep_alive)
}

/// `IO.Promise.resolve` by slean's own code, of which nobody is told ([`crate::cell_reads`]).
///
/// # Safety
/// `promise` is a live promise, borrowed for the call; `value` is owned.
pub unsafe fn resolve_promise(value: lean_obj_arg, promise: b_lean_obj_arg) {
    // SAFETY: the caller's contract.
    unsafe {
        let promise = <Borrowed<'_> as crate::frame::FromC>::from_c(promise);
        Owned::from_raw(value).io_promise_resolve(promise);
    }
}

/// Lean code is about to ask for the state of the task `t`: that of one that has ended never changes.
fn asked(t: Borrowed<'_>) {
    if crate::cell_reads::on() && t.io_get_task_state_core() != LEAN_TASK_STATE_FINISHED {
        crate::cell_reads::asked(t);
    }
}

#[abi(frame)]
pub fn lean_io_get_task_state_core(t: Borrowed<'_>) -> u8 {
    t.io_get_task_state_core()
}

#[abi(frame)]
pub fn lean_io_wait_any_core(task_list: Borrowed<'_>) -> Borrowed<'_> {
    task_list.io_wait_any_core()
}

#[abi(frame)]
pub fn lean_io_promise_resolve(value: Owned, promise: Borrowed<'_>) -> Owned {
    // SAFETY: a live promise (the function's Lean signature), which keeps its task.
    let task = unsafe {
        let task = (*lean_to_promise(promise.obj())).m_result as *mut lean_object;
        <Borrowed<'_> as crate::frame::FromC>::from_c(task)
    };
    let first = task.io_get_task_state_core() != LEAN_TASK_STATE_FINISHED;
    let unit = value.io_promise_resolve(promise);
    if first {
        crate::cell_reads::changed(task);
    }
    unit
}

#[abi(frame)]
pub fn lean_io_promise_result_opt(promise: Borrowed<'_>) -> Owned {
    promise.io_promise_result_opt()
}

#[abi(frame)]
pub fn lean_option_get_or_block(o: Owned) -> Owned {
    o.option_get_or_block()
}

/// `asTask {α : Type} (act : BaseIO α) (prio : Nat) : BaseIO (Task α)`
#[abi(frame)]
pub fn lean_io_as_task(act: Owned, prio: Owned) -> Owned {
    act.io_as_task(prio)
}

/// `mapTask (f : α → BaseIO β) (t : Task α) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[abi(frame)]
pub fn lean_io_map_task(f: Owned, t: Owned, prio: Owned, sync: u8) -> Owned {
    f.io_map_task(t, prio, sync)
}

/// `bindTask (t : Task α) (f : α → BaseIO (Task β)) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[abi(frame)]
pub fn lean_io_bind_task(t: Owned, f: Owned, prio: Owned, sync: u8) -> Owned {
    t.io_bind_task(f, prio, sync)
}

#[abi(frame)]
pub fn lean_io_cancel(t: Borrowed<'_>) -> Owned {
    t.io_cancel()
}

#[abi(frame)]
pub fn lean_io_get_task_state(t: Borrowed<'_>) -> u8 {
    asked(t);
    t.io_get_task_state()
}

#[abi(frame)]
pub fn lean_io_wait(t: Owned) -> Owned {
    t.io_wait()
}

#[abi(frame)]
pub fn lean_io_wait_any(task_list: Borrowed<'_>) -> Owned {
    let mut l = task_list.obj();
    while !lean_is_scalar(l) {
        // SAFETY: a list of tasks (the function's Lean signature), borrowed for the call.
        l = unsafe {
            asked(<Borrowed<'_> as crate::frame::FromC>::from_c(
                lean_ctor_get(l, 0),
            ));
            lean_ctor_get(l, 1)
        };
    }
    task_list.io_wait_any()
}

impl Owned {
    /// [`lean_io_promise_new`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn io_promise_new() -> Owned {
        // SAFETY: no argument; the result is a fresh owned task.
        unsafe { Owned::from_raw(io_promise_new_raw()) }
    }
}

/// `IO.Promise.new`: a fresh promise task, unresolved.
#[abi(frame)]
pub fn lean_io_promise_new() -> Owned {
    Owned::io_promise_new()
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;

    /// spec 010 FR83, FR106: whose turn it is, looked for among all lines of all sessions.
    fn looked_for(st: &State, modules: bool) -> Option<(usize, u64)> {
        let lines = st.of_sessions.iter().flat_map(|(_, its)| {
            let may_run = move |l: &&Line| {
                its.has_worker_left(l.workers) && (!modules || l.workers.is_some())
            };
            let turn = move |l: &Line| (l.prio, its.compute, l.tasks[0].round, l.tasks[0].number);
            its.lines.iter().filter(may_run).map(turn)
        });
        let first = lines.min_by_key(|&(prio, compute, round, number)| {
            (core::cmp::Reverse(prio), compute, round, number)
        });
        first.map(|(prio, .., number)| (prio, number))
    }

    /// spec 010 FR106: the task whose turn it is stands first in its order whatever the sessions' tasks do: queued, taken, waiting for a task or
    /// for something else, going on, too long, ended, and with their session at its end.
    #[test]
    fn the_first_in_order_is_the_one_that_is_looked_for() {
        const WORKERS: usize = 24;
        let mut random = Random::new(0x5ea75);
        let (mut asked, mut of_many) = (0, 0);
        for _ in 0..40 {
            let mut st = State::new(8);
            st.running.resize_with(WORKERS, || None);
            st.idle_std_workers = WORKERS as u32;
            let sessions = 1 + random.below(12) as u64;
            // (0: of no session, which a `lean`'s shell gives workers later on)
            let workers = |session: u64, late: bool| match session {
                0 => late.then_some(3),
                n => (n % 4 != 0).then_some(1 + (n % 3) as u32),
            };
            for step in 0..2000 {
                let whose = {
                    let session = random.below(sessions as usize + 1) as u64;
                    let workers = workers(session, step > 1000);
                    Whose { session, workers }
                };
                let w = random.below(WORKERS);
                let seats = [Seat::Gets, Seat::Waits, Seat::Long, Seat::Taken];
                match random.below(16) {
                    0..5 => {
                        let prio = [0, 0, 0, 1, 8][random.below(5)];
                        st.queue(prio, whose, null_mut());
                    }
                    5..11 => {
                        if let (None, Some(next)) = (st.seat(w), st.first()) {
                            let first = looked_for(&st, false);
                            let of = |st: &State| {
                                let its = st.of_sessions.values().flat_map(|its| &its.lines);
                                its.flat_map(|l| &l.tasks).map(|q| q.number).collect()
                            };
                            let before: BTreeSet<u64> = of(&st);
                            st.take(w, next);
                            let taken = before.difference(&of(&st)).next().copied();
                            assert_eq!(first.map(|(_, number)| number), taken);
                        }
                    }
                    11..13 => {
                        if st.seat(w).is_some_and(|s| s != Seat::Over) {
                            st.sits(w, seats[random.below(4)]);
                        }
                    }
                    13..15 => {
                        if st.seat(w).is_some() {
                            st.ends(w);
                        }
                    }
                    _ if whose.session > 0 && random.below(20) == 0 => {
                        st.end_lines(whose.session);
                        st.session_ends(whose.session);
                    }
                    _ => {}
                }
                for modules in [false, true] {
                    let first = st.first_of(modules).map(|n| {
                        let its = &st.of_sessions[&n.whose.session];
                        let is_its = |l: &&Line| l.prio == n.prio && l.workers == n.whose.workers;
                        (
                            n.prio,
                            its.lines.iter().find(is_its).unwrap().tasks[0].number,
                        )
                    });
                    assert_eq!(first, looked_for(&st, modules));
                    asked += usize::from(first.is_some());
                }
                let lines = st.of_sessions.values().map(|its| its.lines.len());
                of_many += usize::from(lines.sum::<usize>() > 5);
                let queued = st.of_sessions.values().flat_map(|its| &its.lines);
                let queued: usize = queued.map(|l| l.tasks.len()).sum();
                assert_eq!(queued, st.queues_size as usize);
            }
        }
        assert!(asked > 50_000 && of_many > 20_000, "{asked}, {of_many}");
    }
}

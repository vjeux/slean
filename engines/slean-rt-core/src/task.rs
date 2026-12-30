//! Tasks and promises: Lean's task manager (a priority queue of tasks run by a pool of worker
//! threads, plus dedicated threads for priorities above `LEAN_MAX_PRIO`), ported from the
//! `task_manager` of `src/runtime/object.cpp` (Lean 4, Apache 2.0). Without a task manager
//! (`lean_init_task_manager_using(0)`), tasks run immediately, as in Lean.

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::lean::*;
use crate::session::Session;
use core::cell::{Cell, UnsafeCell};
use core::cmp::Reverse;
use core::ffi::c_void;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU32, Ordering, fence};
use slean_base::hash::table::{FxBuildHasher, FxHashMap};
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError, TryLockError};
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
}

// spec 010 FR100: which worker rests, and when one is woken. Each of these chooses between ways that are each right
// (proofs/TaskWakeups.lean).
/// A worker whose task has ended rests, though something is there to run, where the manager's lock is crowded, this many others have asked
/// for their next task and aren't told yet, and its own took less than [`SHORT`]: those run what's there.
const ENOUGH_ASK: u32 = 4;
/// Waking a worker takes longer than such a task.
const SHORT: Duration = Duration::from_micros(50);
/// How long a settled task is left to the workers that are awake, before one that sleeps gets it ([`State::looker`]).
const WAITS_FOR: Duration = Duration::from_micros(100);
/// How often whoever has something to do with the manager's lock finds it taken, in [`ALWAYS`], where it's crowded, so that a worker may
/// rest: then those that are awake take all that it lets through, and one more would only wait there, too.
const CROWDED: u32 = ALWAYS / 8 * 7;
/// And where it's busy: then none is woken for what one that's awake takes soon, if nearly all tasks that ended lately were short, this
/// many of them in [`ALWAYS`]. (Where they are long, nobody who's awake comes soon.)
const BUSY: u32 = ALWAYS / 2;
const MOSTLY: u32 = ALWAYS / 8 * 7;
const ALWAYS: u32 = 1 << 16;

/// spec 010 FR107: with more than this many entries in the line whoever hands one in waits for the manager's lock ([`Lock::sees_to`]).
const LONG_LINE: usize = 64;

/// spec 010 FR107: how many times a thread that gives the manager's lock back does first what others have handed in.
const SERVES: usize = 8;

/// spec 010 FR96: how long a standard worker that has just run a task, and finds none, looks on before it waits: the next one often
/// comes from the event loop or another worker within microseconds, and waking a thread takes longer. One worker at a time does.
const LOOKS_ON: Duration = Duration::from_micros(20);

// The `unsafe` blocks of this file rely on these invariants, cited as T1-T5, and on `lean.h`'s
// object model (object.rs's O1-O4):
// T1. `TaskManager::state` is read and written only while `mutex` is held: `st()`'s `&mut State`
//     lives within such a span, never across an unlock. A function taking a `&mut Lock` is
//     called with it held and returns with it held.
// T2. `TASK_MANAGER` is set once, by `lean_init_task_manager_using` before any task exists, and
//     cleared by `lean_finalize_task_manager` after the workers exited. The manager itself is
//     never freed, so `tm()`'s `&'static` stays valid.
// T3. An unfinished task's `m_imp` belongs to whoever holds the task's lock ([`lock_of`]): its list of dependents and
//     `m_deleted` are read and written only under it, and so is `m_value`'s store: the end of a task clears `m_imp`, then
//     stores the value (Release), and writes nothing to the task after that. Its closure is put there under that lock, and
//     taken by one exchange, by whoever has the task and begins it or by its death: one of them has it then, and needs no
//     lock for it ([`TaskManager::begin`]). What is constant (`m_prio`, `m_keep_alive`) and the atomic `m_canceled` are read
//     without. `m_next_dep` belongs to the list that the task is in: to whoever holds the lock of the task whose list it is,
//     and to the thread that took the list when that one ended or died. Of a task that has begun, which is in no list, it's
//     where the closure lies until it's run ([`Begun`]), and belongs to whoever has the task. A task is in one list or one
//     queue at most, or on the one thread that runs it, and that one frees it if it's dead (`DELETED`). Readers load
//     `m_value` with Acquire. A task holding its value is its last owner's to free. One without is in its session's table,
//     whose tasks [`abandon_tasks`] reads with all locks held: it leaves the table with its lock held too, or while its
//     session counts it among those that run, before it is freed ([`free_dead`]).
// T4. Task, imp and promise cells are small objects of their `lean.h` layouts, each freed once
//     (`free_task`, `free_task_imp`, `deactivate_promise`).
// T5. A running task's imp stays live while its closure runs; `CURRENT_TASK` names that task on
//     the thread running it.
// T6. The manager's lock comes first, then one task's, then the line's ([`TaskManager::line`]): a thread that holds one of them takes
//     none that comes before it, but for a try at the manager's, which waits for nothing ([`Lock::gets_it`]). Two tasks' locks are held at
//     once only by [`abandon_tasks`], which takes all of them in their order.
//     Neither is held where Lean code runs or an object is released, which can end a task ([`Later`]).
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

/// Which of [`LOCKS`] the task `t` has.
fn lock_index(t: *mut lean_task_object) -> usize {
    // (by all of the address: threads that do the same have their tasks at the same places of their pages)
    let hash = (t as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    // fits: its highest eight bits
    (hash >> 56) as usize % LOCKS_OF_TASKS
}

/// The lock number `i` of [`LOCKS`], taken.
fn lock_at(i: usize) -> MutexGuard<'static, Waiters> {
    LOCKS[i].0.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The lock of the task `t`, taken.
fn lock_of(t: *mut lean_task_object) -> TaskLock {
    in_order(TASK_S, true);
    TaskLock(lock_at(lock_index(t)))
}

/// A task's lock, held, with those that wait for one of its tasks.
struct TaskLock(MutexGuard<'static, Waiters>);

impl Drop for TaskLock {
    fn drop(&mut self) {
        in_order(TASK_S, false);
    }
}

/// The calling thread takes the manager's lock or a task's, or gives it back: in debug builds, whether it keeps to their order (T6).
#[inline(always)]
fn in_order(whose: u8, takes: bool) {
    #[cfg(debug_assertions)]
    {
        thread_local!(static HOLDS: Cell<u8> = const { Cell::new(0) });
        let holds = HOLDS.get();
        assert!(
            !takes || holds < whose,
            "the manager's lock first, then one task's (T6)"
        );
        HOLDS.set(if takes { holds | whose } else { holds & !whose });
    }
    let _ = (whose, takes);
}
const MANAGER_S: u8 = 1;
const TASK_S: u8 = 2;
const LINE_S: u8 = 4;

/// A place where a test holds the calling thread up, so that others do what they rarely do in time.
#[inline(always)]
fn at(place: Stop) {
    #[cfg(test)]
    tests::held_up(place);
    let _ = place;
}

/// The places of [`at`].
#[derive(Clone, Copy, PartialEq, Debug)]
enum Stop {
    /// A thread is about to sleep, for as long as nobody wakes it, and gives the manager's lock back by that: it has looked at the line.
    Sleeps,
    /// A `sync` task's closure is taken, and the value of the task before it isn't stored.
    Begins,
    /// A `bind` has found that its inner task has no value, and isn't in its list.
    Nests,
    /// A task's value can be seen, and what its end owes isn't done, nor does it stand in the line.
    Owes,
    /// A thread is among those that wait for a task, and nobody knows yet that it gives up its seat.
    Waits,
    /// A task's last reference is gone, and its closure is about to be taken, with its lock held.
    Dies,
    /// The process ends, and the thread that ends it has the manager's lock and has looked at the line.
    Shuts,
}

/// spec 010 FR107: what a `sync` task has for its closure from when it's taken until the value of the task before it is stored: who asks
/// for its state in between waits for that. (No object's address.)
const BEGINS: *mut lean_object = 1 as *mut lean_object;

/// A task that runs from now on, by official Lean's reckoning: its closure is taken, so its state says so. Until it's run that lies in the
/// task's imp, where a list has its link to the next one: this one is in no list.
struct Begun(Ready);

impl Begun {
    /// The calling thread has taken the closure (owned) of the task of `ready`.
    unsafe fn new(ready: Ready, closure: *mut lean_object) -> Begun {
        // SAFETY: T3: the task is in no list, and its link is whose it is.
        unsafe { (*imp_of(ready.task())).m_next_dep = closure.cast() };
        Begun(ready)
    }
    /// The closure (owned), once.
    unsafe fn takes_closure(&self) -> *mut lean_object {
        // SAFETY: T3, as above.
        unsafe { core::mem::replace(&mut (*imp_of(self.0.task())).m_next_dep, null_mut()).cast() }
    }
}

/// Tasks that can run, in their order. (It's one, nearly always, and takes no memory of its own then.)
#[derive(Clone, Default)]
struct List {
    first: Option<Ready>,
    more: VecDeque<Ready>,
}

impl List {
    fn push(&mut self, ready: Ready) {
        if self.is_empty() {
            self.first = Some(ready);
        } else {
            self.more.push_back(ready);
        }
    }
    fn is_empty(&self) -> bool {
        self.first.is_none() && self.more.is_empty()
    }
}

impl From<Option<Ready>> for List {
    fn from(first: Option<Ready>) -> List {
        List {
            first,
            more: VecDeque::new(),
        }
    }
}

impl Iterator for List {
    type Item = Ready;
    fn next(&mut self) -> Option<Ready> {
        self.first.take().or_else(|| self.more.pop_front())
    }
}

/// spec 010 FR107: a task that has been settled to run next, with its seat: it has begun by that, and runs as soon as a worker has it.
struct Decided {
    begun: Begun,
    running: Running,
}

/// What a standard worker does next.
enum Then {
    /// `slept`: it was given the task while it slept, and is on its way until it says that it's awake ([`Ended::is_here`]).
    Runs { begun: Begun, slept: bool },
    /// It gives its memory back for [`collect_all`], and asks again.
    Sweeps,
    /// spec 044 FR58: a run has ended that it ran something of. It lets go of what it remembers, gives its memory back if that's
    /// [`GIVES_BACK`], and asks again.
    Forgets(u8),
    /// Its thread ends.
    Ends,
}

/// spec 010 FR37: where an idle worker stands among those that sleep.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// On top: it has just run a task.
    Warm,
    /// Where it was: it only gave its memory back for `collect_all`.
    Keep,
    /// At the bottom: back from giving its memory back after an idle time, or new.
    Cold,
}

/// What a worker says of itself when it asks what it does next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asks {
    /// Its thread is new.
    New,
    /// It gave its memory back.
    Back(Place),
    /// Its task has ended.
    Ended,
    /// So it has, and was a short one ([`SHORT`]).
    MayRest,
    /// So it has, and the worker has to give its memory back first, for [`collect_all`].
    Sweeps,
    /// So it has, and its thread ends (spec 010 FR21): there is room now for the stack that a task expects, and the next one gets a worker
    /// that has one.
    Ends,
}

/// spec 010 FR107: a standard worker's own place. It asks what it does next by an entry in the line, and whoever does that with the
/// manager's lock writes the answer here, at once or, if it's to sleep, later: a task that has begun by that, and has its seat. So a worker
/// needs no lock for it.
struct Own {
    me: usize,
    thread: OnceLock<std::thread::Thread>,
    /// [`SLEEPS`], [`TOLD`] and [`PARKED`]; 0 from when it asks.
    state: AtomicU8,
    /// The answer, which is there while `state` says [`TOLD`].
    next: UnsafeCell<Option<Then>>,
    /// When it looks again though nobody has told it anything.
    until: Mutex<Option<Instant>>,
    /// Its place among those that sleep ([`State::sleepers`]), with the manager's lock held, which no other has: above 0 for those that
    /// slept after a task, the last one highest, and below for the others, the last one lowest.
    rank: Cell<i64>,
    /// When its task began, and the last [`COLLECT_EPOCH`] that it has seen.
    since: Cell<Instant>,
    epoch: Cell<usize>,
    /// What it was told of a run's end while it was awake ([`FORGETS`], [`GIVES_BACK`]), and sees to before it sleeps. With the manager's lock held.
    forgets: Cell<u8>,
}
// SAFETY: `since` and `epoch` are the worker's own (whoever answers it reads `epoch`, too, while it waits for that); `rank` and `forgets` are
// used with the manager's lock held; `next` is written by whoever has that lock, before it says `TOLD`, and taken by the worker once it has seen
// that, before it asks again.
unsafe impl Sync for Own {}
/// It's one of [`State::sleepers`].
const SLEEPS: u8 = 1;
const TOLD: u8 = 2;
/// Its thread is parked, or about to be: it has to be woken.
const PARKED: u8 = 4;
/// It was put to rest, so more tasks wait than those that are awake get through the lock (spec 010 FR100).
const RESTS: u8 = 8;

impl Own {
    fn new(me: usize) -> Arc<Own> {
        Arc::new(Own {
            me,
            thread: OnceLock::new(),
            state: AtomicU8::new(0),
            next: UnsafeCell::new(None),
            until: Mutex::new(None),
            rank: Cell::new(0),
            since: Cell::new(Instant::now()),
            epoch: Cell::new(COLLECT_EPOCH.load(Ordering::Acquire)),
            forgets: Cell::new(0),
        })
    }
    fn until(&self) -> MutexGuard<'_, Option<Instant>> {
        self.until.lock().unwrap_or_else(PoisonError::into_inner)
    }
    /// What the worker, whose task ends, says of itself.
    fn asks(&self, now: Instant) -> Asks {
        if self.epoch.get() != COLLECT_EPOCH.load(Ordering::Acquire) {
            Asks::Sweeps
        } else if crate::init::would_get_more_stack() {
            Asks::Ends
        } else if now.saturating_duration_since(self.since.get()) < SHORT {
            Asks::MayRest
        } else {
            Asks::Ended
        }
    }
    fn is_told(&self) -> bool {
        self.state.load(Ordering::Acquire) & TOLD != 0
    }
    /// The worker is told what it does next, by whoever has the manager's lock.
    fn tells(self: &Arc<Own>, lock: &mut Lock, next: Then) {
        // SAFETY: the worker reads it only once it's told.
        unsafe { *self.next.get() = Some(next) };
        if self.state.swap(TOLD, Ordering::AcqRel) & PARKED != 0 {
            lock.later(Later::Told(self.clone()));
        }
    }
    /// The worker, which sleeps, looks again at `until`.
    fn looks_again(&self, until: Instant) {
        *self.until() = Some(until);
        if let Some(thread) = self.thread.get() {
            thread.unpark();
        }
    }
    /// The answer, for which the worker waits if it has to, until its time is over ([`Own::until`]) or that of `idle`, which
    /// `for_long` gives when it goes to sleep: none then.
    fn told(
        &self,
        m: &TaskManager,
        idle: &mut Option<Instant>,
        for_long: impl Fn() -> Option<Instant>,
    ) -> Option<Then> {
        // (somebody is about to answer: [`Lock::sees_to`])
        let answered = || self.state.load(Ordering::Acquire) != 0;
        let _ = slean_base::sync::comes_soon(answered);
        // spec 010 FR96: the next task often comes within microseconds, from the event loop or another task, and waking a worker that
        // sleeps takes longer than that: one of those that have none looks a little longer
        let may_look_on = self.state.load(Ordering::Relaxed) & (TOLD | RESTS) == 0;
        if may_look_on && !m.looks_on.swap(true, Ordering::Relaxed) {
            let since = Instant::now();
            while !self.is_told() && since.elapsed() < LOOKS_ON {
                (0..16).for_each(|_| core::hint::spin_loop());
            }
            m.looks_on.store(false, Ordering::Relaxed);
        }
        while !self.is_told() {
            if self.state.fetch_or(PARKED, Ordering::AcqRel) & TOLD != 0 {
                break;
            }
            *idle = idle.or_else(&for_long);
            let until = *self.until();
            match (*idle).into_iter().chain(until).min() {
                None => std::thread::park(),
                Some(until) => match until.checked_duration_since(Instant::now()) {
                    Some(left) if !left.is_zero() => std::thread::park_timeout(left),
                    _ => return None,
                },
            }
        }
        // SAFETY: it's told.
        unsafe { (*self.next.get()).take() }
    }
}

/// A task that can run, with its session, which counts it as queued: looked up before the manager's lock is taken, which many wait for.
#[derive(Clone)]
struct Ready {
    task: NonNull<lean_task_object>,
    session: Option<Arc<Session>>,
}

impl Ready {
    /// The unfinished task `t`.
    unsafe fn new(t: *mut lean_task_object, session: Option<Arc<Session>>) -> Ready {
        // SAFETY: a task (the caller's contract).
        let task = unsafe { NonNull::new_unchecked(t) };
        Ready { task, session }
    }
    fn task(&self) -> *mut lean_task_object {
        self.task.as_ptr()
    }
    /// Its priority, which never changes.
    fn prio(&self) -> u32 {
        // SAFETY: T3: a task that can run is unfinished, dead or not, and has its imp as long as somebody has this.
        unsafe { (*imp_of(self.task())).m_prio }
    }
}
// SAFETY: T3: a task that can run belongs to whoever has this.
unsafe impl Send for Ready {}

/// spec 010 FR107: what a task's end does with the manager's lock held in Lean's runtime, handed in before its value can be seen: whoever
/// has that lock next does it, before anything else ([`TaskManager::work_off`]).
struct Ended {
    /// The tasks that can run now, in their order.
    ready: List,
    /// The standard worker whose task it was, by its number, or that is there and has none, and what it says of itself: it's told what it
    /// does next. It asked at that time.
    worker: Option<(usize, Asks, Instant)>,
    /// spec 010 FR96: a standard worker that was given a task while it slept is awake now ([`State::coming`]).
    is_here: bool,
    /// This standard worker's task waits for another one from now on, and gives up its seat for that.
    waits: Option<Arc<Waiter>>,
    /// Those that waited for it and have a seat to get back.
    waiters: Vec<Arc<Waiter>>,
    rare: Option<Box<Rare>>,
}

impl Ended {
    fn of(ready: List) -> Ended {
        Ended {
            ready,
            worker: None,
            is_here: false,
            waits: None,
            waiters: Vec::new(),
            rare: None,
        }
    }
}

/// spec 010 FR107: what has been handed in, in the order in which the values were stored, and those that waited for a task that has its
/// value, but whose end isn't through, and that have a seat to get back: they go on at the next end of any task that is.
#[derive(Default)]
struct HandedIn {
    ended: Vec<Ended>,
    waited: Vec<Arc<Waiter>>,
}

/// What an [`Ended`] seldom has, one of these at most.
enum Rare {
    /// The rest of a `bind` whose inner task ended just before it waited for that. Lean's runtime queues it without asking whether it's
    /// dead by now, so a worker may be made for it (spec 010 FR110), and it stands before those of `ready`.
    Late(Ready),
    /// What the event loop's thread has for the session of this number.
    Beside(u64, Beside),
}

/// spec 044 FR44: a `sync` task that the event loop's thread would run ([`TaskManager::run_beside_the_loop`]), and those that can run
/// after it: they're handed on when it has run.
struct Beside {
    begun: Begun,
    rest: Vec<List>,
}

struct State {
    std_workers: Vec<slean_base::thread::JoinHandle<()>>,
    /// How many of them are past their last task.
    std_workers_past: usize,
    /// What each standard worker runs.
    running: Vec<Option<Running>>,
    /// Each standard worker's own place.
    owns: Vec<Arc<Own>>,
    /// spec 010 FR96: how many standard workers are on their way: threads that start and haven't asked for a task yet, and those that were
    /// given one while they slept and haven't said yet that they're awake. While there's one, nobody else is woken for what is queued; that
    /// none of it is left lying so is proved (proofs/TaskWakeups.lean).
    coming: u32,
    /// How many standard workers give their memory back, and ask for a task after that.
    away: u32,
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
    /// spec 010 FR110: which entry of the line is being done, or what else is done with the lock held ([`TaskManager::entry_ends`]).
    entry: u64,
    /// Whether Lean's runtime makes no more workers: the process ends.
    is_over: bool,
    /// spec 010 FR83: the round of the task taken last.
    round: u64,
    /// What the tasks of each session do that has any running or queued, by its number.
    of_sessions: hashbrown::HashMap<u64, OfSession>,
    /// The sleeping standard worker that looks again by itself.
    looker: Option<Looker>,
    /// How many tasks have left the row [`State::decided`] so far.
    given: u64,
    /// Whether a task has given up its seat in this hold of the lock: its worker doesn't come soon.
    one_waits: bool,
    /// spec 010 FR100: how often whoever has something to do with the manager's lock finds it taken, in [`ALWAYS`]: the last thirty-two or
    /// so count.
    crowd: u32,
    /// spec 010 FR100: how many of the tasks that ended lately were short ([`SHORT`]), in [`ALWAYS`]: the last thirty-two or so count.
    short: u32,
    /// spec 010 FR37: the standard workers that have nothing to run, by their ranks ([`Own::rank`]): the last one had a task most recently.
    sleepers: VecDeque<Arc<Own>>,
    /// The ranks of the hottest and of the coldest worker that ever slept.
    sleepers_ranks: (i64, i64),
    /// spec 010 FR47: the tasks that wait in [`blocking`] without a seat, at most `seats`.
    lent: u32,
    /// spec 010 FR77: how many workers stock Lean has for the tasks of no session, when they are a `lean`'s.
    own_workers: Option<u32>,
    /// Since when what runs holds back the queued tasks: since the last one was taken, or the first one queued.
    held_back_since: Instant,
    /// spec 044 FR39: the queued tasks of sessions that ended, which `leftover_threads` threads of their
    /// own run ([`TaskManager::leave_over`]).
    leftovers: VecDeque<Ready>,
    /// (the memory for the line's entries while they're done)
    done: Vec<Ended>,
    /// spec 010 FR107: what has been settled to run next, with its seat, and no worker has yet, the first to be settled first. The next
    /// worker that asks gets the first of them, and while there's one, a worker is on its way or has asked ([`TaskManager::gives_out`]).
    decided: VecDeque<Decided>,
    leftover_threads: u32,
    /// spec 044 FR44: what each session, by its number, still has to run in place of the event loop's
    /// thread, and what the process's own code has, by 0; a thread for each does
    /// ([`TaskManager::run_beside_the_loop`]).
    beside_the_loop: Vec<(u64, VecDeque<Beside>)>,
}

/// [`State::looker`]: when the clock may allow one more of the queued tasks ([`State::next`]), or, where a worker was put to rest (spec 010
/// FR100), once, [`WAITS_FOR`] after that.
struct Looker {
    me: usize,
    until: Instant,
    /// [`State::long`] when `until` was worked out: it's sooner when there are fewer.
    long: u32,
    /// The latter, with how many had been taken out of the row by then ([`State::given`]).
    of_rest: Option<u64>,
}

/// A thread that waits for a task ([`TaskManager::wait_for`]).
struct Waiter {
    thread: std::thread::Thread,
    /// The standard worker that it is, if it's one: its task gives up its seat for the wait.
    worker: Option<usize>,
    /// How that task ran before, once it has given up its seat ([`Ended::waits`]).
    before: Cell<Option<Seat>>,
    /// The task it waited for is done, and its own runs as before: whoever ended that one said so for it ([`State::back`]).
    over: AtomicBool,
}
// SAFETY: `before` is used with the manager's lock held.
unsafe impl Sync for Waiter {}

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
    /// Code of slean's own waits in it ([`blocking`]), which there's nothing like in stock Lean: what it waits for may need a queued task,
    /// so there's one more worker for that time, too.
    Lends,
    /// It waits for something else ([`waiting`]).
    Waits,
    /// spec 010 FR77: it held back the queued ones for too long ([`State::next`]).
    Long,
    /// spec 044 FR39: its session ended.
    Over,
}

/// What a session's tasks do, on standard workers and in the queues. (Changed by [`State::change`].)
#[derive(Default)]
struct OfSession {
    /// Those that run and don't wait for another task.
    workers: u32,
    /// Those that compute: they have a seat, or none as they took too long.
    compute: u32,
    /// spec 010 FR110: the workers that Lean's runtime would have made for these tasks by now. It never goes down.
    made: u32,
    /// Those that have one of them: all that have begun and haven't ended.
    busy: u32,
    /// Those of them for each of which there's room for one worker more ([`Seat::Gets`], [`Seat::Lends`]).
    raises: u32,
    /// How many are queued.
    queued: u32,
    /// How many of those `made` had nothing to do when the entry of this number began ([`State::entry`]).
    idle: u32,
    of_entry: u64,
    /// The first round that none of its queued tasks has.
    next_round: u64,
    /// Since when none of a module's tasks computes, which one did before ([`KEPT_FOR`]).
    idle_since: Option<Instant>,
    /// Those that are queued.
    lines: Vec<Line>,
    /// Whose work they are, by which others know how many are at work ([`OfSession::says`]).
    run: Option<Arc<slean_base::desks::Run>>,
}

impl OfSession {
    /// Another number of them compute, or are queued: that's told to those who ask it without the manager's lock (`slean_base::desks`).
    fn says(&self) {
        if let Some(run) = &self.run {
            run.has_tasks((self.compute + self.queued) as usize);
        }
    }

    /// spec 010 FR77, FR110: whether Lean's runtime, which makes `workers` at most for these tasks, or `seats`, would have one for one more
    /// of them.
    fn has_worker_left(&self, workers: Option<u32>) -> bool {
        // (the worker that asks runs none)
        workers.is_none_or(|n| self.busy - self.raises < n) && self.busy < self.made
    }

    /// spec 010 FR110: the entry number `entry` is about to change something of these tasks, for which Lean's runtime makes `limit` workers
    /// at most: how many of those that it has made have nothing to do is asked before that.
    fn looks(&mut self, entry: u64, limit: u32) {
        if self.of_entry != entry {
            // (modules share their seats: a queued task that lacks only that has its worker in Lean's runtime)
            let places = (limit + self.raises).saturating_sub(self.busy);
            let free = self.made.saturating_sub(self.busy);
            self.idle = free.saturating_sub(self.queued.min(places));
            self.of_entry = entry;
        }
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

/// spec 010 FR83: when it's a line's turn: that of the session with the fewest tasks that compute comes first, and among those the one
/// whose first task has the lowest round, and was queued first. (No two tasks have one number, so no two lines have one turn.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Turn {
    compute: u32,
    round: u64,
    number: u64,
}

/// A task in a queue.
struct Queued {
    ready: Ready,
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
            owns: Vec::new(),
            coming: 0,
            away: 0,
            seats,
            seats_taken: 0,
            num_dedicated_workers: 0,
            queues_size: 0,
            turns: Default::default(),
            seated: Default::default(),
            long: 0,
            queued: 0,
            entry: 0,
            is_over: false,
            round: 0,
            of_sessions: hashbrown::HashMap::new(),
            looker: None,
            given: 0,
            one_waits: false,
            crowd: 0,
            short: 0,
            sleepers: VecDeque::new(),
            sleepers_ranks: (0, 0),
            lent: 0,
            own_workers: None,
            held_back_since: Instant::now(),
            leftovers: VecDeque::new(),
            beside_the_loop: Vec::new(),
            done: Vec::new(),
            decided: VecDeque::new(),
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
        its.says();
        for l in &its.lines {
            if let Some(turn) = its.turn(l) {
                let workers = l.workers;
                self.turns[l.prio].insert(turn, Whose { session, workers });
            }
        }
        r
    }

    /// `task`, of `whose`, is queued behind the others of its session's: in the round after theirs, or in this one.
    fn queue(&mut self, prio: usize, whose: Whose, ready: Ready) {
        let Whose { session, workers } = whose;
        let its = self.of_sessions.entry(session).or_default();
        its.run.get_or_insert_with(|| {
            let run = ready.session.as_ref().map(|s| s.as_a_run().clone());
            run.unwrap_or_else(slean_base::desks::nobodys)
        });
        let round = its.next_round.max(self.round);
        its.next_round = round + 1;
        let queued = Queued {
            ready,
            round,
            number: self.queued,
        };
        self.queued += 1;
        self.queues_size += 1;
        // spec 010 FR110
        let limit = workers.unwrap_or(self.seats);
        its.looks(self.entry, limit);
        its.queued += 1;
        its.says();
        if its.idle == 0 && its.made < limit + its.raises && !self.is_over {
            self.change(session, |its| its.made += 1);
        }
        let its = self.of_sessions.get_mut(&session).expect("made above");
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

    /// [`State::first`] as the process ends, when Lean's runtime holds no worker back any more: each that has nothing to do takes what's
    /// queued, however many run by then.
    fn first_at_the_end(&self) -> Option<Next> {
        let its = self.of_sessions.iter();
        let its = its.filter(|(_, its)| its.busy < its.made);
        let lines =
            its.flat_map(|(&session, its)| its.lines.iter().map(move |l| (session, its, l)));
        let (session, _, l) = lines.min_by_key(|(_, its, l)| {
            let first = &l.tasks[0];
            (Reverse(l.prio), its.compute, first.round, first.number)
        })?;
        let (prio, workers) = (l.prio, l.workers);
        Some(Next {
            prio,
            whose: Whose { session, workers },
        })
    }

    /// The process ends, and those of the workers of Lean's runtime that have found nothing queued have left for good.
    fn idle_ones_leave(&mut self) {
        let all: Vec<u64> = self.of_sessions.keys().copied().collect();
        for session in all {
            self.change(session, |its| its.made = its.busy);
        }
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

    /// The queued task `next` leaves the queue, with a seat, at the time `now`.
    fn take(&mut self, next: &Next, now: Instant) -> Ready {
        let &Next { prio, whose } = next;
        let first = |its: &mut OfSession| {
            let is_its = |l: &Line| l.prio == prio && l.workers == whose.workers;
            let at = its.lines.iter().position(is_its).expect("its line");
            let first = its.lines[at].tasks.pop_front();
            if its.lines[at].tasks.is_empty() {
                its.lines.swap_remove(at);
            }
            its.queued -= 1;
            first.expect("a queued task")
        };
        let queued = self.count(whose, None, Some(Seat::Taken), first);
        self.queues_size -= 1;
        self.round = self.round.max(queued.round);
        self.held_back_since = now;
        queued.ready
    }

    /// The standard worker `w`, idle until now, runs what `running` says.
    fn begins(&mut self, w: usize, running: Running) {
        if running.seat == Seat::Taken && running.whose.workers.is_some() {
            self.seated.insert((running.since, w));
        }
        self.running[w] = Some(running);
    }

    /// Whether nothing is there for a standard worker.
    fn is_empty(&self) -> bool {
        self.queues_size == 0 && self.decided.is_empty()
    }

    /// What `running` says never runs.
    fn never_begins(&mut self, running: Running) {
        self.count(running.whose, Some(running.seat), None, |_| ());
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
        let (round, entry, is_over) = (self.round, self.entry, self.is_over);
        let limit = whose.workers.unwrap_or(self.seats);
        let raises = |s: Option<Seat>| matches!(s, Some(Seat::Gets | Seat::Lends));
        let (r, over) = self.change(whose.session, |its| {
            // spec 010 FR110
            its.looks(entry, limit);
            if raises(to) && !raises(from) && its.idle == 0 && !is_over {
                its.made += 1;
            }
            change(&mut its.raises, raises(from), raises(to));
            change(&mut its.busy, from.is_some(), to.is_some());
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
            // (what Lean's runtime has made stays as long as the session, or the process)
            (f(its), is_new && its.lines.is_empty() && its.made == 0)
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
            self.one_waits |= to != Seat::Taken;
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
    }

    /// The standard worker `w` has nothing to run and sleeps, at its place `at`.
    fn sleeps(&mut self, w: usize, at: Place, how: u8) {
        let own = self.owns[w].clone();
        match at {
            Place::Warm => {
                self.sleepers_ranks.0 += 1;
                own.rank.set(self.sleepers_ranks.0);
            }
            Place::Keep if own.rank.get() != 0 => {}
            Place::Keep | Place::Cold => {
                self.sleepers_ranks.1 -= 1;
                own.rank.set(self.sleepers_ranks.1);
            }
        }
        own.state.fetch_or(how, Ordering::AcqRel);
        let i = self
            .sleepers
            .partition_point(|o| o.rank.get() < own.rank.get());
        self.sleepers.insert(i, own);
    }

    /// Somebody who had something to do with the manager's lock found it `taken`, or free.
    fn finds_it(&mut self, taken: bool) {
        self.crowd = self.crowd - self.crowd / 32 + if taken { ALWAYS / 32 } else { 0 };
    }

    /// The first of the tasks that are settled ([`State::decided`]) leaves the row.
    fn first_settled(&mut self) -> Option<Decided> {
        let first = self.decided.pop_front();
        self.given += u64::from(first.is_some());
        first
    }

    /// How many tasks compute. (Those that have been settled to run next have seats, and don't compute yet.)
    fn computing(&self) -> u32 {
        let settled = self.decided.iter();
        let settled = settled.filter(|d| d.running.seat == Seat::Taken).count();
        // fits: a part of the seats
        self.seats_taken - settled as u32 + self.long
    }

    /// The standard worker `own` sleeps no more. Whether it did.
    fn is_up(&mut self, own: &Own) -> bool {
        if self.looker.as_ref().is_some_and(|l| l.me == own.me) {
            self.looker = None;
            *own.until() = None;
        }
        let rank = |o: &Arc<Own>| o.rank.get();
        let at = self.sleepers.binary_search_by_key(&own.rank.get(), rank);
        at.is_ok_and(|i| self.sleepers.remove(i).is_some())
    }

    /// spec 044 FR39: takes out what is queued of the session `id`, which has ended: its tasks, by priority and in order.
    fn end_lines(&mut self, id: u64) -> Vec<Ready> {
        let mut lines = self.change(id, |its| {
            its.queued = 0;
            core::mem::take(&mut its.lines)
        });
        lines.sort_by_key(|l| l.prio);
        let tasks = lines.into_iter().flat_map(|l| l.tasks);
        let tasks: Vec<_> = tasks.map(|q| q.ready).collect();
        // fits: a part of `queues_size`
        self.queues_size -= tasks.len() as u32;
        tasks
    }

    /// spec 044 FR39: the session `id` ended, and has none queued: its tasks go on without seats.
    fn session_ends(&mut self, id: u64) {
        if let Some(its) = self.of_sessions.get_mut(&id) {
            // (nothing of it is queued any more, so it needs none of Lean's workers)
            (its.next_round, its.idle_since, its.made) = (0, None, 0);
            if its.busy == 0 {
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
        // (and those that have been settled to run next)
        for i in 0..self.decided.len() {
            let r = &mut self.decided[i].running;
            if r.whose.session == id {
                let (whose, from) = (r.whose, core::mem::replace(&mut r.seat, Seat::Over));
                self.count(whose, Some(from), Some(Seat::Over), |_| ());
            }
        }
    }
}

pub(crate) struct TaskManager {
    mutex: Mutex<()>,
    state: UnsafeCell<State>,
    /// Set at shutdown with the lock and that of the line held; read anywhere (`IO.checkCanceled` reads it without them).
    shutting_down: AtomicBool,
    /// spec 010 FR77: whether a `lean` runs here, a module's or a plain one, whose tasks give up their seats.
    lean_runs: AtomicBool,
    /// spec 010 FR96: whether a worker that has nothing to run looks on ([`LOOKS_ON`]).
    looks_on: AtomicBool,
    /// spec 010 FR100: how many standard workers ask what they do next, and aren't told yet. Each counts itself before it does, and is off
    /// the count with the lock held: while there's one, nobody is woken for what is queued.
    back: AtomicU32,
    /// How many threads are blocked in `wait_any`, on `task_finished_cv` and with the manager's lock, woken at every
    /// task's end.
    any_waiters: AtomicU32,
    /// Whether there are any in [`HandedIn::waited`].
    waited: AtomicBool,
    /// spec 010 FR107: a value is stored with this lock held, and with it what its end has to do is written down.
    line: Mutex<HandedIn>,
    /// Whether anything stands in the line, set and cleared with its lock held.
    more: AtomicBool,
    /// How many of its workers had no task that computes when its lock was given back last ([`workers_left`]).
    left: AtomicU32,
    /// Whether the one that has the manager's lock is doing what an end that can be seen owes. Only that one writes it: it's set before the
    /// entry leaves the line, or before the value can be seen that never had one there ([`TaskManager::ends_first`]), or the process's end.
    doing: AtomicBool,
    /// Whether whoever has the manager's lock doesn't look at the line once more after he has given it back ([`Lock::others_wait`]): then
    /// whoever hands something in waits for the lock himself ([`Lock::sees_to`]).
    they_wait: AtomicBool,
    task_finished_cv: Condvar,
    dedicated_finished_cv: Condvar,
}

// SAFETY: T1: the only non-`Sync` field, `state`, is accessed only under `mutex`.
unsafe impl Sync for TaskManager {}

/// What a thread does once it has given the manager's lock back. None of it frees an object or runs Lean code: the thread may have its next
/// task already, which others wait for ([`Own`]).
enum Later {
    /// This session has ended, and its last task ran: it lets go of what it holds (spec 044 FR39).
    Release(Arc<Session>),
    /// The task that it waited for has its value.
    GoesOn(Arc<Waiter>),
    /// The standard worker sleeps, and is told what it runs next.
    Told(Arc<Own>),
}

impl Later {
    /// spec 010 FR107: with the manager's lock held, right before it's given back: whoever waited for a task counts as before the wait. Not
    /// earlier: a worker that has ended that task takes its next one first, which may be one that the other goes on to wait for.
    fn before_unlock(&self, st: &mut State) {
        if let Later::GoesOn(waiter) = self
            && let Some(w) = waiter.worker
            && let Some(before) = waiter.before.take()
        {
            st.back(w, before);
        }
    }

    /// Whether it lets another thread go on, which comes before what may take longer.
    fn is_for_another(&self) -> bool {
        matches!(self, Later::GoesOn(_) | Later::Told(_))
    }

    fn now(self) {
        match self {
            Later::Release(s) => s.release(),
            Later::GoesOn(waiter) => {
                waiter.over.store(true, Ordering::Release);
                waiter.thread.unpark();
            }
            Later::Told(own) => own.thread.get().expect("it has asked").unpark(),
        }
    }
}

/// The task manager's lock for a thread that takes it and gives it back, like C++'s `unique_lock`.
struct Lock {
    m: &'static TaskManager,
    g: Option<MutexGuard<'static, ()>>,
    /// spec 010 FR107: the standard worker that runs its tasks with it, and whether it hasn't asked yet what comes after this one.
    own: Option<Arc<Own>>,
    runs: bool,
    /// What that worker does next, if the lock was free when its task ended: it's told right there.
    then: Option<Then>,
    /// What its thread does when it's given back.
    later: Vec<Later>,
    /// spec 010 FR107: this thread runs a `sync` task that the end of another one set free, which may have been one itself, and so on:
    /// what's left of the list of each of them, the last one's last ([`TaskManager::step`]). It can run once this one is over.
    rest: Vec<List>,
}

impl Lock {
    /// One that is free.
    fn free(m: &'static TaskManager) -> Lock {
        Lock {
            m,
            g: None,
            own: None,
            runs: false,
            then: None,
            later: Vec::new(),
            rest: Vec::new(),
        }
    }
    fn new(m: &'static TaskManager) -> Lock {
        let mut lock = Lock::free(m);
        lock.lock();
        lock
    }
    fn is_held(&self) -> bool {
        self.g.is_some()
    }
    /// Gives it back. Those who hand something in don't wait for the lock where somebody has it, so that one does it for them: before he
    /// gives it back, and if somebody came in between, after that. (Not without an end, though what he does may start threads that hand in
    /// more: after [`SERVES`] looks at the line they wait for the lock, he looks once more, and what comes after that is theirs to do.)
    fn unlock(&mut self) {
        let mut looked = 0;
        while self.is_held() {
            self.m.entry_ends(self);
            while looked < SERVES && !self.m.owes_nothing() {
                self.m.work_off(self, false);
                looked += 1;
            }
            let is_last = looked >= SERVES;
            if is_last {
                self.others_wait();
                self.m.work_off(self, false);
                self.m.owes_nothing();
            }
            self.m.gives_out(self);
            let is_later = !self.later.is_empty();
            if is_later {
                // SAFETY: T1: the lock is held.
                let st = unsafe { self.m.st() };
                self.later.iter().for_each(|it| it.before_unlock(st));
            }
            // (what the next one does with the lock is another entry)
            self.m.locked(self).entry += 1;
            self.says_what_is_left();
            self.g = None;
            in_order(MANAGER_S, false);
            // (who waited goes on now, and the rest may take longer)
            if is_later {
                for it in self.later.extract_if(.., |it| it.is_for_another()) {
                    it.now();
                }
            }
            if is_last {
                break;
            }
            fence(Ordering::SeqCst);
            if self.m.more.load(Ordering::Relaxed) {
                looked += 1;
                self.tries(false);
            }
        }
        if !self.later.is_empty() {
            self.later.drain(..).for_each(Later::now);
        }
    }
    fn lock(&mut self) {
        in_order(MANAGER_S, true);
        self.g = Some(self.m.mutex.lock().unwrap_or_else(|e| e.into_inner()));
        self.begins(false);
    }
    /// Whoever hands something in from now on waits for the lock, unless the calling thread, which has it, finds that when it looks at the
    /// line next: that's the last time, and it doesn't look again once it has given the lock back.
    fn others_wait(&self) {
        self.m.they_wait.store(true, Ordering::Relaxed);
        fence(Ordering::SeqCst);
    }
    /// The thread has the lock from here on. `one_is_ours`: [`TaskManager::work_off`].
    fn begins(&mut self, one_is_ours: bool) {
        self.looks_again();
        self.m.work_off(self, one_is_ours);
    }
    /// The thread that has the lock looks at the line once more after it has given it back, so nobody has to wait for it
    /// ([`Lock::others_wait`]).
    fn looks_again(&self) {
        if self.m.they_wait.load(Ordering::Relaxed) {
            self.m.they_wait.store(false, Ordering::Release);
        }
    }
    /// Takes it, unless it's held.
    fn takes(&mut self) {
        if !self.is_held() {
            self.lock();
        }
    }
    /// Takes it if it's free, and does what stands in the line, of which one is the calling thread's or none.
    fn tries(&mut self, one_is_ours: bool) {
        if self.gets_it() {
            in_order(MANAGER_S, true);
            self.begins(one_is_ours);
        }
    }
    /// Whether it was free, and is the calling thread's now.
    fn gets_it(&mut self) -> bool {
        self.g = match self.m.mutex.try_lock() {
            Ok(g) => Some(g),
            Err(TryLockError::Poisoned(e)) => Some(e.into_inner()),
            Err(TryLockError::WouldBlock) => None,
        };
        self.is_held()
    }
    /// What the calling thread has handed in, `waiting` entries with it, is done, or whoever has the lock does it: he looks at the line
    /// before he gives it back and once more after that, unless he goes to sleep ([`Lock::may_sleep`]). (If many wait there, this one
    /// waits, too, so that they don't get ever more.)
    fn sees_to(&mut self, waiting: usize) {
        if self.is_held() {
            return;
        }
        // (a fence lies between the entry and this: `ends_with`, `hands_in`)
        match self.m.they_wait.load(Ordering::Acquire) || waiting > LONG_LINE {
            true => self.lock(),
            false => self.tries(true),
        }
    }
    /// `it` is done when the lock is given back: now, if it's free. (Called without a task's lock. A waiter that has a seat to get back
    /// comes with the lock held.)
    fn later(&mut self, it: impl Into<Option<Later>>) {
        let Some(it) = it.into() else { return };
        match self.is_held() {
            true => self.later.push(it),
            false => it.now(),
        }
    }
    /// The lock goes back: for those who ask without it ([`workers_left`]).
    fn says_what_is_left(&mut self) {
        let st = self.m.locked(self);
        let left = st.seats.saturating_sub(st.seats_taken + st.long);
        self.m.left.store(left, Ordering::Relaxed);
    }
    /// Whether nothing is left to do for the calling thread, which gives the lock back by going to sleep. If something was, it's done, and
    /// whoever calls this looks again.
    fn may_sleep(&mut self) -> bool {
        self.m.entry_ends(self);
        self.m.gives_out(self);
        self.m.locked(self).entry += 1;
        if self.later.is_empty() {
            self.others_wait();
            if self.m.owes_nothing() {
                self.says_what_is_left();
                return true;
            }
        }
        // (others get the lock in between, so each hold of it ends)
        self.unlock();
        self.lock();
        false
    }
    /// Waits for `cv`, or returns at once if there was something to do without the lock: whoever calls it looks again.
    fn wait(&mut self, cv: &Condvar) {
        if !self.may_sleep() {
            return;
        }
        at(Stop::Sleeps);
        let g = self.g.take().unwrap();
        self.g = Some(cv.wait(g).unwrap_or_else(|e| e.into_inner()));
        self.begins(false);
    }
}

impl Drop for Lock {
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
        m.sleepers_sweep(&mut lock);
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
            m_closure: AtomicPtr::new(c),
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
    crate::task_context::finished(t as usize);
    // SAFETY: T3: nobody else has it.
    unsafe { free_task(t) }
}

unsafe fn free_task(t: *mut lean_task_object) {
    debug_assert!(
        crate::session::of_task(t as usize).is_none(),
        "a session that ends would read it (T3)"
    );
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

    /// The new task `t`, which waits for nothing, can run: a `sync` one runs here at once, one above the highest priority on a thread of
    /// its own, the others when a standard worker takes them.
    unsafe fn starts(&'static self, t: *mut lean_task_object) {
        // SAFETY: T3: `t` is in no list and no queue: this thread's.
        unsafe {
            let mut lock = Lock::free(self);
            let ready = {
                let _its = lock_of(t);
                let session = crate::session::of_task(t as usize);
                if let Some(s) = &session {
                    s.task_queued();
                }
                Ready::new(t, session)
            };
            if ready.prio() == LEAN_SYNC_PRIO {
                if let Some(begun) = self.step(&mut lock, None, Some(ready)) {
                    self.run_begun(&mut lock, begun);
                }
            } else {
                // (whoever finds the lock free does it at once, behind what stands in the line)
                if lock.gets_it() {
                    in_order(MANAGER_S, true);
                    lock.begins(false);
                    self.st().finds_it(false);
                    self.places(&mut lock, [ready], true);
                } else {
                    let waiting = self.hands_in(Ended::of(Some(ready).into()));
                    lock.sees_to(waiting);
                }
            }
        }
    }

    /// The task of `ready` is queued, or goes to those that are left over if its session has ended.
    unsafe fn queue(&'static self, ready: Ready) {
        // SAFETY: T1: called with the lock held; T3: this thread's task.
        unsafe {
            let prio = ready.prio().min(LEAN_MAX_PRIO);
            // (its end takes out what is queued, with the lock held)
            if ready.session.as_ref().is_some_and(|s| s.has_ended()) {
                return self.leave_over(ready);
            }
            let st = self.st();
            if st.queues_size == 0 {
                st.held_back_since = Instant::now();
            }
            let whose = ready.session.as_ref().map_or(
                Whose {
                    session: 0,
                    workers: st.own_workers,
                },
                |s| Whose {
                    session: s.id(),
                    workers: s.workers(),
                },
            );
            st.queue(prio as usize, whose, ready);
        }
    }

    /// spec 044 FR44: a `sync` task that the event loop's thread would run here and now, of the
    /// session `id` or, for 0, of the process's own code (a lakefile's): that thread is every session's,
    /// so another one runs what the loop has for `id`, one after the other. It's given back where the system refuses that thread.
    unsafe fn run_beside_the_loop(&'static self, id: u64, beside: Beside) -> Option<Beside> {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        if let Some((_, tasks)) = st.beside_the_loop.iter_mut().find(|(of, _)| *of == id) {
            tasks.push_back(beside);
            return None;
        }
        st.beside_the_loop.push((id, VecDeque::from([beside])));
        let run = move || {
            crate::uv::event_loop::stands_for_the_loop();
            let mut lock = Lock::new(self);
            loop {
                let its = &mut self.locked(&mut lock).beside_the_loop;
                let Some(i) = its.iter().position(|(of, _)| *of == id) else {
                    break;
                };
                match its[i].1.pop_front() {
                    Some(Beside { begun, rest }) => {
                        lock.unlock();
                        // (what one end sets free is one callback)
                        crate::uv::event_loop::notice_ends();
                        lock.rest = rest;
                        // SAFETY: T3: a task that has begun, for this thread, and the list that came along.
                        unsafe { self.run_begun(&mut lock, begun) };
                        lock.takes();
                    }
                    None => {
                        its.swap_remove(i);
                    }
                }
            }
            lock.unlock();
            crate::init::lean_finalize_thread();
        };
        if crate::init::spawn_or_wait(Some(BESIDE_THE_LOOP_S_NAME), None, run, false).is_ok() {
            return None;
        }
        let its = st.beside_the_loop.iter().position(|(of, _)| *of == id)?;
        // (it was the only one)
        st.beside_the_loop.swap_remove(its).1.pop_front()
    }

    /// The unfinished task `t`, whose lock `its` holds, is dead: it gives up its closure, the caller's to release, and its
    /// dependents, and is marked for the thread that runs it, or whoever has the list or the queue it is in.
    unsafe fn deactivate_task_core(
        its: TaskLock,
        t: *mut lean_task_object,
        c: *mut lean_object,
    ) -> *mut lean_object {
        // SAFETY: T3: the imp is read and written with the lock held; the closure and the list are this thread's then. `t`
        // isn't touched once the lock is given back, unless nobody else has it (`UNLINKED`). Each dependent is
        // looked at with its own lock held.
        unsafe {
            let imp = imp_of(t);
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
                free_dead(t);
            }
            c
        }
    }

    /// The state, the lock `lock` holds standing for T1 (checked: held, and this manager's).
    fn locked<'a>(&'a self, lock: &'a mut Lock) -> &'a mut State {
        assert!(lock.g.is_some() && core::ptr::eq(lock.m, self));
        // SAFETY: T1: the manager's lock is held (checked above) and borrowed mutably for as long as
        // the state is.
        unsafe { &mut *self.state.get() }
    }

    /// A new standard worker comes and asks for a task, unless the system refuses the thread, or none starts any more. Whether one does.
    unsafe fn spawn_worker(&'static self) -> bool {
        // SAFETY: the caller's contract.
        !self.shutting_down.load(Ordering::Relaxed) && unsafe { self.starts_worker() }
    }

    /// [`TaskManager::spawn_worker`], also for the hold of the lock in which the end of the process begins.
    unsafe fn starts_worker(&'static self) -> bool {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        let me = st.running.len();
        let alone = st.computing() + st.coming == 0;
        let own = Own::new(me);
        st.running.push(None);
        st.owns.push(own.clone());
        st.coming += 1;
        // spec 010 FR91: when the system refuses a thread, the queued task has to wait for a worker that computes. With none
        // of those it's waited for, and if there's none in the end, that's an error, as in stock Lean.
        let run = move || self.worker_main(own);
        match crate::init::spawn_or_wait(Some(WORKER_S_NAME), None, run, alone) {
            Ok(h) => {
                st.std_workers.push(h);
                true
            }
            Err(e) => {
                st.running.truncate(me);
                st.owns.truncate(me);
                st.coming -= 1;
                if alone {
                    crate::stop::no_thread(&e);
                }
                false
            }
        }
    }

    /// The queued task that comes next, if one may run now, else as [`State::next`]: it leaves the queue with its seat, and has begun by
    /// that. Its place is behind those that are settled already ([`State::decided`]).
    #[inline(always)]
    unsafe fn settles_next(
        &'static self,
        lock: &mut Lock,
        now: Instant,
    ) -> Result<Decided, Option<Duration>> {
        // SAFETY: T1: called with the lock held.
        unsafe {
            loop {
                let st = self.st();
                let next = match st.is_over {
                    true => st.first_at_the_end().ok_or(None)?,
                    false => st.next()?,
                };
                let ready = st.take(&next, now);
                let running = Running {
                    whose: next.whose,
                    seat: Seat::Taken,
                    since: now,
                };
                match Self::begin(lock, ready) {
                    Some(begun) => return Ok(Decided { begun, running }),
                    None => self.st().never_begins(running),
                }
            }
        }
    }

    /// spec 010 FR107: the standard worker `w` asks what it does next, for which it isn't counted among [`TaskManager::back`] any more. The
    /// queued task that comes next is settled, as Lean's worker takes it in the hold in which its last one ended, and the worker gets the
    /// first of those that are. With none, it sleeps, as it does where the lock is crowded and enough others have asked and are answered
    /// after it (spec 010 FR100): they get what is there. The answer is none then.
    unsafe fn settle(
        &'static self,
        lock: &mut Lock,
        w: usize,
        asks: Asks,
        now: Instant,
    ) -> Option<Then> {
        // SAFETY: T1: called with the lock held. The worker's own `epoch` is this thread's to read while it waits for the answer.
        unsafe {
            let st = self.st();
            let at = match asks {
                Asks::New => {
                    st.coming -= 1;
                    Place::Cold
                }
                Asks::Back(at) => {
                    st.away -= 1;
                    at
                }
                _ => {
                    st.ends(w);
                    let is_short = asks == Asks::MayRest;
                    st.short = st.short - st.short / 32 + if is_short { ALWAYS / 32 } else { 0 };
                    Place::Warm
                }
            };
            let others = self.back.load(Ordering::Relaxed);
            let is_over = st.is_over;
            let rests = asks == Asks::MayRest
                && others >= ENOUGH_ASK
                && st.crowd >= CROWDED
                && !is_over
                && st.owns[w].forgets.get() == 0;
            // (nearly always it goes to who asks right away)
            let is_its =
                st.decided.is_empty() && !rests && !matches!(asks, Asks::Sweeps | Asks::Ends);
            let mut settled = self.settles_next(lock, now).ok();
            let st = self.st();
            if !is_its {
                st.decided.extend(settled.take());
            }
            if asks == Asks::Sweeps && !is_over {
                self.st().away += 1;
                return Some(Then::Sweeps);
            }
            if asks == Asks::Ends && !is_over {
                let st = self.st();
                let is_free = st.decided.is_empty() || others + st.coming > 0;
                if is_free || !st.sleepers.is_empty() || self.spawn_worker() {
                    return Some(self.lets_go());
                }
            }
            let st = self.st();
            if rests {
                st.sleeps(w, at, SLEEPS | RESTS);
                return None;
            }
            if let Some(Decided { begun, running }) = settled.or_else(|| st.first_settled()) {
                st.begins(w, running);
                return Some(Then::Runs {
                    begun,
                    slept: false,
                });
            }
            if is_over {
                return Some(self.lets_go());
            }
            if st.owns[w].epoch.get() != COLLECT_EPOCH.load(Ordering::Acquire) {
                st.away += 1;
                return Some(Then::Sweeps);
            }
            let told = st.owns[w].forgets.take();
            if told != 0 {
                st.away += 1;
                return Some(Then::Forgets(told));
            }
            st.sleeps(w, at, SLEEPS);
            None
        }
    }

    /// The thread of a standard worker, which has nothing to run, ends.
    unsafe fn lets_go(&'static self) -> Then {
        // SAFETY: T1: called with the lock held.
        unsafe { self.st() }.std_workers_past += 1;
        self.dedicated_finished_cv.notify_all();
        Then::Ends
    }

    /// spec 010 FR96, FR107: called at the end of each hold of the lock, with nothing left in the line. If a queued task may run now, or
    /// one is settled, and no standard worker is on its way or has asked, one that sleeps gets it, the one that slept last (spec 010 FR37:
    /// its heap is warm, and the others stay idle long enough to give their memory back), or a new one comes. One at a time: that one says
    /// when it's awake, and the end of that hold looks again.
    ///
    /// spec 010 FR77: where a `lean` runs, and the clock may let one more of the queued tasks run later on, one that sleeps looks again by
    /// then.
    fn gives_out(&'static self, lock: &mut Lock) {
        // SAFETY: T1: called with the lock held.
        unsafe {
            loop {
                let st = self.st();
                if st.is_over {
                    // (what may begin has: [`TaskManager::entry_ends`]. What's settled is for those that sleep, and for the threads that
                    // [`TaskManager::shutdown`] has started for the rest)
                    let Some(own) = st.sleepers.back().cloned() else {
                        return;
                    };
                    if !self.gives_to(lock, &own) {
                        self.st().is_up(&own);
                        let ends = self.lets_go();
                        own.tells(lock, ends);
                    }
                    continue;
                }
                if st.is_empty() || st.coming + self.back.load(Ordering::Relaxed) > 0 {
                    return;
                }
                let lean_runs = self.lean_runs.load(Ordering::Relaxed);
                let is_seen_to = |l: &Looker| l.of_rest.is_some() || l.long == st.long;
                let is_seen_to = st.looker.as_ref().is_some_and(is_seen_to);
                let is_full = st.seats_taken >= st.seats;
                let one_waits = core::mem::take(&mut st.one_waits);
                if !(is_full && (is_seen_to || !lean_runs)) {
                    let held_back = self.settles_all(lock);
                    // (sooner than whoever looks by then, if one does)
                    if let Some(left) = held_back.filter(|_| lean_runs) {
                        self.looks_again(left);
                    }
                }
                let st = self.st();
                if st.decided.is_empty() {
                    return;
                }
                if st.crowd >= BUSY && st.short >= MOSTLY && !one_waits && st.computing() > 0 {
                    // (the next one that asks gets it; if none does, one that sleeps)
                    return self.looks_after_the_row();
                }
                let Some(own) = st.sleepers.back().cloned() else {
                    self.spawn_worker();
                    return;
                };
                self.gives_to(lock, &own);
            }
        }
    }

    /// Each queued task that may run now is settled, behind those that are. If the clock may allow one more later on, in how long.
    unsafe fn settles_all(&'static self, lock: &mut Lock) -> Option<Duration> {
        let now = Instant::now();
        loop {
            // SAFETY: T1: called with the lock held.
            match unsafe { self.settles_next(lock, now) } {
                Ok(next) => self.locked(lock).decided.push_back(next),
                Err(left) => return left,
            }
        }
    }

    /// spec 010 FR110: what Lean's runtime does in one hold of its lock is over, an entry of the line or what the calling thread has done
    /// itself: those of its workers that have nothing to do take what's queued, in its order, as many of them as may run. So that has begun
    /// before anything else is done.
    fn entry_ends(&'static self, lock: &mut Lock) {
        let st = self.locked(lock);
        // (where all seats are taken, only the clock may allow one: [`TaskManager::gives_out`])
        if st.queues_size > 0 && (st.seats_taken < st.seats || st.is_over) {
            // SAFETY: T1: with the lock held.
            unsafe { self.settles_all(lock) };
        }
        let st = self.locked(lock);
        if st.is_over {
            st.idle_ones_leave();
        }
        st.entry += 1;
    }

    /// The time of the standard worker `own`, which sleeps, is over: it looks. (What the clock allows now is given out at the end of this
    /// hold.)
    unsafe fn looks(&'static self, lock: &mut Lock, own: &Arc<Own>) {
        *own.until() = None;
        // SAFETY: T1: called with the lock held.
        unsafe {
            let st = self.st();
            let its = st.looker.take_if(|l| l.me == own.me);
            if let Some(given) = its.and_then(|l| l.of_rest) {
                // (where nobody has taken one for that long, the lock isn't crowded any more; and where it's so in part, the first one has
                // waited long enough)
                let is_late = |d: &Decided| d.running.since.elapsed() >= WAITS_FOR;
                let is_late = st.crowd < CROWDED && st.decided.front().is_some_and(is_late);
                if st.given == given {
                    st.crowd = 0;
                }
                if st.given == given || is_late {
                    self.gives_to(lock, own);
                }
            }
        }
    }

    /// One of the sleeping standard workers looks in [`WAITS_FOR`] whether anybody has taken what is settled now, or a new one comes for
    /// it.
    unsafe fn looks_after_the_row(&'static self) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        if st.looker.as_ref().is_some_and(|l| l.of_rest.is_some()) {
            return;
        }
        if let Some(l) = st.looker.take() {
            *st.owns[l.me].until() = None;
        }
        let Some(own) = st.sleepers.front() else {
            // SAFETY: as above.
            unsafe { self.spawn_worker() };
            return;
        };
        let until = Instant::now() + WAITS_FOR;
        own.looks_again(until);
        st.looker = Some(Looker {
            me: own.me,
            until,
            long: st.long,
            of_rest: Some(st.given),
        });
    }

    /// The standard worker `own`, which sleeps, gets the first of the tasks that are settled. Whether there's one.
    unsafe fn gives_to(&'static self, lock: &mut Lock, own: &Arc<Own>) -> bool {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        let Some(Decided { begun, running }) = st.first_settled() else {
            return false;
        };
        st.is_up(own);
        st.begins(own.me, running);
        st.coming += 1;
        own.tells(lock, Then::Runs { begun, slept: true });
        true
    }

    /// One of the sleeping standard workers looks again in `left`, or a new one, which is told so then.
    unsafe fn looks_again(&'static self, left: Duration) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        let until = Instant::now() + left;
        let long = st.long;
        if let Some(l) = st.looker.as_mut() {
            l.long = long;
            if until < l.until {
                l.until = until;
                st.owns[l.me].looks_again(until);
            }
        } else if let Some(own) = st.sleepers.front() {
            own.looks_again(until);
            let me = own.me;
            st.looker = Some(Looker {
                me,
                until,
                long,
                of_rest: None,
            });
        } else if st.away == 0 {
            // SAFETY: as above.
            unsafe { self.spawn_worker() };
        }
    }

    /// spec 010 FR16: each standard worker that sleeps gives its memory back now ([`collect_all`]).
    fn sleepers_sweep(&'static self, lock: &mut Lock) {
        let all = core::mem::take(&mut self.locked(lock).sleepers);
        for own in all {
            let st = self.locked(lock);
            st.is_up(&own);
            st.away += 1;
            own.tells(lock, Then::Sweeps);
        }
    }

    /// A standard worker's thread. From when a task is given to it until that runs, it runs nothing of Lean's and frees no object, which
    /// can run anything: others may wait for that task.
    fn worker_main(&'static self, own: Arc<Own>) {
        WORKER.with(|w| w.set(own.me));
        let _ = own.thread.set(std::thread::current());
        // spec 010 FR16: a worker idle for `COLLECT_AFTER` after running tasks gives back what its
        // heap no longer uses (blocks other threads freed into it, empty pages and segments),
        // once per idle spell: otherwise each worker kept the memory of the heaviest work it had
        // ever done (a server or daemon with many workers grew with every request). spec 010
        // FR18: what was freed too recently to go back to the system then goes back after the
        // purge delay, if the worker is still idle. So does one that is held back: tasks that wait in the queue are not
        // work that it may run, and in a build they kept every worker past the seats from ever collecting: a cold
        // Mathlib with sixteen files at once held 28.5 GB at its peak, and 19.9 to 21.1 GB with them collecting.
        const COLLECT_AFTER: Duration = Duration::from_millis(100);
        // and at most once a second: a worker of a busy process (sessions' tasks in bursts)
        // went idle for 100 ms many times a second, and each collect swept its whole heap
        // (`sweep_heap`: 0.9% of a cold Mathlib cone's cycles in a lake worker of 8 sessions)
        const COLLECT_EVERY: Duration = Duration::from_secs(1);
        let purge_after = Duration::from_millis(crate::alloc::purge_delay_ms() as u64 + 50);
        let mut collected = Instant::now();
        // how long to stay idle before collecting (none: nothing to collect)
        let mut collect_in: Option<Duration> = None;
        let mut lock = Lock::free(self);
        lock.own = Some(own.clone());
        // (none: its task's end has asked)
        let mut asks = Some(Asks::New);
        loop {
            if let Some(asks) = asks.take() {
                own.state.store(0, Ordering::Relaxed);
                self.back.fetch_add(1, Ordering::Relaxed);
                let mut ended = Ended::of(List::default());
                ended.worker = Some((own.me, asks, Instant::now()));
                let waiting = self.hands_in(ended);
                lock.sees_to(waiting);
            }
            lock.unlock();
            let at_once = lock.then.is_some();
            let mut idle = None;
            let for_long = || {
                collect_in.map(|after| {
                    let since = collected.elapsed();
                    Instant::now() + after.max(COLLECT_EVERY.saturating_sub(since))
                })
            };
            let then = loop {
                if let Some(then) = lock.then.take() {
                    break Some(then);
                }
                if let Some(then) = own.told(self, &mut idle, for_long) {
                    break Some(then);
                }
                let mut lock = Lock::new(self);
                let st = self.locked(&mut lock);
                let now = Instant::now();
                if own.is_told() {
                    continue;
                }
                if own.until().is_some_and(|until| until <= now) {
                    // SAFETY: T1: with the lock held.
                    unsafe { self.looks(&mut lock, &own) };
                    continue;
                }
                if idle.is_some_and(|idle| idle <= now) && st.is_up(&own) {
                    st.away += 1;
                    break None;
                }
            };
            match then {
                Some(Then::Runs { begun, slept }) => {
                    if slept {
                        // (whoever is woken next is, as soon as this one is awake)
                        let mut ended = Ended::of(List::default());
                        ended.is_here = true;
                        let waiting = self.hands_in(ended);
                        lock.sees_to(waiting);
                        lock.unlock();
                    }
                    let now = match at_once {
                        true => own.since.get(),
                        false => Instant::now(),
                    };
                    if !slept {
                        // spec 010 FR18: a worker that's never idle gives back what it freed, too
                        crate::alloc::collect_if_due(now);
                    }
                    collect_in = Some(COLLECT_AFTER);
                    lock.runs = true;
                    own.since.set(now);
                    // SAFETY: T3: a task that has begun, and was given to this worker.
                    unsafe { self.run_begun(&mut lock, begun) };
                }
                Some(Then::Sweeps) => {
                    own.epoch.set(COLLECT_EPOCH.load(Ordering::Acquire));
                    run_idle_hooks();
                    // (`collect_all`: every free page's memory goes back now)
                    let pending = crate::alloc::collect_all_free();
                    collected = Instant::now();
                    collect_in = pending.then_some(purge_after);
                    // spec 010 FR37: it goes back to where it was: the worker that ran the last request's heaviest work, whose heap takes
                    // the longest to sweep, went back last, on top of every other one, or below all of them
                    asks = Some(Asks::Back(Place::Keep));
                }
                Some(Then::Forgets(told)) => {
                    // (what's due once it was idle for long stays due: it may have run something of another run since)
                    crate::session::forget_the_ended();
                    if told & GIVES_BACK != 0 {
                        crate::alloc::collect_all_free();
                        collected = Instant::now();
                    }
                    asks = Some(Asks::Back(Place::Keep));
                }
                None => {
                    run_idle_hooks();
                    let pending = crate::alloc::collect();
                    collected = Instant::now();
                    collect_in = pending.then_some(purge_after);
                    asks = Some(Asks::Back(Place::Cold));
                }
                Some(Then::Ends) => break,
            }
        }
        // The thread's end (`thread_main` in thread.cpp); shutdown joins it without the lock.
        lock.unlock();
        crate::init::lean_finalize_thread();
    }

    /// Runs the task of `ready` on a thread of its own. Whether the system gave one.
    unsafe fn spawn_dedicated_worker(&'static self, ready: &Ready) -> bool {
        // SAFETY: T1: called with the lock held; the thread takes it before it touches the state again. T3: the task is
        // that thread's.
        unsafe {
            self.st().num_dedicated_workers += 1;
            let its = ready.clone();
            let run = move || {
                let its = its;
                self.run_task(&mut Lock::free(self), its);
                // The thread's end (`thread_main` in thread.cpp), before shutdown may go on.
                crate::init::lean_finalize_thread();
                let _lock = Lock::new(self);
                self.st().num_dedicated_workers -= 1;
                self.dedicated_finished_cv.notify_all();
            };
            let of = ready.session.as_deref();
            let started = crate::init::spawn_for_a_task_of(of, DEDICATED_S_NAME, run).is_ok();
            if !started {
                self.st().num_dedicated_workers -= 1;
            }
            started
        }
    }

    /// The task of `ready` begins: its closure is the caller's to run ([`Self::run_begun`]). None if it's dead or its session is stuck.
    /// Whoever takes the closure first decides whether it runs: this one, or its death ([`Self::deactivate_task_core`]). So this needs no
    /// lock of the task's, which somebody else may have who hasn't got a processor now.
    unsafe fn begin(lock: &mut Lock, ready: Ready) -> Option<Begun> {
        // SAFETY: T3: this thread's task, in no list and no queue.
        unsafe {
            let t = ready.task();
            if !Self::is_stuck(ready.session.as_ref()) {
                let closure = (*imp_of(t)).m_closure.swap(null_mut(), Ordering::AcqRel);
                if !closure.is_null() {
                    return Some(Begun::new(ready, closure));
                }
            }
            Self::never_runs(t);
            Self::task_ran(lock, ready.session);
            None
        }
    }

    /// The task `t`, which is in no list and no queue and never runs, is freed if it's dead, and else its last owner's to free.
    unsafe fn never_runs(t: *mut lean_task_object) {
        // SAFETY: T3: this thread's task; its imp is read with its lock held.
        unsafe {
            let its = lock_of(t);
            let imp = imp_of(t);
            match (*imp).m_deleted {
                DELETED => {
                    free_dead(t);
                    drop(its);
                }
                ABANDONED => (*imp).m_deleted = UNLINKED,
                _ => {}
            }
        }
    }

    /// Runs a task that can run ([`Self::run_begun`]).
    unsafe fn run_task(&'static self, lock: &mut Lock, ready: Ready) {
        // SAFETY: the caller's contract.
        unsafe {
            if let Some(begun) = Self::begin(lock, ready) {
                self.run_begun(lock, begun);
            }
        }
    }

    /// Runs a task that has begun, and after it the `sync` ones that its end sets free, theirs, and so on, each before what stands behind
    /// it in the list that it was in: in the order in which Lean's runtime runs them, one inside the other. `lock` is free, and held
    /// afterwards where something was queued or somebody goes on.
    unsafe fn run_begun(&'static self, lock: &mut Lock, begun: Begun) {
        let mut next = Some(begun);
        while let Some(begun) = next {
            // SAFETY: the caller's contract, and `run_one`'s for the next.
            next = unsafe { self.run_one(lock, begun) };
        }
    }

    /// Runs a task that has begun: the `sync` one that's this thread's to run next, which has begun, too.
    unsafe fn run_one(&'static self, lock: &mut Lock, begun: Begun) -> Option<Begun> {
        debug_assert!(!lock.is_held(), "Lean code runs without it (T6)");
        // SAFETY: T3: this thread's task.
        let c = unsafe { begun.takes_closure() };
        let Begun(ready) = begun;
        let (t, session) = (ready.task(), ready.session);
        // SAFETY: T3, T5: this thread's task, whose imp stays live: it's unfinished, and only `deactivate_task_core` marks it deleted.
        // With its lock held again it gets its value, or the continuation of a `bind` whose inner task has not finished.
        unsafe {
            let imp = imp_of(t);
            crate::init::reset_heartbeat();
            let prev = CURRENT_TASK.with(|c| c.replace(t));
            // (a task that runs in the middle of an evaluation: left with it, the task has ended, without a
            // value)
            let if_left = crate::second_stack::evaluates().then(|| {
                let (session, rest) = (session.clone(), lock.rest.clone());
                slean_base::scoped::if_left(move || {
                    // (what this thread was to hand on after it is for others)
                    let mut lock = Lock::new(self);
                    let mut ready = List::default();
                    rest.into_iter().rev().flatten().for_each(|r| ready.push(r));
                    self.does(&mut lock, &mut Ended::of(ready));
                    Self::task_ran(&mut lock, session)
                })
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
            let next = if !v.is_null() {
                debug_assert!(cont.is_null());
                self.step(lock, Some((t, v)), None)
            } else {
                // `bind` task has not finished yet, re-added as a dependency of the nested task. Once the lock is
                // given back, a deactivation may take the continuation from the imp and free it, with the
                // nested task it names, which is held here for that long.
                let nested = *lean_closure_arg_cptr(cont);
                let its = lock_of(t);
                let is_dead = (*imp).m_deleted != 0;
                if is_dead {
                    free_dead(t);
                } else {
                    lean_inc_ref(nested);
                    (*imp).m_closure.store(cont, Ordering::Release);
                }
                drop(its);
                let runs_on = if is_dead {
                    lean_dec_ref(cont);
                    None
                } else {
                    at(Stop::Nests);
                    let waits = Self::add_dep(lean_to_task(nested), t);
                    let ready = (!waits).then(|| {
                        // (its session counts it until `task_ran` below)
                        if let Some(s) = &session {
                            s.task_queued();
                        }
                        Ready::new(t, session.clone())
                    });
                    // (before the end is handed in: this may free it, and run anything. `t` is in nobody's queue yet)
                    lean_dec_ref(nested);
                    ready
                };
                self.step(lock, None, runs_on)
            };
            Self::task_ran(lock, session);
            next
        }
    }

    /// spec 044 FR39: a task of `session` ran: the last one of a session that ended releases what the session holds.
    fn task_ran(lock: &mut Lock, session: Option<Arc<Session>>) {
        if let Some(s) = session
            && s.task_ran()
        {
            lock.later(Later::Release(s));
        }
    }

    /// spec 044 FR39: `t`, a task that can run of a session that has ended, runs on a thread for such
    /// tasks: nobody waits for it, it may never end, and the standard workers are the other
    /// sessions'. (Where the system refuses that thread, it runs beside the next one that is left over.)
    unsafe fn leave_over(&'static self, ready: Ready) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        st.leftovers.push_back(ready);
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
            let Some(ready) = st.leftovers.pop_front() else {
                st.leftover_threads -= 1;
                break;
            };
            lock.unlock();
            // SAFETY: T3: a task that can run, taken off the one queue it was in.
            unsafe { self.run_task(&mut lock, ready) };
            lock.takes();
        }
        lock.unlock();
        crate::init::lean_finalize_thread();
    }

    /// spec 010 FR107: the task `t` of `ends` has the value `v` (owned, marked multi-threaded) from now on, unless it's dead or has one:
    /// the one place where a task gets its value, whoever gives it. All that waited for it can run now, or go on. Without `ends`, that of
    /// `ready` can run, if there's one.
    ///
    /// These stand before what's left of the lists around ([`Lock::rest`]), and of all of them the calling thread runs the first `sync` one
    /// that lives, which is the answer; what's before it is queued, and what's behind it waits until it has ended. (The event loop's thread
    /// leaves all that to another, [`Self::run_beside_the_loop`].)
    ///
    /// Whoever sees the value may queue another task, and that one stands behind all that this end has queued; and he finds that `sync`
    /// task running. So that one begins before the value is stored, which only needs its closure, and the value is stored together with
    /// what is to be done with the manager's lock ([`TaskManager::line`]): one step for everybody else. That is done before anything else
    /// by whoever has that lock next; somebody has it, or the calling thread takes it.
    ///
    /// The lock is free where there's a next one. Else it's held if it was needed: those that waited and have a seat go on when it's given
    /// back ([`Later::GoesOn`]).
    unsafe fn step(
        &'static self,
        lock: &mut Lock,
        ends: Option<(*mut lean_task_object, lean_obj_arg)>,
        ready: Option<Ready>,
    ) -> Option<Begun> {
        debug_assert!(!lock.is_held());
        // SAFETY: T3: `t` is this thread's, which ran it, or its promise's. With its lock held `m_imp` is cleared and the value published
        // last. The imp and the list of dependents are this thread's then: their links are its to read. A task of a list lives, and its
        // priority never changes.
        unsafe {
            let mut its = None;
            let mut to_end = None;
            if let Some((t, v)) = ends {
                let lock_of_t = lock_of(t);
                let has_value = !(*t).m_value.load(Ordering::Acquire).is_null();
                // (it's never `ABANDONED`: the session of a task that runs has work, and a promise's is in no session's table)
                if has_value || (*imp_of(t)).m_deleted == DELETED {
                    if !has_value {
                        free_dead(t);
                    }
                    drop(lock_of_t);
                    lean_dec(v);
                } else {
                    its = Some(lock_of_t);
                    to_end = Some((t, v));
                }
            }
            // `t`'s last writes come before its value: a finished task is its last owner's to free without its lock
            // (`deactivate_task`), and its memory may be another task's as soon as that is there.
            let mut waiters = Vec::new();
            let mut list = List::default();
            if let (Some((t, _)), Some(its)) = (to_end, its.as_mut()) {
                let imp = (*t).m_imp.load(Ordering::Relaxed);
                (*t).m_imp.store(null_mut(), Ordering::Relaxed);
                Self::ready_of(
                    &mut list,
                    (*imp).m_head_dep,
                    (*imp).m_canceled.load(Ordering::Relaxed) != 0,
                );
                (*imp).m_head_dep = null_mut();
                free_task_imp(imp);
                crate::task_context::finished(t as usize);
                crate::session::task_finished(t as usize);
                // (with the lock held: a new task at the same address has the same key)
                if !its.0.is_empty() {
                    waiters = its.0.remove(&(t as usize)).unwrap_or_default();
                }
            }
            // What comes before the `sync` one that begins now: of `t`'s list, and of those around that are over by that.
            let mut ended = Ended::of(List::default());
            // (without `ends` it's a new one, which lives, or the rest of a `bind`)
            if let Some(it) = ready {
                match it.prio() == LEAN_SYNC_PRIO {
                    true => list.push(it),
                    false => ended.rare = Some(Box::new(Rare::Late(it))),
                }
            }
            let mut never = Vec::new();
            let mut next = None;
            let mut begun = None;
            let has_front = to_end.is_some();
            let mut is_through = false;
            let mut own = true;
            loop {
                while let Some(it) = list.next() {
                    let imp = imp_of(it.task());
                    if (*imp).m_prio != LEAN_SYNC_PRIO {
                        ended.ready.push(it);
                        continue;
                    }
                    let closure = match Self::is_stuck(it.session.as_ref()) {
                        true => null_mut(),
                        false => (*imp).m_closure.load(Ordering::Relaxed),
                    };
                    // (its death may take it first)
                    let (ok, no) = (Ordering::AcqRel, Ordering::Relaxed);
                    let begins = !closure.is_null() && {
                        let taken = (*imp).m_closure.compare_exchange(closure, BEGINS, ok, no);
                        taken.is_ok()
                    };
                    if !begins {
                        never.push(it);
                        continue;
                    }
                    begun = Some(it.task());
                    next = Some(Begun::new(it, closure));
                    break;
                }
                // (without `ends` the first list is no task's)
                let is_a_task_s = !own || has_front;
                if next.is_some() {
                    if is_a_task_s {
                        lock.rest.push(list);
                    }
                    break;
                }
                is_through |= is_a_task_s;
                own = false;
                match lock.rest.pop() {
                    Some(outer) => list = outer,
                    None => break,
                }
            }
            if crate::session::enabled() && crate::uv::event_loop::here() {
                let rest = core::mem::take(&mut lock.rest);
                if let Some(begun) = next.take() {
                    let id = begun.0.session.as_ref().map_or(0, |s| s.id());
                    ended.rare = Some(Box::new(Rare::Beside(id, Beside { begun, rest })));
                }
            }
            // Those without a seat go on once the value is there: nobody can tell them from one that asks for it a moment later. The others
            // give their workers' places back when this end is through, and until then what `t` set free may need those.
            let mut waited = Vec::new();
            let mut others = Vec::new();
            if !waiters.is_empty() {
                let seated;
                (seated, others) = waiters.into_iter().partition(|w| w.worker.is_some());
                match is_through {
                    true => ended.waiters = seated,
                    false => waited = seated,
                }
            }
            let asks = match &lock.own {
                Some(own) if next.is_none() && core::mem::take(&mut lock.runs) => {
                    let now = Instant::now();
                    // (before anybody can answer)
                    own.state.store(0, Ordering::Relaxed);
                    Some((own.me, own.asks(now), now))
                }
                _ => None,
            };
            let to_do = !ended.ready.is_empty()
                || asks.is_some()
                || ended.rare.is_some()
                || !ended.waiters.is_empty();
            if begun.is_some() {
                at(Stop::Begins);
            }
            let is_first = to_do && lock.gets_it() && self.ends_first(to_end, begun, &mut waited);
            if is_first {
                drop(its);
                at(Stop::Owes);
                in_order(MANAGER_S, true);
                lock.looks_again();
                self.st().finds_it(false);
                self.does(lock, &mut ended);
                if let Some((w, asks, now)) = asks {
                    lock.then = self.settle(lock, w, asks, now);
                    if let Some(own) = &lock.own {
                        // (its next one begins now)
                        own.since.set(now);
                    }
                }
            } else {
                if asks.is_some() {
                    self.back.fetch_add(1, Ordering::Relaxed);
                    ended.worker = asks;
                }
                let ended = Some(ended).filter(|_| to_do);
                let waiting = match to_end {
                    Some((t, v)) => self.ends_with(t, v, begun, ended, waited),
                    None => {
                        begun.into_iter().for_each(|t| Self::has_begun(t));
                        ended.map_or(0, |ended| self.hands_in(ended))
                    }
                };
                drop(its);
                if lock.is_held() {
                    in_order(MANAGER_S, true);
                    lock.begins(true);
                } else if to_do {
                    lock.sees_to(waiting);
                }
            }
            for waiter in others {
                Later::GoesOn(waiter).now();
            }
            for it in never {
                Self::never_runs(it.task());
                Self::task_ran(lock, it.session);
            }
            // (a fence lies between the value's store and these loads: `wait_any` adds itself, and then looks at the values)
            if is_through && self.waited.load(Ordering::Relaxed) {
                lock.takes();
                for waiter in self.takes_waited() {
                    lock.later(Later::GoesOn(waiter));
                }
            }
            if to_end.is_some() && self.any_waiters.load(Ordering::Relaxed) != 0 {
                lock.takes();
                self.task_finished_cv.notify_all();
            }
            if next.is_some() {
                lock.unlock();
            }
            next
        }
    }

    /// The tasks of the list that begins with `it` can run now, by their links, behind those of `all`: their sessions count them from here
    /// on.
    ///
    /// # Safety
    /// T3: the calling thread has the lock of the task whose list it is, and is the only one to have that list: `abandon_tasks` has given
    /// up one of them, and it's no session's any more, or finds its session with work.
    unsafe fn ready_of(all: &mut List, mut it: *mut lean_task_object, canceled: bool) {
        while !it.is_null() {
            let session = crate::session::of_task(it as usize);
            if let Some(s) = &session {
                s.task_queued();
            }
            // SAFETY: the caller's contract: a task of the list lives, and its link is the list's.
            unsafe {
                let imp = imp_of(it);
                if canceled {
                    (*imp).m_canceled.store(1, Ordering::Relaxed);
                }
                let next = core::mem::replace(&mut (*imp).m_next_dep, null_mut());
                all.push(Ready::new(it, session));
                it = next;
            }
        }
    }

    /// spec 044 FR10: whether a task of `session` never runs, nor what waits for it: its process would be gone. (That stays so.)
    fn is_stuck(session: Option<&Arc<Session>>) -> bool {
        session.is_some_and(|s| s.stop().stuck())
    }

    /// spec 010 FR107: `t` has the value `v` from now on, and what its end has to do with the manager's lock stands in the line, if there's
    /// anything, as do those that waited for it and don't go on yet: one step for everybody else, by which `next` runs, too. The one place
    /// where a value is stored. How many entries stand there with it.
    #[must_use]
    unsafe fn ends_with(
        &self,
        t: *mut lean_task_object,
        v: lean_obj_arg,
        next: Option<*mut lean_task_object>,
        ended: Option<Ended>,
        mut waited: Vec<Arc<Waiter>>,
    ) -> usize {
        // SAFETY: T3: the caller has `t`'s lock, and `t` no value; `next` is the caller's, and nobody else's until the line's lock is free.
        let store = || unsafe {
            (*t).m_value.store(v, Ordering::Release);
            next.into_iter().for_each(|t| Self::has_begun(t));
        };
        if ended.is_none() && waited.is_empty() {
            // (it sets nothing free, so nothing goes by when it was)
            store();
            fence(Ordering::SeqCst);
            return 0;
        }
        in_order(LINE_S, true);
        let waiting = {
            let mut line = self.line.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(ended) = ended {
                line.ended.push(ended);
                self.more.store(true, Ordering::Relaxed);
            }
            if !waited.is_empty() {
                line.waited.append(&mut waited);
                self.waited.store(true, Ordering::Relaxed);
            }
            store();
            line.ended.len()
        };
        in_order(LINE_S, false);
        fence(Ordering::SeqCst);
        waiting
    }

    /// [`TaskManager::ends_with`] for a thread that has the manager's lock, if nothing stands in the line: whether that's so. Then nothing
    /// is written down: what the end owes comes before all that's handed in from now on, and the calling thread does it at once, as
    /// [`TaskManager::doing`] says.
    #[must_use]
    unsafe fn ends_first(
        &self,
        ends: Option<(*mut lean_task_object, lean_obj_arg)>,
        next: Option<*mut lean_task_object>,
        waited: &mut Vec<Arc<Waiter>>,
    ) -> bool {
        in_order(LINE_S, true);
        let is_first = {
            let mut line = self.line.lock().unwrap_or_else(PoisonError::into_inner);
            let is_first = line.ended.is_empty();
            if is_first {
                self.doing.store(true, Ordering::Relaxed);
                if !waited.is_empty() {
                    line.waited.append(waited);
                    self.waited.store(true, Ordering::Relaxed);
                }
                // SAFETY: as in `ends_with`.
                unsafe {
                    if let Some((t, v)) = ends {
                        (*t).m_value.store(v, Ordering::Release);
                    }
                    next.into_iter().for_each(|t| Self::has_begun(t));
                }
            }
            is_first
        };
        in_order(LINE_S, false);
        is_first
    }

    /// The task `t`, which begins ([`BEGINS`]), runs for everybody.
    unsafe fn has_begun(t: *mut lean_task_object) {
        // SAFETY: T3: the calling thread's task, whose imp lives as long as it's unfinished.
        unsafe { (*imp_of(t)).m_closure.store(null_mut(), Ordering::Release) };
    }

    /// `ended` stands in the line: whoever has the manager's lock next does what it says.
    /// How many entries that makes ([`Lock::sees_to`]).
    #[must_use]
    fn hands_in(&self, ended: Ended) -> usize {
        in_order(LINE_S, true);
        let waiting = {
            let mut line = self.line.lock().unwrap_or_else(PoisonError::into_inner);
            line.ended.push(ended);
            self.more.store(true, Ordering::Relaxed);
            line.ended.len()
        };
        in_order(LINE_S, false);
        fence(Ordering::SeqCst);
        waiting
    }

    /// Those of [`HandedIn::waited`].
    fn takes_waited(&self) -> Vec<Arc<Waiter>> {
        in_order(LINE_S, true);
        let waited = {
            let mut line = self.line.lock().unwrap_or_else(PoisonError::into_inner);
            self.waited.store(false, Ordering::Relaxed);
            core::mem::take(&mut line.waited)
        };
        in_order(LINE_S, false);
        waited
    }

    /// Whether some end can be seen whose work with the manager's lock isn't done. (In this order: what leaves the line is being done
    /// before that.)
    fn owes(&self) -> bool {
        self.more.load(Ordering::Acquire) || self.doing.load(Ordering::Acquire)
    }

    /// Whether the calling thread, which has the manager's lock and is about to give it back, has done all that the ends that can be seen
    /// owe: nothing stands in the line.
    fn owes_nothing(&self) -> bool {
        if self.more.load(Ordering::Relaxed) {
            return false;
        }
        if self.doing.load(Ordering::Relaxed) {
            self.doing.store(false, Ordering::Release);
        }
        true
    }

    /// spec 010 FR107: every end that the calling thread has seen is through when this returns: a task that it set free has its place, and
    /// the one that its worker takes next has begun.
    fn see_ends_through(&'static self) {
        if self.owes() {
            drop(Lock::new(self));
        }
    }

    /// Does what has been handed in, with the lock held. `one_is_ours`: the calling thread handed in one of them, and found the lock free.
    fn work_off(&'static self, lock: &mut Lock, one_is_ours: bool) {
        // (whoever has seen a value has seen this before it)
        if self.more.load(Ordering::Acquire) {
            self.empties_the_line(lock, one_is_ours, || ());
        }
    }

    /// [`TaskManager::work_off`], and `with_it` is done in the step in which all that stands in the line leaves it: whoever has handed something
    /// in by then has done so before that, and whoever does later finds what `with_it` has written.
    fn empties_the_line(&'static self, lock: &mut Lock, one_is_ours: bool, with_it: impl FnOnce()) {
        self.doing.store(true, Ordering::Relaxed);
        in_order(LINE_S, true);
        let mut all = core::mem::take(&mut self.locked(lock).done);
        {
            let mut line = self.line.lock().unwrap_or_else(PoisonError::into_inner);
            core::mem::swap(&mut line.ended, &mut all);
            self.more.store(false, Ordering::Release);
            with_it();
        }
        in_order(LINE_S, false);
        let mut is_free = one_is_ours;
        for mut ended in all.drain(..) {
            self.locked(lock).finds_it(!core::mem::take(&mut is_free));
            // SAFETY: they were taken out of the line, with the lock held, the first to end first.
            unsafe { self.does(lock, &mut ended) };
            self.entry_ends(lock);
        }
        self.locked(lock).done = all;
    }

    /// Does what `ended` says, with the lock held: what was set free is queued, its worker's next task settled, and those that waited
    /// go on when the lock is given back.
    unsafe fn does(&'static self, lock: &mut Lock, ended: &mut Ended) {
        // SAFETY: T1: with the lock held. T3: the lists, their links and the tasks in them are this thread's; each is looked at with its
        // own lock held.
        unsafe {
            let mut beside = None;
            match ended.rare.take().map(|rare| *rare) {
                Some(Rare::Late(it)) => self.places(lock, [it], false),
                Some(Rare::Beside(id, its)) => beside = Some((id, its)),
                None => {}
            }
            self.places(lock, &mut ended.ready, true);
            if let Some((id, beside)) = beside
                && let Some(Beside { begun, rest }) = self.run_beside_the_loop(id, beside)
            {
                // spec 010 FR91: where the system refuses that thread, it takes its turn before the others, and so do those after it.
                let closure = begun.takes_closure();
                let Begun(ready) = begun;
                (*imp_of(ready.task()))
                    .m_closure
                    .store(closure, Ordering::Release);
                self.places(lock, [ready], true);
                self.places(lock, rest.into_iter().rev().flatten(), true);
            }
            if let Some(waiter) = &ended.waits {
                self.begins_to_wait(waiter);
            }
            if ended.is_here {
                self.st().coming -= 1;
            }
            if let Some((w, asks, now)) = ended.worker {
                self.back.fetch_sub(1, Ordering::Relaxed);
                if let Some(then) = self.settle(lock, w, asks, now) {
                    let own = self.st().owns[w].clone();
                    own.tells(lock, then);
                }
            }
        }
        for waiter in ended.waiters.drain(..) {
            lock.later(Later::GoesOn(waiter));
        }
    }

    /// The task of the standard worker of `waiter` waits for another one, and gives up its seat for that.
    unsafe fn begins_to_wait(&self, waiter: &Waiter) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        waiter.before.set(waiter.worker.and_then(|w| st.gets(w)));
    }

    /// Each task of `all`, which its session counts as queued, gets a thread of its own or its place in the queue. One that has died is
    /// freed, and no worker is made for it, where Lean's runtime asks for that (`is_asked`): of what an end sets free. The rest of a `bind`
    /// that comes late is queued there all the same, and found dead when its turn comes ([`Rare::Late`]).
    unsafe fn places(
        &'static self,
        lock: &mut Lock,
        all: impl IntoIterator<Item = Ready>,
        is_asked: bool,
    ) {
        for ready in all {
            // SAFETY: T1: with the lock held. T3: the tasks are this thread's.
            unsafe {
                let (t, prio) = (ready.task(), ready.prio());
                let is_dead = (*imp_of(t)).m_closure.load(Ordering::Relaxed).is_null();
                if is_dead && (is_asked || prio > LEAN_MAX_PRIO) {
                    Self::never_runs(t);
                    Self::task_ran(lock, ready.session);
                    continue;
                }
                // (spec 010 FR91: where the system refuses that thread, the task takes its turn before the others)
                let has_its_own = prio > LEAN_MAX_PRIO && prio != LEAN_SYNC_PRIO;
                if has_its_own && self.spawn_dedicated_worker(&ready) {
                    continue;
                }
                self.queue(ready);
            }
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
        // SAFETY: T3: a task resolves once: a value already there (checked again under the lock) means the owned `v` is released instead.
        unsafe {
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                lean_dec(v);
                return;
            }
            lean_mark_mt(v);
            let mut lock = Lock::free(self);
            if let Some(begun) = self.step(&mut lock, Some((t, v)), None) {
                self.run_begun(&mut lock, begun);
            }
        }
    }

    /// The unfinished task `t2`, which is in no list and no queue, waits for `t1`, which the caller holds. `false` if that one has its
    /// value.
    unsafe fn add_dep(t1: *mut lean_task_object, t2: *mut lean_task_object) -> bool {
        // SAFETY: T3: `t2` goes into `t1`'s dependency list with `t1`'s lock held while `t1` is unfinished (its value
        // checked again there).
        unsafe {
            if !(*t1).m_value.load(Ordering::Acquire).is_null() {
                return false;
            }
            let _its = lock_of(t1);
            let waits = (*t1).m_value.load(Ordering::Acquire).is_null();
            if waits {
                let imp = imp_of(t1);
                (*imp_of(t2)).m_next_dep = core::mem::replace(&mut (*imp).m_head_dep, t2);
            }
            waits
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
            let prio = (!cur.is_null()).then(|| (*imp_of(cur)).m_prio);
            if prio == Some(LEAN_SYNC_PRIO) {
                crate::object::lean_panic(
                    c"`Task.get` called from a `(sync := true)` task".as_ptr(),
                    false,
                );
            }
            // spec 010 FR107: `t` has no value, this thread gives up its seat and waits: that stands in the line before the end of `t`,
            // which needs the lock of `t`, too, and so whoever ends `t` finds both done. It parks without a lock: an unpark before that
            // only makes it return at once.
            let w = WORKER.with(Cell::get);
            let me = Arc::new(Waiter {
                thread: std::thread::current(),
                // (one that runs a `sync` task keeps its seat, as in Lean's runtime)
                worker: Some(w).filter(|&w| w != usize::MAX && prio != Some(LEAN_SYNC_PRIO)),
                before: Cell::new(None),
                over: AtomicBool::new(false),
            });
            let mut lock = Lock::free(self);
            let mut its = lock_of(t);
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return true;
            }
            its.0.entry(t as usize).or_default().push(me.clone());
            at(Stop::Waits);
            if me.worker.is_none() {
                drop(its);
            } else if lock.gets_it() && self.ends_first(None, None, &mut Vec::new()) {
                drop(its);
                in_order(MANAGER_S, true);
                lock.looks_again();
                self.st().finds_it(false);
                self.begins_to_wait(&me);
            } else {
                let mut ended = Ended::of(List::default());
                ended.waits = Some(me.clone());
                let waiting = self.hands_in(ended);
                drop(its);
                if lock.is_held() {
                    in_order(MANAGER_S, true);
                    lock.begins(true);
                } else {
                    lock.sees_to(waiting);
                }
            }
            drop(lock);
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
    fn waits_no_longer(&'static self, t: *mut lean_task_object, me: &Arc<Waiter>) -> bool {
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
            let mut lock = Lock::free(self);
            if me.worker.is_some() {
                lock.lock();
            }
            lock.later(Later::GoesOn(me.clone()));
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

    unsafe fn deactivate_task(&'static self, t: *mut lean_task_object) -> *mut lean_object {
        // SAFETY: T3: the dead task (its last reference gone) with a value is freed without its
        // lock (its resolution writes nothing to it after the value); one without is checked
        // again under the lock, then deactivated there.
        unsafe {
            // A finished task is freed without a lock (which every freed task took,
            // as in Lean's C++: up to 4% of the cycles of a parallel `exact?`): its resolution
            // writes nothing to the task after its value ([`TaskManager::step`]).
            let mut v = (*t).m_value.load(Ordering::Acquire);
            if v.is_null() {
                // spec 010 FR107: one that hasn't begun may have, by an end that can be seen, and it runs then all the same. (The question
                // for that comes first: once nothing is owed, the closure says whether it has.)
                let mut owes = self.owes();
                let mut waits = slean_base::sync::Spinning::new();
                loop {
                    let its = lock_of(t);
                    v = (*t).m_value.load(Ordering::Acquire);
                    if !v.is_null() {
                        break;
                    }
                    let closure = &raw const (*imp_of(t)).m_closure;
                    if core::mem::take(&mut owes) && !(*closure).load(Ordering::Acquire).is_null() {
                        drop(its);
                        self.see_ends_through();
                        continue;
                    }
                    at(Stop::Dies);
                    // Who begins it doesn't take its lock, so whether it does is asked in the step that takes the closure. This thread can tell
                    // that the task before it has no value yet, and in Lean's runtime one that dies then never runs: so it goes on once that
                    // one has its value.
                    let takes = |c| (c != BEGINS).then_some(null_mut());
                    let (ok, no) = (Ordering::AcqRel, Ordering::Acquire);
                    if let Ok(c) = (*closure).try_update(ok, no, takes) {
                        return Self::deactivate_task_core(its, t, c);
                    }
                    drop(its);
                    waits.pause();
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

    /// Whether the process ends. Whoever finds that, and then asks for a task, finds what the end has let begin ([`TaskManager::owes`]).
    fn shutting_down(&self) -> bool {
        self.shutting_down.load(Ordering::Acquire)
    }

    unsafe fn get_task_state(&'static self, t: *mut lean_task_object) -> u8 {
        // SAFETY: a live task (the caller's); as `cancel`; the imp is there while the lock is held and the task has no value (T3).
        let state = || unsafe {
            let mut waits = slean_base::sync::Spinning::new();
            loop {
                let its = lock_of(t);
                let imp = imp_of(t);
                if imp.is_null() {
                    return LEAN_TASK_STATE_FINISHED;
                }
                let c = (*imp).m_closure.load(Ordering::Acquire);
                if c.is_null() {
                    return LEAN_TASK_STATE_RUNNING;
                }
                if c != BEGINS {
                    return LEAN_TASK_STATE_WAITING;
                }
                drop(its);
                waits.pause();
            }
        };
        // spec 010 FR107: one that waits may have begun by an end that can be seen (asked first, as in `deactivate_task`)
        let owes = self.owes();
        match state() {
            LEAN_TASK_STATE_WAITING if owes => {
                self.see_ends_through();
                state()
            }
            state => state,
        }
    }

    /// Ends the workers once the queues are empty, and waits for them and the dedicated threads.
    /// spec 044 FR39: `false`, without waiting, while tasks of a session that ended still run: nobody
    /// waits for those, and the process's end ends them, as it ends a `lean` process's.
    fn shutdown(&'static self) -> bool {
        {
            let mut lock = Lock::new(self);
            at(Stop::Shuts);
            // In one step for everybody else, as in Lean's runtime: what has been handed in by now comes before the end, and whoever hands
            // something in later finds that it has begun (`IO.checkCanceled`).
            let begins = || self.shutting_down.store(true, Ordering::Release);
            self.empties_the_line(&mut lock, false, begins);
            self.locked(&mut lock).is_over = true;
            // spec 010 FR110: what the workers of Lean's runtime take now begins, and each of these tasks gets its thread, too: one that
            // sleeps, at the end of this hold ([`TaskManager::gives_out`], which lets the others go), or a new one. None starts after that,
            // and otherwise they come one after the other.
            self.entry_ends(&mut lock);
            let st = self.locked(&mut lock);
            let missing = st.decided.len().saturating_sub(st.sleepers.len());
            // SAFETY: T1: with the lock held.
            (0..missing).all(|_| unsafe { self.starts_worker() });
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
        looks_on: AtomicBool::new(false),
        back: AtomicU32::new(0),
        any_waiters: AtomicU32::new(0),
        waited: AtomicBool::new(false),
        line: Mutex::new(HandedIn::default()),
        more: AtomicBool::new(false),
        left: AtomicU32::new(num_workers),
        doing: AtomicBool::new(false),
        they_wait: AtomicBool::new(false),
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
    // (the end of this hold looks whether the clock may allow one more)
    let st = m.locked(&mut lock);
    if let Some(l) = st.looker.take_if(|l| l.of_rest.is_none()) {
        *st.owns[l.me].until() = None;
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

/// The number of the standard worker that this thread is.
pub(crate) fn this_worker() -> Option<usize> {
    let w = WORKER.with(Cell::get);
    (w != usize::MAX).then_some(w)
}

/// spec 044 FR58: the run is over.
pub(crate) const FORGETS: u8 = 1;
/// And what it left is freed.
pub(crate) const GIVES_BACK: u8 = 2;

/// spec 044 FR58: a run has ended, or what it left is freed, and `its` are the workers that ran something of it. Each one that sleeps wakes and lets
/// go of what it remembers and of its free memory ([`Then::Forgets`]); one that's awake does so before it sleeps. Work goes to who slept last, so a
/// worker of a build's busiest moment may never run anything again: it kept the environment of its last run for as long as the build took, and
/// what others freed into its heap (a build of 124,600 modules had 126 GiB in the end, with one module at work).
pub(crate) fn tell_workers(its: &BTreeSet<usize>, what: u8) {
    let Some(m) = tm().filter(|_| !its.is_empty()) else {
        return;
    };
    let mut lock = Lock::new(m);
    for &w in its {
        let st = m.locked(&mut lock);
        let Some(own) = st.owns.get(w).cloned() else {
            continue;
        };
        if st.is_up(&own) {
            st.away += 1;
            own.tells(&mut lock, Then::Forgets(what));
        } else {
            own.forgets.set(own.forgets.get() | what);
        }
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
        for ready in its {
            if s.stop().stuck() {
                s.task_ran(); // it never runs
            } else {
                m.leave_over(ready);
            }
        }
        m.st().session_ends(s.id());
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
        // (none of its tasks can become one that runs meanwhile: [`TaskManager::ready_of`])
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
                let c = (*imp).m_closure.swap(null_mut(), Ordering::AcqRel);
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
            Some(m) => m.deactivate_task(t),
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
    slean_base::step::spoils("a task");
    // (what it does may look, whatever its thread)
    slean_base::goes::now();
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
                if !TaskManager::add_dep(lean_to_task(t), nt) {
                    m.starts(nt);
                }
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
                if !TaskManager::add_dep(lean_to_task(x), nt) {
                    m.starts(nt);
                }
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
    // (whoever cancels it may look first)
    slean_base::goes::now();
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

/// spec 014 FR107: how many of the workers have no task that computes now, or a moment ago: for what computes beside the tasks and takes no worker from them, but only as many threads as they
/// leave. (A task that waits leaves its worker's, and one that has taken so long that another one runs beside it doesn't: [`Seat`].) None without a task manager.
pub fn workers_left() -> Option<usize> {
    tm().map(|m| m.left.load(Ordering::Relaxed) as usize)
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
        let to = match lends {
            Lends::Modules => Seat::Waits,
            Lends::Some | Lends::Always => Seat::Lends,
        };
        let left = st.running[me].as_ref().is_some_and(its) && st.leave_seat(me, to);
        let lent = u32::from(left && lends != Lends::Modules);
        st.lent += lent;
        let holds = st.running[me]
            .as_ref()
            .is_some_and(|r| r.seat == Seat::Taken);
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

/// Registers `f` to run on each task manager worker as it goes idle (see [`IDLE_HOOKS`]); a
/// function registered twice runs once. (It takes the first slot that nobody has, and stops at the one that has it: so
/// two threads that register it at once find the same one.)
pub fn on_worker_idle(f: fn()) {
    let is_its =
        |slot: &slean_base::sync::OnceLock<fn()>| std::ptr::fn_addr_eq(*slot.get_or_init(|| f), f);
    assert!(
        IDLE_HOOKS.iter().any(is_its),
        "more than {MAX_IDLE_HOOKS} idle hooks"
    );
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
            m.starts(t);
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
                // (the task may look before it ends)
                slean_base::goes::now();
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
                    Some(m) => m.get_task_state(o),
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
        // (the task may look once it's told)
        slean_base::goes::now();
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
    // (a task that waits for it may look)
    slean_base::goes::now();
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
    crate::observe::races();
    act.io_as_task(prio)
}

/// [`lean_io_as_task`] for slean's own code, which tells nobody (`observe::races`).
#[abi(frame)]
pub fn slean_io_as_task(act: Owned, prio: Owned) -> Owned {
    act.io_as_task(prio)
}

/// `mapTask (f : α → BaseIO β) (t : Task α) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[abi(frame)]
pub fn lean_io_map_task(f: Owned, t: Owned, prio: Owned, sync: u8) -> Owned {
    crate::observe::races();
    f.io_map_task(t, prio, sync)
}

/// [`lean_io_map_task`] for slean's own code.
#[abi(frame)]
pub fn slean_io_map_task(f: Owned, t: Owned, prio: Owned, sync: u8) -> Owned {
    f.io_map_task(t, prio, sync)
}

/// `bindTask (t : Task α) (f : α → BaseIO (Task β)) (prio : Nat) (sync : Bool) : BaseIO (Task β)`
#[abi(frame)]
pub fn lean_io_bind_task(t: Owned, f: Owned, prio: Owned, sync: u8) -> Owned {
    crate::observe::races();
    t.io_bind_task(f, prio, sync)
}

/// [`lean_io_bind_task`] for slean's own code.
#[abi(frame)]
pub fn slean_io_bind_task(t: Owned, f: Owned, prio: Owned, sync: u8) -> Owned {
    t.io_bind_task(f, prio, sync)
}

#[abi(frame)]
pub fn lean_io_cancel(t: Borrowed<'_>) -> Owned {
    t.io_cancel()
}

#[abi(frame)]
pub fn lean_io_get_task_state(t: Borrowed<'_>) -> u8 {
    crate::observe::races();
    asked(t);
    t.io_get_task_state()
}

/// [`lean_io_get_task_state`] for slean's own code.
#[abi(frame)]
pub fn slean_io_get_task_state(t: Borrowed<'_>) -> u8 {
    asked(t);
    t.io_get_task_state()
}

#[abi(frame)]
pub fn lean_io_wait(t: Owned) -> Owned {
    t.io_wait()
}

#[abi(frame)]
pub fn lean_io_wait_any(task_list: Borrowed<'_>) -> Owned {
    crate::observe::races();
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

    /// Where a thread is to be held up ([`at`]), and where one is.
    static STOPS: Mutex<[Vec<Stop>; 2]> = Mutex::new([Vec::new(), Vec::new()]);
    static CHANGED: Condvar = Condvar::new();

    pub(super) fn held_up(place: Stop) {
        let mut stops = STOPS.lock().unwrap();
        if stops[0].contains(&place) {
            stops[1].push(place);
            CHANGED.notify_all();
            while stops[0].contains(&place) {
                stops = CHANGED.wait(stops).unwrap();
            }
            stops[1].retain(|&s| s != place);
        }
    }

    /// A thread is held up at this place, until it's dropped.
    struct HeldUp(Stop);

    impl HeldUp {
        /// `gets_there` brings about that one comes there; none is there before.
        fn at(place: Stop, gets_there: impl FnOnce()) -> HeldUp {
            STOPS.lock().unwrap()[0].push(place);
            let held = HeldUp(place);
            gets_there();
            let mut stops = STOPS.lock().unwrap();
            while !stops[1].contains(&place) {
                stops = CHANGED.wait(stops).unwrap();
            }
            held
        }
    }

    impl Drop for HeldUp {
        fn drop(&mut self) {
            STOPS.lock().unwrap()[0].retain(|&s| s != self.0);
            CHANGED.notify_all();
        }
    }

    /// `meanwhile` runs while a thread is held up at `place`, which `gets_there` brings about.
    fn while_one_is_at<R>(
        place: Stop,
        gets_there: impl FnOnce(),
        meanwhile: impl FnOnce() -> R,
    ) -> R {
        let _held = HeldUp::at(place, gets_there);
        meanwhile()
    }

    /// Runs `body` as the test `name` alone in a process of its own: the task manager is the process's.
    fn alone(name: &str, body: impl FnOnce()) {
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if alone.is_set() {
            return body();
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                &format!("task::tests::{name}"),
                "--nocapture",
                "--test-threads=1",
            ])
            .env(alone.name, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stdout);
        assert!(said.contains("running 1 test"), "no test {name}: {said}");
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{}: {said}", out.status);
    }

    /// A closure that calls `f`.
    fn closure(f: fn() -> usize) -> *mut lean_object {
        extern "C" fn call(f: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
            // SAFETY: the function's address, put there below.
            lean_box(unsafe {
                core::mem::transmute::<usize, fn() -> usize>(lean_unbox_usize(f))
            }())
        }
        // SAFETY: a fresh closure of arity 2 with its first argument, a number.
        unsafe {
            let c = lean_alloc_closure(call as *mut c_void, 2, 1);
            lean_closure_set(c, 0, lean_box_usize(f as usize));
            c
        }
    }

    fn a_task(f: fn() -> usize) -> *mut lean_object {
        // SAFETY: a fresh closure, moved into the task.
        unsafe { lean_task_spawn_core(closure(f), 0, false) }
    }

    /// spec 010 FR107: a thread that waits for one of two tasks has looked at the line, and is about to sleep, when another thread queues a
    /// task. That one must not leave it to the first, which doesn't look again.
    #[test]
    fn what_is_handed_in_to_one_who_falls_asleep_is_done() {
        alone("what_is_handed_in_to_one_who_falls_asleep_is_done", || {
            lean_init_task_manager_using(1);
            // SAFETY: a fresh promise and its task, resolved once; a list of that; owned tasks, whose values are read when they're there.
            unsafe {
                let promise = lean_io_promise_new();
                lean_mark_mt(promise);
                let waited = lean_io_promise_result_opt(promise);
                let list = lean_alloc_ctor(1, 2, 0);
                lean_ctor_set(list, 0, waited);
                lean_ctor_set(list, 1, lean_box(0));
                lean_mark_mt(list);
                let (list, promise) = (list as usize, promise as usize);
                let mut waits = None;
                let second = while_one_is_at(
                    Stop::Sleeps,
                    || {
                        waits = Some(slean_base::thread::spawn(move || {
                            tm().unwrap().wait_any(list as *mut lean_object);
                        }));
                    },
                    || {
                        let queued = slean_base::thread::spawn(|| a_task(|| 2) as usize);
                        // (it has handed it in by then, and waits for the lock)
                        std::thread::sleep(Duration::from_millis(100));
                        queued
                    },
                );
                let second = second.join().unwrap() as *mut lean_object;
                let since = Instant::now();
                while (*lean_to_task(second))
                    .m_value
                    .load(Ordering::Acquire)
                    .is_null()
                {
                    assert!(since.elapsed() < Duration::from_secs(5), "nobody runs it");
                    std::thread::sleep(Duration::from_millis(1));
                }
                lean_dec(second);
                let promise = promise as *mut lean_object;
                lean_dec(lean_io_promise_resolve(lean_box(1), promise));
                lean_dec(promise);
                waits.unwrap().join().unwrap();
                lean_dec(list as *mut lean_object);
            }
        });
    }

    /// spec 010 FR110: a `bind` dies, and its inner task ends, just before it waits for that one. Lean's runtime queues the rest of it
    /// without asking whether it's dead (`add_dep`, `enqueue_core`), and makes a second worker for that, since the one that's there is
    /// busy. So of three tasks that one end sets free later, two run at once, and the third stays queued: a worker is idle as they're
    /// queued.
    #[test]
    fn a_dead_bind_that_comes_late_has_a_worker_made_for_it() {
        static INNER: AtomicPtr<lean_object> = AtomicPtr::new(null_mut());
        static GATE: AtomicBool = AtomicBool::new(false);
        static OVER: AtomicBool = AtomicBool::new(false);
        static RUN: AtomicU32 = AtomicU32::new(0);
        extern "C" fn inner(_: *mut lean_object) -> *mut lean_object {
            INNER.swap(null_mut(), Ordering::AcqRel)
        }
        fn waits(until: &AtomicBool) -> usize {
            while !until.load(Ordering::Acquire) {
                std::thread::yield_now();
            }
            1
        }
        alone(
            "a_dead_bind_that_comes_late_has_a_worker_made_for_it",
            || {
                lean_init_task_manager_using(3);
                // SAFETY: a fresh promise and its task, resolved once; owned tasks, released once.
                unsafe {
                    let promise = lean_io_promise_new();
                    lean_mark_mt(promise);
                    INNER.store(lean_io_promise_result_opt(promise), Ordering::Release);
                    let makes = lean_alloc_closure(inner as *mut c_void, 1, 0);
                    // (one worker is made for this one, and idle when the `bind` is queued)
                    let ended = a_task(|| 1);
                    lean_task_get(ended);
                    let b = Cell::new(null_mut());
                    while_one_is_at(
                        Stop::Nests,
                        || b.set(lean_task_bind_core(ended, makes, 0, false, false)),
                        || {
                            lean_dec(b.get());
                            lean_dec(lean_io_promise_resolve(lean_box(7), promise));
                            lean_dec(promise);
                        },
                    );
                    // (its worker has asked for the next one by then)
                    std::thread::sleep(Duration::from_millis(100));
                    let first = a_task(|| waits(&GATE));
                    lean_inc_n(first, 2);
                    let of_first = || {
                        let runs = closure(|| {
                            RUN.fetch_add(1, Ordering::AcqRel);
                            waits(&OVER)
                        });
                        lean_task_map_core(runs, first, 0, false, false)
                    };
                    let three = [of_first(), of_first(), of_first()];
                    GATE.store(true, Ordering::Release);
                    until("they run", || RUN.load(Ordering::Acquire) >= 2);
                    std::thread::sleep(Duration::from_millis(300));
                    assert_eq!(RUN.load(Ordering::Acquire), 2, "one stays queued");
                    OVER.store(true, Ordering::Release);
                    for t in three {
                        assert_eq!(lean_unbox(lean_task_get_own(t)), 1);
                    }
                    assert_eq!(RUN.load(Ordering::Acquire), 3);
                }
            },
        );
    }

    /// spec 010 FR110: a task is queued as the process's end begins: the thread that ends it has the lock, and has looked at the line. Whoever
    /// has queued it finds that the process doesn't end yet (`IO.checkCanceled`): so it was before the end, and runs, as with official Lean.
    #[test]
    fn what_is_queued_before_the_end_runs() {
        alone("what_is_queued_before_the_end_runs", || {
            lean_init_task_manager_using(1);
            let mut ends = None;
            let x = while_one_is_at(
                Stop::Shuts,
                || ends = Some(slean_base::thread::spawn(|| lean_finalize_task_manager())),
                || {
                    let x = a_task(|| {
                        X_RAN.store(true, Ordering::Release);
                        2
                    });
                    assert!(!tm().unwrap().shutting_down(), "it doesn't end yet");
                    x
                },
            );
            ends.unwrap().join().unwrap();
            assert!(
                X_RAN.load(Ordering::Acquire),
                "it was queued before the end"
            );
            // SAFETY: an owned task, which has its value.
            unsafe { lean_dec(x) };
        });
    }

    /// spec 010 FR107: the task that runs waits for `t`, and that one is ended by another thread just then. By the time that its end is
    /// through the first has given up its seat, and has it back: what's queued after that waits until it ends, as with official Lean's one
    /// worker.
    #[test]
    fn who_waits_for_a_task_has_given_up_its_seat_before_that_one_ends() {
        static T: AtomicPtr<lean_object> = AtomicPtr::new(null_mut());
        static GOES_ON: AtomicBool = AtomicBool::new(false);
        fn waits() -> usize {
            // SAFETY: a live task.
            let v =
                lean_unbox(unsafe { lean_ctor_get(lean_task_get(T.load(Ordering::Acquire)), 0) });
            GOES_ON.store(true, Ordering::Release);
            let since = Instant::now();
            while since.elapsed() < Duration::from_millis(300) {
                assert!(!X_RAN.load(Ordering::Acquire), "there's one seat");
                std::thread::yield_now();
            }
            v
        }
        alone(
            "who_waits_for_a_task_has_given_up_its_seat_before_that_one_ends",
            || {
                lean_init_task_manager_using(1);
                // SAFETY: a fresh promise and its task, resolved once; owned tasks, released at the end.
                unsafe {
                    let promise = lean_io_promise_new();
                    lean_mark_mt(promise);
                    T.store(lean_io_promise_result_opt(promise), Ordering::Release);
                    let its = promise as usize;
                    let (w, ends) = {
                        let mut w = null_mut();
                        let ends = while_one_is_at(
                            Stop::Waits,
                            || w = a_task(waits),
                            || {
                                let ends = slean_base::thread::spawn(move || {
                                    let promise = its as *mut lean_object;
                                    lean_dec(lean_io_promise_resolve(lean_box(7), promise));
                                    lean_dec(promise);
                                });
                                // (it gets as far as it can)
                                std::thread::sleep(Duration::from_millis(100));
                                ends
                            },
                        );
                        (w, ends)
                    };
                    ends.join().unwrap();
                    until("it goes on", || GOES_ON.load(Ordering::Acquire));
                    let x = a_task(|| {
                        X_RAN.store(true, Ordering::Release);
                        2
                    });
                    assert_eq!(lean_unbox(lean_task_get_own(w)), 7);
                    assert_eq!(lean_unbox(lean_task_get_own(x)), 2);
                    lean_dec(T.load(Ordering::Acquire));
                }
            },
        );
    }

    /// spec 010 FR107: `t` ends and sets `a` free, and after it `s`, a `sync` one, which begins right there. Whoever finds `s` running
    /// queues `b`: that one runs after `a`, however long it takes from the beginning of `s` until `a` is handed in.
    #[test]
    fn who_sees_a_sync_task_run_comes_behind_those_before_it() {
        alone(
            "who_sees_a_sync_task_run_comes_behind_those_before_it",
            || {
                static GO: AtomicBool = AtomicBool::new(false);
                static ORDER: Mutex<Vec<char>> = Mutex::new(Vec::new());
                fn until_go() -> usize {
                    while !GO.load(Ordering::Acquire) {
                        std::thread::yield_now();
                    }
                    1
                }
                fn runs(which: char) -> usize {
                    ORDER.lock().unwrap().push(which);
                    1
                }
                lean_init_task_manager_using(1);
                let t = a_task(until_go);
                // SAFETY: a live task, used once more by each call, which takes the closure.
                let after_t = |f: fn() -> usize, sync: bool| unsafe {
                    lean_inc(t);
                    lean_task_map_core(closure(f), t, 0, sync, false)
                };
                // (the one added last comes first)
                let s = after_t(|| 1, true) as usize;
                let a = after_t(|| runs('a'), false);
                let queued = while_one_is_at(
                    Stop::Begins,
                    || GO.store(true, Ordering::Release),
                    || {
                        let sees = slean_base::thread::spawn(move || {
                            // SAFETY: a live task: the test releases it at its end.
                            let state = || unsafe {
                                tm().unwrap()
                                    .get_task_state(lean_to_task(s as *mut lean_object))
                            };
                            while state() == LEAN_TASK_STATE_WAITING {}
                            a_task(|| runs('b')) as usize
                        });
                        // (time enough for it, if it's told now)
                        std::thread::sleep(Duration::from_millis(200));
                        sees
                    },
                );
                let b = queued.join().unwrap() as *mut lean_object;
                // SAFETY: owned tasks, released once their values are there.
                unsafe {
                    for o in [a, b, s as *mut lean_object] {
                        while (*lean_to_task(o)).m_value.load(Ordering::Acquire).is_null() {
                            std::thread::yield_now();
                        }
                        lean_dec(o);
                    }
                    lean_dec(t);
                }
                assert_eq!(*ORDER.lock().unwrap(), ['a', 'b']);
            },
        );
    }

    /// spec 010 FR107: `t` is about to end, and `s`, a `sync` one after it, is about to begin with that, but `t` has no value yet. Whoever drops
    /// `s` now drops it once `t` has ended, so `s` runs; or, as in Lean's runtime, before that, and then it never does. Not in between: `t` had
    /// no value after the drop, and `s` ran. (It begins before anybody drops it, or while who does is about to take its closure.)
    #[test]
    fn who_drops_a_sync_task_that_begins_finds_the_one_before_it_ended() {
        static GO: AtomicBool = AtomicBool::new(false);
        static S_RAN: AtomicBool = AtomicBool::new(false);
        alone(
            "who_drops_a_sync_task_that_begins_finds_the_one_before_it_ended",
            || {
                lean_init_task_manager_using(1);
                for begins_first in [true, false] {
                    GO.store(false, Ordering::Release);
                    S_RAN.store(false, Ordering::Release);
                    let t = a_task(|| {
                        until("it may end", || GO.load(Ordering::Acquire));
                        1
                    });
                    let s = loop {
                        let s = closure(|| {
                            S_RAN.store(true, Ordering::Release);
                            2
                        });
                        // SAFETY: a live task, used once more; the closure is taken; and the last reference to `s`, which never runs then.
                        unsafe {
                            lean_inc(t);
                            let s = lean_task_map_core(s, t, 0, true, false);
                            // (one that has the lock of `t` for its own, too, would hold that one up)
                            if lock_index(lean_to_task(s)) != lock_index(lean_to_task(t)) {
                                break s as usize;
                            }
                            lean_dec(s);
                        }
                    };
                    let of_t = t as usize;
                    // Whether `t` had its value by then.
                    let drops = move || {
                        // SAFETY: the last reference to `s`, and a live task `t`.
                        unsafe {
                            lean_dec(s as *mut lean_object);
                            let v = &(*lean_to_task(of_t as *mut lean_object)).m_value;
                            !v.load(Ordering::Acquire).is_null()
                        }
                    };
                    let ends = || GO.store(true, Ordering::Release);
                    let mut dropper = None;
                    let mut starts = || dropper = Some(slean_base::thread::spawn(drops));
                    let begins = if begins_first {
                        let begins = HeldUp::at(Stop::Begins, ends);
                        starts();
                        begins
                    } else {
                        let _dies = HeldUp::at(Stop::Dies, starts);
                        HeldUp::at(Stop::Begins, ends)
                    };
                    // (time to come to an end, for who wouldn't wait)
                    std::thread::sleep(Duration::from_millis(100));
                    drop(begins);
                    let had_ended = dropper.expect("begun").join().unwrap();
                    // SAFETY: an owned task.
                    assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 1);
                    std::thread::sleep(Duration::from_millis(50));
                    assert_eq!(had_ended, S_RAN.load(Ordering::Acquire));
                }
            },
        );
    }

    /// spec 010 FR107: `b`, a `bind`, finds its inner task without a value, and that one ends before `b` waits for it. Then `b` can run at
    /// once, and what was queued before comes first; a `sync` one goes on right there.
    #[test]
    fn a_bind_whose_inner_task_ends_just_before_it_waits_runs_on() {
        alone(
            "a_bind_whose_inner_task_ends_just_before_it_waits_runs_on",
            || {
                static INNER: AtomicPtr<lean_object> = AtomicPtr::new(null_mut());
                static ORDER: Mutex<Vec<char>> = Mutex::new(Vec::new());
                fn runs(which: char) -> usize {
                    ORDER.lock().unwrap().push(which);
                    1
                }
                extern "C" fn inner(_: *mut lean_object) -> *mut lean_object {
                    INNER.swap(null_mut(), Ordering::AcqRel)
                }
                lean_init_task_manager_using(1);
                for sync in [false, true] {
                    ORDER.lock().unwrap().clear();
                    // SAFETY: a fresh promise and its task, resolved once; owned tasks, released once their values are there.
                    unsafe {
                        let promise = lean_io_promise_new();
                        lean_mark_mt(promise);
                        let of_promise = lean_io_promise_result_opt(promise);
                        INNER.store(of_promise, Ordering::Release);
                        let gate = lean_io_promise_new();
                        lean_mark_mt(gate);
                        let opened = lean_io_promise_result_opt(gate);
                        let makes = lean_alloc_closure(inner as *mut c_void, 1, 0);
                        let b = lean_task_bind_core(opened, makes, 0, sync, false);
                        lean_inc(b);
                        let after = lean_task_map_core(closure(|| runs('b')), b, 0, true, false);
                        let gate = gate as usize;
                        let opens = std::sync::mpsc::channel();
                        let other = while_one_is_at(
                            Stop::Nests,
                            || {
                                opens
                                    .0
                                    .send(slean_base::thread::spawn(move || {
                                        let gate = gate as *mut lean_object;
                                        lean_dec(lean_io_promise_resolve(lean_box(0), gate));
                                        lean_dec(gate);
                                    }))
                                    .unwrap();
                            },
                            || {
                                // (queued before `b` can be)
                                let other = a_task(|| runs('o'));
                                lean_dec(lean_io_promise_resolve(lean_box(7), promise));
                                lean_dec(promise);
                                other
                            },
                        );
                        opens.1.recv().unwrap().join().unwrap();
                        for o in [other, after, b] {
                            let since = Instant::now();
                            while (*lean_to_task(o)).m_value.load(Ordering::Acquire).is_null() {
                                assert!(since.elapsed() < Duration::from_secs(5), "it never ends");
                                std::thread::yield_now();
                            }
                        }
                        // `some 7`, the inner task's value
                        let v = (*lean_to_task(b)).m_value.load(Ordering::Acquire);
                        assert_eq!(lean_unbox(lean_ctor_get(v, 0)), 7);
                        [other, after, b].into_iter().for_each(|o| lean_dec(o));
                    }
                    if !sync {
                        assert_eq!(*ORDER.lock().unwrap(), ['o', 'b']);
                    }
                }
            },
        );
    }

    /// Waits until `is_so`, for some seconds at most.
    fn until(what: &str, is_so: impl Fn() -> bool) {
        let since = Instant::now();
        while !is_so() {
            assert!(since.elapsed() < Duration::from_secs(5), "{what}");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// spec 010 FR107: `t` ends on the one worker, and `x` is queued: it runs next, and whoever sees the value of `t` finds that it does,
    /// though the worker is held up before it takes `x`. `sees` is what he does with `x` then.
    fn who_sees_an_end(sees: fn(*mut lean_object)) {
        static OPEN: AtomicBool = AtomicBool::new(false);
        lean_init_task_manager_using(1);
        let t = a_task(|| {
            while !OPEN.load(Ordering::Acquire) {
                std::thread::yield_now();
            }
            1
        });
        until("the worker comes", || {
            // SAFETY: a live task.
            (unsafe { lean_io_get_task_state_core(t) }) == LEAN_TASK_STATE_RUNNING
        });
        let x = a_task(|| {
            X_RAN.store(true, Ordering::Release);
            2
        });
        let (t_, x) = (t as usize, x as usize);
        let other = while_one_is_at(
            Stop::Owes,
            || OPEN.store(true, Ordering::Release),
            || {
                let other = slean_base::thread::spawn(move || {
                    // SAFETY: a live task.
                    let v = unsafe { &(*lean_to_task(t_ as *mut lean_object)).m_value };
                    assert!(!v.load(Ordering::Acquire).is_null(), "it can be seen");
                    sees(x as *mut lean_object);
                });
                std::thread::sleep(Duration::from_millis(100));
                other
            },
        );
        other.join().unwrap();
        until("it runs", || X_RAN.load(Ordering::Acquire));
        // SAFETY: an owned task.
        unsafe { lean_dec(t) };
    }
    static X_RAN: AtomicBool = AtomicBool::new(false);

    /// spec 010 FR107.
    #[test]
    fn who_sees_an_end_finds_that_the_next_task_runs() {
        alone("who_sees_an_end_finds_that_the_next_task_runs", || {
            who_sees_an_end(|x| {
                // SAFETY: an owned task.
                unsafe {
                    assert_ne!(lean_io_get_task_state_core(x), LEAN_TASK_STATE_WAITING);
                    lean_dec(x);
                }
            });
        });
    }

    /// spec 010 FR107: what runs by then does so though nobody has it any more.
    #[test]
    fn who_sees_an_end_and_drops_the_next_task_drops_one_that_runs() {
        alone(
            "who_sees_an_end_and_drops_the_next_task_drops_one_that_runs",
            || {
                // SAFETY: the last reference to an owned task.
                who_sees_an_end(|x| unsafe { lean_dec(x) });
            },
        );
    }

    /// spec 010 FR107: a `sync` `bind` of the list of `t` finds that its inner task has just ended and goes on right there; what stands
    /// behind it in that list, a `sync` one, runs after it.
    #[test]
    fn what_stands_behind_a_bind_that_runs_on_runs_too() {
        alone("what_stands_behind_a_bind_that_runs_on_runs_too", || {
            static INNER: AtomicPtr<lean_object> = AtomicPtr::new(null_mut());
            extern "C" fn inner(_: *mut lean_object) -> *mut lean_object {
                INNER.swap(null_mut(), Ordering::AcqRel)
            }
            lean_init_task_manager_using(1);
            // SAFETY: fresh promises and their tasks, each resolved once; owned tasks, released once their values are there.
            unsafe {
                let promise = || {
                    let p = lean_io_promise_new();
                    lean_mark_mt(p);
                    (p, lean_io_promise_result_opt(p))
                };
                let (late, of_late) = promise();
                INNER.store(of_late, Ordering::Release);
                let (gate, t) = promise();
                lean_inc(t);
                // (the last one to come is the first in the list)
                let behind = lean_task_map_core(closure(|| 3), t, 0, true, false);
                let makes = lean_alloc_closure(inner as *mut c_void, 1, 0);
                let b = lean_task_bind_core(t, makes, 0, true, false);
                let gate = gate as usize;
                let mut opens = None;
                while_one_is_at(
                    Stop::Nests,
                    || {
                        opens = Some(slean_base::thread::spawn(move || {
                            let gate = gate as *mut lean_object;
                            lean_dec(lean_io_promise_resolve(lean_box(0), gate));
                            lean_dec(gate);
                        }));
                    },
                    || {
                        lean_dec(lean_io_promise_resolve(lean_box(7), late));
                        lean_dec(late);
                    },
                );
                opens.unwrap().join().unwrap();
                for o in [b, behind] {
                    let v = &(*lean_to_task(o)).m_value;
                    until("it ends", || !v.load(Ordering::Acquire).is_null());
                    lean_dec(o);
                }
            }
        });
    }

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

    /// spec 010 FR106: the task whose turn it is stands first in its order whatever the sessions' tasks do: queued, taken, waiting for a
    /// task or for something else, going on, too long, ended, and with their session at its end.
    #[test]
    fn the_first_in_order_is_the_one_that_is_looked_for() {
        const WORKERS: usize = 24;
        let mut random = Random::new(0x5ea75);
        let (mut asked, mut of_many) = (0, 0);
        for _ in 0..40 {
            let mut st = State::new(8);
            st.running.resize_with(WORKERS, || None);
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
                let seats = [
                    Seat::Gets,
                    Seat::Lends,
                    Seat::Waits,
                    Seat::Long,
                    Seat::Taken,
                ];
                match random.below(16) {
                    0..5 => {
                        let prio = [0, 0, 0, 1, 8][random.below(5)];
                        let ready = Ready {
                            task: NonNull::dangling(),
                            session: None,
                        };
                        st.queue(prio, whose, ready);
                    }
                    5..11 => {
                        if let (None, Some(next)) = (st.seat(w), st.first()) {
                            let first = looked_for(&st, false);
                            let of = |st: &State| {
                                let its = st.of_sessions.values().flat_map(|its| &its.lines);
                                its.flat_map(|l| &l.tasks).map(|q| q.number).collect()
                            };
                            let before: BTreeSet<u64> = of(&st);
                            let now = Instant::now();
                            st.take(&next, now);
                            let running = Running {
                                whose: next.whose,
                                seat: Seat::Taken,
                                since: now,
                            };
                            st.begins(w, running);
                            let taken = before.difference(&of(&st)).next().copied();
                            assert_eq!(first.map(|(_, number)| number), taken);
                        }
                    }
                    11..13 => {
                        if st.seat(w).is_some_and(|s| s != Seat::Over) {
                            st.sits(w, seats[random.below(5)]);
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

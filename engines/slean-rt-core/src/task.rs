//! Tasks and promises: Lean's task manager (a priority queue of tasks run by a pool of worker
//! threads, plus dedicated threads for priorities above `LEAN_MAX_PRIO`), ported from the
//! `task_manager` of `src/runtime/object.cpp` (Lean 4, Apache 2.0). Without a task manager
//! (`lean_init_task_manager_using(0)`), tasks run immediately, as in Lean.

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::lean::*;
use crate::session::Session;
use crate::task_queue::{Claim, Hands, How, Queue, Where};
use crate::task_workers::{Mine, Next, Pool, SWEEPS, Seat, Worker};
use core::cell::{Cell, RefCell};
use core::ffi::c_void;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, Ordering, fence};
use slean_base::hash::table::{FxBuildHasher, FxHashMap};
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::collections::{BTreeSet, VecDeque};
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

/// [`WORKER`]: this thread runs no task of the task manager's.
const NOBODYS: usize = usize::MAX;
const A_TASKS: usize = usize::MAX - 1;

thread_local! {
    static CURRENT_TASK: Cell<*mut lean_task_object> = const { Cell::new(null_mut()) };
    /// This thread's number among the task manager's standard workers ([`Pool`]), if it is one; [`A_TASKS`] for one that a task has for itself.
    static WORKER: Cell<usize> = const { Cell::new(NOBODYS) };
    /// The queue whose task it runs, if it's one.
    static SERVES: RefCell<Option<Arc<Queue>>> = const { RefCell::new(None) };
    /// The queue of its task's session, if that task has a thread of its own ([`TaskManager::spawn_dedicated_worker`]).
    static APART: RefCell<Option<Arc<Queue>>> = const { RefCell::new(None) };
    /// That task waits in [`blocking`], and its queue has one more worker for it.
    static LENT: Cell<bool> = const { Cell::new(false) };
    /// The task that runs on this thread asks in vain ([`asks_in_vain`]), and its queue knows that.
    static IN_VAIN: Cell<bool> = const { Cell::new(false) };
    /// spec 010 FR54: the continuation a `Task.bind` closure running on this thread returned null
    /// for (`task_bind_fn1`: its nested task is unfinished), which [`TaskManager::run_one`] takes (owned).
    static BIND_CONT: Cell<*mut lean_object> = const { Cell::new(null_mut()) };
}

// The `unsafe` blocks of this file rely on these invariants, cited as T1-T5, and on `lean.h`'s
// object model (object.rs's O1-O4):
// T1. A queued task's second word lies where a list has its link (`m_next_dep`): from when it's on its way to a queue until its
//     closure is run, it's written ([`is_at`], [`Begun`]) and read ([`is_where`]) as an atomic only.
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
//     by which [`abandon_tasks`] finds it: it leaves that with its lock held, before it is freed ([`free_dead`]). So whoever finds a
//     task there with the lock of its address held has one that lives.
// T4. Task, imp and promise cells are small objects of their `lean.h` layouts, each freed once
//     (`free_task`, `free_task_imp`, `deactivate_promise`).
// T5. A running task's imp stays live while its closure runs; `CURRENT_TASK` names that task on
//     the thread running it.
// T6. A thread that holds a task's lock takes no other one's, nor the manager's ([`TaskManager::state`]); that of those who ask
//     ([`Queue::asks`]), a queue's and the pool's come after it, in this order. None is held where Lean code runs or an object is released, which can end a task.
// That T3 and T4 hold for every order of the threads' steps is proved in proofs/TaskOwnership.lean, whose table names the
// functions here: a change of what a lock covers, or of who frees a task, is one of that table, too.

slean_base::noted! {
    pub(crate) fn note { task: cell(CURRENT_TASK), continuation: cell(BIND_CONT) }
}

/// spec 010 FR86: the locks of the unfinished tasks. Each task has one of them, by its address ([`lock_of`]).
static LOCKS: [OfTasks; LOCKS_OF_TASKS] =
    [const { OfTasks(Mutex::new(FxHashMap::with_hasher(FxBuildHasher))) }; LOCKS_OF_TASKS];
const LOCKS_OF_TASKS: usize = 256;

/// The lock of some tasks, with the threads that wait for one of them ([`TaskManager::wait_for`], [`TaskManager::wait_any`]), by the task (its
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

/// The lock of the task `t`, taken. (It's one by the address, whatever lies there.)
fn lock_of(t: *mut lean_task_object) -> TaskLock {
    in_order(true);
    let its = LOCKS[lock_index(t)].0.lock();
    TaskLock(its.unwrap_or_else(PoisonError::into_inner))
}

/// A task's lock, held, with those that wait for one of its tasks.
struct TaskLock(MutexGuard<'static, Waiters>);

impl Drop for TaskLock {
    fn drop(&mut self) {
        in_order(false);
    }
}

/// The calling thread takes a task's lock, or has given it back: in debug builds, whether it has none (T6).
#[inline(always)]
fn in_order(takes: bool) {
    #[cfg(debug_assertions)]
    {
        thread_local!(static HOLDS: Cell<bool> = const { Cell::new(false) });
        assert!(!takes || !HOLDS.get(), "one task's lock at a time (T6)");
        HOLDS.set(takes);
    }
    let _ = takes;
}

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
    /// A thread waits for the first of some tasks, has found a value in none of them, and is noted with none yet.
    Notes,
    /// It is with all of them, and about to sleep.
    Sleeps,
    /// A `sync` task's closure is taken, and the value of the task before it isn't stored.
    Begins,
    /// A `bind` has found that its inner task has no value, and isn't in its list.
    Nests,
    /// A task's value can be seen, and those that it set free are counted, but nobody can take them yet.
    Owes,
    /// A thread is among those that wait for a task, and nobody knows yet that it gives up its seat.
    Waits,
    /// A task's last reference is gone, and its closure is about to be taken, with its lock held.
    Dies,
    /// The process is about to end.
    Shuts,
    /// A session is over, and its tasks that wait are about to be given up.
    GivesUp,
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
        // SAFETY: T1, T3: the task is in no list and no queue any more. (Others may still look where it is, and find nothing of that kind:
        // an address has its lowest bits clear.)
        unsafe { second(ready.task()) }.store(closure.cast(), Ordering::Release);
        Begun(ready)
    }
    /// The closure (owned), once.
    unsafe fn takes_closure(&self) -> *mut lean_object {
        // SAFETY: T1, T3, as above.
        let closure = unsafe { second(self.0.task()) }.swap(null_mut(), Ordering::AcqRel);
        closure.cast()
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

/// A task that can run, with its session, which counts it as queued.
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
    /// The unfinished task `t` can run from now on, and its session counts it. `Err` where that one is over: it never runs then, and isn't counted
    /// ([`TaskManager::comes_too_late`]).
    unsafe fn now(t: *mut lean_task_object) -> Result<Ready, Ready> {
        let session = crate::session::of_task(t as usize);
        let is_counted = session.as_ref().is_none_or(|s| s.task_queued());
        // SAFETY: the caller's contract.
        let ready = unsafe { Ready::new(t, session) };
        if is_counted { Ok(ready) } else { Err(ready) }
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

/// spec 044 FR44: a `sync` task that the event loop's thread would run ([`TaskManager::run_beside_the_loop`]), and those that can run
/// after it: they're handed on when it has run.
struct Beside {
    begun: Begun,
    rest: Vec<List>,
}

/// What the manager's own lock guards: what seldom happens.
#[derive(Default)]
struct State {
    /// How many tasks have a thread of their own now.
    dedicated: usize,
    /// spec 044 FR39: the queued tasks of sessions that ended, which `leftover_threads` threads of their
    /// own run ([`TaskManager::leave_over`]).
    leftovers: VecDeque<Ready>,
    leftover_threads: u32,
    /// spec 044 FR44: what each session, by its number, still has to run in place of the event loop's
    /// thread, and what the process's own code has, by 0; a thread for each does
    /// ([`TaskManager::run_beside_the_loop`]).
    beside_the_loop: Vec<(u64, VecDeque<Beside>)>,
}

/// A thread that sleeps until another one wakes it: it waits for a task ([`TaskManager::wait_for`]), for the first of some ([`TaskManager::wait_any`]), for a lock or for a notification
/// (`crate::mutex`).
pub(crate) struct Waiter {
    thread: std::thread::Thread,
    /// The queue of its task's session, if it runs one: it's a standard worker, or that task's own.
    of: Option<Arc<Queue>>,
    /// Its task has given up its place there for that.
    has_a_place: bool,
    /// That queue was told that it goes on, by whoever wakes it first or by itself. (For one that keeps its place.)
    is_woken: AtomicBool,
    /// What it waited for is done, and it may go on.
    over: AtomicBool,
}

impl Waiter {
    /// The calling thread, and whether its task gives up its place.
    fn here(has_a_place: bool) -> Arc<Waiter> {
        // (from here on it rests in another way, and whoever wakes it has an answer for it)
        has_an_answer();
        Arc::new(Waiter {
            thread: std::thread::current(),
            of: its_queue(),
            has_a_place,
            is_woken: AtomicBool::new(false),
            over: AtomicBool::new(false),
        })
    }

    /// The calling thread, whose task keeps its place.
    pub(crate) fn that_rests() -> Arc<Waiter> {
        Waiter::here(false)
    }

    /// Whoever makes it go on says so while he still counts himself ([`Queue::busy`]).
    fn is_told(&self) {
        let Some(queue) = &self.of else { return };
        if self.has_a_place {
            queue.goes_on();
        } else if !self.is_woken.swap(true, Ordering::AcqRel) {
            queue.wakes();
        }
    }

    fn goes_on(&self) {
        self.over.store(true, Ordering::Release);
        self.thread.unpark();
    }

    /// Wakes one that rests.
    pub(crate) fn wakes(&self) {
        self.is_told();
        self.goes_on();
    }

    /// The calling thread, whose it is, sleeps until it's woken.
    pub(crate) fn rests(&self) {
        self.falls_asleep();
        while !self.over.load(Ordering::Acquire) {
            std::thread::park();
        }
    }

    /// (Somebody else can wake it by then.)
    fn falls_asleep(&self) {
        if let Some(queue) = self.of.as_ref().filter(|_| !self.has_a_place) {
            queue.rests();
        }
    }
}

pub(crate) struct TaskManager {
    /// The standard workers. Each session has its own queue for them ([`queue_of`]).
    pool: Pool,
    state: Mutex<State>,
    /// The process ends (`IO.checkCanceled`).
    shutting_down: AtomicBool,
    /// spec 010 FR77: whether a `lean` runs here, a module's or a plain one, whose tasks give up their seats.
    lean_runs: AtomicBool,
    /// spec 010 FR107: those that waited for a task that has its value, but whose end isn't through, and that have a place to get back:
    /// they go on at the next end of any task that is. And whether there are any.
    waited: Mutex<Vec<Arc<Waiter>>>,
    has_waited: AtomicBool,
    dedicated_finished_cv: Condvar,
}

/// What a thread that runs tasks has to do after the one that it runs.
#[derive(Default)]
struct Turn {
    /// It's a standard worker, and hasn't asked yet what comes after its task; and what does, once it has.
    asks: bool,
    claim: Option<Claim>,
    /// spec 010 FR107: it runs a `sync` task that the end of another one set free, which may have been one itself, and so on: what's
    /// left of the list of each of them, the last one's last ([`TaskManager::step`]). It can run once this one is over.
    rest: Vec<List>,
}

static TASK_MANAGER: AtomicPtr<TaskManager> = AtomicPtr::new(null_mut());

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
    if let Some(m) = tm() {
        m.pool.tells_all(SWEEPS);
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

/// In a closure's word: the task is on its way to the queue, or there.
const MARKED: usize = 1;

fn unmarked(c: *mut lean_object) -> *mut lean_object {
    c.map_addr(|a| a & !MARKED)
}

/// A queued task's second word (T1): where it is.
unsafe fn second(t: *mut lean_task_object) -> &'static AtomicPtr<lean_task_object> {
    // SAFETY: T1, T3: an unfinished task's imp lives.
    unsafe { AtomicPtr::from_ptr(&raw mut (*imp_of(t)).m_next_dep) }
}
pub(crate) fn is_at(t: *mut lean_task_object, w: Where) {
    // SAFETY: a queued task.
    unsafe { second(t) }.store(w.word() as *mut lean_task_object, Ordering::Release);
}
pub(crate) fn is_where(t: *mut lean_task_object) -> Where {
    // SAFETY: as above.
    Where::of(unsafe { second(t) }.load(Ordering::Acquire).addr())
}
/// An end's value can be seen.
pub(crate) fn owes() {
    at(Stop::Owes);
}
/// It died while it was queued, and its place is drawn, or its queue is gone.
pub(crate) fn was_killed(t: *mut lean_task_object) {
    // (whoever killed it took its closure first, and says a moment later that it's dead)
    let mut waits = slean_base::sync::Spinning::new();
    // SAFETY: T3: whoever drew its place has it; its imp is read with its lock held.
    unsafe {
        loop {
            let its = lock_of(t);
            if (*imp_of(t)).m_deleted != 0 {
                break;
            }
            drop(its);
            waits.pause();
        }
        TaskManager::never_runs(t);
    }
}

/// Some of what's handed in at once: what one session's queue gets.
struct Part<'a> {
    queue: &'a Arc<Queue>,
    ordinary: Vec<*mut lean_task_object>,
    urgent: Vec<(u32, *mut lean_task_object)>,
    dead: i64,
}

impl<'a> Part<'a> {
    fn of(queue: &'a Arc<Queue>) -> Part<'a> {
        let (ordinary, urgent) = (Vec::new(), Vec::new());
        Part {
            queue,
            ordinary,
            urgent,
            dead: 0,
        }
    }
}

/// What seldom is so of what's handed in.
#[derive(Clone, Copy)]
struct Few {
    /// The rest of a `bind` whose inner task ended just before it waited for that. Lean's runtime queues it without asking whether it's dead
    /// by now, so a worker may be made for it (spec 010 FR110).
    late: *mut lean_task_object,
    /// spec 010 FR91: the system has refused threads of their own for these: they take their turn before the others.
    has_no_thread: bool,
}
const NONE_OF_THESE: Few = Few {
    late: null_mut(),
    has_no_thread: false,
};

/// What's left to do of what was handed in, once no lock is held any more.
#[derive(Default)]
struct AfterThat {
    /// Dead by now: they never run.
    dead: Vec<Ready>,
    /// Those that have a thread of their own, above the highest priority.
    threads: Vec<Ready>,
    /// spec 044 FR39: those of a session that has ended.
    left: Vec<Ready>,
}

/// Where a task that can run goes.
enum Goes {
    Queued(u32),
    Never,
    OnItsOwn,
    LeftOver,
}

fn hand_parts(
    pool: &Pool,
    parts: &[Part<'_>],
    ends: Option<&Arc<Queue>>,
    is_end: bool,
    stores: &mut dyn FnMut(),
) -> Option<Claim> {
    let Some((first, rest)) = parts.split_first() else {
        stores();
        return None;
    };
    let how = match ends.is_some_and(|q| Arc::ptr_eq(q, first.queue)) {
        true => How::Ends,
        false => How::Queues,
    };
    let its = Hands {
        ordinary: &first.ordinary,
        urgent: &first.urgent,
        dead: first.dead,
        is_end,
    };
    let mut inner = None;
    let own = first.queue.hands(pool, &its, how, || {
        inner = hand_parts(pool, rest, ends, is_end, stores)
    });
    own.or(inner)
}

impl TaskManager {
    fn state(&self) -> MutexGuard<'_, State> {
        // (T6: the calling thread holds no task's lock)
        in_order(true);
        in_order(false);
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The queue for the tasks of the session `s`, or for those of none.
    fn queue_of<'a>(&'a self, s: Option<&'a Arc<Session>>) -> &'a Arc<Queue> {
        let Some(s) = s else { return &self.pool.own };
        s.queue.get_or_init(|| {
            let workers = s.workers();
            // fits: made from a `u32`
            let queue = Queue::new(s.id(), workers.unwrap_or(self.pool.seats() as u32));
            queue.is_a_leans.store(workers.is_some(), Ordering::Relaxed);
            // (the run may outlast the session, and whoever frees a queue frees tasks)
            let its = Arc::downgrade(&queue);
            s.as_a_run()
                .has_tasks(move || its.upgrade().map_or(0, |q| q.tasks()));
            queue
        })
    }

    /// The new task `t`, which waits for nothing, can run: a `sync` one runs here at once, one above the highest priority on a thread of
    /// its own, the others when a standard worker takes them.
    unsafe fn starts(&'static self, t: *mut lean_task_object) {
        // SAFETY: T3: `t` is in no list and no queue: this thread's.
        unsafe {
            let ready = match Ready::now(t) {
                Ok(ready) => ready,
                Err(its) => return Self::comes_too_late(its),
            };
            let mut turn = Turn::default();
            if ready.prio() != LEAN_SYNC_PRIO {
                let its = List::from(Some(ready));
                let after = self.hands_on(&mut turn, its, None, false, NONE_OF_THESE, &mut || ());
                self.after_that(after);
            } else if let Some(begun) = self.step(&mut turn, None, Some(ready)) {
                self.run_begun(&mut turn, begun);
            }
        }
    }

    /// spec 044 FR44: a `sync` task that the event loop's thread would run here and now, of the
    /// session `id` or, for 0, of the process's own code (a lakefile's): that thread is every session's,
    /// so another one runs what the loop has for `id`, one after the other. It's given back where the system refuses that thread.
    fn run_beside_the_loop(&'static self, id: u64, beside: Beside) -> Option<Beside> {
        let mut st = self.state();
        if let Some((_, tasks)) = st.beside_the_loop.iter_mut().find(|(of, _)| *of == id) {
            tasks.push_back(beside);
            return None;
        }
        st.beside_the_loop.push((id, VecDeque::from([beside])));
        let run = move || {
            crate::uv::event_loop::stands_for_the_loop();
            while let Some(Beside { begun, rest }) = self.next_beside_the_loop(id) {
                let mut turn = Turn {
                    rest,
                    ..Turn::default()
                };
                // (what one end sets free is one callback)
                crate::uv::event_loop::notice_ends();
                // SAFETY: T3: a task that has begun, for this thread, and the list that came along.
                unsafe { self.run_begun(&mut turn, begun) };
            }
            crate::init::lean_finalize_thread();
        };
        if crate::init::spawn_or_wait(Some(BESIDE_THE_LOOP_S_NAME), None, run, false).is_ok() {
            return None;
        }
        let its = st.beside_the_loop.iter().position(|(of, _)| *of == id)?;
        // (it was the only one: the lock was held since)
        st.beside_the_loop.swap_remove(its).1.pop_front()
    }

    /// The next one of `id`. With none left its thread ends, and says so by that.
    fn next_beside_the_loop(&self, id: u64) -> Option<Beside> {
        let its = &mut self.state().beside_the_loop;
        let i = its.iter().position(|(of, _)| *of == id)?;
        let next = its[i].1.pop_front();
        if next.is_none() {
            its.swap_remove(i);
        }
        next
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

    /// Where the task of `r` goes, which is the calling thread's. If it's queued, it says so from here on.
    unsafe fn goes(r: &Ready, few: Few) -> Goes {
        let (t, prio) = (r.task(), r.prio());
        // SAFETY: T3: as said.
        let closure = unsafe { &(*imp_of(t)).m_closure };
        if prio > LEAN_MAX_PRIO && !few.has_no_thread {
            return match closure.load(Ordering::Acquire).is_null() {
                true => Goes::Never,
                false => Goes::OnItsOwn,
            };
        }
        if r.session.as_ref().is_some_and(|s| s.has_ended()) {
            return Goes::LeftOver;
        }
        // (first where it is, then that it's there: whoever drops it may take its closure until then)
        is_at(t, Where::OnItsWay);
        let mark = |c: *mut lean_object| (!c.is_null()).then(|| c.map_addr(|a| a | MARKED));
        let (ok, no) = (Ordering::AcqRel, Ordering::Acquire);
        match closure.try_update(ok, no, mark) {
            Ok(_) => Goes::Queued(prio.min(LEAN_MAX_PRIO)),
            Err(_) => Goes::Never,
        }
    }

    /// These are queued, each in its session's queue, `stores` is done, and then they lie there for whoever takes them: one step for everybody
    /// else. `ends`: the queue of the standard worker whose task ends by this, and which gets its next one ([`Turn::claim`]).
    unsafe fn hands_on(
        &'static self,
        turn: &mut Turn,
        mut ready: List,
        ends: Option<&Arc<Queue>>,
        is_end: bool,
        few: Few,
        stores: &mut dyn FnMut(),
    ) -> AfterThat {
        let mut after = AfterThat::default();
        // (nearly always it's none, or one of the same queue)
        if ready.more.is_empty()
            && let (Some(queue), first) = match (&ready.first, ends) {
                (Some(r), _) if few.late == r.task() => (None, None),
                (Some(r), None) => (Some(self.queue_of(r.session.as_ref())), Some(r)),
                (Some(r), Some(q)) => {
                    let its = self.queue_of(r.session.as_ref());
                    (Some(q).filter(|q| Arc::ptr_eq(q, its)), Some(r))
                }
                (None, _) => (ends, None),
            }
        {
            let how = match ends {
                Some(_) => How::Ends,
                None => How::Queues,
            };
            // SAFETY: T3: the task is this thread's.
            let goes = first.map(|r| (r.task(), unsafe { Self::goes(r, few) }));
            let (mut ordinary, mut urgent) = (None, None);
            match goes {
                Some((t, Goes::Queued(0))) => ordinary = Some(t),
                Some((t, Goes::Queued(prio))) => urgent = Some((prio, t)),
                // (its thread goes on from now on: whoever sets it free is about to be counted out)
                Some((_, Goes::OnItsOwn)) => queue.goes_on(),
                _ => {}
            }
            let its = Hands {
                ordinary: ordinary.as_slice(),
                urgent: urgent.as_slice(),
                dead: 0,
                is_end,
            };
            turn.claim = queue.hands(&self.pool, &its, how, stores);
            match (goes.map(|(_, goes)| goes), ready.first.take()) {
                (Some(Goes::Never), Some(r)) => after.dead.push(r),
                (Some(Goes::OnItsOwn), Some(r)) => after.threads.push(r),
                (Some(Goes::LeftOver), Some(r)) => after.left.push(r),
                _ => {}
            }
            return after;
        }
        let all: Vec<Ready> = ready.collect();
        let mut parts: Vec<Part<'_>> = ends.into_iter().map(Part::of).collect();
        for r in &all {
            // SAFETY: T3: the task is this thread's.
            let goes = unsafe { Self::goes(r, few) };
            let is_late = few.late == r.task();
            if !matches!(goes, Goes::Queued(_)) {
                match goes {
                    Goes::OnItsOwn => {
                        // (as above)
                        self.queue_of(r.session.as_ref()).goes_on();
                        after.threads.push(r.clone());
                    }
                    Goes::LeftOver => after.left.push(r.clone()),
                    _ => after.dead.push(r.clone()),
                }
                if !(is_late && matches!(goes, Goes::Never)) {
                    continue;
                }
            }
            let queue = self.queue_of(r.session.as_ref());
            let at = parts.iter().position(|p| Arc::ptr_eq(p.queue, queue));
            let at = at.unwrap_or_else(|| {
                parts.push(Part::of(queue));
                parts.len() - 1
            });
            match goes {
                Goes::Queued(0) => parts[at].ordinary.push(r.task()),
                Goes::Queued(prio) => parts[at].urgent.push((prio, r.task())),
                _ => parts[at].dead += 1,
            }
        }
        // (two queues' locks are taken in this order)
        parts.sort_by_key(|p| p.queue.id);
        turn.claim = hand_parts(&self.pool, &parts, ends, is_end, stores);
        after
    }

    /// What's left to do of that, and whoever has begun by it gets a thread. (Without any lock.)
    unsafe fn after_that(&'static self, after: AfterThat) {
        // (first of all: what comes after it may take its time)
        self.wakes_one();
        // SAFETY: T3: the tasks are this thread's.
        unsafe {
            let (mut refused, mut queues) = (List::default(), Vec::new());
            for r in after.threads {
                if !self.spawn_dedicated_worker(&r) {
                    queues.push(self.queue_of(r.session.as_ref()).clone());
                    refused.push(r);
                }
            }
            if !refused.is_empty() {
                self.has_no_thread(refused);
                // (they're counted there now, and may have run and ended by themselves)
                queues.iter().for_each(|queue| queue.is_through());
            }
            after.left.into_iter().for_each(|r| self.leave_over(r));
            for r in after.dead {
                Self::never_runs(r.task());
                Self::task_ran(r.session);
            }
        }
    }

    /// spec 010 FR91: the system refuses these their own threads: they're queued, before the others.
    unsafe fn has_no_thread(&'static self, these: List) {
        let few = Few {
            has_no_thread: true,
            ..NONE_OF_THESE
        };
        // SAFETY: T3: the tasks are this thread's.
        unsafe {
            let its = self.hands_on(&mut Turn::default(), these, None, false, few, &mut || ());
            self.after_that(its);
        }
    }

    fn wakes_one(&'static self) {
        self.pool
            .wakes_if_owed(&|me, waits| self.starts_one(me, waits));
    }

    fn starts_one(
        &'static self,
        me: Arc<Worker>,
        waits: bool,
    ) -> std::io::Result<slean_base::thread::JoinHandle<()>> {
        let run = move || {
            // (where a check of slean's own fails here and nothing has ended the process for it yet, as in a test: what this worker had begun would
            // be left lying, and nobody would hear of it)
            let serves = std::panic::AssertUnwindSafe(|| self.serves(&me));
            std::panic::catch_unwind(serves).unwrap_or_else(|_| slean_base::panic::abort());
        };
        crate::init::spawn_or_wait(Some(WORKER_S_NAME), None, run, waits)
    }

    /// A standard worker's thread.
    fn serves(&'static self, me: &Arc<Worker>) {
        // spec 010 FR16: a worker idle for `COLLECT_AFTER` after running tasks gives back what its heap no longer uses, once per idle spell, and
        // at most once in `COLLECT_EVERY`: one of a busy process goes idle for that long many times a second. FR18: what was freed too recently
        // to go back to the system goes back after the purge delay, if it's still idle.
        const COLLECT_AFTER: Duration = Duration::from_millis(100);
        const COLLECT_EVERY: Duration = Duration::from_secs(1);
        let purge_after = Duration::from_millis(crate::alloc::purge_delay_ms() as u64 + 50);
        WORKER.with(|w| w.set(Pool::number(me)));
        let starts = |me, waits| self.starts_one(me, waits);
        let mut mine = Mine::new();
        let mut collected = Instant::now();
        let mut turn = Turn::default();
        // (what it goes on with, or what it has to ask with)
        let (mut next, mut ended) = (None, None);
        let mut now = collected;
        loop {
            let claim = match next.take() {
                Some((_, claim)) => claim,
                None => match self.pool.gets(me, &mut mine, ended.take(), &starts) {
                    Next::Runs(queue, claim) => {
                        SERVES.replace(Some(queue));
                        now = Instant::now();
                        claim
                    }
                    Next::Told(what) => {
                        if what & !SWEEPS != 0 {
                            crate::session::forget_the_ended();
                        }
                        if what & SWEEPS != 0 {
                            run_idle_hooks();
                        }
                        if what & (GIVES_BACK | SWEEPS) != 0 {
                            // (what a deep task used of the stack)
                            crate::stack_overflow::give_back_stack();
                            crate::second_stack::give_back();
                            // (a run ends every moment in a build, and this worker may be at another one's tasks in a moment. What's left for that goes back later, if it isn't: spec 010 FR129)
                            let pending = match what & SWEEPS != 0 {
                                true => crate::alloc::collect_all_free(),
                                false => crate::alloc::collect_at_a_runs_end(),
                            };
                            collected = Instant::now();
                            if what & SWEEPS != 0 || pending && mine.idle_at.is_none() {
                                mine.idle_at = pending.then(|| collected + purge_after);
                            }
                        }
                        continue;
                    }
                    Next::Idle => {
                        run_idle_hooks();
                        crate::stack_overflow::give_back_stack();
                        crate::second_stack::give_back();
                        let pending = crate::alloc::collect();
                        collected = Instant::now();
                        mine.idle_at = pending.then(|| collected + purge_after);
                        mine.is_cold();
                        continue;
                    }
                    Next::Ends => break,
                },
            };
            self.pool.begins(me, now);
            // spec 010 FR18: one that's never idle gives back what it freed, too
            crate::alloc::collect_if_due(now);
            turn.asks = true;
            // SAFETY: T3: whoever draws a task's place has it; no lock is held.
            unsafe {
                let its = |q: &Option<Arc<Queue>>| q.as_ref().expect("it serves one").takes(claim);
                let t = SERVES.with_borrow(its);
                let session = crate::session::of_task(t as usize);
                self.run_task(&mut turn, Ready::new(t, session));
                if core::mem::take(&mut turn.asks) {
                    // (it never ran: its session is stuck)
                    self.ends_a_task(&mut turn, List::default(), true, NONE_OF_THESE, &mut || ());
                    self.wakes_one();
                }
            }
            now = Instant::now();
            next = self.pool.goes_on_with(turn.claim.take(), now);
            self.wakes_one();
            if next.is_none() || !self.pool.may_go_on(me) {
                let since = now.saturating_duration_since(collected);
                mine.idle_at = Some(now + COLLECT_AFTER.max(COLLECT_EVERY.saturating_sub(since)));
                let queue = SERVES.take().expect("it served one");
                ended = Some((queue, next.take()));
            }
        }
        crate::init::lean_finalize_thread();
        self.pool.is_through(me);
    }

    /// [`TaskManager::hands_on`] for the end of what this thread runs: a standard worker that `asks` gets its next task by it.
    unsafe fn ends_a_task(
        &'static self,
        turn: &mut Turn,
        ready: List,
        asks: bool,
        few: Few,
        stores: &mut dyn FnMut(),
    ) -> AfterThat {
        // SAFETY: as there.
        unsafe {
            match asks {
                true => SERVES.with_borrow(|queue| {
                    let after = self.hands_on(turn, ready, queue.as_ref(), true, few, stores);
                    if let Some(queue) = queue {
                        queue.has_come_to_rest();
                    }
                    after
                }),
                false => self.hands_on(turn, ready, None, true, few, stores),
            }
        }
    }

    /// Runs the task of `ready` on a thread of its own, which counts as one that goes on already. Whether the system gave one.
    unsafe fn spawn_dedicated_worker(&'static self, ready: &Ready) -> bool {
        self.state().dedicated += 1;
        let is_gone = || {
            self.state().dedicated -= 1;
            self.dedicated_finished_cv.notify_all();
        };
        let its = ready.clone();
        let queue = self.queue_of(ready.session.as_ref()).clone();
        let run = move || {
            let its = its;
            WORKER.set(A_TASKS);
            APART.replace(Some(queue));
            // SAFETY: T3: the task is this thread's.
            unsafe { self.run_task(&mut Turn::default(), its) };
            if let Some(queue) = APART.take() {
                queue.is_through();
            }
            // The thread's end (`thread_main` in thread.cpp), before shutdown may go on.
            crate::init::lean_finalize_thread();
            is_gone();
        };
        let of = ready.session.as_deref();
        let started = crate::init::spawn_for_a_task_of(of, DEDICATED_S_NAME, run).is_ok();
        if !started {
            is_gone();
        }
        started
    }

    /// The task of `ready` begins: its closure is the caller's to run ([`Self::run_begun`]). None if it's dead or its session is stuck.
    /// Whoever takes the closure first decides whether it runs: this one, or its death ([`Self::deactivate_task_core`]). So this needs no
    /// lock of the task's, which somebody else may have who hasn't got a processor now.
    unsafe fn begin(ready: Ready) -> Option<Begun> {
        // SAFETY: T3: this thread's task, in no list and no queue.
        unsafe {
            let t = ready.task();
            if !Self::is_stuck(ready.session.as_ref()) {
                let closure = (*imp_of(t)).m_closure.swap(null_mut(), Ordering::AcqRel);
                if !closure.is_null() {
                    return Some(Begun::new(ready, unmarked(closure)));
                }
            }
            Self::never_runs(t);
            Self::task_ran(ready.session);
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

    /// spec 044 FR39: the task of `ready` could run now, but its session is over, and doesn't count it: it never runs, and gives up what it holds, unless
    /// [`abandon_tasks`] has come to it before.
    unsafe fn comes_too_late(ready: Ready) {
        let t = ready.task();
        let Some(s) = ready.session else { return };
        let mut held = Vec::new();
        // SAFETY: T3: this thread's task, in no list and no queue: nobody else frees it.
        unsafe {
            {
                let _its = lock_of(t);
                if crate::session::is_of(t as usize, &s) {
                    gives_up(t, &mut held);
                }
            }
            Self::never_runs(t);
        }
        if !held.is_empty() {
            s.lets_go_of(held);
        }
    }

    /// Runs a task that can run ([`Self::run_begun`]).
    unsafe fn run_task(&'static self, turn: &mut Turn, ready: Ready) {
        // SAFETY: the caller's contract.
        unsafe {
            if let Some(begun) = Self::begin(ready) {
                self.run_begun(turn, begun);
            }
        }
    }

    /// Runs a task that has begun, and after it the `sync` ones that its end sets free, theirs, and so on, each before what stands behind
    /// it in the list that it was in: in the order in which Lean's runtime runs them, one inside the other.
    unsafe fn run_begun(&'static self, turn: &mut Turn, begun: Begun) {
        let mut next = Some(begun);
        while let Some(begun) = next {
            // SAFETY: the caller's contract, and `run_one`'s for the next.
            next = unsafe { self.run_one(turn, begun) };
        }
    }

    /// Runs a task that has begun: the `sync` one that's this thread's to run next, which has begun, too.
    unsafe fn run_one(&'static self, turn: &mut Turn, begun: Begun) -> Option<Begun> {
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
                let (session, rest) = (session.clone(), turn.rest.clone());
                slean_base::scoped::if_left(move || {
                    has_an_answer();
                    // (what this thread was to hand on after it is for others)
                    let mut ready = List::default();
                    rest.into_iter().rev().flatten().for_each(|r| ready.push(r));
                    let its = Turn::default();
                    let its =
                        self.hands_on(&mut { its }, ready, None, true, NONE_OF_THESE, &mut || ());
                    self.those_that_waited_go_on();
                    self.after_that(its);
                    Self::task_ran(session)
                })
            });
            let ctx = crate::task_context::enter(t as usize);
            let bound = crate::session::task_enter(session.as_ref());
            let its_own = crate::runs::of_a_task();
            let v = lean_apply_1(c, lean_box(0));
            // (before its end is counted)
            has_an_answer();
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
                self.step(turn, Some((t, v)), None)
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
                        // (its session counts it until `task_ran` below: so it isn't over, and counts it once more)
                        let is_counted = session.as_ref().is_none_or(|s| s.task_queued());
                        debug_assert!(is_counted, "a session that a task runs in is over");
                        Ready::new(t, session.clone())
                    });
                    // (before the end is handed in: this may free it, and run anything. `t` is in nobody's queue yet)
                    lean_dec_ref(nested);
                    ready
                };
                self.step(turn, None, runs_on)
            };
            Self::task_ran(session);
            next
        }
    }

    /// spec 044 FR39: a task of `session` ran: the last one of a session that ended releases what the session holds.
    fn task_ran(session: Option<Arc<Session>>) {
        if let Some(s) = session
            && s.task_ran()
        {
            s.release();
        }
    }

    /// spec 044 FR39: `t`, a task that can run of a session that has ended, runs on a thread for such
    /// tasks: nobody waits for it, it may never end, and the standard workers are the other
    /// sessions'. (Where the system refuses that thread, it runs beside the next one that is left over.)
    fn leave_over(&'static self, ready: Ready) {
        {
            let mut st = self.state();
            st.leftovers.push_back(ready);
            if st.leftover_threads >= LEFT_OVER_AT_ONCE || self.shutting_down() {
                return;
            }
            st.leftover_threads += 1;
        }
        let run = move || self.leftover_main();
        if crate::init::spawn_or_wait(Some(LEFT_OVER_S_NAME), None, run, false).is_err() {
            self.state().leftover_threads -= 1;
        }
    }

    /// A thread of [`TaskManager::leave_over`]: runs the tasks left over while there are any.
    fn leftover_main(&'static self) {
        let next = || {
            let mut st = self.state();
            let next = st.leftovers.pop_front();
            st.leftover_threads -= u32::from(next.is_none());
            next
        };
        while let Some(ready) = next() {
            // SAFETY: T3: a task that can run, taken off the one queue it was in.
            unsafe { self.run_task(&mut Turn::default(), ready) };
        }
        crate::init::lean_finalize_thread();
    }

    /// spec 010 FR107: those that waited for a task that had its value, but whose end wasn't through.
    fn those_that_waited_go_on(&self) {
        // (a fence lies between a value's store and this)
        if self.has_waited.load(Ordering::Relaxed) {
            let all = {
                let mut waited = self.waited.lock().unwrap_or_else(PoisonError::into_inner);
                self.has_waited.store(false, Ordering::Relaxed);
                core::mem::take(&mut *waited)
            };
            all.iter().for_each(|w| w.goes_on());
        }
    }

    /// spec 010 FR107: the task `t` of `ends` has the value `v` (owned, marked multi-threaded) from now on, unless it's dead or has one:
    /// the one place where a task gets its value, whoever gives it. All that waited for it can run now, or go on. Without `ends`, that of
    /// `ready` can run, if there's one.
    ///
    /// These stand before what's left of the lists around ([`Turn::rest`]), and of all of them the calling thread runs the first `sync` one
    /// that lives, which is the answer; what's before it is queued, and what's behind it waits until it has ended. (The event loop's thread
    /// leaves all that to another, [`Self::run_beside_the_loop`].)
    ///
    /// Whoever sees the value may queue another task, and that one stands behind all that this end has queued; he finds the `sync` task
    /// running, and the one that this worker takes next. So these have begun, and the others are queued and counted, before the value is stored
    /// ([`Queue::hands`]). Who asks for a task without a value finds its lock taken from before that until the value is there, and waits.
    unsafe fn step(
        &'static self,
        turn: &mut Turn,
        ends: Option<(*mut lean_task_object, lean_obj_arg)>,
        ready: Option<Ready>,
    ) -> Option<Begun> {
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
            let (mut list, mut too_late) = (List::default(), Vec::new());
            if let (Some((t, _)), Some(its)) = (to_end, its.as_mut()) {
                let imp = (*t).m_imp.load(Ordering::Relaxed);
                (*t).m_imp.store(null_mut(), Ordering::Relaxed);
                Self::ready_of(
                    &mut list,
                    &mut too_late,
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
                    // (before `t` is counted out)
                    waiters.iter().for_each(|w| w.is_told());
                }
            }
            // What comes before the `sync` one that begins now: of `t`'s list, and of those around that are over by that.
            let (mut front, mut few) = (List::default(), NONE_OF_THESE);
            // (without `ends` it's a new one, which lives, or the rest of a `bind`)
            if let Some(it) = ready {
                match it.prio() == LEAN_SYNC_PRIO {
                    true => list.push(it),
                    false => {
                        few.late = it.task();
                        front.push(it);
                    }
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
                        front.push(it);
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
                        turn.rest.push(list);
                    }
                    break;
                }
                is_through |= is_a_task_s;
                own = false;
                match turn.rest.pop() {
                    Some(outer) => list = outer,
                    None => break,
                }
            }
            let mut beside = None;
            if crate::session::enabled() && crate::uv::event_loop::here() {
                let rest = core::mem::take(&mut turn.rest);
                if let Some(begun) = next.take() {
                    let id = begun.0.session.as_ref().map_or(0, |s| s.id());
                    beside = Some((id, Beside { begun, rest }));
                }
            }
            // Those without a place go on once the value is there: nobody can tell them from one that asks for it a moment later. The others
            // take theirs back when this end is through, and until then what `t` set free may need those.
            let is_put_off = |w: &mut Arc<Waiter>| w.has_a_place && !is_through;
            let mut waited: Vec<_> = waiters.extract_if(.., is_put_off).collect();
            let mut stores = || {
                if let Some((t, v)) = to_end {
                    (*t).m_value.store(v, Ordering::Release);
                }
                if !waited.is_empty() {
                    let mut all = self.waited.lock().unwrap_or_else(PoisonError::into_inner);
                    all.append(&mut waited);
                    self.has_waited.store(true, Ordering::Relaxed);
                }
                begun.into_iter().for_each(|t| Self::has_begun(t));
            };
            if begun.is_some() {
                at(Stop::Begins);
            }
            let asks = next.is_none() && core::mem::take(&mut turn.asks);
            let after = match to_end.is_some() || asks {
                true => self.ends_a_task(turn, front, asks, few, &mut stores),
                false => self.hands_on(turn, front, None, false, few, &mut stores),
            };
            fence(Ordering::SeqCst);
            drop(its);
            waiters.iter().for_each(|w| w.goes_on());
            if is_through {
                self.those_that_waited_go_on();
            }
            self.after_that(after);
            if let Some((id, beside)) = beside
                && let Some(Beside { begun, rest }) = self.run_beside_the_loop(id, beside)
            {
                // spec 010 FR91: where the system refuses that thread, it takes its turn before the others, and so do those after it.
                let closure = begun.takes_closure();
                let Begun(ready) = begun;
                let its = &(*imp_of(ready.task())).m_closure;
                its.store(closure, Ordering::Release);
                let mut these = List::from(Some(ready));
                rest.into_iter().rev().flatten().for_each(|r| these.push(r));
                self.has_no_thread(these);
            }
            for it in never {
                Self::never_runs(it.task());
                Self::task_ran(it.session);
            }
            for it in too_late {
                Self::comes_too_late(it);
            }
            next
        }
    }

    /// The tasks of the list that begins with `it` can run now, by their links, behind those of `all`: their sessions count them from here
    /// on. Those of a session that's over are `too_late`: [`Self::comes_too_late`] once no lock is held. (One that [`abandon_tasks`] has given up is no session's any more, and has no
    /// closure: it never runs either, [`Self::goes`].)
    ///
    /// # Safety
    /// T3: the calling thread has the lock of the task whose list it is, and is the only one to have that list.
    unsafe fn ready_of(
        all: &mut List,
        too_late: &mut Vec<Ready>,
        mut it: *mut lean_task_object,
        canceled: bool,
    ) {
        while !it.is_null() {
            // SAFETY: the caller's contract: a task of the list lives, and its link is the list's.
            unsafe {
                let imp = imp_of(it);
                if canceled {
                    (*imp).m_canceled.store(1, Ordering::Relaxed);
                }
                let next = core::mem::replace(&mut (*imp).m_next_dep, null_mut());
                match Ready::now(it) {
                    Ok(ready) => all.push(ready),
                    Err(its) => too_late.push(its),
                }
                it = next;
            }
        }
    }

    /// spec 044 FR10: whether a task of `session` never runs, nor what waits for it: its process would be gone. (That stays so.)
    fn is_stuck(session: Option<&Arc<Session>>) -> bool {
        session.is_some_and(|s| s.stop().stuck())
    }

    /// The task `t`, which begins ([`BEGINS`]), runs for everybody.
    unsafe fn has_begun(t: *mut lean_task_object) {
        // SAFETY: T3: the calling thread's task, whose imp lives as long as it's unfinished.
        unsafe { (*imp_of(t)).m_closure.store(null_mut(), Ordering::Release) };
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
            let mut turn = Turn::default();
            if let Some(begun) = self.step(&mut turn, Some((t, v)), None) {
                self.run_begun(&mut turn, begun);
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

    /// Waits until `t` has its value, or one of `told` says to go on without it, whose thread is unparked then: whether it has one.
    unsafe fn wait_for(&'static self, t: *mut lean_task_object, told: &[&AtomicBool]) -> bool {
        // SAFETY: T1, T3, T5: the value is read atomically; the waiters are touched with the task's lock held; the current task's imp is live
        // while it runs.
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
            // spec 010 FR107: `t` has no value, and this thread's task gives up its place, with the lock of `t`, which its end needs, too: so whoever
            // ends `t` finds both done. It parks without a lock: an unpark before that only makes it return at once.
            let w = WORKER.with(Cell::get);
            // (one that runs a `sync` task keeps its place, as in Lean's runtime)
            let queue = match prio != Some(LEAN_SYNC_PRIO) {
                true => SERVES.with_borrow(Clone::clone),
                false => None,
            };
            // (one that waits in `blocking` has given it up already)
            let place = queue.as_ref().filter(|_| !LENT.with(Cell::get));
            let me = Waiter::here(place.is_some());
            let mut its = lock_of(t);
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return true;
            }
            its.0.entry(t as usize).or_default().push(me.clone());
            at(Stop::Waits);
            if let Some(queue) = place {
                queue.begins_to_wait(&self.pool);
            }
            drop(its);
            me.falls_asleep();
            let starts = |me, waits| self.starts_one(me, waits);
            let before = queue.as_ref().and_then(|_| self.pool.waits(w, &starts));
            let mut has_it = true;
            while !me.over.load(Ordering::Acquire) {
                let is_told = told.iter().any(|told| told.load(Ordering::Acquire));
                if is_told && Self::waits_no_longer(t, &me) {
                    has_it = false;
                    break;
                }
                std::thread::park();
            }
            match place {
                Some(queue) => {
                    queue.wait_is_over();
                    // (whoever ended `t` has told it)
                    if has_it {
                        queue.has_gone_on();
                    }
                }
                None => me.is_told(),
            }
            if let Some(before) = before {
                self.pool.goes_on(w, before, &starts);
            }
            has_it
        }
    }

    /// The thread of `me` doesn't wait for the live task `t` any more. `false` where `t` has just ended, and whoever ended it is about to say so.
    fn waits_no_longer(t: *mut lean_task_object, me: &Arc<Waiter>) -> bool {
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
        waits
    }

    /// `f` on each task of a list, from the first on, for as long as it says so.
    unsafe fn each_of(mut it: lean_obj_arg, mut f: impl FnMut(*mut lean_task_object) -> bool) {
        // SAFETY: O1: as in `wait_any_check`.
        unsafe {
            while !lean_is_scalar(it) && f(lean_to_task(lean_ctor_get(it, 0))) {
                it = lean_ctor_get(it, 1);
            }
        }
    }

    unsafe fn wait_any(&'static self, task_list: lean_obj_arg) -> *mut lean_object {
        // SAFETY: `wait_any_check` reads the borrowed list (the caller's), whose tasks live.
        unsafe {
            let t = Self::wait_any_check(task_list);
            if !t.is_null() {
                return t;
            }
            at(Stop::Notes);
            // Each of them wakes it, and one that has ended since is as good. (Whoever finds no value in a task with its lock held finds no end of it under way either: what that sets free may have
            // begun by then.)
            let me = Waiter::that_rests();
            let mut has_one = false;
            Self::each_of(task_list, |t| {
                let mut its = lock_of(t);
                has_one = !(*t).m_value.load(Ordering::Acquire).is_null();
                if !has_one {
                    its.0.entry(t as usize).or_default().push(me.clone());
                }
                !has_one
            });
            match has_one {
                // (those before it may have woken it by now)
                true => me.wakes(),
                false => at(Stop::Sleeps),
            }
            me.rests();
            let t = Self::wait_any_check(task_list);
            Self::each_of(task_list, |t| {
                if (*t).m_value.load(Ordering::Acquire).is_null() {
                    Self::waits_no_longer(t, &me);
                }
                true
            });
            debug_assert!(!t.is_null());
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
                let mut waits = slean_base::sync::Spinning::new();
                loop {
                    let its = lock_of(t);
                    v = (*t).m_value.load(Ordering::Acquire);
                    if !v.is_null() {
                        break;
                    }
                    let closure = &raw const (*imp_of(t)).m_closure;
                    at(Stop::Dies);
                    // Who begins it doesn't take its lock, so whether it does is asked in the step that takes the closure. This thread can tell
                    // that the task before it has no value yet, and in Lean's runtime one that dies then never runs: so it goes on once that
                    // one has its value.
                    let takes = |c: *mut lean_object| {
                        (c != BEGINS && c.addr() & MARKED == 0).then_some(null_mut())
                    };
                    let (ok, no) = (Ordering::AcqRel, Ordering::Acquire);
                    let c = match (*closure).try_update(ok, no, takes) {
                        Ok(c) => return Self::deactivate_task_core(its, t, c),
                        Err(c) => c,
                    };
                    if c != BEGINS {
                        // (It's queued, and whether anybody has claimed it is asked there. With its own lock held it doesn't end meanwhile.)
                        let session = crate::session::of_task(t as usize);
                        let queue = self.queue_of(session.as_ref());
                        let prio = (*imp_of(t)).m_prio.min(LEAN_MAX_PRIO);
                        let mut taken = null_mut();
                        let takes = || taken = (*closure).swap(null_mut(), Ordering::AcqRel);
                        let never_runs = queue.kills(t, prio as usize, takes);
                        let c = Self::deactivate_task_core(its, t, unmarked(taken));
                        if never_runs {
                            if prio > 0 {
                                // (it's in no list any more, and has no place that anybody draws)
                                Self::never_runs(t);
                            }
                            queue.has_come_to_rest();
                            Self::task_ran(session);
                        }
                        return c;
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

    /// Whether the process ends. Whoever finds that, and then asks for a task, finds what the end has let begin ([`Pool::ends`]).
    fn shutting_down(&self) -> bool {
        self.shutting_down.load(Ordering::Acquire)
    }

    unsafe fn get_task_state(&'static self, t: *mut lean_task_object) -> u8 {
        // SAFETY: a live task (the caller's); as `cancel`; the imp is there while the lock is held and the task has no value (T3).
        unsafe {
            let mut waits = slean_base::sync::Spinning::new();
            loop {
                let its = lock_of(t);
                let imp = imp_of(t);
                if imp.is_null() {
                    return LEAN_TASK_STATE_FINISHED;
                }
                let c = (*imp).m_closure.load(Ordering::Acquire);
                let has_begun = match c {
                    _ if c.is_null() => Some(true),
                    // (the end of the one before it is under way)
                    BEGINS => None,
                    _ if c.addr() & MARKED == 0 => Some(false),
                    _ => {
                        let session = crate::session::of_task(t as usize);
                        self.queue_of(session.as_ref()).has_begun(t)
                    }
                };
                match has_begun {
                    Some(true) => return LEAN_TASK_STATE_RUNNING,
                    Some(false) => return LEAN_TASK_STATE_WAITING,
                    None => {}
                }
                drop(its);
                waits.pause();
            }
        }
    }

    /// Ends the workers once the queues are empty, and waits for them and the dedicated threads.
    /// spec 044 FR39: `false`, without waiting, while tasks of a session that ended still run: nobody
    /// waits for those, and the process's end ends them, as it ends a `lean` process's.
    fn shutdown(&'static self) -> bool {
        at(Stop::Shuts);
        let says = || self.shutting_down.store(true, Ordering::Release);
        self.pool
            .ends(&|me, waits| self.starts_one(me, waits), says);
        if crate::session::left_over() {
            return false;
        }
        self.pool.waits_for_all();
        let mut st = self.state();
        while st.dedicated != 0 {
            let waits = self.dedicated_finished_cv.wait(st);
            st = waits.unwrap_or_else(PoisonError::into_inner);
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
        pool: Pool::new(num_workers),
        state: Mutex::default(),
        shutting_down: AtomicBool::new(false),
        lean_runs: AtomicBool::new(false),
        waited: Mutex::default(),
        has_waited: AtomicBool::new(false),
        dedicated_finished_cv: Condvar::new(),
    });
    // (whichever manager there is when somebody asks)
    slean_base::desks::nobodys().has_tasks(|| tm().map_or(0, |m| m.pool.own.tasks()));
    TASK_MANAGER.store(Box::into_raw(m), Ordering::Release);
}

/// spec 010 FR33: the task manager of a `lean`'s shell. One that the process runs already (Lake's, for a module) keeps
/// its number of workers: every module's shell set it to the machine's processors when nothing ran at
/// that moment, so that `LEAN_NUM_THREADS=16 lake build` ran up to 176 tasks at once. Otherwise one with
/// `num_workers` is made.
///
/// spec 010 FR77: the tasks of the bound session, or those of none, are a `lean`'s from now on ([`Queue::is_a_leans`]).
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
        None => m.pool.own.may_have(workers),
    }
    m.lean_runs.store(true, Ordering::Relaxed);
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
    (w < A_TASKS).then_some(w)
}

/// spec 044 FR58: the run is over.
pub(crate) const FORGETS: u8 = 1;
/// And what it left is freed.
pub(crate) const GIVES_BACK: u8 = 2;

/// spec 044 FR58: a run has ended, or what it left is freed, and `its` are the workers that ran something of it. Each one that sleeps wakes and lets
/// go of what it remembers and of its free memory ([`Next::Told`]); one that's awake does so before it sleeps. Work goes to who slept last, so a
/// worker of a build's busiest moment may never run anything again: it kept the environment of its last run for as long as the build took, and
/// what others freed into its heap (a build of 124,600 modules had 126 GiB in the end, with one module at work).
pub(crate) fn tell_workers(its: &BTreeSet<usize>, what: u8) {
    if let Some(m) = tm().filter(|_| !its.is_empty()) {
        m.pool.tells(its.iter().copied(), what);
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
    let Some(active) = s.set_ended() else {
        return;
    };
    let queue = m.queue_of(Some(s));
    let starts = |me, waits| m.starts_one(me, waits);
    for claim in queue.leaves(&m.pool, &starts) {
        let t = queue.takes(claim);
        if s.stop().stuck() {
            s.task_ran(); // it never runs
        } else {
            // SAFETY: T3: whoever draws a task's place has it.
            m.leave_over(unsafe { Ready::new(t, Some(s.clone())) });
        }
    }
    if active > 0 {
        // one that still runs may stop, holding what others wait for
        crate::stop::watch();
    } else if s.all_over() {
        s.release();
    }
}

/// spec 044 FR39: the unfinished tasks of the session `s`, which is over: each waits for a promise, or for another of them, or somebody has just found that it could run
/// ([`TaskManager::comes_too_late`]). None will ever run, whatever becomes of the promise (a `lean` process's would be gone): each gives up its closure, with what that holds, and is
/// freed with its last reference. The references that they held, the caller's to release now.
pub(crate) fn abandon_tasks(s: &Arc<Session>) -> Vec<usize> {
    at(Stop::GivesUp);
    let mut held = Vec::new();
    // (nobody makes a new one in it. Each of these may have died since, and be freed)
    for t in crate::session::tasks_of(s) {
        let _its = lock_of(t as *mut lean_task_object);
        if crate::session::is_of(t, s) {
            // SAFETY: T3: with the lock held, one that's in the table lives.
            unsafe { gives_up(t as *mut lean_task_object, &mut held) };
        }
    }
    held
}

/// The unfinished task `t`, whose lock the calling thread has, is in the table of a session that's over: it gives up its closure and its reference to itself, which are `held` then, and leaves
/// the table.
unsafe fn gives_up(t: *mut lean_task_object, held: &mut Vec<usize>) {
    // SAFETY: T3: its imp is this thread's.
    unsafe {
        let imp = imp_of(t);
        // (a dead one has given them up: whoever has the list that it's in frees it)
        if (*imp).m_deleted == 0 {
            (*imp).m_deleted = ABANDONED;
            let c = unmarked((*imp).m_closure.swap(null_mut(), Ordering::AcqRel));
            // (the closure's one reference, or the task's own to itself, which its run would release)
            if !c.is_null() {
                held.push(c as usize);
            }
            if (*imp).m_keep_alive != 0 {
                held.push(t as usize);
            }
        }
    }
    // (last: whoever finds that it's no session's finds no closure either)
    crate::session::task_finished(t as usize);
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
        if crate::session::tracking() {
            crate::session::note_unshared("a task");
        }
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

/// Whether this thread is a standard worker that runs a task of that queue now.
pub(crate) fn serves(queue: &Arc<Queue>) -> bool {
    SERVES.with_borrow(|its| its.as_ref().is_some_and(|q| Arc::ptr_eq(q, queue)))
}

/// Whether this thread is one that runs the queued tasks, or that one task has for itself: what it does counts in a queue ([`Queue::busy`]). (For a signal handler too.)
pub(crate) fn runs_one() -> bool {
    WORKER.with(Cell::get) != NOBODYS
}

/// Whether this thread is one that runs the queued tasks.
pub(crate) fn on_a_worker() -> bool {
    WORKER.with(Cell::get) < A_TASKS
}

/// How many tasks of `session` (none: of no session) are queued, or run and neither wait for another one nor sleep until one wakes them
/// ([`Queue::at_work`]).
pub(crate) fn at_work(session: Option<&Arc<Session>>) -> usize {
    tm().map_or(0, |m| m.queue_of(session).at_work())
}

/// The queue of the session whose task this thread runs.
fn its_queue() -> Option<Arc<Queue>> {
    let serves = SERVES.with_borrow(Clone::clone);
    serves.or_else(|| APART.with_borrow(Clone::clone))
}

/// spec 010 FR128: the task that runs on this thread has asked once more for something that nobody has changed meanwhile, or is about to sleep and look again. If another one is to change it that waits itself, it'll do so
/// for ever, and nobody can see it by this thread, which sleeps or computes like any other. So for [`ends_if_nobody_goes_on`] it counts as one at rest from now on, whatever it does, until it [`has_an_answer`], has to wait
/// for another task, a lock or a notification (one that has its value already, or is free, it doesn't wait for), or ends. (Said often, it costs a look at a thread-local. A thread that runs no task has nothing to say.)
pub fn asks_in_vain() {
    if IN_VAIN.get() || !runs_one() {
        return;
    }
    if let Some(queue) = its_queue() {
        IN_VAIN.set(true);
        queue.asks_in_vain();
    }
}

/// It goes on: something is otherwise than when it asked before.
pub fn has_an_answer() {
    if IN_VAIN.replace(false)
        && let Some(queue) = its_queue()
    {
        queue.has_an_answer();
    }
}

/// spec 010 FR128: whether any task of the calling thread's session goes on, or is to run: the one that asks among them, unless it [`asks_in_vain`].
pub fn does_anybody_go_on() -> bool {
    queue_of(crate::session::current().as_ref()).is_some_and(|queue| queue.busy() > 0)
}

/// spec 010 FR128: waits until the task `t` has its value, for as long as anything of the calling thread's session is queued or runs that may give it one, and until the session is over: whether it has one.
/// A program can have a task end by something that it does later, and whoever waits for that before it lets it go on would wait for ever. (A thread of a program's own isn't counted: what
/// that would do comes too late.)
///
/// # Safety
/// `t` is a live task object.
pub unsafe fn ends_if_nobody_goes_on(t: b_lean_obj_arg) -> bool {
    // SAFETY: a live task (the caller's contract), borrowed for the call.
    let task = unsafe { <Borrowed<'_> as crate::frame::FromC>::from_c(t) };
    let Some(queue) = queue_of(crate::session::current().as_ref()) else {
        return task.has_its_value();
    };
    let nobody_else = AtomicBool::new(false);
    task.has_a_value_while_somebody_goes_on(&nobody_else, &queue, None)
        .0
}

/// The queue for the tasks of `session` (none: of no session). None without a task manager.
pub(crate) fn queue_of(session: Option<&Arc<Session>>) -> Option<Arc<Queue>> {
    tm().map(|m| m.queue_of(session).clone())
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
        if crate::session::tracking() {
            crate::session::note_unshared("a promise");
        }
        p
    }
}

/// The mark in a promise's header (`m_other`, which nothing else uses) of one that slean's own code made for a cancellation token. The work that the token is for asks at its steps whether it's still wanted, and waits for
/// nothing by that (spec 043 FR39).
const OF_A_TOKEN_OF_SLEANS: u8 = 0x01;

/// # Safety
/// `p` is a live promise.
unsafe fn marks_of_promise<'a>(p: b_lean_obj_arg) -> &'a AtomicU8 {
    // SAFETY: a live promise (the caller's contract), whose header's byte is changed and read through this alone.
    unsafe { AtomicU8::from_ptr(&raw mut (*p).m_other) }
}

/// The promise `p` is that of a cancellation token of slean's own.
///
/// # Safety
/// `p` is a live promise.
pub unsafe fn is_for_a_token_of_sleans(p: b_lean_obj_arg) {
    // SAFETY: the caller's contract.
    unsafe { marks_of_promise(p) }.fetch_or(OF_A_TOKEN_OF_SLEANS, Ordering::Relaxed);
}

/// Whether [`is_for_a_token_of_sleans`] was said of the promise `p`.
///
/// # Safety
/// `p` is a live promise.
pub unsafe fn is_of_a_token_of_sleans(p: b_lean_obj_arg) -> bool {
    // SAFETY: the caller's contract.
    unsafe { marks_of_promise(p) }.load(Ordering::Relaxed) & OF_A_TOKEN_OF_SLEANS != 0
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
    crate::observe::looks_or_sleeps();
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
    tm().map(|m| m.pool.seats_left())
}

/// Lean's `dbgSleep` and `IO.sleep` ([`waiting`]).
pub fn sleep(ms: u32) {
    crate::observe::looks_or_sleeps();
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
    let (Some(m), Some(queue)) = (tm(), SERVES.with_borrow(Clone::clone)) else {
        return f(false);
    };
    let me = WORKER.with(Cell::get);
    let starts = |me, waits| m.starts_one(me, waits);
    let (gives, has_one) = match lends {
        Lends::Modules if !queue.is_a_leans.load(Ordering::Relaxed) => (false, true),
        Lends::Modules => m.pool.lends(me, Seat::Waits, true, &starts),
        _ => (m.pool).lends(me, Seat::Lends, lends == Lends::Always, &starts),
    };
    if !gives {
        return f(has_one);
    }
    /// Takes a seat again when `f` returns or unwinds.
    struct Back {
        m: &'static TaskManager,
        queue: Arc<Queue>,
        me: usize,
        is_lent: bool,
    }
    impl Drop for Back {
        fn drop(&mut self) {
            if self.is_lent {
                LENT.with(|l| l.set(false));
                self.queue.wait_is_over();
                self.queue.has_gone_on();
            }
            let starts = |me, waits| self.m.starts_one(me, waits);
            self.m.pool.goes_on(self.me, Seat::Taken, &starts);
        }
    }
    let is_lent = lends != Lends::Modules;
    if is_lent {
        // (slean's own code waits for something here)
        has_an_answer();
        LENT.with(|l| l.set(true));
        // (what it waits for comes by itself)
        queue.goes_on();
        queue.begins_to_wait(&m.pool);
        m.wakes_one();
    }
    let _back = Back {
        m,
        queue,
        me,
        is_lent,
    };
    f(false)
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

    /// [`Borrowed::has_a_value_unless`], for no longer than any task of `queue` goes on, `after` so many have come to rest ([`Queue::asks`]); and how many had as it was told that none does, if it was.
    pub(crate) fn has_a_value_while_somebody_goes_on(
        self,
        told: &AtomicBool,
        queue: &Queue,
        after: Option<u64>,
    ) -> (bool, Option<u64>) {
        match self.has_its_value() {
            true => (true, None),
            false => queue.asks(after, |me| self.has_a_value_unless(&[&me.is_told, told])),
        }
    }

    /// Waits until the task has its value, or one of `told` says to go on without it ([`TaskManager::wait_for`]): whether it has one.
    pub(crate) fn has_a_value_unless(self, told: &[&AtomicBool]) -> bool {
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
                self.has_a_value_unless(&[]);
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
    let _its = crate::observe::about_tasks();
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
    let _its = crate::observe::about_tasks();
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
    let _its = crate::observe::about_tasks();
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
    crate::observe::reads(crate::observe::Reads::Ended);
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
pub(crate) mod tests {
    use super::*;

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
        alone_in("task", name, body);
    }

    /// The same for one of another module.
    pub(crate) fn alone_in(module: &str, name: &str, body: impl FnOnce()) {
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if alone.is_set() {
            return body();
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                &format!("{module}::tests::{name}"),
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

    /// The process forks while another thread has what `takes` gives, and the new process does `then` and ends.
    #[cfg(unix)]
    pub(crate) fn forks_beside<Has>(takes: impl FnOnce() -> Has + Send, then: impl FnOnce()) {
        let has_it = AtomicBool::new(false);
        slean_base::sync::scope(|s| {
            s.spawn(|| {
                let _has = takes();
                has_it.store(true, Ordering::SeqCst);
                std::thread::sleep(std::time::Duration::from_millis(5));
            });
            while !has_it.load(Ordering::SeqCst) {
                core::hint::spin_loop();
            }
            // SAFETY: the new process has this thread alone, and ends here. It has ten seconds for what takes it no time.
            let child = unsafe { libc::fork() };
            if child == 0 {
                // SAFETY: as said.
                unsafe { libc::alarm(10) };
                then();
                // SAFETY: as said.
                unsafe { libc::_exit(0) };
            }
            let mut how = 1;
            // SAFETY: this test's child.
            let ended = unsafe { libc::waitpid(child, &mut how, 0) };
            assert_eq!((ended, how), (child, 0), "it stands still");
        });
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

    /// spec 010 FR107: a thread that waits for the first of some tasks has looked at all of them, and is about to sleep with the task manager's lock, when
    /// another thread queues a task. That one runs meanwhile: nothing that's queued waits for whoever holds that lock.
    #[test]
    fn what_is_queued_beside_one_who_falls_asleep_runs() {
        alone("what_is_queued_beside_one_who_falls_asleep_runs", || {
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
                        let queued = queued.join().unwrap() as *mut lean_object;
                        lean_task_get(queued);
                        queued
                    },
                );
                lean_dec(second);
                let promise = promise as *mut lean_object;
                lean_dec(lean_io_promise_resolve(lean_box(1), promise));
                lean_dec(promise);
                waits.unwrap().join().unwrap();
                lean_dec(list as *mut lean_object);
            }
        });
    }

    /// spec 010 FR128: a task that asked in vain and then has to wait rests in that way alone, and counts once more when it's woken.
    #[test]
    fn who_asked_in_vain_and_waits_counts_once_he_is_woken() {
        alone(
            "who_asked_in_vain_and_waits_counts_once_he_is_woken",
            || {
                lean_init_task_manager_using(1);
                static PROMISE: AtomicPtr<lean_object> = AtomicPtr::new(null_mut());
                static IS_RIGHT: AtomicBool = AtomicBool::new(false);
                extern "C" fn waits(_: *mut lean_object) -> *mut lean_object {
                    let queue = its_queue().expect("a worker's");
                    asks_in_vain();
                    asks_in_vain();
                    let in_vain = (queue.busy(), queue.at_work()) == (0, 1);
                    // SAFETY: a live promise, whose task gets a reference of its own.
                    unsafe {
                        let t = lean_io_promise_result_opt(PROMISE.load(Ordering::Acquire));
                        lean_dec(lean_task_get_own(t));
                    }
                    let counts = (queue.busy(), queue.at_work()) == (1, 1);
                    IS_RIGHT.store(in_vain && counts && !IN_VAIN.get(), Ordering::Release);
                    lean_box(0)
                }
                // SAFETY: a fresh promise, resolved once, and a task that waits for that.
                unsafe {
                    let promise = lean_io_promise_new();
                    lean_mark_mt(promise);
                    PROMISE.store(promise, Ordering::Release);
                    let queue = tm().unwrap().queue_of(None);
                    let mut its = None;
                    while_one_is_at(
                        Stop::Waits,
                        || {
                            let c = lean_alloc_closure(waits as *mut c_void, 1, 0);
                            its = Some(lean_task_spawn_core(c, 0, false));
                        },
                        || (),
                    );
                    while queue.at_work() > 0 {
                        std::thread::yield_now();
                    }
                    assert_eq!(queue.busy(), 0);
                    lean_dec(lean_io_promise_resolve(lean_box(1), promise));
                    lean_dec(lean_task_get_own(its.unwrap()));
                    lean_dec(promise);
                }
                assert!(IS_RIGHT.load(Ordering::Acquire));
            },
        );
    }

    /// spec 010 FR107: the only one of the tasks that a thread waits for ends as it has looked at that one, and before it's noted there. It goes on all the same.
    #[test]
    fn who_waits_for_the_first_of_some_sees_one_that_has_just_ended() {
        alone(
            "who_waits_for_the_first_of_some_sees_one_that_has_just_ended",
            || {
                lean_init_task_manager_using(1);
                // SAFETY: a fresh promise and its task, resolved once; a list of that, which this thread keeps until the other one is through.
                unsafe {
                    let promise = lean_io_promise_new();
                    lean_mark_mt(promise);
                    let list = lean_alloc_ctor(1, 2, 0);
                    lean_ctor_set(list, 0, lean_io_promise_result_opt(promise));
                    lean_ctor_set(list, 1, lean_box(0));
                    lean_mark_mt(list);
                    let its = list as usize;
                    let mut waits = None;
                    while_one_is_at(
                        Stop::Notes,
                        || {
                            waits = Some(slean_base::thread::spawn(move || {
                                tm().unwrap().wait_any(its as *mut lean_object) as usize
                            }));
                        },
                        || lean_dec(lean_io_promise_resolve(lean_box(1), promise)),
                    );
                    let first = waits.unwrap().join().unwrap();
                    assert_eq!(first, lean_ctor_get(list, 0) as usize);
                    lean_dec(promise);
                    lean_dec(list);
                }
            },
        );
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
        static RUN: AtomicU8 = AtomicU8::new(0);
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

    /// spec 010 FR110: a task is queued as the process's end begins: the thread that ends it is about to say so. Whoever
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

    /// A new promise, shared, and its task.
    fn a_promise() -> (*mut lean_object, *mut lean_object) {
        // SAFETY: a fresh promise, lent for its task.
        unsafe {
            let p = lean_io_promise_new();
            lean_mark_mt(p);
            (p, lean_io_promise_result_opt(p))
        }
    }

    /// spec 044 FR39: a session is over, and about to give up its tasks that wait, when the promise of one of them is resolved. That one could run now, and never does: whoever found it has it give up its closure right
    /// there, and leaves the task to its last owner. (Before that the promise's end waited until all of them were given up.)
    #[test]
    fn what_could_run_as_its_session_is_over_never_does() {
        alone("what_could_run_as_its_session_is_over_never_does", || {
            static RAN: AtomicBool = AtomicBool::new(false);
            fn runs() -> usize {
                RAN.store(true, Ordering::Release);
                1
            }
            lean_init_task_manager_using(1);
            for (sync, keeps_itself) in [(false, false), (true, false), (false, true), (true, true)]
            {
                let (promise, result) = a_promise();
                let s = Session::new();
                // SAFETY: a fresh closure and the promise's task, moved into the new one.
                let waits = || unsafe {
                    lean_task_map_core(closure(runs), result, 0, sync, keeps_itself) as usize
                };
                let t = s.run(waits).unwrap() as *mut lean_object;
                let ends = move || s.end();
                let mut ended = None;
                while_one_is_at(
                    Stop::GivesUp,
                    || ended = Some(slean_base::thread::spawn(ends)),
                    // SAFETY: the promise is resolved and released once; `t` is this thread's, and has no value.
                    || unsafe {
                        lean_dec(lean_io_promise_resolve(lean_box(0), promise));
                        lean_dec(promise);
                        let imp = imp_of(lean_to_task(t));
                        assert!((*imp).m_closure.load(Ordering::Acquire).is_null());
                        assert_eq!((*imp).m_deleted, UNLINKED);
                    },
                );
                ended.unwrap().join().unwrap();
                assert_eq!(crate::session::census().2, 0, "no task carries it");
                // SAFETY: an owned task.
                unsafe { lean_dec(t) };
            }
            assert!(
                !RAN.load(Ordering::Acquire),
                "a task of a session that's over ran"
            );
        });
    }

    /// spec 010 FR86: whoever ends a session waits for nobody who has another session's task: he takes the lock of each of its own by itself. (Red first: he took all 256, for which he waited until each of them was free
    /// at once, and everybody else for him.)
    #[test]
    fn who_ends_a_session_waits_for_no_other_s_task() {
        alone("who_ends_a_session_waits_for_no_other_s_task", || {
            static HAS_ENDED: AtomicBool = AtomicBool::new(false);
            lean_init_task_manager_using(1);
            let (promise, result) = a_promise();
            let s = Session::new();
            // SAFETY: a fresh closure and the promise's task, moved into the new one.
            let waits =
                || unsafe { lean_task_map_core(closure(|| 1), result, 0, false, false) as usize };
            let t = s.run(waits).unwrap() as *mut lean_task_object;
            // (one with another lock)
            let mut others = Vec::new();
            let other = loop {
                let (p, of_p) = a_promise();
                others.extend([p, of_p]);
                // SAFETY: a promise's task.
                let of_p = unsafe { lean_to_task(of_p) };
                if lock_index(of_p) != lock_index(t) {
                    break of_p;
                }
            };
            let its = lock_of(other);
            let ends = slean_base::thread::spawn(move || {
                s.end();
                HAS_ENDED.store(true, Ordering::Release);
            });
            until("the session has ended", || {
                HAS_ENDED.load(Ordering::Acquire)
            });
            drop(its);
            ends.join().unwrap();
            others.extend([promise, t as *mut lean_object]);
            for o in others {
                // SAFETY: owned references.
                unsafe { lean_dec(o) };
            }
        });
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
}

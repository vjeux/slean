//! Tasks and promises: Lean's task manager (a priority queue of tasks run by a pool of worker
//! threads, plus dedicated threads for priorities above `LEAN_MAX_PRIO`), ported from the
//! `task_manager` of `src/runtime/object.cpp` (Lean 4, Apache 2.0). Without a task manager
//! (`lean_init_task_manager_using(0)`), tasks run immediately, as in Lean.

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::lean::*;
use core::cell::{Cell, UnsafeCell};
use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, Ordering};
use slean_base::sync::{Condvar, Mutex, MutexGuard};
use std::collections::VecDeque;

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

/// spec 044 FR39: how many threads at most run the queued tasks of sessions that ended.
const LEFTOVER_THREADS: u32 = 64;

thread_local! {
    static CURRENT_TASK: Cell<*mut lean_task_object> = const { Cell::new(null_mut()) };
    /// spec 010 FR54: the continuation a `Task.bind` closure running on this thread returned null
    /// for (`task_bind_fn1`: its nested task is unfinished), which `run_task` takes under the
    /// manager's lock (owned).
    static BIND_CONT: Cell<*mut lean_object> = const { Cell::new(null_mut()) };
}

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
// T3. An unfinished task's `m_imp` (closure, dependency links, priority, flags) belongs to the
//     manager: it is written only under the lock, except the atomic `m_canceled`. The
//     resolution clears `m_imp`, then stores `m_value` (Release) under the lock and writes
//     nothing to the task after that. Readers load `m_value` with Acquire. A task holding its
//     value is its last owner's to free.
// T4. Task, imp and promise cells are small objects of their `lean.h` layouts, each freed once
//     (`free_task`, `free_task_imp`, `deactivate_promise`).
// T5. A running task's imp stays live while its closure runs; `CURRENT_TASK` names that task on
//     the thread running it.

struct TaskPtr(*mut lean_task_object);
// SAFETY: hands a queued task to the dedicated thread that runs it; T3 governs its fields.
unsafe impl Send for TaskPtr {}

struct State {
    std_workers: Vec<std::thread::JoinHandle<()>>,
    idle_std_workers: u32,
    max_std_workers: u32,
    num_dedicated_workers: u32,
    queues: [VecDeque<*mut lean_task_object>; LEAN_MAX_PRIO as usize + 1],
    queues_size: u32,
    max_prio: u32,
    /// The threads blocked in `wait_for`, with the task each waits for (its address): a task's
    /// resolution wakes its own waiters only. Lean's C++ wakes every waiter at every task's end
    /// (`m_task_finished_cv.notify_all()`), and slean's frontend finishes many small tasks: a main
    /// thread waiting for one snapshot woke, took the lock and slept again for each of them.
    waiters: Vec<(usize, std::thread::Thread)>,
    /// How many threads are blocked in `wait_any` (on `task_finished_cv`, woken at every task's
    /// end).
    any_waiters: u32,
    /// spec 010 FR37: the idle standard workers waiting for a task, the most recently idle last
    /// (by their parks' `rank`).
    idle_stack: Vec<std::sync::Arc<Park>>,
    /// spec 010 FR37: the last rank a worker going idle after a task took.
    idle_tick: u64,
    /// spec 010 FR47: the workers [`blocking`] lends now, at most `std_workers_limit`.
    lent: u32,
    /// spec 044 FR52: the workers [`more_workers`] lends now.
    more: u32,
    /// The standard workers the manager was made with (`LEAN_NUM_THREADS`).
    std_workers_limit: u32,
    /// spec 044 FR39: the queued tasks of sessions that ended, which `leftover_threads` threads of their
    /// own run ([`TaskManager::leave_over`]).
    leftovers: VecDeque<*mut lean_task_object>,
    leftover_threads: u32,
    /// spec 044 FR52: the queued tasks of sessions that wait for memory, which came up ([`take_up`]).
    aside: VecDeque<*mut lean_task_object>,
}

/// spec 010 FR37: an idle standard worker's own wait: the task that wakes it sets `woken` (under
/// the manager's lock) and signals `cv`.
struct Park {
    cv: Condvar,
    woken: AtomicBool,
    /// Its place on the idle stack (under the manager's lock): higher went idle after a task more
    /// recently, 0 the coldest.
    rank: core::sync::atomic::AtomicU64,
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
    queue_cv: Condvar,
    task_finished_cv: Condvar,
    dedicated_finished_cv: Condvar,
}

// SAFETY: T1: the only non-`Sync` field, `state`, is accessed only under `mutex`.
unsafe impl Sync for TaskManager {}

/// A held (or temporarily released) task manager lock, like C++'s `unique_lock`.
struct Lock<'a> {
    m: &'a Mutex<()>,
    g: Option<MutexGuard<'a, ()>>,
}

impl<'a> Lock<'a> {
    fn new(m: &'a Mutex<()>) -> Lock<'a> {
        Lock {
            m,
            g: Some(m.lock().unwrap_or_else(|e| e.into_inner())),
        }
    }
    fn unlock(&mut self) {
        self.g = None;
    }
    fn lock(&mut self) {
        self.g = Some(self.m.lock().unwrap_or_else(|e| e.into_inner()));
    }
    fn wait(&mut self, cv: &Condvar) {
        let g = self.g.take().unwrap();
        self.g = Some(cv.wait(g).unwrap_or_else(|e| e.into_inner()));
    }
    /// [`Lock::wait`] for at most `d`: whether it timed out.
    fn wait_timeout(&mut self, cv: &Condvar, d: std::time::Duration) -> bool {
        let g = self.g.take().unwrap();
        let (g, r) = cv.wait_timeout(g, d).unwrap_or_else(|e| e.into_inner());
        self.g = Some(g);
        r.timed_out()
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
        let mut lock = Lock::new(&m.mutex);
        TaskManager::wake_all(m.locked(&mut lock), &m.queue_cv);
    }
    crate::alloc::trim_system_heap();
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

unsafe fn free_task(t: *mut lean_task_object) {
    crate::task_context::finished(t as usize);
    crate::session::task_finished(t as usize);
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

    unsafe fn dequeue(&self) -> *mut lean_task_object {
        // SAFETY: T1: called with the lock held and a non-empty queue at `max_prio`.
        unsafe {
            let st = self.st();
            let q = &mut st.queues[st.max_prio as usize];
            let r = q.pop_front().unwrap();
            st.queues_size -= 1;
            if q.is_empty() {
                while st.max_prio > 0 {
                    st.max_prio -= 1;
                    if !st.queues[st.max_prio as usize].is_empty() {
                        break;
                    }
                }
            }
            r
        }
    }

    unsafe fn enqueue_core(&'static self, lock: &mut Lock, t: *mut lean_task_object) {
        // SAFETY: T1, T3: with the lock held, the unfinished task's imp and the queues are the
        // manager's.
        unsafe {
            let prio = (*imp_of(t)).m_prio;
            let ended = crate::session::of_task(t as usize).is_some_and(|s| s.task_queued());
            if prio == LEAN_SYNC_PRIO {
                self.run_task(lock, t);
                return;
            }
            if prio > LEAN_MAX_PRIO {
                self.spawn_dedicated_worker(t);
                return;
            }
            if ended {
                self.leave_over(t);
                return;
            }
            let st = self.st();
            if prio > st.max_prio {
                st.max_prio = prio;
            }
            st.queues[prio as usize].push_back(t);
            st.queues_size += 1;
            // fits: the pool's threads
            if st.idle_std_workers == 0 && (st.std_workers.len() as u32) < st.max_std_workers {
                self.spawn_worker();
            } else {
                Self::wake_one(st, &self.queue_cv);
            }
        }
    }

    unsafe fn deactivate_task_core(&self, lock: &mut Lock, t: *mut lean_task_object) {
        // SAFETY: T1, T3: under the lock, the dead unfinished task's imp gives up its closure and
        // dependents (each owned by it, freed or released once the lock is dropped) and is marked
        // deleted for the worker that may still run it.
        unsafe {
            let imp = imp_of(t);
            let c = (*imp).m_closure;
            let mut it = (*imp).m_head_dep;
            let unlinked = (*imp).m_deleted == UNLINKED;
            (*imp).m_closure = null_mut();
            (*imp).m_head_dep = null_mut();
            (*imp).m_deleted = DELETED;
            (*imp).m_canceled.store(1, Ordering::Relaxed);
            // Its dependents died with it, their closures holding it, but for those an ended session
            // abandoned, whose owners free them.
            let mut dead = Vec::new();
            while !it.is_null() {
                let dep = imp_of(it);
                let next = core::mem::replace(&mut (*dep).m_next_dep, null_mut());
                if (*dep).m_deleted == ABANDONED {
                    (*dep).m_deleted = UNLINKED;
                } else {
                    dead.push(it);
                }
                it = next;
            }
            lock.unlock();
            for it in dead {
                free_task(it);
            }
            if unlinked {
                free_task(t);
            }
            if !c.is_null() {
                lean_dec_ref(c);
            }
            lock.lock();
        }
    }

    /// The state, the lock `lock` holds standing for T1 (checked: held, and this manager's).
    fn locked<'a>(&'a self, lock: &'a mut Lock<'_>) -> &'a mut State {
        assert!(lock.g.is_some() && core::ptr::eq(lock.m, &self.mutex));
        // SAFETY: T1: the manager's lock is held (checked above) and borrowed mutably for as long as
        // the state is.
        unsafe { &mut *self.state.get() }
    }

    /// spec 010 FR37: wakes the most recently idle standard worker for a queued task (last in, first
    /// out): a burst of tasks goes to the workers that just ran tasks, whose heaps are warm, while
    /// the others stay idle long enough to give their memory back (FR16, FR18). Waking the
    /// longest idle one instead spread each LSP edit's temporaries over every worker's heap
    /// (perf-snapshot, Dec 15: 16 MiB live across 85 MiB of assigned pages). With no idle worker
    /// waiting, a worker held back by the limit (on `queue_cv`) is signalled. `st` is borrowed
    /// under the lock.
    fn wake_one(st: &mut State, queue_cv: &Condvar) {
        match st.idle_stack.pop() {
            Some(p) => {
                p.woken.store(true, Ordering::Relaxed);
                p.cv.notify_one();
            }
            None => queue_cv.notify_one(),
        }
    }

    /// spec 010 FR37: wakes every idle standard worker (shutdown, `collect_all`); `st` is borrowed
    /// under the lock.
    fn wake_all(st: &mut State, queue_cv: &Condvar) {
        for p in st.idle_stack.drain(..) {
            p.woken.store(true, Ordering::Relaxed);
            p.cv.notify_one();
        }
        queue_cv.notify_all();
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
        park: &std::sync::Arc<Park>,
        timeout: Option<std::time::Duration>,
        place: Place,
    ) -> bool {
        park.woken.store(false, Ordering::Relaxed);
        let st = self.locked(lock);
        let rank = |p: &std::sync::Arc<Park>| p.rank.load(Ordering::Relaxed);
        match place {
            Place::Warm => {
                st.idle_tick += 1;
                park.rank.store(st.idle_tick, Ordering::Relaxed);
                st.idle_stack.push(park.clone());
            }
            Place::Keep => {
                let r = rank(park);
                let i = st.idle_stack.partition_point(|p| rank(p) <= r);
                st.idle_stack.insert(i, park.clone());
            }
            Place::Cold => {
                park.rank.store(0, Ordering::Relaxed);
                st.idle_stack.insert(0, park.clone());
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
            return false;
        }
        let stack = &mut self.locked(lock).idle_stack;
        if let Some(i) = stack.iter().rposition(|p| std::sync::Arc::ptr_eq(p, park)) {
            stack.remove(i);
        }
        timed_out
    }

    unsafe fn spawn_worker(&'static self) {
        if self.shutting_down.load(Ordering::Relaxed) {
            return;
        }
        let h = crate::init::spawn_lean_thread_in(None, None, move || self.worker_main())
            .expect("failed to create thread");
        // SAFETY: T1: called with the lock held.
        unsafe { self.st() }.std_workers.push(h);
    }

    fn worker_main(&'static self) {
        let _guard = crate::stack_overflow::StackGuard::new();
        let mut lock = Lock::new(&self.mutex);
        let park = std::sync::Arc::new(Park {
            cv: Condvar::new(),
            woken: AtomicBool::new(false),
            rank: core::sync::atomic::AtomicU64::new(0),
        });
        // SAFETY: T1: the state is read and written with `lock` held (`wait` releases and takes
        // it back, and `run_task` returns with it held); each `st()` borrow ends before them.
        unsafe {
            self.st().idle_std_workers += 1;
            // spec 010 FR16: a worker idle for `COLLECT_AFTER` after running tasks gives back what its
            // heap no longer uses (blocks other threads freed into it, empty pages and segments),
            // once per idle spell: otherwise each worker kept the memory of the heaviest work it had
            // ever done (a server or daemon with many workers grew with every request). spec 010
            // FR18: what was freed too recently to go back to the system then goes back after the
            // purge delay, if the worker is still idle.
            const COLLECT_AFTER: std::time::Duration = std::time::Duration::from_millis(100);
            // and at most once a second: a worker of a busy process (sessions' tasks in bursts)
            // went idle for 100 ms many times a second, and each collect swept its whole heap
            // (`sweep_heap`: 0.9% of a cold Mathlib cone's cycles in a lake worker of 8 sessions)
            const COLLECT_EVERY: std::time::Duration = std::time::Duration::from_secs(1);
            let mut collected = std::time::Instant::now();
            let purge_after =
                std::time::Duration::from_millis(crate::alloc::purge_delay_ms() as u64 + 50);
            // how long to stay idle before collecting (none: nothing to collect)
            let mut collect_in: Option<std::time::Duration> = None;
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
                    lock.unlock();
                    run_idle_hooks();
                    // (`collect_all`: every free page's memory goes back now)
                    let pending = crate::alloc::collect_all_free();
                    collected = std::time::Instant::now();
                    lock.lock();
                    collect_in = pending.then_some(purge_after);
                    collected_for_all = true;
                    continue;
                }
                let st = self.st();
                if st.queues_size == 0 {
                    if self.shutting_down.load(Ordering::Relaxed) {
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
                            collected = std::time::Instant::now();
                            lock.lock();
                            collect_in = pending.then_some(purge_after);
                        }
                        continue;
                    }
                    let at = place(&mut ran_task, &mut collected_for_all);
                    self.park_idle(&mut lock, &park, None, at);
                    continue;
                }
                // Throttle when the maximum was decreased by `task_get` (not during shutdown).
                if !self.shutting_down.load(Ordering::Relaxed)
                    // fits: the pool's threads
                    && st.std_workers.len() as u32 - st.idle_std_workers >= st.max_std_workers
                {
                    lock.wait(&self.queue_cv);
                    continue;
                }
                let t = self.dequeue();
                let session = crate::session::of_task(t as usize);
                if session.as_ref().is_some_and(|s| crate::pace::holds(s)) && !self.shutting_down()
                {
                    // spec 044 FR52: it would wait for memory, on a worker that others' tasks need
                    self.st().aside.push_back(t);
                    continue;
                }
                self.st().idle_std_workers -= 1;
                if let Some(s) = &session {
                    s.on_pool(true);
                }
                self.run_task(&mut lock, t);
                if session.is_some_and(|s| s.on_pool(false)) {
                    // spec 044 FR39: its session ended meanwhile, and another worker made up for this one
                    self.take_back_worker(&mut lock);
                }
                self.st().idle_std_workers += 1;
                collect_in = Some(COLLECT_AFTER);
                ran_task = true;
                crate::init::reset_heartbeat();
            }
            self.st().idle_std_workers -= 1;
            // The thread's end (`thread_main` in thread.cpp); shutdown joins it without the lock.
            lock.unlock();
            crate::init::lean_finalize_thread();
        }
    }

    unsafe fn spawn_dedicated_worker(&'static self, t: *mut lean_task_object) {
        // SAFETY: T1: called with the lock held; the thread takes the lock before it runs the
        // task (T3) and before it touches the state again.
        unsafe {
            self.st().num_dedicated_workers += 1;
            let tp = TaskPtr(t);
            crate::init::spawn_lean_thread_in(None, None, move || {
                let tp = tp;
                let _guard = crate::stack_overflow::StackGuard::new();
                let mut lock = Lock::new(&self.mutex);
                self.run_task(&mut lock, tp.0);
                // The thread's end (`thread_main` in thread.cpp), before shutdown may go on.
                lock.unlock();
                crate::init::lean_finalize_thread();
                lock.lock();
                self.st().num_dedicated_workers -= 1;
                self.dedicated_finished_cv.notify_all();
            })
            .expect("failed to create thread");
        }
    }

    unsafe fn run_task(&'static self, lock: &mut Lock, t: *mut lean_task_object) {
        // SAFETY: T1, T3, T5: entered with the lock held; the closure moves out of the imp under
        // the lock and runs without it (the imp stays live: the task is unfinished and only
        // `deactivate_task_core` marks it deleted), then the lock is back for the resolution or
        // the re-queuing of a `bind` whose inner task has not finished.
        unsafe {
            let imp = imp_of(t);
            // spec 044 FR4: the task runs in the session it was created in
            let session = crate::session::of_task(t as usize);
            if (*imp).m_deleted != 0 {
                free_task(t);
                Self::task_ran(lock, session);
                return;
            }
            if session.as_ref().is_some_and(|s| s.stop().stuck()) {
                // spec 044 FR10: its process would be gone: it never runs, nor what waits for it
                Self::task_ran(lock, session);
                return;
            }
            crate::init::reset_heartbeat();
            let prev = CURRENT_TASK.with(|c| c.replace(t));
            let c = (*imp).m_closure;
            (*imp).m_closure = null_mut();
            lock.unlock();
            let ctx = crate::task_context::enter(t as usize);
            let bound = crate::session::task_enter(session.as_ref());
            let v = lean_apply_1(c, lean_box(0));
            drop(bound);
            crate::task_context::exit(ctx);
            // If deactivation was delayed by `m_keep_alive`, deactivate after the final execution.
            if !v.is_null() && (*imp).m_keep_alive != 0 {
                lean_dec_ref(t as *mut lean_object);
            }
            lock.lock();
            CURRENT_TASK.with(|cur| cur.set(prev));
            // spec 010 FR54: a `bind` whose nested task is unfinished left its continuation here,
            // not in the imp: written there unlocked, a deactivation meanwhile (the task's last
            // owner gone) would find no closure to release, and the continuation, with the nested
            // task it holds, leaked once the task was freed as deleted.
            let cont = BIND_CONT.with(|b| b.replace(null_mut()));
            if (*imp).m_deleted != 0 {
                lock.unlock();
                if !v.is_null() {
                    lean_dec(v);
                }
                if !cont.is_null() {
                    lean_dec_ref(cont);
                }
                free_task(t);
                lock.lock();
            } else if !v.is_null() {
                debug_assert!(cont.is_null());
                self.resolve_core(lock, t, v);
            } else {
                // `bind` task has not finished yet, re-added as a dependency of the nested task
                // with the lock held throughout: once it is released, a deactivation may take
                // the continuation from the imp and free it, with the nested task it names.
                (*imp).m_closure = cont;
                self.add_dep_core(lock, lean_to_task(*lean_closure_arg_cptr(cont)), t);
            }
            Self::task_ran(lock, session);
        }
    }

    /// spec 044 FR39: a task of `session` ran, with the lock held: the last one of a session that ended
    /// releases what the session holds.
    fn task_ran(lock: &mut Lock, session: Option<std::sync::Arc<crate::session::Session>>) {
        if let Some(s) = session
            && s.task_ran()
        {
            lock.unlock();
            s.release();
            drop(s);
            lock.lock();
        }
    }

    /// spec 044 FR39: `t`, a task that can run of a session that has ended, runs on a thread for such
    /// tasks: nobody waits for it, it may never end, and the standard workers are the other
    /// sessions'.
    unsafe fn leave_over(&'static self, t: *mut lean_task_object) {
        // SAFETY: T1: called with the lock held.
        let st = unsafe { self.st() };
        st.leftovers.push_back(t);
        if st.leftover_threads < LEFTOVER_THREADS && !self.shutting_down() {
            st.leftover_threads += 1;
            crate::init::spawn_lean_thread_in(None, None, move || self.leftover_main())
                .expect("failed to create thread");
        }
    }

    /// A thread of [`TaskManager::leave_over`]: runs the tasks left over while there are any.
    fn leftover_main(&'static self) {
        let _guard = crate::stack_overflow::StackGuard::new();
        let mut lock = Lock::new(&self.mutex);
        loop {
            let st = self.locked(&mut lock);
            let Some(t) = st.leftovers.pop_front() else {
                st.leftover_threads -= 1;
                break;
            };
            // SAFETY: T1, T3: with the lock held, a task that can run, taken off its queue.
            unsafe { self.run_task(&mut lock, t) };
        }
        lock.unlock();
        crate::init::lean_finalize_thread();
    }

    unsafe fn resolve_core(
        &'static self,
        lock: &mut Lock,
        t: *mut lean_task_object,
        v: lean_obj_arg,
    ) {
        // SAFETY: T1, T3: with the lock held, the owned value is marked multi-threaded, `m_imp`
        // is cleared and the value published last; the imp's dependents are handled, then the
        // imp is freed (T4).
        unsafe {
            lean_mark_mt(v);
            // `t`'s last writes come before its value: a finished task is its last owner's to free
            // without the manager's lock (`deactivate_task`). The lock is held from here to the
            // value's store, so no locked reader sees the cleared `m_imp` without the value.
            let imp = (*t).m_imp.swap(null_mut(), Ordering::Relaxed);
            crate::task_context::finished(t as usize);
            crate::session::task_finished(t as usize);
            (*t).m_value.store(v, Ordering::Release);
            // After the value: a `sync` dependent runs right here and reads it.
            self.handle_finished(lock, imp);
            free_task_imp(imp);
            let st = self.st();
            if !st.waiters.is_empty() {
                st.waiters.retain(|(task, thread)| {
                    if *task == t as usize {
                        thread.unpark();
                        false
                    } else {
                        true
                    }
                });
            }
            if st.any_waiters != 0 {
                self.task_finished_cv.notify_all();
            }
        }
    }

    unsafe fn handle_finished(&'static self, lock: &mut Lock, imp: *mut lean_task_imp) {
        // SAFETY: T1, T3: with the lock held, the finished task's dependents (unfinished, so
        // their imps are the manager's) are unlinked and queued, or freed when deleted.
        unsafe {
            let mut it = (*imp).m_head_dep;
            (*imp).m_head_dep = null_mut();
            while !it.is_null() {
                let it_imp = imp_of(it);
                if (*imp).m_canceled.load(Ordering::Relaxed) != 0 {
                    (*it_imp).m_canceled.store(1, Ordering::Relaxed);
                }
                let next = (*it_imp).m_next_dep;
                (*it_imp).m_next_dep = null_mut();
                match (*it_imp).m_deleted {
                    0 => self.enqueue_core(lock, it),
                    ABANDONED => (*it_imp).m_deleted = UNLINKED,
                    _ => free_task(it),
                }
                it = next;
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

    unsafe fn enqueue(&'static self, t: *mut lean_task_object) {
        let mut lock = Lock::new(&self.mutex);
        // SAFETY: T1: with the lock just taken; `t` is an unfinished task (the caller's).
        unsafe { self.enqueue_core(&mut lock, t) };
    }

    unsafe fn resolve(&'static self, t: *mut lean_task_object, v: lean_obj_arg) {
        // SAFETY: T3: a task resolves once: a value already there (checked again under the lock)
        // means the owned `v` is released instead.
        unsafe {
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                lean_dec(v);
                return;
            }
            let mut lock = Lock::new(&self.mutex);
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                lock.unlock();
                lean_dec(v);
                return;
            }
            self.resolve_core(&mut lock, t, v);
        }
    }

    unsafe fn add_dep(&'static self, t1: *mut lean_task_object, t2: *mut lean_task_object) {
        // SAFETY: T1, T3: `t2` goes into `t1`'s dependency list under the lock while `t1` is
        // unfinished (its value checked again under the lock), else straight to the queue.
        unsafe {
            if !(*t1).m_value.load(Ordering::Acquire).is_null() {
                self.enqueue(t2);
                return;
            }
            let mut lock = Lock::new(&self.mutex);
            self.add_dep_core(&mut lock, t1, t2);
        }
    }

    /// [`Self::add_dep`] with the lock `lock` holds.
    unsafe fn add_dep_core(
        &'static self,
        lock: &mut Lock,
        t1: *mut lean_task_object,
        t2: *mut lean_task_object,
    ) {
        // SAFETY: T1, T3: under the lock, `t2` goes into `t1`'s dependency list while `t1` is
        // unfinished, else to the queue.
        unsafe {
            if !(*t1).m_value.load(Ordering::Acquire).is_null() {
                self.enqueue_core(lock, t2);
                return;
            }
            (*imp_of(t2)).m_next_dep = (*imp_of(t1)).m_head_dep;
            (*imp_of(t1)).m_head_dep = t2;
        }
    }

    unsafe fn wait_for(&'static self, t: *mut lean_task_object) {
        // SAFETY: T1, T3, T5: the value is read atomically; the state (worker count, waiters) is
        // touched with the lock held, released only around `park`; the current task's imp is
        // live while it runs.
        unsafe {
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return;
            }
            let mut lock = Lock::new(&self.mutex);
            if !(*t).m_value.load(Ordering::Acquire).is_null() {
                return;
            }
            // see `Task.get`
            let cur = CURRENT_TASK.with(|c| c.get());
            let cur_prio = if cur.is_null() {
                None
            } else {
                Some((*imp_of(cur)).m_prio)
            };
            let in_pool = cur_prio.is_some_and(|p| p <= LEAN_MAX_PRIO);
            if cur_prio == Some(LEAN_SYNC_PRIO) {
                crate::object::lean_panic(
                    c"`Task.get` called from a `(sync := true)` task".as_ptr(),
                    false,
                );
            }
            if in_pool {
                self.lend_worker(&mut lock);
            }
            // Registered under the lock and parked without it: the resolution (under the lock, after
            // the value is stored) unparks this thread, and an unpark before the park only makes
            // the park return at once.
            while (*t).m_value.load(Ordering::Acquire).is_null() {
                let me = std::thread::current();
                self.st().waiters.push((t as usize, me.clone()));
                lock.unlock();
                std::thread::park();
                lock.lock();
                // A spurious wake-up leaves the entry behind (the resolution removes it).
                let id = me.id();
                self.st()
                    .waiters
                    .retain(|(task, thread)| *task != t as usize || thread.id() != id);
            }
            if in_pool {
                self.take_back_worker(&mut lock);
            }
        }
    }

    /// One more standard worker may run while the pool task on this thread waits (`wait_for`,
    /// [`blocking`]): an idle one is woken, or a new one started, for the queued tasks.
    unsafe fn lend_worker(&'static self, _lock: &mut Lock) {
        // SAFETY: T1: called with the lock held.
        unsafe {
            let st = self.st();
            st.max_std_workers += 1;
            if st.idle_std_workers == 0 {
                self.spawn_worker();
            } else {
                Self::wake_one(st, &self.queue_cv);
            }
        }
    }

    /// The wait of [`TaskManager::lend_worker`] is over: the workers are throttled back to the
    /// maximum as they finish their tasks.
    unsafe fn take_back_worker(&self, _lock: &mut Lock) {
        // SAFETY: T1: called with the lock held.
        unsafe { self.st().max_std_workers -= 1 };
    }

    unsafe fn wait_any(&'static self, task_list: lean_obj_arg) -> *mut lean_object {
        // SAFETY: T1: the waiter count changes with the lock held; `wait_any_check` reads the
        // borrowed list (the caller's).
        unsafe {
            let t = Self::wait_any_check(task_list);
            if !t.is_null() {
                return t;
            }
            let mut lock = Lock::new(&self.mutex);
            self.st().any_waiters += 1;
            let t = loop {
                let t = Self::wait_any_check(task_list);
                if !t.is_null() {
                    break t;
                }
                lock.wait(&self.task_finished_cv);
            };
            self.st().any_waiters -= 1;
            t
        }
    }

    unsafe fn deactivate_task(&'static self, t: *mut lean_task_object) {
        // SAFETY: T3: the dead task (its last reference gone) with a value is freed without the
        // lock (its resolution writes nothing to it after the value); one without is checked
        // again under the lock, then deactivated there.
        unsafe {
            // A finished task is freed without the manager's lock (which every freed task took,
            // as in Lean's C++: up to 4% of the cycles of a parallel `exact?`): its resolution
            // writes nothing to the task after its value (`resolve_core`).
            let v = (*t).m_value.load(Ordering::Acquire);
            if !v.is_null() {
                lean_dec(v);
                free_task(t);
                return;
            }
            let mut lock = Lock::new(&self.mutex);
            let v = (*t).m_value.load(Ordering::Acquire);
            if !v.is_null() {
                lock.unlock();
                lean_dec(v);
                free_task(t);
            } else {
                self.deactivate_task_core(&mut lock, t);
            }
        }
    }

    unsafe fn cancel(&self, t: *mut lean_task_object) {
        let _lock = Lock::new(&self.mutex);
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

    unsafe fn get_task_state(&self, t: *mut lean_task_object) -> u8 {
        let _lock = Lock::new(&self.mutex);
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
            let mut lock = Lock::new(&self.mutex);
            self.shutting_down.store(true, Ordering::Relaxed);
            Self::wake_all(self.locked(&mut lock), &self.queue_cv);
        }
        if crate::session::left_over() {
            return false;
        }
        let workers = {
            let mut lock = Lock::new(&self.mutex);
            core::mem::take(&mut self.locked(&mut lock).std_workers)
        };
        for w in workers {
            let _ = w.join();
        }
        let mut lock = Lock::new(&self.mutex);
        // SAFETY: T1: with the lock held (`wait` gives it back before returning).
        while unsafe { self.st().num_dedicated_workers } != 0 {
            lock.wait(&self.dedicated_finished_cv);
        }
        true
    }
}

#[abi]
pub extern "C-unwind" fn lean_init_task_manager_using(num_workers: u32) {
    if num_workers == 0 {
        return;
    }
    let m = Box::new(TaskManager {
        mutex: Mutex::new(()),
        state: UnsafeCell::new(State {
            std_workers: Vec::new(),
            idle_std_workers: 0,
            max_std_workers: num_workers,
            num_dedicated_workers: 0,
            queues: Default::default(),
            queues_size: 0,
            max_prio: 0,
            waiters: Vec::new(),
            any_waiters: 0,
            idle_stack: Vec::new(),
            idle_tick: 0,
            lent: 0,
            more: 0,
            std_workers_limit: num_workers,
            leftovers: VecDeque::new(),
            leftover_threads: 0,
            aside: VecDeque::new(),
        }),
        shutting_down: AtomicBool::new(false),
        queue_cv: Condvar::new(),
        task_finished_cv: Condvar::new(),
        dedicated_finished_cv: Condvar::new(),
    });
    TASK_MANAGER.store(Box::into_raw(m), Ordering::Release);
}

/// spec 010 FR33: the task manager of a shell started in a process that may hold one already (a
/// session's run, `startup::run_shell`, in a process whose earlier sessions ran tasks): an existing
/// manager keeps running, with `num_workers` (when not 0) as its worker limit when no task runs
/// (a worker waiting inside a task holds a raised limit, which stays); otherwise one is made, as
/// by [`lean_init_task_manager_using`]. Returns whether a manager existed.
pub fn init_or_resize_task_manager(num_workers: u32) -> bool {
    let Some(m) = tm() else {
        lean_init_task_manager_using(num_workers);
        return false;
    };
    if num_workers > 0 {
        let mut lock = Lock::new(&m.mutex);
        let st = m.locked(&mut lock);
        let busy =
            st.std_workers.len() - st.idle_std_workers as usize + st.num_dedicated_workers as usize;
        if busy == 0 {
            st.max_std_workers = num_workers;
            st.std_workers_limit = num_workers;
        }
    }
    true
}

fn get_lean_num_threads() -> u32 {
    lean_num_threads(std::env::var_os("LEAN_NUM_THREADS").as_deref())
}

/// spec 031 FR37: the task pool's thread count, which bounds a Lake build's jobs at once:
/// `LEAN_NUM_THREADS` read as Lean's runtime reads it (`atoi`: 0 without a number, and -1 is 2^32 - 1),
/// else the machine's parallelism.
fn lean_num_threads(var: Option<&std::ffi::OsStr>) -> u32 {
    if let Some(n) = var {
        return crate::init::c_atoi(n).cast_unsigned();
    }
    std::thread::available_parallelism()
        .map(|n| n.get() as u32)
        .unwrap_or(1)
}

#[cfg(test)]
mod lean_num_threads_tests {
    /// spec 031 FR37, spec 010 FR71: `LEAN_NUM_THREADS` as Lean's runtime reads it (`atoi`, of glibc),
    /// else the machine's parallelism.
    #[test]
    fn lean_num_threads_reads_as_leans_atoi() {
        for (text, threads) in [
            ("8", 8),
            ("  3x", 3),
            ("\t\u{b}\r\n3", 3),
            ("x", 0),
            ("", 0),
            ("-", 0),
            ("+4", 4),
            ("-1", u32::MAX),
            ("+-1", 0),
            ("4294967296", 0),
            ("4294967297", 1),
            ("99999999999999999999", u32::MAX),
            ("-99999999999999999999", 0),
            ("9223372036854775807", u32::MAX),
            ("-9223372036854775808", 0),
        ] {
            assert_eq!(
                super::lean_num_threads(Some(text.as_ref())),
                threads,
                "{text:?}"
            );
        }
        assert!(super::lean_num_threads(None) >= 1);
    }
}

#[abi]
pub extern "C-unwind" fn lean_init_task_manager() {
    lean_init_task_manager_using(get_lean_num_threads());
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
/// threads of their own ([`TaskManager::leave_over`]), and for each standard worker that runs one, the
/// others may use one more until it ends. With none queued or running, it lets go of what it
/// holds.
pub(crate) fn end_session(s: &std::sync::Arc<crate::session::Session>) {
    let Some(m) = tm() else {
        if s.set_ended().is_some() && s.all_over() {
            s.release();
        }
        return;
    };
    let mut lock = Lock::new(&m.mutex);
    let Some((active, on_pool)) = s.set_ended() else {
        return;
    };
    if active == 0 {
        lock.unlock();
        if s.all_over() {
            s.release();
        }
        return;
    }
    // SAFETY: T1, T3: the queues and the workers' counts are read and written with the lock held; the queued
    // tasks are unfinished.
    unsafe {
        let mut its = Vec::new();
        let mut take_its = |q: &mut VecDeque<*mut lean_task_object>| {
            q.retain(|&t| {
                let its_own = crate::session::of_task(t as usize)
                    .is_some_and(|of| std::sync::Arc::ptr_eq(&of, s));
                if its_own {
                    its.push(t);
                }
                !its_own
            });
        };
        let st = m.st();
        take_its(&mut st.aside);
        st.queues.iter_mut().for_each(take_its);
        // fits: a part of `queues_size`
        st.queues_size = st.queues.iter().map(|q| q.len() as u32).sum();
        st.max_prio = st.queues.iter().rposition(|q| !q.is_empty()).unwrap_or(0) as u32;
        for t in its {
            if s.stop().stuck() {
                s.task_ran(); // it never runs
            } else {
                m.leave_over(t);
            }
        }
        for _ in 0..on_pool {
            m.lend_worker(&mut lock);
        }
    }
    lock.unlock();
    // one that still runs may stop, holding what others wait for
    crate::stop::watch();
}

/// spec 044 FR39: the unfinished tasks of the session `s`, which ended and has none queued or running:
/// each waits for a promise, or for another of them. None will ever run, whatever becomes of the promise
/// (a `lean` process's would be gone): each gives up its closure, with what that holds, and is freed with
/// its last reference. `false`, nothing done, when one can run after all (its end comes back
/// here).
pub(crate) fn abandon_tasks(s: &std::sync::Arc<crate::session::Session>) -> bool {
    let mut held: Vec<*mut lean_object> = Vec::new();
    {
        let m = tm();
        let _lock = m.map(|m| Lock::new(&m.mutex));
        if s.active() {
            return false;
        }
        for t in crate::session::take_tasks(s) {
            let t = t as *mut lean_task_object;
            // SAFETY: T3: with the lock held, a task of the table is unfinished (its resolution and its
            // end take it out), and its imp the manager's.
            unsafe {
                let imp = imp_of(t);
                if (*imp).m_deleted != 0 {
                    continue; // dead: the list it is in frees it
                }
                (*imp).m_deleted = ABANDONED;
                let c = core::mem::replace(&mut (*imp).m_closure, null_mut());
                if !c.is_null() {
                    held.push(c);
                }
                if (*imp).m_keep_alive != 0 {
                    held.push(t as *mut lean_object);
                }
            }
        }
    }
    for o in held {
        // SAFETY: the closure's one reference, or the task's own to itself, which its run would release.
        unsafe { lean_dec_ref(o) };
    }
    true
}

pub(crate) unsafe fn deactivate_task(t: *mut lean_task_object) {
    // SAFETY: T3: the dead task (its last reference gone) goes to the manager, or, without one
    // (no task ever ran on a worker), is freed with its value.
    unsafe {
        match tm() {
            Some(m) => m.deactivate_task(t),
            None => {
                let v = (*t).m_value.load(Ordering::Acquire);
                if !v.is_null() {
                    lean_dec(v);
                }
                free_task(t);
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
    crate::refs::note_spawn();
    let tell = crate::task_reads::telling();
    // SAFETY: O2, T3: the owned `f` and `t` move into a fresh task depending on `t`, or, without
    // a manager or for a `sync` map of a finished task, `f` is applied to `t`'s value at once.
    unsafe {
        match tm() {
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
    crate::refs::note_spawn();
    let tell = crate::task_reads::telling();
    // SAFETY: as `lean_task_map_core`, with `bind`'s closure.
    unsafe {
        match tm() {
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
        if tm().is_none() {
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
        p
    }
}

pub(crate) unsafe fn deactivate_promise(p: *mut lean_promise_object) {
    // SAFETY: O4, T4: the dead promise resolves its task with `none` (a no-op when resolved
    // already), releases its reference to it and is freed once.
    unsafe {
        if let Some(m) = tm() {
            m.resolve((*p).m_result, lean_box(0));
        }
        lean_dec_ref((*p).m_result as lean_obj_res);
        lean_free_small_object(p as *mut lean_object);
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
    lending(false, f)
}

/// [`blocking`], another worker lent however many are: for a wait that few tasks ever have, and which
/// may need a queued task to run.
pub(crate) fn blocking_always<R>(f: impl FnOnce() -> R) -> R {
    lending(true, |_| f())
}

fn lending<R>(always: bool, f: impl FnOnce(bool) -> R) -> R {
    let Some(tm) = tm() else {
        return f(false);
    };
    let cur = CURRENT_TASK.with(|c| c.get());
    // SAFETY: T5: the task running on this thread keeps its imp while it runs.
    if cur.is_null() || unsafe { (*imp_of(cur)).m_prio } > LEAN_MAX_PRIO {
        return f(false);
    }
    /// Takes the lent worker back when `f` returns or unwinds.
    struct Lent(&'static TaskManager);
    impl Drop for Lent {
        fn drop(&mut self) {
            let mut lock = Lock::new(&self.0.mutex);
            // SAFETY: T1: with the lock held.
            unsafe {
                self.0.st().lent -= 1;
                self.0.take_back_worker(&mut lock);
            }
        }
    }
    let lent = {
        let mut lock = Lock::new(&tm.mutex);
        // SAFETY: T1: with the lock held.
        unsafe {
            let st = tm.st();
            let lend = always || st.lent < st.std_workers_limit;
            if lend {
                st.lent += 1;
                tm.lend_worker(&mut lock);
            }
            lend
        }
    };
    let _lent = lent.then(|| Lent(tm));
    f(!lent)
}

/// spec 044 FR52: `n` standard workers more than the manager was made with may run the queued tasks, at most as many again,
/// until this is called with another number: for `n` whose tasks wait for memory ([`crate::pace`]).
pub fn more_workers(n: u32) {
    let Some(tm) = tm() else {
        return;
    };
    let mut lock = Lock::new(&tm.mutex);
    // SAFETY: T1: with the lock held.
    unsafe {
        let n = n.min(tm.st().std_workers_limit);
        while tm.st().more < n {
            tm.st().more += 1;
            tm.lend_worker(&mut lock);
        }
        while tm.st().more > n {
            tm.st().more -= 1;
            tm.take_back_worker(&mut lock);
        }
    }
}

/// spec 044 FR52: the tasks put aside whose sessions don't wait for memory any more are queued again, before
/// the others.
pub(crate) fn take_up() {
    let Some(m) = tm() else {
        return;
    };
    let _lock = Lock::new(&m.mutex);
    // SAFETY: T1, T3: the queues are read and written with the lock held; the queued tasks are unfinished.
    unsafe {
        let st = m.st();
        let mut taken_up = 0;
        for t in core::mem::take(&mut st.aside).into_iter().rev() {
            if crate::session::of_task(t as usize).is_some_and(|s| crate::pace::holds(&s)) {
                st.aside.push_front(t);
                continue;
            }
            let prio = (*imp_of(t)).m_prio;
            st.queues[prio as usize].push_front(t);
            st.queues_size += 1;
            st.max_prio = st.max_prio.max(prio);
            taken_up += 1;
        }
        for _ in 0..taken_up.min(st.max_std_workers) {
            // fits: the pool's threads
            if st.idle_std_workers == 0 && (st.std_workers.len() as u32) < st.max_std_workers {
                m.spawn_worker();
            } else {
                TaskManager::wake_one(st, &m.queue_cv);
            }
        }
    }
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
        crate::refs::note_spawn();
        let Some(m) = tm() else {
            // no manager: the closure runs now
            return self.apply_unit().task_pure();
        };
        let c = self.into_raw();
        // SAFETY: the objects as `lean_task_spawn_core`'s Lean signature declares them (the
        // frame's contract); O2: the owned closure moves into a fresh queued task.
        unsafe {
            let t = alloc_task(c, prio, keep_alive);
            m.enqueue(t);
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
                    std::thread::sleep(std::time::Duration::from_secs(u64::MAX));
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
                match tm() {
                    Some(m)
                        if crate::time_task::PROFILING
                            .with(|p| p.report_blocked.load(Ordering::Relaxed)) =>
                    {
                        let start = std::time::Instant::now();
                        m.wait_for(lean_to_task(t));
                        crate::time_task::report_task_get_blocked_time(start.elapsed());
                    }
                    Some(m) => m.wait_for(lean_to_task(t)),
                    None => crate::object::internal_panic(
                        b"Task.get on an unfinished task without a task manager",
                    ),
                }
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
                    Some(m) => m.wait_any(task_list),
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
            if let Some(m) = tm() {
                m.cancel(t);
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
    value.io_promise_resolve(promise)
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
    t.io_get_task_state()
}

#[abi(frame)]
pub fn lean_io_wait(t: Owned) -> Owned {
    t.io_wait()
}

#[abi(frame)]
pub fn lean_io_wait_any(task_list: Borrowed<'_>) -> Owned {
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

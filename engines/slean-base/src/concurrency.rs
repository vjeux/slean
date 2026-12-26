//! spec 010 FR58: the process's one budget of threads for the work it spreads over threads (an
//! import's maps and its packs' parts, a pack's sections, a store's chunks, a shim's
//! compilation, Lake's module workers): `budget()` threads, the calling thread included, and, for
//! work whose helpers each hold memory, what the process's memory has room for now
//! (`mem::available`). Work says how much it has (its items, and for memory-heavy work the bytes a
//! worker holds); the budget decides how many threads take it: no caller names a thread count of
//! its own. A request never blocks: it lends what is left, possibly no helper,
//! and the work then runs on the asking thread. A burst's helpers are threads started for it, only
//! while they raise its throughput, and ending with it (spec 044 FR28): rayon's global pool, which
//! `start_pool` sizes to the budget, runs only the crates' own parallel iterators.
//!
//! Each subsystem had sized itself on its own: from the processor count, capped by constants
//! (8, 16, 32, 64 threads), so concurrent ones (a session's import beside another's, a pack written
//! while modules import) multiplied threads, allocator heaps and stacks, while a lone cold
//! `import Mathlib` stayed at the 8 threads its pack reader allowed itself.
//!
//! The counts here only bound how many threads work at once: no other memory is published through
//! them, so their atomics are relaxed (the threads' joins order the work's own data).
//! What they say, and that a list worked on by several has each index once, is proved in
//! proofs/ThreadBudget.lean.

use crate::fsgate::lent;
use crate::sync::{Mutex, OnceLock};
use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

/// A budget of threads: `cap` threads, the one asking included, `taken` lent out.
pub struct Budget {
    cap: AtomicUsize,
    /// Helpers lent ([`Budget::acquire`]) less the threads blocked in [`Budget::yielding`]:
    /// negative while more threads wait than helpers work.
    taken: AtomicIsize,
    /// Threads running work of their own beside others ([`Budget::occupying`]: module sessions), less those in [`Budget::resting`].
    sessions: AtomicIsize,
}

impl Budget {
    /// A budget of `cap` threads (at least 1, at most half of `isize::MAX`: its counts never
    /// wrap), none lent.
    pub const fn new(cap: usize) -> Budget {
        Budget {
            cap: AtomicUsize::new(Budget::within(cap)),
            taken: AtomicIsize::new(0),
            sessions: AtomicIsize::new(0),
        }
    }

    /// `cap` as a budget has it.
    const fn within(cap: usize) -> usize {
        let max = isize::MAX as usize / 2;
        match cap {
            0 => 1,
            n if n > max => max,
            n => n,
        }
    }

    /// Its threads, the one asking included.
    pub fn cap(&self) -> usize {
        self.cap.load(Ordering::Relaxed)
    }

    /// The threads one of its sessions' work may take at once, its own included: the budget
    /// divided among the sessions running ([`Budget::occupying`]), the whole budget without any
    /// (spec 010 FR58: a burst's helpers and a long-lived pool's workers take at most this many, so
    /// that one session's import does not take the places the others' ask for next; in a Lake
    /// process running many sessions, helpers on every free place cost 5% more CPU and 10% more
    /// memory for no time).
    pub fn share(&self) -> usize {
        let sessions = self.sessions.load(Ordering::Relaxed).max(1);
        (self.cap() / sessions.unsigned_abs()).max(1)
    }

    /// Helpers for `items` items of work beside the thread asking (at most `items - 1`: the asking
    /// thread takes items too), each holding `bytes_per_worker` bytes, `headroom` the bytes the
    /// process has room for now (`None` when unknown, or 0 bytes a worker: threads alone count):
    /// as many as the budget has left and the room holds besides the asking thread's own worker,
    /// possibly none, never waiting. They go back when the [`Permits`] drop.
    pub fn acquire(
        &self,
        items: usize,
        bytes_per_worker: u64,
        headroom: Option<u64>,
    ) -> Permits<'_> {
        let mut want = items.saturating_sub(1).min(self.share() - 1);
        if bytes_per_worker > 0
            && let Some(room) = headroom
        {
            want = want.min(
                (usize::try_from(room / bytes_per_worker).unwrap_or(usize::MAX)).saturating_sub(1),
            );
        }
        let room = self.cap() as isize - 1;
        let want = want.min(isize::MAX as usize) as isize;
        let mut taken = self.taken.load(Ordering::Relaxed);
        loop {
            let take = want.min(room.saturating_sub(taken));
            if take <= 0 {
                return Permits { budget: self, n: 0 };
            }
            match self.taken.compare_exchange_weak(
                taken,
                taken + take,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    return Permits {
                        budget: self,
                        n: take as usize,
                    };
                }
                Err(now) => taken = now,
            }
        }
    }

    /// `f()`, with the asking thread's own place in the budget lent to others while `f` runs: for
    /// a coarse blocking wait only (a child process, a file read, another job of the build), never
    /// a lock held briefly. The place is taken back when `f` returns even if the budget is full
    /// then, which never waits: the threads at work may then exceed the budget by the ones that
    /// came back, and no helper is lent until they fit again (`taken` is always the helpers lent
    /// less the threads yielding, and a lend leaves it at most the budget's threads less one).
    pub fn yielding<R>(&self, f: impl FnOnce() -> R) -> R {
        self.taken.fetch_sub(1, Ordering::Relaxed);
        struct Back<'a>(&'a AtomicIsize);
        impl Drop for Back<'_> {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        let _back = Back(&self.taken);
        f()
    }

    /// `f()`, with the calling thread holding a place in the budget while `f` runs: for a thread
    /// that runs work of its own at once with others (a module's session beside the other
    /// modules' sessions), which helpers asked meanwhile must leave room for. It never waits, even
    /// when the budget is full: the threads at work may then exceed the budget by the ones that
    /// came, and no helper is lent until they fit again (`taken` is the helpers lent and the places
    /// held less the threads yielding).
    pub fn occupying<R>(&self, f: impl FnOnce() -> R) -> R {
        self.taken.fetch_add(1, Ordering::Relaxed);
        self.sessions.fetch_add(1, Ordering::Relaxed);
        struct Leave<'a>(&'a Budget);
        impl Drop for Leave<'_> {
            fn drop(&mut self) {
                self.0.sessions.fetch_sub(1, Ordering::Relaxed);
                self.0.taken.fetch_sub(1, Ordering::Relaxed);
            }
        }
        let _leave = Leave(self);
        f()
    }

    /// `f()`, where a thread in [`Budget::occupying`] only waits for what another one makes for both: its place is lent
    /// meanwhile, as in [`Budget::yielding`], and it's no session that the budget is divided among ([`Budget::share`]).
    pub fn resting<R>(&self, f: impl FnOnce() -> R) -> R {
        self.sessions.fetch_sub(1, Ordering::Relaxed);
        struct Back<'a>(&'a AtomicIsize);
        impl Drop for Back<'_> {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        let _back = Back(&self.sessions);
        self.yielding(f)
    }

    /// The helpers lent now and the places held ([`Budget::occupying`]) less the threads yielding
    /// ([`Budget::yielding`]).
    pub fn taken(&self) -> isize {
        self.taken.load(Ordering::Relaxed)
    }
}

/// Helpers lent by a [`Budget`] ([`Budget::acquire`]), given back when dropped.
#[must_use = "the helpers go back to the budget when the permits drop"]
pub struct Permits<'a> {
    budget: &'a Budget,
    n: usize,
}

impl Permits<'_> {
    /// The helpers lent, besides the thread that asked.
    pub fn helpers(&self) -> usize {
        self.n
    }
}

impl Drop for Permits<'_> {
    fn drop(&mut self) {
        if self.n > 0 {
            self.budget
                .taken
                .fetch_sub(self.n as isize, Ordering::Relaxed);
        }
    }
}

/// The process's budget: the threads that Lean's runtime would have for its tasks ([`lean_num_threads`]), until
/// somebody asks for another number ([`set_budget`]).
pub fn process() -> &'static Budget {
    static PROCESS: OnceLock<Budget> = OnceLock::new();
    PROCESS.get_or_init(|| Budget::new(to_spread(lean_num_threads() as usize)))
}

/// The budget for a runtime that has `n` threads for tasks: `n`, or the processors where `n` is no number of threads
/// but none at all (`LEAN_NUM_THREADS=-1`, which is 2^32 - 1 there).
fn to_spread(n: usize) -> usize {
    match i32::try_from(n) {
        Ok(_) => n,
        Err(_) => processors(),
    }
}

/// The process's budget is `n` threads from now on (a `-j` / `--threads` option; what a program starts Lean's task
/// manager with).
pub fn set_budget(n: usize) {
    let n = Budget::within(to_spread(n));
    process().cap.store(n, Ordering::Relaxed);
}

/// spec 031 FR37: how many threads a program of Lean's has for its tasks, and Lake for its jobs, unless told
/// otherwise: `LEAN_NUM_THREADS` ([`threads_by`]), else the processors.
pub fn lean_num_threads() -> u32 {
    threads_by(crate::env::LEAN_NUM_THREADS.get().as_deref())
}

/// `LEAN_NUM_THREADS` as Lean's runtime reads it (`atoi`: 0 without a number, and -1 is 2^32 - 1), else the processors.
fn threads_by(var: Option<&std::ffi::OsStr>) -> u32 {
    match var {
        Some(n) => crate::c_number::atoi(n).cast_unsigned(),
        None => u32::try_from(processors()).unwrap_or(u32::MAX),
    }
}

thread_local! {
    /// The most threads that the calling thread's work takes at once, 0 for as many as the budget has ([`keep_to`]).
    static AT_MOST: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The calling thread works for a run that was given `-j n` of its own, in a process that others share (a module of a
/// `lake build`): what it spreads takes at most `n` threads, itself included. 0: as many as the process's budget.
pub fn keep_to(n: usize) {
    AT_MOST.set(n);
}

/// The calling thread's own bound ([`keep_to`]).
fn at_most() -> usize {
    match AT_MOST.get() {
        0 => usize::MAX,
        n => n,
    }
}

/// The machine's processors, whichever of them this process may use: what C++'s `std::thread::hardware_concurrency`
/// says, and as many workers as a `lean` of stock Lean's has.
pub fn machine_processors() -> usize {
    slean_os::processors_online().unwrap_or(1)
}

/// The processors this process may run on (1 where unknown): for what is the machine's rather
/// than the process's (Lean's `IO.getNumHeartbeats`'s neighbor, `getHardwareConcurrency`); work the
/// process spreads asks the budget.
pub fn processors() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// The threads for what the calling thread spreads, itself included: the process's ([`process`]), or the run's own, if
/// that is less ([`keep_to`]).
pub fn budget() -> usize {
    process().cap().min(at_most())
}

/// How many of `of` processors have nothing to do now: those, less the threads that the system counts as runnable (`/proc/loadavg`'s fourth
/// field, this one included). What's worth a thread only then asks it, and takes nothing from others on a machine that is fully busy, as in a
/// parallel build. `None` where the system doesn't tell.
pub fn idle(of: usize) -> Option<usize> {
    let load = std::fs::read_to_string("/proc/loadavg").ok()?;
    let runnable = load.split_whitespace().nth(3)?.split('/').next()?;
    Some(of.saturating_sub(runnable.parse().ok()?))
}

/// How many workers `items` items of work get at most, each holding `bytes_per_worker` bytes (0:
/// threads alone count): the budget's threads, the items and what the process's memory holds (its
/// total, slean-base's `mem::total`: the workers' own memory is part of what is used once they
/// run, so the room left now would count them twice), at least 1. For work that sizes itself
/// once (Lake's module workers, whose admission the machine's lanes check against the room left,
/// spec 031 FR104) rather than borrows helpers ([`acquire_for_work`]).
pub fn capacity(items: usize, bytes_per_worker: u64) -> usize {
    let mut n = budget().min(items);
    if bytes_per_worker > 0 {
        n = n.min(usize::try_from(crate::mem::total() / bytes_per_worker).unwrap_or(usize::MAX));
    }
    n.max(1)
}

/// How many workers the machine runs at once for every process on it (lanes several builds share),
/// each holding `bytes_per_worker` bytes: its processors and, at most, what its memory holds
/// (slean-base's `mem::total`: the machine's, or less under the cgroup's limit), at least 1.
pub fn machine_capacity(bytes_per_worker: u64) -> usize {
    let mut n = processors();
    if bytes_per_worker > 0 {
        n = n.min(usize::try_from(crate::mem::total() / bytes_per_worker).unwrap_or(usize::MAX));
    }
    n.max(1)
}

/// The memory workers hold together where part of it is the same for however many run (Lake's
/// module workers: the imports every session shares, spec 010 FR58): `shared` bytes once, `each`
/// bytes for every worker past them, and never fewer workers than one for each
/// `never_fewer_than_one_per` bytes, so that a small machine loses nothing to the shared part.
#[derive(Clone, Copy)]
pub struct WorkersMemory {
    pub shared: u64,
    pub each: u64,
    pub never_fewer_than_one_per: u64,
}

impl WorkersMemory {
    /// How many workers `total` bytes hold, by this memory alone (it may be none).
    fn room(self, total: u64) -> usize {
        let past_shared = total.saturating_sub(self.shared) / self.each.max(1);
        let floor = total / self.never_fewer_than_one_per.max(1);
        usize::try_from(past_shared.max(floor)).unwrap_or(usize::MAX)
    }
}

/// [`capacity`] for workers whose memory is part shared ([`WorkersMemory`]).
pub fn capacity_sharing(items: usize, memory: WorkersMemory) -> usize {
    let mut n = budget().min(items);
    n = n.min(memory.room(crate::mem::total()));
    n.max(1)
}

/// [`machine_capacity`] for workers whose memory is part shared ([`WorkersMemory`]).
pub fn machine_capacity_sharing(memory: WorkersMemory) -> usize {
    let mut n = processors();
    n = n.min(memory.room(crate::mem::total()));
    n.max(1)
}

/// [`Budget::acquire`] on the process's budget: helpers for `items` items, each worker holding
/// `bytes_per_worker` bytes, within the memory's room now.
pub fn acquire_for_work(items: usize, bytes_per_worker: u64) -> Permits<'static> {
    let headroom = (bytes_per_worker > 0).then(crate::mem::available);
    process().acquire(items.min(at_most()), bytes_per_worker, headroom)
}

/// A place in the process's budget for a thread that outlives a burst (a pool's worker of its
/// own): one helper, held as long as the [`Permits`] live; `None` when the budget has none left.
pub fn acquire_worker() -> Option<Permits<'static>> {
    let permits = process().acquire(at_most().min(2), 0, None);
    (permits.helpers() == 1).then_some(permits)
}

/// [`Budget::yielding`] on the process's budget.
pub fn yielding<R>(f: impl FnOnce() -> R) -> R {
    process().yielding(f)
}

/// [`Budget::occupying`] on the process's budget.
pub fn occupying<R>(f: impl FnOnce() -> R) -> R {
    process().occupying(f)
}

/// [`Budget::resting`] on the process's budget.
pub fn resting<R>(f: impl FnOnce() -> R) -> R {
    process().resting(f)
}

/// [`Budget::share`] of the process's budget, or the run's own number, if that is less ([`keep_to`]).
pub fn share() -> usize {
    process().share().min(at_most())
}

/// Sizes rayon's global pool to the budget if it is not built yet: before a crate's own parallel
/// iterators first run (leantar's), so that they run on the budget's threads rather than on a pool
/// of rayon's own sizing. Bursts do not run on it (spec 044 FR28).
pub fn start_pool() {
    static POOL: OnceLock<()> = OnceLock::new();
    POOL.get_or_init(|| {
        // Another crate built rayon's global pool first: its iterators run on that one.
        let _ = rayon::ThreadPoolBuilder::new()
            .num_threads(budget())
            .thread_name(|i| format!("slean-pool-{i}"))
            .build_global();
    });
}

/// A rayon pool of its own for a crate's parallel iterators over `items` items that need `stack` bytes of
/// stack a thread, which the global pool ([`start_pool`]) does not give: with as many threads as the budget
/// has, and no more than there are items (leantar's, whose recursion is as deep as an object is long).
pub fn deep_pool(items: usize, stack: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new()
        .num_threads(budget().min(items).max(1))
        .stack_size(stack)
        .thread_name(|i| format!("slean-deep-{i}"))
        .build()
        .expect("a thread pool")
}

/// One thread's part in a burst ([`spread`]): whether it is a helper (a thread started for the
/// burst), so that it lets go of what it opened for it; and where it reports each item of the work
/// it finished ([`Worker::done`]), which decides whether more helpers join.
pub struct Worker<'s, 'b> {
    /// The pool's scope the burst's helpers start in; none for a burst lent no helper, which runs
    /// on the asking thread alone, outside the pool (whose first use would start it).
    scope: Option<crate::thread::Scope<'b, 's>>,
    burst: &'s Burst<'s>,
    helper: bool,
    /// The wave the worker joined in, whether it has finished an item since, and the last wave
    /// whose window it finished an item in.
    wave: usize,
    finished_one: std::cell::Cell<bool>,
    reported_in: std::cell::Cell<usize>,
}

impl Worker<'_, '_> {
    /// Whether this worker is a helper rather than the thread that asked.
    pub fn is_helper(&self) -> bool {
        self.helper
    }

    /// Reports one item of the work finished: the measure of the burst's throughput.
    pub fn done(&self) {
        self.burst.done(self);
    }
}

/// A burst's helpers and its measure of throughput. Helpers join in waves that double the
/// workers (the asking thread, then 2, 4, ...). A wave is measured once each of its new workers
/// finished its first item (which pays for its start: a thread that opens its own files, warms
/// its own caches), over as many items as it has workers and at least the share of the work one
/// budget thread would take, but no more than the square root of the work's items (`share`: items
/// differ in size, and a window of a few items measures their sizes rather than the threads'
/// pace; a budget thread's share alone made a small budget's ramp a large part of the work:
/// `import Mathlib` on 8 threads took 4.8 s, 3.2 s with windows of the square root, which shrink
/// as a part of the work as it grows), until each of its workers finished an item in it (one held up by a long item would make the others' pace look like the wave's); the next
/// wave starts only while the work
/// has more for it (`more`), the budget lent helpers still unstarted (`left`), and the wave just
/// measured finished items faster than the one before. Work stops gaining from more threads where
/// its own limits bind (a shared table, memory bandwidth, the allocator), and helpers past that
/// point would only hold their heaps; and helpers never join work that the threads at it finish
/// first (a pool's thread woken for nothing spins before it sleeps again).
struct Burst<'s> {
    work: &'s (dyn for<'a, 'b> Fn(&Worker<'a, 'b>) + Sync),
    more: &'s (dyn Fn() -> bool + Sync),
    left: AtomicUsize,
    finished: AtomicUsize,
    /// The share of the work's items one budget thread would take, at most their square root: the
    /// least items a window spans.
    share: usize,
    /// The count of finished items that ends the measured wave's window (`usize::MAX` while none
    /// is measured), and the wave whose window is open (`usize::MAX` for none).
    window_end: AtomicUsize,
    window_wave: AtomicUsize,
    wave: Mutex<Wave>,
}

struct Wave {
    /// Its number, the workers at the burst (the asking thread included), those of this wave
    /// that have not finished their first item yet, its window's start (time, items), and the
    /// workers that finished an item in the window.
    id: usize,
    workers: usize,
    warming: usize,
    window: Option<(std::time::Instant, usize)>,
    reported: usize,
    /// The last measured wave's throughput (items per second), none before the first.
    rate: Option<f64>,
    /// Whether another wave may start.
    open: bool,
}

/// spec 010 FR58: whether a burst's next wave starts, from the throughput of the wave just
/// measured (`rate`) and of the one before (`before`, none for the first): only when it rose.
fn wave_gained(rate: f64, before: Option<f64>) -> bool {
    before.is_none_or(|b| rate > b)
}

impl<'s> Burst<'s> {
    fn done(&'s self, w: &Worker<'s, '_>) {
        let finished = self.finished.fetch_add(1, Ordering::Relaxed) + 1;
        let first = !w.finished_one.replace(true);
        let window = self.window_wave.load(Ordering::Relaxed);
        let unreported = window != usize::MAX && w.reported_in.get() != window;
        if !first && !unreported && finished < self.window_end.load(Ordering::Relaxed) {
            return;
        }
        let mut wave = self.wave.lock().unwrap_or_else(|e| e.into_inner());
        if !wave.open {
            return;
        }
        if first && w.wave == wave.id {
            wave.warming -= 1;
            if wave.warming == 0 {
                // Every new worker of the wave is at work: its window starts, at the items finished
                // now (read under the lock with the time: a count from before it, with more items
                // finished meanwhile, would make the window look faster than it was).
                let at = self.finished.load(Ordering::Relaxed);
                wave.window = Some((std::time::Instant::now(), at));
                wave.reported = 0;
                self.window_end
                    .store(at + wave.workers.max(self.share), Ordering::Relaxed);
                self.window_wave.store(wave.id, Ordering::Relaxed);
            }
            return;
        }
        let Some((started, at)) = wave.window else {
            return;
        };
        if w.reported_in.get() != wave.id {
            w.reported_in.set(wave.id);
            wave.reported += 1;
        }
        if finished < at + wave.workers.max(self.share) || wave.reported < wave.workers {
            return;
        }
        // The window ended: the wave's throughput over it (the items finished read with the time).
        let now = std::time::Instant::now();
        let finished = self.finished.load(Ordering::Relaxed);
        let secs = now.duration_since(started).as_secs_f64();
        let rate = finished.saturating_sub(at) as f64 / secs.max(f64::MIN_POSITIVE);
        let workers = wave.workers;
        let add = if wave_gained(rate, wave.rate) && (self.more)() {
            self.left
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
                    (n > 0).then(|| n - n.min(workers))
                })
                .map_or(0, |n| n.min(workers))
        } else {
            0
        };
        self.window_end.store(usize::MAX, Ordering::Relaxed);
        self.window_wave.store(usize::MAX, Ordering::Relaxed);
        if add == 0 {
            wave.open = false;
            return;
        }
        wave.id += 1;
        wave.workers += add;
        wave.warming = add;
        wave.window = None;
        wave.rate = Some(rate);
        let id = wave.id;
        drop(wave);
        // (`open` only for a burst lent helpers, which runs in the pool's scope)
        if let Some(scope) = w.scope {
            for _ in 0..add {
                let started = crate::thread::Builder::new()
                    .name("slean-helper".into())
                    .spawn_scoped(scope, lent(move || self.run(Some(scope), true, id)));
                if started.is_err() {
                    // (the lent place goes back with the permits; the work runs on the others)
                    break;
                }
            }
        }
    }

    fn run<'b>(&'s self, scope: Option<crate::thread::Scope<'b, 's>>, helper: bool, wave: usize) {
        let w = Worker {
            scope,
            burst: self,
            helper,
            wave,
            finished_one: std::cell::Cell::new(false),
            reported_in: std::cell::Cell::new(usize::MAX),
        };
        (self.work)(&w);
    }
}

/// `work` on this thread and on the helpers the process's budget lends for `items` items of work
/// (at most `items - 1` helpers), each worker holding `bytes_per_worker` bytes (0: threads alone
/// count), which join as the burst's throughput rises (each item reported finished with
/// [`Worker::done`]); returns once every call returned. For work that shares its items through a
/// queue of its own.
pub fn spread_with_mem(
    items: usize,
    bytes_per_worker: u64,
    work: impl for<'a, 'b> Fn(&Worker<'a, 'b>) + Sync,
) {
    let permits = acquire_for_work(items, bytes_per_worker);
    run_spread(permits.helpers(), items, &|| true, &work);
}

/// [`spread_with_mem`] for work whose workers hold little memory.
pub fn spread(items: usize, work: impl for<'a, 'b> Fn(&Worker<'a, 'b>) + Sync) {
    spread_with_mem(items, 0, work)
}

/// [`spread_with_mem`] on `budget`, `headroom` the memory's room.
pub fn spread_on(
    budget: &Budget,
    items: usize,
    bytes_per_worker: u64,
    headroom: Option<u64>,
    work: impl for<'a, 'b> Fn(&Worker<'a, 'b>) + Sync,
) {
    let permits = budget.acquire(items, bytes_per_worker, headroom);
    run_spread(permits.helpers(), items, &|| true, &work);
}

/// `work` here, and on up to `helpers` threads started for it as the burst's throughput rises
/// ([`Burst`]) while `more` says the work has more for them. A helper keeps its heap when its part
/// is done: giving its free memory back then (`alloc::collect_all_free`) handed its emptied
/// segments to the heap of the thread that went on with the burst's results, which then ran 5 to
/// 8% slower (leanchecker's replay after a helper-decoded closure: 95 to 98.5 s of CPU, 89 s
/// without it, the same peak resident memory).
fn run_spread(
    helpers: usize,
    items: usize,
    more: &(dyn Fn() -> bool + Sync),
    work: &(dyn for<'a, 'b> Fn(&Worker<'a, 'b>) + Sync),
) {
    // The first wave: every thread lent, when the work has at most two items for each (a wave
    // takes each new worker's first item, then one more each to measure: the waves could not
    // measure one before the work ran out, and only kept its items waiting: a pack's compact
    // encoding decoded in 1.25 s on waves, 0.86 s at once, its encoding took 16.8 s, 7 s at once);
    // else the square root of them and the asking thread, at once (from the asking thread alone,
    // a burst of a few heavy items, a closure's modules decoded, spent most of its time doubling
    // up to the threads it gained from).
    let first = if items <= 2 * (helpers + 1) {
        helpers
    } else {
        (helpers + 1).isqrt().max(1) - 1
    };
    let burst = Burst {
        work,
        more,
        left: AtomicUsize::new(helpers - first),
        finished: AtomicUsize::new(0),
        share: items.div_ceil(budget()).min(items.isqrt()).max(1),
        window_end: AtomicUsize::new(usize::MAX),
        window_wave: AtomicUsize::new(usize::MAX),
        wave: Mutex::new(Wave {
            id: 0,
            workers: 1 + first,
            warming: 1 + first,
            window: None,
            reported: 0,
            rate: None,
            open: helpers > first,
        }),
    };
    if helpers == 0 {
        burst.run(None, false, 0);
    } else {
        let burst = &burst;
        crate::sync::scope(|s| {
            for _ in 0..first {
                let started = crate::thread::Builder::new()
                    .name("slean-helper".into())
                    .spawn_scoped(s, lent(move || burst.run(Some(s), true, 0)));
                if started.is_err() {
                    break;
                }
            }
            burst.run(Some(s), false, 0)
        });
    }
}

/// `f(i)` for each `i` below `n`, each worker holding `bytes_per_worker` bytes (0: threads alone
/// count), on this thread and the helpers the process's budget lends for them as the burst's
/// throughput rises ([`spread`]), each taking the next index; the results in order.
pub fn par_map_with_mem<R: Send>(
    n: usize,
    bytes_per_worker: u64,
    f: impl Fn(usize) -> R + Sync,
) -> Vec<R> {
    par_map_init_with_mem(n, bytes_per_worker, || (), |_, i| f(i))
}

/// [`par_map_with_mem`] for work whose workers hold little memory.
pub fn par_map<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    par_map_with_mem(n, 0, f)
}

/// [`par_map_with_mem`] with a state of each worker's own, made by `init` when the worker
/// starts (a decoder's builder) and passed to `f` for each index it takes.
pub fn par_map_init_with_mem<S, R: Send>(
    n: usize,
    bytes_per_worker: u64,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) -> R + Sync,
) -> Vec<R> {
    let permits = acquire_for_work(n, bytes_per_worker);
    run_map(permits.helpers(), n, init, f)
}

/// [`par_map_with_mem`] on `budget`, `headroom` the memory's room.
pub fn par_map_on<R: Send>(
    budget: &Budget,
    n: usize,
    bytes_per_worker: u64,
    headroom: Option<u64>,
    f: impl Fn(usize) -> R + Sync,
) -> Vec<R> {
    let permits = budget.acquire(n, bytes_per_worker, headroom);
    run_map(permits.helpers(), n, || (), |_, i| f(i))
}

/// `f` over `0..n` on this thread and up to `helpers` of the pool's, each worker with its own
/// state from `init`, the results in order.
fn run_map<S, R: Send>(
    helpers: usize,
    n: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) -> R + Sync,
) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::with_capacity(n));
    run_spread(helpers, n, &|| next.load(Ordering::Relaxed) < n, &|w| {
        let mut state = None;
        let mut got = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            let state = state.get_or_insert_with(&init);
            got.push((i, f(state, i)));
            w.done();
        }
        done.lock().unwrap_or_else(|e| e.into_inner()).extend(got);
    });
    let mut out: Vec<Option<R>> = (0..n).map(|_| None).collect();
    for (i, r) in done.into_inner().unwrap_or_else(|e| e.into_inner()) {
        out[i] = Some(r);
    }
    out.into_iter()
        .map(|r| r.expect("each index taken once"))
        .collect()
}

/// [`par_map`] for its effects.
pub fn par_for(n: usize, f: impl Fn(usize) + Sync) {
    par_map(n, f);
}

/// [`par_map_with_mem`] for its effects.
pub fn par_for_with_mem(n: usize, bytes_per_worker: u64, f: impl Fn(usize) + Sync) {
    par_map_with_mem(n, bytes_per_worker, f);
}

/// `(a(), b())`, `a` on a helper the process's budget lends while `b` runs on this thread, else
/// one after the other on this thread.
pub fn join<RA: Send, RB>(a: impl FnOnce() -> RA + Send, b: impl FnOnce() -> RB) -> (RA, RB) {
    join_on(process(), a, b)
}

/// [`join`] on `budget`.
pub fn join_on<RA: Send, RB>(
    budget: &Budget,
    a: impl FnOnce() -> RA + Send,
    b: impl FnOnce() -> RB,
) -> (RA, RB) {
    let permits = budget.acquire(2, 0, None);
    if permits.helpers() == 0 {
        let ra = a();
        return (ra, b());
    }
    crate::sync::scope(|s| {
        let ra = crate::thread::Builder::new()
            .name("slean-helper".into())
            .spawn_scoped(s, lent(a));
        let rb = b();
        let ra = ra
            .expect("a helper thread")
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ra, rb)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::AtomicUsize;

    /// spec 031 FR37, spec 010 FR71: `LEAN_NUM_THREADS` as Lean's runtime reads it (`atoi`, of glibc), else the
    /// processors.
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
            assert_eq!(threads_by(Some(text.as_ref())), threads, "{text:?}");
        }
        assert_eq!(threads_by(None) as usize, processors());
    }

    /// spec 010 FR58: a number of threads given late (`lean -j`, read after the process used its budget) holds from then
    /// on; one that a run was given in a process that others share holds for that run's threads and nobody else's, and is
    /// never more than the process has.
    #[test]
    fn a_number_of_threads_given_late_holds() {
        if !crate::goes_on_alone("concurrency::tests::a_number_of_threads_given_late_holds") {
            return;
        }
        let threads = || (budget(), share(), acquire_for_work(100, 0).helpers());
        assert_eq!(budget(), lean_num_threads().max(1) as usize);
        set_budget(6);
        assert_eq!(threads(), (6, 6, 5));
        keep_to(2);
        assert_eq!(threads(), (2, 2, 1));
        assert_eq!(capacity(100, 0), 2);
        assert!(acquire_worker().is_some());
        let others = crate::thread::spawn(threads).join().unwrap();
        assert_eq!(others, (6, 6, 5));
        keep_to(1);
        assert_eq!(threads(), (1, 1, 0));
        assert!(acquire_worker().is_none());
        keep_to(9);
        assert_eq!(threads(), (6, 6, 5));
        keep_to(0);
        set_budget(0);
        assert_eq!(threads(), (1, 1, 0));
        set_budget(u32::MAX as usize);
        assert_eq!(budget(), processors());
    }

    /// spec 010 FR58: a budget lends at most its threads less the asking one, and no more helpers
    /// than the items less the asking thread's, never waiting (what it lacks comes back as fewer
    /// helpers, possibly none); what the permits held goes back when they drop; a thread yielding
    /// lends its place until it returns.
    #[test]
    fn a_budget_lends_what_it_has_left_without_waiting() {
        let b = Budget::new(4);
        let a = b.acquire(3, 0, None);
        assert_eq!(a.helpers(), 2);
        let c = b.acquire(9, 0, None);
        assert_eq!(c.helpers(), 1, "one left of three");
        assert_eq!(
            b.acquire(2, 0, None).helpers(),
            0,
            "none left: the work runs inline"
        );
        drop(a);
        assert_eq!(b.taken(), 1);
        b.yielding(|| {
            assert_eq!(
                b.acquire(10, 0, None).helpers(),
                3,
                "two back and the yielding thread's"
            );
        });
        assert_eq!(b.taken(), 1);
        b.occupying(|| {
            assert_eq!(
                b.acquire(10, 0, None).helpers(),
                1,
                "a session's thread holds one"
            );
            b.occupying(|| b.occupying(|| assert_eq!(b.acquire(10, 0, None).helpers(), 0)));
        });
        drop(c);
        assert_eq!(b.taken(), 0);
        assert_eq!(
            b.acquire(1, 0, None).helpers(),
            0,
            "one item: the asking thread's alone"
        );
        let b = Budget::new(16);
        assert_eq!(
            b.acquire(100, 0, None).helpers(),
            15,
            "no session: the whole budget"
        );
        b.occupying(|| {
            assert_eq!(
                b.acquire(100, 0, None).helpers(),
                14,
                "a session: what it leaves"
            );
            b.occupying(|| {
                b.occupying(|| {
                    b.occupying(|| {
                        assert_eq!(b.share(), 4, "four sessions: a quarter each");
                        assert_eq!(b.acquire(100, 0, None).helpers(), 3);
                        b.resting(|| {
                            b.resting(|| {
                                assert_eq!(
                                    b.share(),
                                    8,
                                    "two wait for what one of the others makes"
                                );
                                assert_eq!(b.acquire(100, 0, None).helpers(), 7);
                            })
                        });
                        assert_eq!(b.share(), 4);
                    })
                })
            });
        });
        assert_eq!(b.share(), 16);
        assert_eq!(
            Budget::new(0).acquire(3, 0, None).helpers(),
            0,
            "a budget of one thread"
        );
    }

    /// spec 010 FR58: memory-heavy work gets no more workers than the memory's room holds, the
    /// asking thread's own worker included (at least that one: it runs inline); unknown room or
    /// workers holding nothing leave the threads alone to count.
    #[test]
    fn workers_holding_memory_get_what_the_room_holds() {
        let b = Budget::new(64);
        let gib = 1u64 << 30;
        assert_eq!(
            b.acquire(100, gib, Some(10 * gib)).helpers(),
            9,
            "ten workers fit"
        );
        assert_eq!(b.taken(), 0);
        assert_eq!(
            b.acquire(100, gib, Some(gib / 2)).helpers(),
            0,
            "inline when none fits"
        );
        assert_eq!(
            b.acquire(100, gib, None).helpers(),
            63,
            "unknown room: threads count"
        );
        assert_eq!(
            b.acquire(100, 0, Some(1)).helpers(),
            63,
            "no memory a worker"
        );
        assert_eq!(
            b.acquire(5, 1, Some(u64::MAX)).helpers(),
            4,
            "the items bound it"
        );
    }

    /// spec 010 FR58: threads asking at once never hold more helpers together than the budget's
    /// threads less one.
    #[test]
    fn helpers_asked_at_once_stay_within_the_budget() {
        let b = Arc::new(Budget::new(6));
        let high = Arc::new(AtomicUsize::new(0));
        let now = Arc::new(AtomicUsize::new(0));
        let ts: Vec<_> = (0..16)
            .map(|t| {
                let (b, high, now) = (b.clone(), high.clone(), now.clone());
                crate::thread::spawn(move || {
                    for k in 0..2000 {
                        let p = b.acquire(2 + (t + k) % 4, 0, None);
                        let held = now.fetch_add(p.helpers(), Ordering::SeqCst) + p.helpers();
                        high.fetch_max(held, Ordering::SeqCst);
                        now.fetch_sub(p.helpers(), Ordering::SeqCst);
                    }
                })
            })
            .collect();
        for t in ts {
            t.join().unwrap();
        }
        assert!(high.load(Ordering::SeqCst) <= 5);
        assert_eq!(b.taken(), 0);
    }

    /// spec 010 FR58: spread work gives each index's result once, in order, on the helpers the
    /// budget lends (the pool's, named `slean-pool-`) and the asking thread, at most as many
    /// threads at once as the memory's room holds workers; with no helper left it runs on the
    /// asking thread alone; a burst inside a burst does not wait for itself; a join runs both
    /// parts.
    #[test]
    fn spread_work_runs_each_index_once_within_its_threads() {
        let b = Budget::new(8);
        let running = AtomicUsize::new(0);
        let high = AtomicUsize::new(0);
        let out = par_map_on(&b, 200, 100, Some(300), |i| {
            let r = running.fetch_add(1, Ordering::SeqCst) + 1;
            high.fetch_max(r, Ordering::SeqCst);
            std::thread::sleep(std::time::Duration::from_micros(200));
            running.fetch_sub(1, Ordering::SeqCst);
            i * i
        });
        assert_eq!(out, (0..200).map(|i| i * i).collect::<Vec<_>>());
        assert!(high.load(Ordering::SeqCst) <= 3, "three workers' room");
        assert_eq!(b.taken(), 0);
        let me = std::thread::current().id();
        let full = Budget::new(1);
        let inline = par_map_on(&full, 5, 0, None, |_| std::thread::current().id() == me);
        assert!(
            inline.iter().all(|&on_me| on_me),
            "a full budget runs inline"
        );
        let nested = par_map_on(&b, 4, 0, None, |i| {
            par_map_on(&b, 4, 0, None, |j| i * 4 + j)
        });
        assert_eq!(nested.concat(), (0..16).collect::<Vec<_>>());
        let ours = par_map_on(&b, 64, 0, None, |_| {
            std::thread::sleep(std::time::Duration::from_micros(100));
            let t = std::thread::current();
            t.id() == me || t.name() == Some("slean-helper")
        });
        assert!(ours.iter().all(|&o| o), "the asking thread or the pool's");
        assert_eq!(join_on(&b, || 1, || 2), (1, 2));
        assert_eq!(
            join_on(&full, || "a", || "b"),
            ("a", "b"),
            "inline when full"
        );
        assert_eq!(b.taken(), 0);
    }

    /// spec 010 FR58: a burst's next wave of helpers starts only when the last one raised its
    /// throughput (the first always: nothing to compare with).
    #[test]
    fn a_wave_of_helpers_follows_only_a_gain() {
        assert!(wave_gained(10.0, None));
        assert!(wave_gained(10.0, Some(9.0)));
        assert!(!wave_gained(10.0, Some(10.0)), "no gain: no more helpers");
        assert!(!wave_gained(8.0, Some(10.0)));
    }

    /// spec 010 FR58: work that gains from every thread (items that only wait) takes the helpers
    /// the budget lends, in waves that double them; work that the asking thread finishes before a
    /// helper could take an item takes none.
    #[test]
    fn helpers_join_while_the_work_gains_from_them() {
        let b = Budget::new(16);
        let running = AtomicUsize::new(0);
        let high = AtomicUsize::new(0);
        let out = par_map_on(&b, 600, 0, None, |i| {
            let r = running.fetch_add(1, Ordering::SeqCst) + 1;
            high.fetch_max(r, Ordering::SeqCst);
            std::thread::sleep(std::time::Duration::from_millis(2));
            running.fetch_sub(1, Ordering::SeqCst);
            i
        });
        assert_eq!(out, (0..600).collect::<Vec<_>>());
        assert!(
            high.load(Ordering::SeqCst) >= 8,
            "waves of 1, 2, 4, 8: {high:?}"
        );
        assert!(high.load(Ordering::SeqCst) <= 16);
        let me = std::thread::current().id();
        let alone = par_map_on(&b, 1, 0, None, |_| std::thread::current().id() == me);
        assert_eq!(alone, vec![true], "one item: the asking thread's");
        assert_eq!(b.taken(), 0);
    }

    /// spec 010 FR58: a burst with at most two items for each thread lent starts them all at
    /// once (no wave could be measured before its work ran out); one with more starts the square
    /// root of them.
    #[test]
    fn a_burst_of_few_items_for_its_threads_starts_them_all() {
        let b = Budget::new(16);
        // How many of `n` items have begun when the first of them ends. Each waits until `all` have, for as long as a busy machine takes to
        // run a thread, so what's counted is the threads that the burst started, not those that the system had run by then.
        let begun = |n: usize, all: usize, wait: std::time::Duration| {
            let running = AtomicUsize::new(0);
            let when_one_ends = crate::sync::OnceLock::new();
            par_map_on(&b, n, 0, None, |_| {
                running.fetch_add(1, Ordering::SeqCst);
                let start = std::time::Instant::now();
                while running.load(Ordering::SeqCst) < all && start.elapsed() < wait {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                when_one_ends.get_or_init(|| running.load(Ordering::SeqCst));
            });
            when_one_ends.into_inner().unwrap()
        };
        let (minute, moment) = (
            std::time::Duration::from_secs(60),
            std::time::Duration::from_millis(100),
        );
        assert_eq!(
            begun(16, 16, minute),
            16,
            "an item for each thread: all at once"
        );
        assert_eq!(
            begun(32, 16, minute),
            16,
            "two items for each thread: all at once"
        );
        assert!(begun(33, 16, moment) <= 4, "more: the square root first");
        assert_eq!(b.taken(), 0);
    }

    /// spec 010 FR58: workers that share part of their memory get one for each of their own
    /// share past the shared part, and never fewer than the floor gives a small machine. The
    /// totals are what real machines of 8 to 64 GB report (their kernel keeps about 3%), and
    /// the memory is Lake's measured one (7.5 GiB shared, 1.7 GiB a module, one for each 4 GiB at
    /// least).
    #[test]
    fn workers_sharing_memory_get_what_the_room_past_the_shared_part_holds() {
        let m = WorkersMemory {
            shared: 15 << 29,
            each: 1740 << 20,
            never_fewer_than_one_per: 4 << 30,
        };
        let machine = |gb: u64| m.room((gb << 30) * 97 / 100);
        assert_eq!(machine(8), 1, "8 GB: as before");
        assert_eq!(machine(16), 4, "16 GB");
        assert_eq!(machine(24), 9, "24 GB");
        assert_eq!(machine(32), 13, "32 GB");
        assert_eq!(machine(64), 32, "64 GB");
        assert_eq!(m.room(0), 0, "nothing holds none; the callers keep one");
    }
}

//! spec 031 FR66, spec 044 FR1: slean's `lake build` runs its modules' `lean` as sessions of a
//! few long-lived worker processes (`lean --lake-worker`, slean-driver's lake_worker.rs), each
//! running up to [`AT_ONCE`] modules at a time, rather than in a process of its own each: a module's
//! command line, directory and the variables Lake sets for it go to a worker with room (a new one
//! while fewer than the build's [`count`] slots allow) as one JSON line, and its exit code and
//! outputs come back by its id. A worker that declines the request (its environment is not the one
//! the request needs, an option changes the process: native plugins run in processes of their own,
//! spec 044 FR12), dies or answers what is not an answer leaves the module to `lean` spawned as
//! before. Lake's output is the same either way. A module's `lean` also runs in a lane of the
//! machine's, which the builds running on it share (spec 031 FR104, [`machine_lanes`]).

#![forbid(unsafe_code)]

use slean_base::sync::{Condvar, Mutex};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, Ordering};

#[path = "machine_lanes.rs"]
mod machine_lanes;
#[path = "schedule.rs"]
pub mod schedule;

/// What a module's `lean` did: as `IO.Process.output` reports it.
#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub exit: u32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// spec 031 FR125: whether a signal ends the build ([`abandon`]).
static ENDING: AtomicBool = AtomicBool::new(false);

/// spec 031 FR125: the processes running the build's modules, by id: its workers, and each `lean`
/// it runs itself.
static MODULE_PROCESSES: Mutex<BTreeSet<u32>> = Mutex::new(BTreeSet::new());

/// One of [`MODULE_PROCESSES`], until it was waited for.
pub(crate) struct ModuleProcess(u32);

impl ModuleProcess {
    pub(crate) fn new(pid: u32) -> ModuleProcess {
        let mut all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        all.insert(pid);
        ModuleProcess(pid)
    }
}

impl Drop for ModuleProcess {
    fn drop(&mut self) {
        let mut all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        all.remove(&self.0);
    }
}

/// The file a module's command line `args` builds.
pub(crate) fn module_file(args: &[String]) -> &str {
    let file = args.iter().find(|a| a.ends_with(".lean"));
    file.map_or("", String::as_str)
}

/// spec 044 FR41: what a module's run gave whose worker died: it is not run again, since it had changed
/// something outside.
fn not_again() -> Ran {
    let why = "slean: the process this module's run was in ended, after the run had changed files, started programs or used the network: it is not run again in this build";
    Ran {
        exit: 1,
        stdout: Vec::new(),
        stderr: why.as_bytes().to_vec(),
    }
}

/// spec 031 FR125: a signal ends the build: from now on it starts nothing ([`wait_if_ending`]), and
/// the processes running its modules are killed. Called once more right before the process ends,
/// for one that was starting.
#[cfg(unix)]
pub fn abandon() {
    use nix::sys::signal::{Signal, kill};
    ENDING.store(true, Ordering::Release);
    let all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
    for &pid in all.iter() {
        let _ = kill(nix::unistd::Pid::from_raw(pid as i32), Signal::SIGKILL);
    }
}

/// Whether the calling thread is to start nothing more: the build ends, and doesn't wait for what this thread does (spec 044
/// FR51).
fn starts_nothing() -> bool {
    ENDING.load(Ordering::Acquire) && !slean_rt::runs::goes_to_its_end()
}

/// spec 031 FR125: where a thread of the build about to start a module or a process stays once a
/// signal ends the build, until the process does: a module waiting for a runner, one that a
/// finishing module releases, one whose worker died of the same signal (the terminal's Ctrl-C),
/// which would run in a `lean` of its own.
fn wait_if_ending() {
    while starts_nothing() {
        std::thread::park();
    }
}

/// spec 031 FR66: ends every worker once it answered what it runs, waits for it, and starts no
/// more: the build's end (`lake`'s main returning, or `IO.Process.exit`), so that no worker outlives
/// the build and the build's resource usage includes its workers'.
pub fn shutdown() {
    lean_runner::wait_for_modules();
    muxed::shutdown();
}

/// spec 044 DEC-8 / spec 031 FR66: dedicated OS runner pool for `Kind::Lean` module builds, so
/// Lake jobs waiting for a slot or running an in-process `lean` session never hold a `TaskManager`
/// worker (preventing pool starvation deadlocks at any `LEAN_NUM_THREADS >= 1`). A runner's module
/// takes one of the build's slots ([`Slot`]) as a `lean` a job runs itself does.
mod lean_runner {
    use super::{Asker, Kind, Slot, count};
    use slean_base::sync::{Condvar, Mutex};
    use std::cmp::Ordering;
    use std::collections::BinaryHeap;

    type Job = Box<dyn FnOnce() + Send + 'static>;

    struct Entry {
        priority: u32,
        seq: u64,
        job: Job,
    }

    impl PartialEq for Entry {
        fn eq(&self, other: &Self) -> bool {
            self.priority == other.priority && self.seq == other.seq
        }
    }
    impl Eq for Entry {}
    impl PartialOrd for Entry {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }
    impl Ord for Entry {
        fn cmp(&self, other: &Self) -> Ordering {
            self.priority
                .cmp(&other.priority)
                .then_with(|| other.seq.cmp(&self.seq))
        }
    }

    struct State {
        shutdown: bool,
        seq: u64,
        spawned: usize,
        busy: usize,
        /// How many of the busy ones run a job: the others free what modules left.
        at_work: usize,
        queue: BinaryHeap<Entry>,
        threads: Vec<slean_base::thread::JoinHandle<()>>,
    }

    static STATE: Mutex<State> = Mutex::new(State {
        shutdown: false,
        seq: 0,
        spawned: 0,
        busy: 0,
        at_work: 0,
        queue: BinaryHeap::new(),
        threads: Vec::new(),
    });
    static WAKE: Condvar = Condvar::new();

    thread_local! {
        static ON_RUNNER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        /// The slot of this runner's module, while it has one.
        static SLOT: std::cell::RefCell<Option<Slot>> = const { std::cell::RefCell::new(None) };
    }

    /// The calling runner has a slot ([`SLOT`]), until this is dropped.
    struct HasSlot;

    impl HasSlot {
        fn take(priority: u32) -> HasSlot {
            SLOT.set(Some(Slot::take(Kind::Lean, priority, Asker::Runner)));
            HasSlot
        }
    }

    impl Drop for HasSlot {
        fn drop(&mut self) {
            drop(SLOT.take());
        }
    }

    /// spec 031 FR144: the calling runner's module gives its slot back, and waits for its turn.
    pub(super) fn takes_another_slot() {
        drop(SLOT.take());
        let priority = super::schedule::current();
        SLOT.set(Some(Slot::take(Kind::Lean, priority, Asker::Runner)));
    }

    /// Whether the current thread is one of [`lean_runner`]'s dedicated `Kind::Lean` slots.
    pub(super) fn on_runner() -> bool {
        ON_RUNNER.with(|c| c.get())
    }

    /// Enqueues `job` to run on one of at most `count()` dedicated `Kind::Lean` runner threads,
    /// prioritized by `priority` (highest first, FIFO among equals). Returns immediately without
    /// blocking the caller's `TaskManager` worker.
    pub(super) fn enqueue(priority: u32, job: Job) {
        let limit = count().max(1);
        let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let seq = st.seq;
        st.seq += 1;
        st.queue.push(Entry { priority, seq, job });
        // Spawn a new runner lazily while demand exceeds idle runners and we are under `count()`.
        let idle = st.spawned.saturating_sub(st.busy);
        if st.queue.len() > idle && st.spawned < limit && !st.shutdown {
            st.spawned += 1;
            let idx = st.spawned;
            let name = format!("lake-lean-{idx}");
            match slean_rt::init::spawn_lean_thread_unbound(Some(&name), worker_loop) {
                Ok(h) => st.threads.push(h),
                Err(_) => {
                    st.spawned -= 1;
                    // Fallback: run directly on a fresh standard thread if `spawn_lean_thread` failed.
                    if let Some(e) = st.queue.pop() {
                        drop(st);
                        (e.job)();
                        return;
                    }
                }
            }
        }
        WAKE.notify_one();
    }

    fn worker_loop() {
        let state = || STATE.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            let first = {
                let mut st = state();
                loop {
                    if let Some(e) = st.queue.peek() {
                        break e.priority;
                    }
                    if st.shutdown {
                        st.spawned = st.spawned.saturating_sub(1);
                        WAKE.notify_all();
                        return;
                    }
                    st = WAKE.wait(st).unwrap_or_else(|e| e.into_inner());
                }
            };
            // The slot first: the module that then runs is the first one when it may start.
            let _slot = HasSlot::take(first);
            let entry = {
                let mut st = state();
                let e = st.queue.pop();
                st.busy += usize::from(e.is_some());
                st.at_work += usize::from(e.is_some());
                e
            };
            let Some(entry) = entry else {
                continue; // another runner took it
            };
            struct RunnerGuard;
            impl Drop for RunnerGuard {
                fn drop(&mut self) {
                    let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
                    st.busy = st.busy.saturating_sub(1);
                }
            }
            struct AtWork;
            impl Drop for AtWork {
                fn drop(&mut self) {
                    ON_RUNNER.with(|c| c.set(false));
                    let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
                    st.at_work = st.at_work.saturating_sub(1);
                    if st.shutdown {
                        WAKE.notify_all();
                    }
                }
            }
            ON_RUNNER.with(|c| c.set(true));
            let _guard = RunnerGuard;
            let at_work = AtWork;
            super::wait_if_ending();
            (entry.job)();
            drop(at_work);
            // (not at the build's end: the process's end frees everything)
            if let Some((_, after)) = super::IN_PROCESS.get() {
                while !state().shutdown && after() {}
            }
        }
    }

    /// The build's end: once the modules that are queued or run have run, and no thread takes another.
    pub(super) fn wait_for_modules() {
        let threads = {
            let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
            st.shutdown = true;
            WAKE.notify_all();
            std::mem::take(&mut st.threads)
        };
        if slean_rt::ending::is_work_done() {
            // spec 044 FR53: (one that frees what a module left goes with the process; and what is queued once all have left, by
            // code that goes on beside one that exits, is nobody's to run)
            let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
            while st.at_work > 0 || !(st.queue.is_empty() || st.spawned == 0) {
                st = WAKE.wait(st).unwrap_or_else(|e| e.into_inner());
            }
            // (a handle that is dropped waits for a thread past its work)
            std::mem::forget(threads);
            return;
        }
        for h in threads {
            let _ = h.join();
        }
        let mut st = STATE.lock().unwrap_or_else(|e| e.into_inner());
        st.shutdown = false;
        st.spawned = 0;
        st.busy = 0;
    }
}

/// spec 044 DEC-8: enqueues a module build onto `lake_workers`'s dedicated `Kind::Lean` runner
/// pool (bounded to `count()` threads, prioritized by `priority`), returning immediately so the
/// calling `TaskManager` worker is never blocked waiting for a slot or running an in-process
/// `lean` session.
pub fn enqueue_lean_job(priority: u32, job: impl FnOnce() + Send + 'static) {
    lean_runner::enqueue(priority, Box::new(job));
}

/// The build's processes of one kind running at once ([`Slot`]): at most `n`, the waiting asker with
/// the highest priority taking the next free slot, the first to ask among equals. For
/// [`Kind::Lean`], every module the build runs, whatever runs it: a session of this process or of a
/// worker, a `lean` of its own.
struct Slots {
    /// The slots asked for so far (granted or waiting), each asker's turn among equals.
    next: u64,
    /// The slots granted and not yet freed.
    running: u64,
    /// Those of them granted to jobs ([`Asker::Job`]), whose `lean` is a process.
    jobs: u64,
    /// spec 031 FR144: how many may run at once since the system refused one of them a thread or its process ([`refused`]); `u64::MAX`: as many
    /// as there are slots.
    at_most: u64,
    /// How often that was made less, and how many of those that began after the last time have ended.
    made_less: u64,
    ended: u64,
    /// The askers waiting: their priority ([`schedule::current`], 0 for other processes than
    /// modules' `lean`) and turn, the highest priority first, the earliest turn among equals.
    waiting: std::collections::BinaryHeap<(u32, std::cmp::Reverse<u64>)>,
}

/// spec 031 FR66: the kinds of the build's external processes, each with slots of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A module's `lean`, whatever runs it: [`count`] slots.
    Lean = 0,
    /// The others (the C compiler, the linker, `git`, `curl`…): [`threads`] slots.
    Other = 1,
}

impl Kind {
    /// The kind of a process running `cmd`.
    pub fn of(cmd: &str) -> Kind {
        if std::path::Path::new(cmd).file_name() == Some(std::ffi::OsStr::new("lean")) {
            Kind::Lean
        } else {
            Kind::Other
        }
    }

    /// How many of its processes run at once.
    fn slots(self) -> usize {
        match self {
            Kind::Lean => count(),
            Kind::Other => threads(),
        }
    }
}

static SLOTS: [Mutex<Slots>; 2] = [
    Mutex::new(Slots {
        next: 0,
        running: 0,
        jobs: 0,
        at_most: u64::MAX,
        made_less: 0,
        ended: 0,
        waiting: std::collections::BinaryHeap::new(),
    }),
    Mutex::new(Slots {
        next: 0,
        running: 0,
        jobs: 0,
        at_most: u64::MAX,
        made_less: 0,
        ended: 0,
        waiting: std::collections::BinaryHeap::new(),
    }),
];
static SLOT_FREED: [Condvar; 2] = [Condvar::new(), Condvar::new()];

/// Who asks for a slot.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asker {
    /// A thread of [`lean_runner`]'s: waiting, it holds nothing another needs.
    Runner,
    /// A job on a thread of the task manager's, or another thread.
    Job {
        /// Whether it holds, while it waits, a worker the queued tasks need (spec 010 FR47: as many
        /// were lent as may be).
        holds_worker: bool,
    },
}

/// spec 031 FR66: one of the build's slots of a kind, until dropped, and for a module's `lean` a
/// lane of the machine's, which the builds running on it share (spec 031 FR104).
struct Slot {
    kind: Kind,
    asker: Asker,
    lane: Option<machine_lanes::Lane<'static>>,
}

impl Slot {
    /// A slot of `kind`, once one is free and no asker of a higher `priority`, nor an earlier one
    /// among equals, waits. A job that holds a worker the queued tasks need waits for the other
    /// jobs' processes only: the modules running as sessions of this process may need that worker to
    /// end.
    fn take(kind: Kind, priority: u32, asker: Asker) -> Slot {
        let (slots, freed) = (&SLOTS[kind as usize], &SLOT_FREED[kind as usize]);
        let n = kind.slots() as u64;
        let mut s = slots.lock().unwrap_or_else(|e| e.into_inner());
        let me = (priority, std::cmp::Reverse(s.next));
        s.next += 1;
        let holds_worker = kind == Kind::Lean && asker == (Asker::Job { holds_worker: true });
        if holds_worker {
            while s.jobs >= n.min(s.at_most) {
                s = freed.wait(s).unwrap_or_else(|e| e.into_inner());
            }
        } else {
            s.waiting.push(me);
            while s.running >= n.min(s.at_most) || s.waiting.peek() != Some(&me) {
                s = freed.wait(s).unwrap_or_else(|e| e.into_inner());
            }
            s.waiting.pop();
        }
        s.running += 1;
        s.jobs += u64::from(asker != Asker::Runner);
        if kind == Kind::Lean {
            BEGAN.set(Some(Began {
                made_less: s.made_less,
                waits_for_jobs_alone: holds_worker,
            }));
        }
        // The next asker may take a slot still free.
        freed.notify_all();
        drop(s);
        let lane = match kind {
            // (the sessions of this process hold lanes too)
            Kind::Lean if holds_worker => machine().and_then(|m| m.try_acquire()),
            Kind::Lean => machine().map(|m| m.acquire()),
            Kind::Other => None,
        };
        Slot { kind, asker, lane }
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        // The lane first: the slot's next holder asks for one.
        drop(self.lane.take());
        let mut s = SLOTS[self.kind as usize]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        s.running -= 1;
        s.jobs -= u64::from(self.asker != Asker::Runner);
        // (a build that met the limit once isn't held back for good. Those that began before say nothing of the new number: where one may run at once, one
        // that began after that has to end before two may)
        let since =
            self.kind == Kind::Lean && BEGAN.take().is_some_and(|b| b.made_less == s.made_less);
        if since && s.at_most != u64::MAX {
            s.ended += 1;
            if s.ended >= s.at_most {
                s.ended = 0;
                s.at_most += (s.at_most / 4).max(1);
                if s.at_most >= count() as u64 {
                    s.at_most = u64::MAX;
                }
            }
        }
        SLOT_FREED[self.kind as usize].notify_all();
    }
}

/// spec 031 FR66: runs `f`, which runs one of the build's processes of the kind `kind` (a module's
/// `lean`, or the C compiler, `git`, `curl`…) and waits for it, in one of that kind's slots
/// ([`Slot`]), granted in the order they are asked for (a module's `lean` by its priority first,
/// FR115: [`schedule::with_priority`]), while the task manager lends the queued tasks another
/// worker (spec 010 FR47, at most `LEAN_NUM_THREADS` at once). Lake runs its jobs, their processes
/// included, in the task manager's `LEAN_NUM_THREADS` workers, which bounded the processes running
/// at once; but a job waiting for its process held its worker, so with every worker waiting for a
/// module, the jobs that replay the dependencies' traces and find the remaining modules waited for
/// whole modules to end (cslib: the replays of the Mathlib modules its critical path imports ran
/// 25 s after its first modules; built first, they left its modules 47 s instead of 77 s). A
/// module's `lean` waits for no other kind of process: modules waited behind C compilations of
/// minutes that held every slot (LeanCert: 1-second modules waited 324 s behind
/// `Mathlib.Tactic.Widget.StringDiagram:c.o`).
pub(crate) fn with_slot<R>(kind: Kind, f: impl FnOnce() -> R) -> R {
    // A `Kind::Lean` job running on `lean_runner` already owns its slot and machine lane without
    // occupying a `TaskManager` worker (spec 044 DEC-8).
    if kind == Kind::Lean && lean_runner::on_runner() {
        wait_if_ending();
        return f();
    }
    slean_rt::task::blocking_told(|holds_worker| {
        let priority = match kind {
            Kind::Lean => schedule::current(),
            Kind::Other => 0,
        };
        let _slot = loop {
            let slot = Slot::take(kind, priority, Asker::Job { holds_worker });
            if !starts_nothing() {
                break slot;
            }
            // (somebody whom the build's end waits for may need it)
            drop(slot);
            wait_if_ending();
        };
        f()
    })
}

/// How it was as a module got its slot.
#[derive(Clone, Copy)]
struct Began {
    /// How often fewer modules had been allowed ([`Slots::made_less`]).
    made_less: u64,
    /// Whether it waits for the other jobs' processes alone ([`Slot::take`]): the sessions of this process may need its worker to end.
    waits_for_jobs_alone: bool,
}

thread_local! {
    /// Of the module that this thread runs; none once it was refused.
    static BEGAN: std::cell::Cell<Option<Began>> = const { std::cell::Cell::new(None) };
}

/// spec 031 FR144: the system refused the module that this thread runs a thread, or its process, beside those that run now: from now on half as many
/// run at once. (Not once more for each that had begun before that.) `false` where it began as the only one, or as the only one that it may wait for: then
/// nobody's end would help it.
fn refused() -> bool {
    let mut s = SLOTS[Kind::Lean as usize]
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let began = BEGAN.take();
    if began.is_some_and(|b| b.made_less < s.made_less) {
        return true;
    }
    let others = match began.is_some_and(|b| b.waits_for_jobs_alone) {
        true => s.jobs,
        false => s.running,
    };
    if s.at_most == 1 && others <= 1 {
        return false;
    }
    s.at_most = (s.at_most.min(s.running) / 2).max(1);
    s.made_less += 1;
    s.ended = 0;
    slean_base::logln!(
        "lake-worker",
        "the system refuses a module a thread or a process beside {} others: {} at once",
        s.running.saturating_sub(1),
        s.at_most
    );
    true
}

/// spec 031 FR144: [`with_slot`] for a process of its own that runs a module. `f` gives `Err` where the system refused that a thread, or the process
/// itself, before it had changed anything: it runs again once there's a slot among fewer. What it gave the last time, if it ran alone then.
pub(crate) fn with_slot_again<R>(kind: Kind, mut f: impl FnMut() -> Result<R, R>) -> R {
    loop {
        let (r, again) = with_slot(kind, || match f() {
            Ok(r) => (r, false),
            Err(r) => (r, kind == Kind::Lean && refused()),
        });
        if !again {
            return r;
        }
        if lean_runner::on_runner() {
            lean_runner::takes_another_slot();
        }
    }
}

/// How many modules may run at once ([`Slots::at_most`]).
#[cfg(test)]
pub fn at_most() -> u64 {
    let s = SLOTS[Kind::Lean as usize].lock();
    s.unwrap_or_else(|e| e.into_inner()).at_most
}

/// spec 031 FR104: the machine's lanes, which this build shares with the slean builds running
/// beside it ([`machine_lanes`]): [`machine_count`] of them, the builds registered under
/// in a cache of their own ([`slean_base::Cache::Lanes`]); `None` for a user without a home. Tests register in a
/// directory of their own, with memory without end (admitting every lane).
fn machine() -> Option<&'static machine_lanes::MachineLanes> {
    static MACHINE: slean_base::sync::OnceLock<Option<machine_lanes::MachineLanes>> =
        slean_base::sync::OnceLock::new();
    MACHINE
        .get_or_init(|| {
            #[cfg(not(test))]
            let (dir, available): (_, fn() -> u64) =
                (slean_base::Cache::Lanes.dir()?, slean_base::mem::available);
            #[cfg(test)]
            let (dir, available): (_, fn() -> u64) = (
                std::env::temp_dir().join(format!("slean-lake-lanes-{}", std::process::id())),
                || u64::MAX,
            );
            machine_lanes::MachineLanes::open(&dir, machine_count(), available)
        })
        .as_ref()
}

/// How many slots of `kind` were asked for so far (granted or waiting).
#[cfg(test)]
pub fn slots_asked(kind: Kind) -> u64 {
    SLOTS[kind as usize]
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .next
}

/// As many as `lean` would use threads: the process's thread budget (spec 010 FR58: a `-j`
/// option, else `LEAN_NUM_THREADS`, else the processors).
pub fn threads() -> usize {
    slean_base::concurrency::budget()
}

/// spec 010 FR58: what a build's modules hold, measured on cold builds of Mathlib. The imports
/// every session shares are there however many modules run, and so are the imports a worker
/// process holds again once a build passes its budget (spec 044 FR35); together they are most
/// of a small machine's peak, which the files running at once only add to. The count leaves
/// 7.5 GiB for that shared part and 1.7 GiB for each module past it, and a machine never gets
/// fewer than one module for each 4 GiB, which is what it got before. Sixteen GB then runs four
/// files at once and 32 GB thirteen. Counting 4 GiB a module alone ran seven files at once on
/// a 32 GB machine with sixteen cores; counting five files into 16 GB put its peak a little
/// past what such a machine can give a build.
const MODULE_MEMORY: slean_base::concurrency::WorkersMemory =
    slean_base::concurrency::WorkersMemory {
        shared: 15 << 29,
        each: 1740 << 20,
        never_fewer_than_one_per: 4 << 30,
    };

/// How many modules a build runs at once in its workers: as many as the process's thread budget
/// and its memory's room for [`MODULE_MEMORY`] allow (spec 010 FR58); its workers are
/// `ceil(count / AT_ONCE)`.
pub fn count() -> usize {
    slean_base::concurrency::capacity_sharing(usize::MAX, MODULE_MEMORY)
}

/// spec 031 FR104: the machine's lanes, the same for every build on it: one per processor, and at
/// most what its memory holds by [`MODULE_MEMORY`] (spec 010 FR58).
pub fn machine_count() -> usize {
    slean_base::concurrency::machine_capacity_sharing(MODULE_MEMORY)
}

/// spec 044 FR35: the build's memory budget (MiB): half the machine's memory (its cgroup's limit
/// when less), at least 4 GiB, shared by the Lake process's own sessions and its workers. A module
/// runs as a session of the Lake process while the two hold less ([`build_anon_mib`]); a worker
/// gets, as it starts, what they leave ([`worker_budget_mib`]). Each had half the machine before:
/// a Lake process grown to its half started workers budgeted for the other half, and filled the
/// machine (an OpenAI BSD build: 140 GiB resident and 98 GiB swapped out on a 313 GiB host).
pub fn build_budget_mib() -> u64 {
    (mem_total_mib() / 2).max(4096)
}

/// spec 044 FR35: the anonymous memory, resident or swapped out (MiB), the Lake process and the
/// processes running its modules hold ([`MODULE_PROCESSES`]: its workers, each `lean` of its own).
pub fn build_anon_mib() -> u64 {
    let all: Vec<u32> = {
        let all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        all.iter().copied().collect()
    };
    let of = |pid| slean_base::mem::held_by(pid).map(|h| h.own);
    let held: u64 = all.into_iter().filter_map(of).sum();
    (slean_base::mem::held().own + held) >> 20
}

/// spec 044 FR35: the anonymous memory (MiB) past which a worker starting now retires after an
/// answer: what the build's `budget` leaves past what is `held` ([`build_anon_mib`]), shared
/// among the `slots` workers left to start, at least 4 GiB (a worker holds up to
/// [`AT_ONCE`] modules' sessions and what ended sessions left, spec 044 OQ2);
/// `SLEAN_TUNE=lake-worker-rss-mib` sets it.
pub fn worker_budget_mib(budget: u64, held: u64, slots: usize) -> u64 {
    slean_base::tune::<u64>("lake-worker-rss-mib")
        .unwrap_or_else(|| (budget.saturating_sub(held) / slots.max(1) as u64).max(4096))
}

/// The machine's memory in MiB (or the process's cgroup limit when less).
fn mem_total_mib() -> u64 {
    slean_base::mem::total() >> 20
}

/// spec 044 FR1: how many modules a worker runs at a time, as sessions of its process.
pub const AT_ONCE: usize = 8;

/// What became of a module's run as a session of this process.
pub enum Here {
    Ran(Ran),
    /// spec 044 FR48: it needs a process of its own, and starts over there: here it changed nothing.
    Left,
}

/// spec 044 DEC-8: hook installed by the multi-call `slean` driver to run eligible module builds
/// directly as in-process sessions inside `lake` (zero worker subprocesses, zero JSON pipes); the
/// last argument is where the run's effects are noted (spec 044 FR41).
pub type InProcessRunner =
    fn(&str, &[String], &[(String, String)], Option<&slean_rt::runs::Run>) -> Option<Here>;

static IN_PROCESS: slean_base::sync::OnceLock<(InProcessRunner, fn() -> bool)> =
    slean_base::sync::OnceLock::new();

/// Installs the in-process session runner for `lake` builds (spec 044 DEC-8), and what its thread does
/// `after` each module, for as long as that says there is more: when the modules that wait for this one can
/// run, and before its slot is free (spec 044 FR47).
pub fn set_in_process_runner(f: InProcessRunner, after: fn() -> bool) {
    let _ = IN_PROCESS.set((f, after));
}

thread_local! {
    static OUT_OF_PROCESS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `f`, its `lean` runs ([`run`]) in other processes than this one (spec 044 FR29: a module's C
/// compiled by its `:c`, whose job holds a thread of this process while it waits for a slot).
pub fn out_of_process<R>(f: impl FnOnce() -> R) -> R {
    let was = OUT_OF_PROCESS.with(|c| c.replace(true));
    let r = f();
    OUT_OF_PROCESS.with(|c| c.set(was));
    r
}

/// `lean args` (the module's command line) with the variables `env` set, run as a session of this
/// process (spec 044 DEC-8) or of a worker; `None` when the caller must spawn `lean` itself:
/// another `lean` or environment than the workers', no worker could start, or the worker declined,
/// died or answered wrongly before the module's run had changed anything outside (spec 044 FR41);
/// and a module that needs a process of its own (FR48).
pub fn run(lean: &str, args: &[String], env: &[(&str, String)]) -> Option<Ran> {
    use slean_rt::runs::Before;
    let file = module_file(args);
    match slean_rt::runs::before(file) {
        // as its `lean` ends
        Some(Before::Crashed(signal)) => {
            return Some(Ran {
                exit: 128 + signal.unsigned_abs(),
                stdout: Vec::new(),
                stderr: Vec::new(),
            });
        }
        Some(Before::Changed) => return Some(not_again()),
        Some(Before::Suspect) => {
            slean_base::logln!(
                "own-process",
                "{file}: it was running when its process broke"
            );
            return None;
        }
        None => {}
    }
    let text = std::fs::read_to_string(file).ok();
    if let Some(name) = text.and_then(|text| slean_base::own_process::named_in(&text)) {
        slean_base::logln!("own-process", "{file}: it names {name}");
        return None;
    }
    if slean_rt::runs::needs_own_process(args) {
        slean_base::logln!("own-process", "{file}: its last run needed one");
        return None;
    }
    let env: Vec<(String, String)> = env
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect();
    with_slot(Kind::Lean, || {
        let note = slean_rt::runs::own_process_note(args);
        let noted = slean_rt::runs::run(file, note.as_deref());
        let noted = noted.as_ref();
        if !OUT_OF_PROCESS.with(|c| c.get())
            && let Some((runner, _)) = IN_PROCESS.get()
            // spec 010 FR58: the session's thread holds a place in the process's thread budget,
            // which the helpers of the sessions running beside it leave room for.
            && let Some(here) =
                slean_base::concurrency::occupying(|| runner(lean, args, &env, noted))
        {
            return match here {
                Here::Ran(ran) => Some(ran),
                Here::Left => None,
            };
        }
        muxed::run(lean, args, &env, noted, count(), AT_ONCE).or_else(|| {
            let broken = noted.is_some_and(|run| run.had_effects());
            broken.then(not_again)
        })
    })
}

/// A request's line: `{"id", "argv", "cwd", "env": [[name, value], ...], "run"}`, the last where
/// the run's effects are noted (spec 044 FR41), or null.
pub fn request(
    id: u64,
    args: &[String],
    cwd: &str,
    env: &[(String, String)],
    run: Option<usize>,
) -> String {
    let env: Vec<[&str; 2]> = env.iter().map(|(k, v)| [k.as_str(), v.as_str()]).collect();
    serde_json::json!({"id": id, "argv": args, "cwd": cwd, "env": env, "run": run}).to_string()
}

enum Exchange {
    /// What the module's `lean` did, and whether the worker ends now.
    Ran(Ran, bool),
    Declined,
    Broken,
}

/// An answer's line, for the request `id`.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    /// The exit code, the lengths of the outputs that follow, and whether the worker retires after
    /// this answer (its memory budget is spent).
    Ran {
        exit: u32,
        stdout: usize,
        stderr: usize,
        retire: bool,
    },
    Declined,
}

/// The answer `line` gives to the request `id`; `None` for what is not one.
pub fn answer(line: &str, id: u64) -> Option<Answer> {
    let v: serde_json::Value = serde_json::from_str(line).ok()?;
    if v.get("id")?.as_u64()? != id {
        return None;
    }
    if v.get("declined").is_some() {
        return Some(Answer::Declined);
    }
    let len = |k: &str| v.get(k)?.as_u64().map(|n| n as usize);
    Some(Answer::Ran {
        exit: u32::try_from(v.get("exit")?.as_i64()?).ok()?,
        stdout: len("stdout")?,
        stderr: len("stderr")?,
        retire: v.get("retire").and_then(serde_json::Value::as_bool) == Some(true),
    })
}

/// spec 044 FR1: workers that run up to `at_once` modules at a time each, every module a session
/// of the worker's process: a request goes
/// to a worker with room (a new one while fewer than the build's slots allow), and its answer comes
/// back by its id, read by the worker's reader thread, in the order the sessions end. A worker that
/// says it retires (its memory budget spent) takes no more requests and ends once it answered its
/// last.
mod muxed {
    use super::{Exchange, Ran, answer, request};
    use slean_base::sync::{Arc, Condvar, Mutex, mpsc};
    use std::collections::HashMap;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    struct Muxed {
        child: Mutex<Child>,
        /// spec 031 FR125: until the worker was waited for.
        running: Mutex<Option<super::ModuleProcess>>,
        stdin: Mutex<Option<ChildStdin>>,
        /// The requests not answered yet, each with where its answer goes; `None` once nobody reads the
        /// worker's answers any more.
        pending: Mutex<Option<HashMap<u64, mpsc::Sender<Exchange>>>>,
        in_flight: AtomicUsize,
        /// It retires or broke: no more requests.
        draining: AtomicBool,
    }

    #[derive(Default)]
    struct Pool {
        with: Option<(String, Vec<(String, String)>)>,
        workers: Vec<Arc<Muxed>>,
        next_id: u64,
        unavailable: bool,
    }

    static POOL: Mutex<Option<Pool>> = Mutex::new(None);

    /// Whether this build's `lean` has the worker: slean-driver runs `--lake-worker` with slean's
    /// runtime on Linux only. Elsewhere each module runs in a `lean` of its own from the start,
    /// as when a worker declines. GitHub #2: on macOS every `lake build` asked a worker of a `lean`
    /// that has none, which printed its usage.
    const WORKERS: bool = cfg!(target_os = "linux");

    #[cfg(test)]
    mod tests {
        /// spec 031 FR66: a `lean` that is no worker (one that answers anything but `ready`:
        /// nothing, its usage, `unsupported`) leaves each module to a `lean` of its own; off Linux
        /// none is asked (GitHub #2).
        #[test]
        fn a_lean_that_is_no_worker_runs_each_module_by_itself() {
            assert_eq!(super::WORKERS, cfg!(target_os = "linux"));
            for not_a_worker in ["true", "echo", "/nonexistent/lean"] {
                assert!(
                    super::start(not_a_worker, &[], 64, 1).is_none(),
                    "{not_a_worker}"
                );
            }
        }
    }
    static ROOM: Condvar = Condvar::new();

    fn lock<T>(m: &Mutex<T>) -> slean_base::sync::MutexGuard<'_, T> {
        m.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The module's `lean` run in a worker (`None`: declined, or no worker, and the build runs
    /// `lean` itself); `slots` the build's, `at_once` each worker's.
    pub(super) fn run(
        lean: &str,
        args: &[String],
        env: &[(String, String)],
        noted: Option<&slean_rt::runs::Run>,
        slots: usize,
        at_once: usize,
    ) -> Option<Ran> {
        // (a directory that is gone is no worker's to run in)
        let cwd = std::env::current_dir().ok()?;
        // (a worker has what all runs are given alike: spec 017 FR88's name is each run's own)
        let is_a_run_s =
            |(name, _): &&(String, String)| *name == slean_base::env::SLEAN_INTERNAL_MADE_AT.name;
        let of_all: Vec<_> = env.iter().filter(|v| !is_a_run_s(v)).cloned().collect();
        let place = checkout(lean, &of_all, slots.div_ceil(at_once).max(1), at_once)?;
        let (w, id) = (&place.worker, place.id);
        let (tx, rx) = mpsc::channel();
        let read = lock(&w.pending)
            .as_mut()
            .map(|p| p.insert(id, tx))
            .is_some();
        let run = noted.map(|run| run.index());
        let req = request(id, args, &cwd.to_string_lossy(), env, run);
        let send = || {
            let mut stdin = lock(&w.stdin);
            let s = stdin.as_mut()?;
            writeln!(s, "{req}").and_then(|()| s.flush()).ok()
        };
        let exchange = if read && send().is_some() {
            rx.recv().unwrap_or(Exchange::Broken)
        } else {
            Exchange::Broken
        };
        match exchange {
            Exchange::Ran(ran, retire) => {
                if retire {
                    w.draining.store(true, Ordering::Release);
                }
                Some(ran)
            }
            Exchange::Declined => None,
            Exchange::Broken => {
                w.draining.store(true, Ordering::Release);
                None
            }
        }
    }

    /// One request's place in a worker, and the request's id. Dropped, it is free for another request,
    /// however this one ended, and a retired worker with none left ends.
    struct Place {
        worker: Arc<Muxed>,
        id: u64,
    }

    impl Place {
        fn take(worker: &Arc<Muxed>, id: u64) -> Place {
            worker.in_flight.fetch_add(1, Ordering::AcqRel);
            Place {
                worker: worker.clone(),
                id,
            }
        }
    }

    impl Drop for Place {
        fn drop(&mut self) {
            let w = &self.worker;
            let left = w.in_flight.fetch_sub(1, Ordering::AcqRel) - 1;
            if left == 0 && w.draining.load(Ordering::Acquire) {
                end(w);
            }
            let _g = lock(&POOL);
            ROOM.notify_all();
        }
    }

    /// A place for one more request, in a worker with room.
    fn checkout(
        lean: &str,
        env: &[(String, String)],
        max_workers: usize,
        at_once: usize,
    ) -> Option<Place> {
        if !WORKERS {
            return None;
        }
        let mut g = lock(&POOL);
        loop {
            let pool = g.get_or_insert_with(Pool::default);
            if pool.unavailable {
                return None;
            }
            match &pool.with {
                Some((l, e)) if l != lean || e != env => return None,
                Some(_) => {}
                None => pool.with = Some((lean.to_string(), env.to_vec())),
            }
            pool.next_id += 1;
            let id = pool.next_id;
            pool.workers.retain(|w| {
                !(w.draining.load(Ordering::Acquire) && w.in_flight.load(Ordering::Acquire) == 0)
            });
            if let Some(w) = pool.workers.iter().find(|w| {
                !w.draining.load(Ordering::Acquire) && w.in_flight.load(Ordering::Acquire) < at_once
            }) {
                return Some(Place::take(w, id));
            }
            let live = pool
                .workers
                .iter()
                .filter(|w| !w.draining.load(Ordering::Acquire))
                .count();
            if live < max_workers {
                let budget = super::worker_budget_mib(
                    super::build_budget_mib(),
                    super::build_anon_mib(),
                    max_workers - live,
                );
                match start(lean, env, budget, at_once) {
                    Some(w) => {
                        let place = Place::take(&w, id);
                        pool.workers.push(w);
                        return Some(place);
                    }
                    None => {
                        pool.unavailable = true;
                        ROOM.notify_all();
                        return None;
                    }
                }
            }
            g = ROOM.wait(g).unwrap_or_else(|e| e.into_inner());
        }
    }

    /// The build's end: no more workers, each one's input closed and the worker waited for.
    pub(super) fn shutdown() {
        let workers = {
            let mut g = lock(&POOL);
            let pool = g.get_or_insert_with(Pool::default);
            pool.unavailable = true;
            std::mem::take(&mut pool.workers)
        };
        for w in workers {
            end(&w);
        }
    }

    /// Waits for the worker `w`, which ends at the end of its input, closed here.
    fn end(w: &Muxed) {
        drop(lock(&w.stdin).take());
        let _ = lock(&w.child).wait();
        lock(&w.running).take();
    }

    /// A new worker, once it said it is ready, with its reader thread.
    fn start(
        lean: &str,
        env: &[(String, String)],
        rss_budget_mib: u64,
        at_once: usize,
    ) -> Option<Arc<Muxed>> {
        let mut child = Command::new(lean)
            .arg("--lake-worker")
            .arg(rss_budget_mib.to_string())
            .arg(at_once.to_string())
            .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
            .envs(slean_rt::runs::worker_variable())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let mut stdout = BufReader::new(child.stdout.take()?);
        let mut ready = String::new();
        if stdout.read_line(&mut ready).ok()? == 0 || ready.trim_end() != "ready" {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        let w = Arc::new(Muxed {
            running: Mutex::new(Some(super::ModuleProcess::new(child.id()))),
            child: Mutex::new(child),
            stdin: Mutex::new(Some(stdin)),
            pending: Mutex::new(Some(HashMap::new())),
            in_flight: AtomicUsize::new(0),
            draining: AtomicBool::new(false),
        });
        let r = w.clone();
        let reads = slean_base::thread::Builder::new().spawn(move || read_answers(&r, stdout));
        if reads.is_err() {
            // (spec 031 FR144: with no thread for that, nobody would hear what it answers)
            let _ = lock(&w.child).kill();
            let _ = lock(&w.child).wait();
            lock(&w.running).take();
            return None;
        }
        Some(w)
    }

    /// The worker's answers, each handed to its request; at the end of its output, every request
    /// still waiting is broken.
    fn read_answers(w: &Muxed, mut stdout: BufReader<std::process::ChildStdout>) {
        loop {
            let mut line = String::new();
            if !matches!(stdout.read_line(&mut line), Ok(n) if n > 0) {
                break;
            }
            let Some(id) = serde_json::from_str::<serde_json::Value>(&line)
                .ok()
                .and_then(|v| v.get("id")?.as_u64())
            else {
                break;
            };
            let exchange = match answer(&line, id) {
                Some(super::Answer::Declined) => Exchange::Declined,
                Some(super::Answer::Ran {
                    exit,
                    stdout: out_len,
                    stderr: err_len,
                    retire,
                    ..
                }) => {
                    let mut read = |len: usize| -> Option<Vec<u8>> {
                        let mut b = vec![0u8; len];
                        stdout.read_exact(&mut b).ok()?;
                        Some(b)
                    };
                    match (read(out_len), read(err_len)) {
                        (Some(stdout), Some(stderr)) => Exchange::Ran(
                            Ran {
                                exit,
                                stdout,
                                stderr,
                            },
                            retire,
                        ),
                        _ => break,
                    }
                }
                None => Exchange::Broken,
            };
            if let Some(tx) = lock(&w.pending).as_mut().and_then(|p| p.remove(&id)) {
                let _ = tx.send(exchange);
            }
        }
        w.draining.store(true, Ordering::Release);
        // (their senders dropped, the requests still waiting are broken, and so is one that comes now)
        lock(&w.pending).take();
    }
}

//! spec 031 FR66, spec 044 FR1: slean's `lake build` runs its modules' `lean` as sessions of a
//! few long-lived worker processes (`lean --lake-worker`, slean-driver's lake_worker.rs), each
//! running up to [`AT_ONCE`] modules at a time, rather than in a process of its own each: a module's
//! command line, directory and the variables Lake sets for it go to a worker with room (a new one
//! while fewer than the build's [`count`] slots allow) as one JSON line, and its exit code and
//! outputs come back by its id. A worker that declines the request (its environment is not the one
//! the request needs, an option changes the process: native plugins run in processes of their own,
//! spec 044 FR12), dies or answers what is not an answer leaves the module to `lean` spawned as
//! before. Lake's output is the same either way. A module's `lean` also runs in a lane of the
//! machine's, which the builds running on it share (spec 031 FR104, [`machine_lanes`]), and begins
//! once there's room for it (FR147, [`room`]).

#![forbid(unsafe_code)]

use setup::Setup;
use slean_base::sync::{Condvar, Mutex};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};

#[path = "machine_lanes.rs"]
mod machine_lanes;
#[path = "room.rs"]
mod room;
#[path = "schedule.rs"]
pub mod schedule;
#[path = "setup.rs"]
pub mod setup;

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
/// it runs itself; which of the two each is.
static MODULE_PROCESSES: Mutex<BTreeMap<u32, For>> = Mutex::new(BTreeMap::new());

/// What one of [`MODULE_PROCESSES`] is for.
#[derive(PartialEq, Eq)]
enum For {
    /// Modules, one after the other and beside one another.
    Many,
    /// One module, whose `lean` says in this file what its imports hold (spec 031 FR147); one that can't say it has none.
    One(Option<std::path::PathBuf>),
}

/// One of [`MODULE_PROCESSES`], until it was waited for.
pub(crate) struct ModuleProcess(u32);

impl ModuleProcess {
    /// A worker.
    fn worker(pid: u32) -> ModuleProcess {
        ModuleProcess::new(pid, For::Many)
    }

    /// The `lean` of the module that this thread is at, which says in the file `asked` what its imports hold.
    pub(crate) fn of_one(pid: u32, asked: Option<&std::path::Path>) -> ModuleProcess {
        let its = ModuleProcess::new(pid, For::One(asked.map(Into::into)));
        let imports = IMPORTS
            .get()
            .map_or("nobody knows how many".into(), |n| n.to_string());
        slean_base::logln!(
            "lake-worker",
            "{pid}: a module's own process begins, with {imports} imports besides Lean's own"
        );
        if let Some(module) = AT.get() {
            with_room(|room| room.is_apart(module, pid));
        }
        its
    }

    fn new(pid: u32, whose: For) -> ModuleProcess {
        let mut all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        all.insert(pid, whose);
        ModuleProcess(pid)
    }
}

impl Drop for ModuleProcess {
    fn drop(&mut self) {
        let all = || MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        let is_one_s = all().get(&self.0).is_some_and(|whose| *whose != For::Many);
        if is_one_s {
            // (one that was quick has said what its imports hold, and nobody has read it)
            looks();
        }
        all().remove(&self.0);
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

/// spec 031 FR125: a signal ends the build, or a module's run has broken its process (spec 044 FR40): from now on it starts nothing ([`wait_if_ending`]), and
/// the processes running its modules are killed. Called once more right before the process ends,
/// for one that was starting.
pub fn abandon() {
    ENDING.store(true, Ordering::Release);
    let all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
    // (nobody has waited for one of these: its number is its own)
    all.keys().for_each(|&pid| slean_os::programs::kill(pid));
    SLOT_FREED[Kind::Lean as usize].notify_all();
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
    modules::wait_for_all();
    muxed::shutdown();
}

/// spec 044 DEC-8, spec 031 FR66, spec 010 FR116: the build's modules, each a piece of work that one of slean's threads does. No worker of the task
/// manager's is at one, or waits for one, so the build goes on at any number of threads. A module takes one of the build's slots
/// ([`Slot`]) as a `lean` that a job runs itself does, and [`count`] of them run at once.
mod modules {
    use super::{Asker, Kind, Slot, count};
    use slean_base::desks;
    use slean_base::sync::{Condvar, Mutex, MutexGuard};
    use std::cmp::Reverse;
    use std::collections::BTreeMap;

    type Job = Box<dyn FnOnce() + Send + 'static>;

    struct State {
        /// Those that wait for a place, the highest priority first, the first to ask among equals.
        waiting: BTreeMap<(Reverse<u32>, u64), Job>,
        asked: u64,
        /// How many places are taken: one for each piece that's at a module, or is to begin one.
        places: usize,
        /// How often [`ONE_LESS`] was told.
        told: u64,
        /// The build ends, and no more places are taken.
        ends: bool,
    }

    static STATE: Mutex<State> = Mutex::new(State {
        waiting: BTreeMap::new(),
        asked: 0,
        places: 0,
        told: 0,
        ends: false,
    });
    /// A place is free, or one is taken and its piece lies in the queue.
    static ONE_LESS: Condvar = Condvar::new();

    fn state() -> MutexGuard<'static, State> {
        STATE.lock().unwrap_or_else(|e| e.into_inner())
    }

    impl State {
        fn tells(&mut self) {
            self.told += 1;
            ONE_LESS.notify_all();
        }
    }

    thread_local! {
        /// The slot of the module that this thread is at, while it has one.
        static SLOT: std::cell::RefCell<Option<Slot>> = const { std::cell::RefCell::new(None) };
    }

    /// Whether the current thread is at one of the build's modules, which has its slot.
    pub(super) fn is_at_one() -> bool {
        SLOT.with_borrow(Option::is_some)
    }

    /// spec 031 FR144: the calling thread's module gives its slot back, and waits for its turn.
    pub(super) fn takes_another_slot() {
        drop(SLOT.take());
        let priority = super::schedule::current();
        SLOT.set(Some(Slot::take(Kind::Lean, priority, Asker::Module)));
    }

    /// `job` runs once there's a place, before the others that wait if its `priority` is higher. Returns at once.
    pub(super) fn enqueue(priority: u32, job: Job) {
        let mut st = state();
        let at = (Reverse(priority), st.asked);
        st.asked += 1;
        st.waiting.insert(at, job);
        // (once the build ends, only the places that are taken still go on to another one: [`wait_for_all`])
        if st.places < count().max(1) && !st.ends {
            st.places += 1;
            drop(st);
            begins_one(priority);
        }
    }

    /// The piece that a place is taken for: the first module of those that wait when it begins.
    fn begins_one(rank: u32) {
        let piece = || {
            let _place = OnesPlace;
            at_one();
        };
        drop(desks::later(desks::Kind::ranked(u64::from(rank)), piece));
        state().tells();
    }

    fn at_one() {
        let first = state().waiting.first_key_value().map(|(at, _)| at.0.0);
        let Some(priority) = first else {
            return;
        };
        // The slot first: the module that then runs is the first one when it may start.
        SLOT.set(Some(Slot::take(Kind::Lean, priority, Asker::Module)));
        let job = state().waiting.pop_first();
        if let Some((_, job)) = job {
            super::wait_if_ending();
            job();
        }
    }

    /// One of [`State::places`], until its piece is over, by a panic too. It goes to the next module that waits then, in a piece of its own: what's more
    /// urgent goes first.
    struct OnesPlace;

    impl Drop for OnesPlace {
        fn drop(&mut self) {
            drop(SLOT.take());
            let mut st = state();
            let next = st.waiting.first_key_value().map(|(at, _)| at.0.0);
            if let Some(next) = next {
                drop(st);
                return begins_one(next);
            }
            st.places -= 1;
            st.tells();
        }
    }

    /// The build's end: once the modules that wait or run have run. (Spec 044 FR53: what they left is freed by others, whom nobody waits for; and what's queued by code that goes on beside one
    /// that exits is nobody's to wait for either, once no place is taken.)
    pub(super) fn wait_for_all() {
        let mut st = state();
        st.ends = true;
        while st.places > 0 {
            // (spec 010 FR91: it does what nobody has begun, as there may be no thread for it. Whatever changes meanwhile is told, and it looks again.)
            let told = st.told;
            drop(st);
            desks::does_what_lies_there();
            st = desks::rests(|| {
                let st = ONE_LESS.wait_while(state(), |st| st.told == told && st.places > 0);
                st.unwrap_or_else(|e| e.into_inner())
            });
        }
        st.ends = slean_rt::ending::is_work_done();
    }
}

/// spec 044 DEC-8: a module's build, as a piece of work for slean's threads ([`modules`]): the one with the highest `priority` first. Returns at once, so
/// that no worker of the task manager's waits for a slot or runs a session.
pub fn enqueue_lean_job(priority: u32, job: impl FnOnce() + Send + 'static) {
    modules::enqueue(priority, Box::new(job));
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
    /// spec 031 FR147: what the build's modules take, once there was one.
    room: Option<room::Room>,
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
    /// The kind of a process running `cmd`, a program that Lake names with the system's suffix for one (`lean.exe`).
    pub fn of(cmd: &str) -> Kind {
        match slean_rt::io::tool_named(cmd.as_ref(), &["lean"]) {
            Some(_) => Kind::Lean,
            None => Kind::Other,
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
        room: None,
    }),
    Mutex::new(Slots {
        next: 0,
        running: 0,
        jobs: 0,
        at_most: u64::MAX,
        made_less: 0,
        ended: 0,
        waiting: std::collections::BinaryHeap::new(),
        room: None,
    }),
];
/// One of a kind's slots is free, or for a module's `lean` there may be room.
static SLOT_FREED: [Condvar; 2] = [Condvar::new(), Condvar::new()];

/// Who asks for a slot.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asker {
    /// One of the build's modules ([`modules`]): waiting, it holds nothing another needs.
    Module,
    /// A job on a thread of the task manager's, or another thread.
    Job {
        /// Whether it holds, while it waits, a worker the queued tasks need (spec 010 FR47: as many
        /// were lent as may be).
        holds_worker: bool,
    },
}

impl Asker {
    /// `f`, a wait for a slot or a lane. A module's thread is one of slean's, and another one has its place meanwhile (spec 010 FR116): who has the
    /// slot may be a job, whose run needs that place.
    fn waits<R>(self, f: impl FnOnce() -> R) -> R {
        match self {
            Asker::Module => slean_base::desks::rests(f),
            Asker::Job { .. } => f(),
        }
    }
}

/// spec 031 FR66: one of the build's slots of a kind, until dropped, and for a module's `lean` a
/// lane of the machine's, which the builds running on it share (spec 031 FR104), and room for it
/// (FR147).
struct Slot {
    kind: Kind,
    asker: Asker,
    lane: Option<machine_lanes::Lane<'static>>,
    /// Its number in [`Slots::room`].
    module: Option<u64>,
}

thread_local! {
    /// The number of the module that this thread runs ([`Slot::module`]).
    static AT: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// How many modules besides those of Lean's library the module imports whose `lean` this thread runs next, where that's known ([`with_imports`]).
    static IMPORTS: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// How long this thread has waited in the middle of modules ([`goes_apart`]).
    static WAITED: std::cell::Cell<std::time::Duration> = const { std::cell::Cell::new(std::time::Duration::ZERO) };
}

/// How many milliseconds this thread has waited, in the middle of what it does, until others had ended: the time that a module took is without them.
pub(crate) fn waited_ms() -> u64 {
    WAITED.get().as_millis() as u64
}

/// Runs `f`, which runs the `lean` of a module that imports `n` modules besides those of Lean's library.
pub(crate) fn with_imports<R>(n: u64, f: impl FnOnce() -> R) -> R {
    let _those = slean_base::scoped::set(&IMPORTS, Some(n));
    f()
}

/// `f` of [`Slots::room`], once it was looked at what the build's processes hold now.
fn with_room<R>(f: impl FnOnce(&mut room::Room) -> R) -> R {
    let slots = &SLOTS[Kind::Lean as usize];
    let mut slots = slots.lock().unwrap_or_else(|e| e.into_inner());
    let room = slots.room.get_or_insert_with(|| room::Room::new(count()));
    room.looks(held(), own_of, says);
    f(room)
}

/// spec 031 FR147: looks at what the processes of modules' own hold now, if there are any. For whoever comes by time and again while the build goes on, as Lake's monitor
/// does ten times a second: what a process held nobody can ask once it's gone, and modules may begin and end too seldom to see it.
pub(crate) fn looks() {
    let slots = &SLOTS[Kind::Lean as usize];
    let mut slots = slots.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(room) = slots.room.as_mut().filter(|room| room.has_any_apart()) {
        room.looks(held(), own_of, says);
    }
}

/// What the `lean` of one module that's the process `pid` has said by now of its imports.
fn says(pid: u32) -> slean_base::imported::Said {
    use slean_base::imported::Said;
    let all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
    let said = match all.get(&pid) {
        Some(For::One(Some(asked))) => slean_base::imported::said(asked),
        Some(_) => Said::Never,
        // (it's gone)
        None => Said::NotYet,
    };
    if let Said::Is(there) = said {
        slean_base::logln!(
            "lake-worker",
            "{pid}: its {} imports are there: {} MiB",
            there.modules,
            there.own >> 20
        );
    }
    said
}

/// What the machine has available for the build.
#[cfg(not(test))]
fn available() -> u64 {
    slean_base::mem::available()
}

/// The same for the tests, whose modules hold nothing: without end, unless one says otherwise.
#[cfg(test)]
pub static AVAILABLE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(u64::MAX);

#[cfg(test)]
fn available() -> u64 {
    AVAILABLE.load(Ordering::SeqCst)
}

/// spec 031 FR147: waits until it's the turn of the module of this number, and it `goes`. What others on the machine give back nobody tells, so the one whose turn it is
/// asks again and again.
fn waits_for_room(module: u64, what: &str, goes: impl Fn() -> bool) {
    slean_base::logln!("lake-worker", "{what} waits for room");
    let (slots, freed) = (
        &SLOTS[Kind::Lean as usize],
        &SLOT_FREED[Kind::Lean as usize],
    );
    let is_later = |s: &mut Slots| {
        let is_next = s.room.as_ref().is_none_or(|room| room.is_next(module));
        !is_next && !starts_nothing()
    };
    let mut s = slots.lock().unwrap_or_else(|e| e.into_inner());
    let mut to_hear = false;
    loop {
        drop(freed.wait_while(s, is_later));
        if goes() {
            break;
        }
        s = slots.lock().unwrap_or_else(|e| e.into_inner());
        // (one that waited for room and waits to hear something by now is before nobody any more: who's next then sleeps)
        let hears = s.room.as_ref().is_some_and(|room| room.is_to_hear(module));
        if std::mem::replace(&mut to_hear, hears) != hears {
            freed.notify_all();
        }
        s = machine_lanes::a_moment(s, freed);
    }
    // (it's the next one's turn)
    freed.notify_all();
}

/// spec 031 FR147: the module that this thread is at goes on in a `lean` of its own, which is about to start: once there's room for that. The `lean` of a job that holds a
/// worker which the modules at work may need to end goes at once: it would wait for them, and they for it.
pub(crate) fn goes_apart() {
    let Some(module) = AT.get() else {
        return;
    };
    let must = BEGAN.get().is_some_and(|b| b.waits_for_jobs_alone);
    let imports = IMPORTS.get();
    let goes = || {
        with_room(|room| {
            if starts_nothing() {
                room.ends(module);
                return true;
            }
            if must {
                room.has_gone_apart(module, imports);
                return true;
            }
            room.goes_apart(module, imports, available)
        })
    };
    if !goes() {
        let since = std::time::Instant::now();
        let waits = || waits_for_room(module, "a module's own process", goes);
        match modules::is_at_one() {
            true => slean_base::desks::rests(waits),
            false => waits(),
        }
        WAITED.set(WAITED.get() + since.elapsed());
    }
    wait_if_ending();
}

impl Slot {
    /// A slot of `kind`, once one is free and no asker of a higher `priority`, nor an earlier one
    /// among equals, waits. A job that holds a worker the queued tasks need waits for the other
    /// jobs' processes only: the modules running as sessions of this process may need that worker to
    /// end.
    fn take(kind: Kind, priority: u32, asker: Asker) -> Slot {
        if kind == Kind::Lean {
            // spec 031 FR149: each module that runs in here has some files open, and one that runs elsewhere, or its program, some pipes
            slean_os::allow_many_open_files();
        }
        let (slots, freed) = (&SLOTS[kind as usize], &SLOT_FREED[kind as usize]);
        let n = kind.slots() as u64;
        let mut s = slots.lock().unwrap_or_else(|e| e.into_inner());
        let me = (priority, std::cmp::Reverse(s.next));
        s.next += 1;
        let holds_worker = kind == Kind::Lean && asker == (Asker::Job { holds_worker: true });
        if !holds_worker {
            s.waiting.push(me);
        }
        let is_mine = |s: &Slots| match holds_worker {
            true => s.jobs < n.min(s.at_most),
            false => s.running < n.min(s.at_most) && s.waiting.peek() == Some(&me),
        };
        if !is_mine(&s) {
            drop(s);
            let waits = || {
                let s = slots.lock().unwrap_or_else(|e| e.into_inner());
                freed
                    .wait_while(s, |s| !is_mine(s))
                    .unwrap_or_else(|e| e.into_inner())
            };
            s = asker.waits(waits);
        }
        if !holds_worker {
            s.waiting.pop();
        }
        s.running += 1;
        s.jobs += u64::from(asker != Asker::Module);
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
            Kind::Lean => asker.waits(|| machine().map(|m| m.acquire())),
            Kind::Other => None,
        };
        let module = (kind == Kind::Lean).then(|| {
            let begins = |room: &mut room::Room, module| {
                if starts_nothing() {
                    // (it never does: nobody is to wait for it)
                    room.ends(module);
                    return true;
                }
                if holds_worker {
                    room.has_begun(module);
                    return true;
                }
                room.begins(module, available)
            };
            let (module, begun) = with_room(|room| {
                let module = room.comes();
                (module, begins(room, module))
            });
            if !begun {
                let goes = || with_room(|room| begins(room, module));
                asker.waits(|| waits_for_room(module, "a module", goes));
            }
            AT.set(Some(module));
            module
        });
        Slot {
            kind,
            asker,
            lane,
            module,
        }
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        // The room and the lane first: the slot's next holder asks for them.
        if let Some(module) = self.module {
            AT.set(None);
            with_room(|room| room.ends(module));
        }
        drop(self.lane.take());
        let mut s = SLOTS[self.kind as usize]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        s.running -= 1;
        s.jobs -= u64::from(self.asker != Asker::Module);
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
    // One of the build's modules has its slot and its lane already ([`modules`]).
    if kind == Kind::Lean && modules::is_at_one() {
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

/// [`with_slot`] for the `lean` of a job that holds a worker which the queued tasks need.
#[cfg(test)]
pub fn with_the_slot_of_a_worker<R>(f: impl FnOnce() -> R) -> R {
    let _slot = Slot::take(Kind::Lean, 0, Asker::Job { holds_worker: true });
    f()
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
            Err(r) => {
                // (this process may have the threads that it lacked)
                slean_base::desks::all_that_sleep_end();
                (r, kind == Kind::Lean && refused())
            }
        });
        if !again {
            return r;
        }
        if modules::is_at_one() {
            modules::takes_another_slot();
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
/// beside it ([`machine_lanes`]): one for each processor, the builds registered under
/// in a cache of their own ([`slean_base::Cache::Lanes`]); `None` for a user without a home. Tests register in a
/// directory of their own.
fn machine() -> Option<&'static machine_lanes::MachineLanes> {
    static MACHINE: slean_base::sync::OnceLock<Option<machine_lanes::MachineLanes>> =
        slean_base::sync::OnceLock::new();
    MACHINE
        .get_or_init(|| {
            #[cfg(not(test))]
            let dir = slean_base::Cache::Lanes.dir()?;
            #[cfg(test)]
            let dir = std::env::temp_dir().join(format!("slean-lake-lanes-{}", std::process::id()));
            machine_lanes::MachineLanes::open(&dir, slean_base::concurrency::processors())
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

/// How many modules a build runs at once at most: the process's thread budget (spec 010 FR58);
/// whether there's memory for as many is asked as each begins ([`room`]). Its workers are
/// `ceil(count / AT_ONCE)`.
pub fn count() -> usize {
    threads()
}

/// spec 044 FR35: how much this process and its workers may hold (MiB) for a module to run in this one: half the machine's memory (its cgroup's limit
/// when less). What it holds is there until the build ends; a worker can be replaced. So past that a module runs in a worker, which gets a part of what's left
/// ([`worker_budget_mib`]).
pub fn build_budget_mib() -> u64 {
    mem_total_mib() / 2
}

/// spec 044 FR35: the anonymous memory, resident or swapped out (MiB), the Lake process and its
/// workers hold. (What a `lean` of a module's own holds goes with that module, and there's room for it before it starts: spec 031
/// FR147. Another worker, with its imports, would only take more.)
pub fn build_anon_mib() -> u64 {
    held().own >> 20
}

/// What this process holds, its workers' own memory with it.
fn held() -> room::Holds {
    let workers: Vec<u32> = {
        let all = MODULE_PROCESSES.lock().unwrap_or_else(|e| e.into_inner());
        let workers = all.iter().filter(|(_, whose)| *whose == &For::Many);
        workers.map(|(pid, _)| *pid).collect()
    };
    let holds = slean_base::mem::held();
    room::Holds {
        own: holds.own + workers.into_iter().filter_map(own_of).sum::<u64>(),
        files: holds.resident.saturating_sub(holds.own),
        most: holds.most,
    }
}

/// What the process `pid` holds of its own, in bytes, `None` once it's gone.
fn own_of(pid: u32) -> Option<u64> {
    slean_base::mem::held_by(pid).map(|holds| holds.own)
}

/// spec 044 FR35: the anonymous memory (MiB) past which a worker starting now retires after an
/// answer: its part, among the `slots` workers left to start, of what's `available` beside what `others` are still to take. (Where that's less than its
/// imports take, it retires after its first module, as a `lean` of the module's own would end.) `SLEAN_TUNE=lake-worker-rss-mib` sets it.
pub fn worker_budget_mib(available: u64, others: u64, slots: usize) -> u64 {
    slean_base::tune::<u64>("lake-worker-rss-mib")
        .unwrap_or_else(|| available.saturating_sub(others) / slots.max(1) as u64)
}

/// [`worker_budget_mib`] now: what others are still to take is what one more module needs, and this process's own up to its half.
fn next_worker_s_budget_mib(slots: usize) -> u64 {
    let needs = with_room(|room| room.needs(None)) >> 20;
    let own = build_budget_mib().saturating_sub(build_anon_mib());
    worker_budget_mib(available() >> 20, own + needs, slots)
}

/// Whether there's room for another worker that has `own` bytes of its own once it has imported, and for one more module.
fn is_room_for(own: u64) -> bool {
    available() >= with_room(|room| room.needs(None)).saturating_add(own)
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
/// last but one is where the run's effects are noted (spec 044 FR41). The last: a run ahead of its turn (spec 031 FR151), and who's told of its session as that begins.
pub type InProcessRunner = fn(
    Command<'_>,
    &[(String, String)],
    Option<&slean_rt::runs::Run>,
    Option<Begun<'_>>,
) -> Option<Here>;

/// A module's `lean`, its arguments, and the setup that one of these names, where that's no file (spec 017 FR102).
pub type Command<'a> = (&'a str, &'a [String], Option<&'a Setup>);

/// Who is told of the session of a run ahead of its turn, before that begins, and says whether it may.
pub type Begun<'a> = &'a dyn Fn(&slean_base::sync::Arc<slean_rt::session::Session>) -> bool;

static IN_PROCESS: slean_base::sync::OnceLock<InProcessRunner> = slean_base::sync::OnceLock::new();

/// Installs the in-process session runner for `lake` builds (spec 044 DEC-8).
pub fn set_in_process_runner(f: InProcessRunner) {
    let _ = IN_PROCESS.set(f);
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
pub fn run(command: Command<'_>, env: &[(&str, String)]) -> Option<Ran> {
    let (lean, args, setup) = command;
    use slean_rt::runs::Before;
    let file = module_file(args);
    match slean_rt::runs::before(file) {
        // as its `lean` ends
        Some(Before::Crashed(code)) => {
            return Some(Ran {
                exit: code.cast_unsigned(),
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
    if is_for_its_own_process(file, args) {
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
            && let Some(runner) = IN_PROCESS.get()
            // spec 010 FR58: the module holds a place in the process's thread budget, which the helpers of whoever still asks that for them leave
            // room for. (It goes when nobody does any more.)
            && let Some(here) =
                slean_base::desks::occupies(|| runner(command, &env, noted, None))
        {
            return match here {
                Here::Ran(ran) => Some(ran),
                Here::Left => None,
            };
        }
        let args: Cow<'_, [String]> = match setup {
            Some(setup) => setup.for_another_process(args).ok()?.into(),
            None => args.into(),
        };
        muxed::run(lean, &args, &env, noted, count(), AT_ONCE).or_else(|| {
            let broken = noted.is_some_and(|run| run.had_effects());
            broken.then(not_again)
        })
    })
}

/// Whether the module `file`, which `lean args` runs, has a process of its own from the start.
fn is_for_its_own_process(file: &str, args: &[String]) -> bool {
    let text = std::fs::read_to_string(file).ok();
    if let Some(name) = text.and_then(|text| slean_base::own_process::named_in(&text)) {
        slean_base::logln!("own-process", "{file}: it names {name}");
        return true;
    }
    if slean_rt::runs::needs_own_process(args) {
        slean_base::logln!("own-process", "{file}: its last run needed one");
        return true;
    }
    false
}

/// spec 031 FR151: [`run`] ahead of the module's turn, as a session of this process that leaves before anything that somebody else could see; `begun` is told of it. By a thread that has a
/// module's slot ([`enqueue_lean_job`]). None where it has left, or can't run so.
pub(crate) fn run_ahead(
    command: Command<'_>,
    env: &[(String, String)],
    begun: Begun<'_>,
) -> Option<Ran> {
    let (_, args, _) = command;
    let file = module_file(args);
    if slean_rt::runs::before(file).is_some() || is_for_its_own_process(file, args) {
        return None;
    }
    let runner = IN_PROCESS.get()?;
    let note = slean_rt::runs::own_process_note(args);
    let noted = slean_rt::runs::run(file, note.as_deref());
    let here = || runner(command, env, noted.as_ref(), Some(begun));
    match slean_base::desks::occupies(here)? {
        Here::Ran(ran) => Some(ran),
        Here::Left => None,
    }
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
        /// It has answered.
        answered: AtomicBool,
        /// It retires or broke: no more requests.
        draining: AtomicBool,
    }

    #[derive(Default)]
    struct Pool {
        with: Option<(String, Vec<(String, String)>)>,
        workers: Vec<Arc<Muxed>>,
        /// One is being started.
        one_comes: bool,
        /// How many bytes one had of its own as it had answered for the first time.
        first: u64,
        next_id: u64,
        unavailable: bool,
    }

    static POOL: Mutex<Option<Pool>> = Mutex::new(None);

    #[cfg(test)]
    mod tests {
        /// spec 031 FR66: a `lean` that is no worker (one that answers anything but `ready`:
        /// nothing, its usage, `unsupported`) leaves each module to a `lean` of its own.
        #[test]
        fn a_lean_that_is_no_worker_runs_each_module_by_itself() {
            // (two programs that end at once, whatever they're asked: Windows' `where` says that it doesn't know that)
            let ends_at_once = if cfg!(windows) { "where" } else { "true" };
            for not_a_worker in [ends_at_once, "hostname", "/nonexistent/lean"] {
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
                if !w.answered.swap(true, Ordering::AcqRel) {
                    let own = super::own_of(lock(&w.child).id());
                    if let Some(pool) = lock(&POOL).as_mut() {
                        pool.first = own.unwrap_or(pool.first);
                    }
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
            // (one that retires has its memory until it ends: where there's no room for the next one beside it, that one waits)
            let fits = live == pool.workers.len() || super::is_room_for(pool.first);
            if live < max_workers && !pool.one_comes && fits {
                let budget = super::next_worker_s_budget_mib(max_workers - live);
                // (without the lock: `slean_base::thread::with_room`)
                pool.one_comes = true;
                drop(g);
                let started = start(lean, env, budget, at_once);
                g = lock(&POOL);
                let pool = g.get_or_insert_with(Pool::default);
                pool.one_comes = false;
                match started {
                    Some(w) if pool.unavailable => {
                        // (the build's end has come meanwhile, and didn't see it)
                        drop(g);
                        end(&w);
                        return None;
                    }
                    Some(w) => {
                        let place = Place::take(&w, id);
                        pool.workers.push(w);
                        ROOM.notify_all();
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
        let mut command = Command::new(lean);
        let command = command
            .arg("--lake-worker")
            .arg(rss_budget_mib.to_string())
            .arg(at_once.to_string())
            .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        slean_rt::runs::goes_along_with_a_worker(command);
        let mut child = slean_base::starts::spawn(command).ok()?;
        let stdin = child.stdin.take()?;
        let mut stdout = BufReader::new(child.stdout.take()?);
        let mut ready = String::new();
        if stdout.read_line(&mut ready).ok()? == 0 || ready.trim_end() != "ready" {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        let w = Arc::new(Muxed {
            running: Mutex::new(Some(super::ModuleProcess::worker(child.id()))),
            child: Mutex::new(child),
            stdin: Mutex::new(Some(stdin)),
            pending: Mutex::new(Some(HashMap::new())),
            in_flight: AtomicUsize::new(0),
            answered: AtomicBool::new(false),
            draining: AtomicBool::new(false),
        });
        let r = w.clone();
        let reads = move || read_answers(&r, stdout);
        let reads = slean_base::desks::outside("lake-worker", "a worker's answers", reads);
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

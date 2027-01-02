//! spec 044: a module's run as a session of a long-lived process, instead of a forked child.
//!
//! A process that runs sessions ([`enable`], before its builtin initialization) notes every
//! reference cell created until [`freeze`] ends its pristine phase. Those cells are its **global
//! cells** (FR2): [`freeze`] marks them in their header ([`GLOBAL_CELL`]) and makes them and what
//! they hold multi-threaded, so that sessions on any thread may read them. While a session is
//! bound to a thread ([`Session::run`], and the tasks it creates, FR4), every read or write of a
//! global cell goes to the session's own cell for it, made on first use from the global cell's
//! value ([`cell_of`], FR3); the global cell itself is never written by a session. A cell created
//! after the pristine phase is local: its header has no mark and it takes the plain path, at the
//! cost of the one test of that mark. A thunk that nobody has asked by then is as such a cell: each
//! session has a thunk of its own for it ([`thunk_of`]), whose value is the session's.
//!
//! A session also holds the values Rust code keeps per session ([`SessionLocal`]), its standard
//! streams (FR7), and how it ended: `IO.Process.exit` called in it ends only it (FR10), with the
//! code [`Session::run`] returns.

use crate::ended::{Left, Objects, RanOn, Share};
pub use crate::ended::{free_elsewhere, on_session_end};
use crate::lean::*;
use slean_base::desks;
use slean_base::file::Place;
use slean_base::regions::Kept;
use slean_base::sync::{Arc, Mutex, MutexGuard, OnceLock, Weak};
use std::any::Any;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU8, AtomicU64, AtomicUsize, Ordering};

/// spec 044 FR2: the bit of a reference cell's `m_other` that marks a global cell. A cell's header
/// is otherwise `m_other = 0` (`lean_st_mk_ref`), but for its other marks ([`crate::cell_reads::marks`]).
pub const GLOBAL_CELL: u8 = 0x01;

/// Whether this process runs sessions ([`enable`]).
static ENABLED: AtomicBool = AtomicBool::new(false);
/// Whether the tasks created while a session is bound carry it ([`task_created`]): in a process
/// that runs sessions ([`enable`]), and in one that bound a session to a thread without running
/// sessions ([`Session::run`]: spec 033 FR7, `slean check`'s files, each interrupted alone with
/// its tasks).
static CARRY: AtomicBool = AtomicBool::new(false);
/// Whether cells and thunks created now are global (from [`enable`] to [`freeze`]).
static TRACKING: AtomicBool = AtomicBool::new(false);
/// The cells and thunks created while [`TRACKING`], one reference held to each ([`note_pristine`]).
static PRISTINE: Mutex<Vec<usize>> = Mutex::new(Vec::new());
static NEXT_ID: AtomicU64 = AtomicU64::new(1);
/// spec 044 FR11: the global cells whose session cells start from a fresh value of their own, by
/// the global cell's address, with the function making that value ([`fresh_per_session`]).
static FRESH: Mutex<Vec<(usize, fn() -> *mut lean_object)>> = Mutex::new(Vec::new());
/// How many sessions were freed.
static FREED: AtomicU64 = AtomicU64::new(0);

/// Whether a session of this process is alive (made and not freed yet).
pub fn running() -> bool {
    NEXT_ID.load(Ordering::Relaxed) - 1 > FREED.load(Ordering::Relaxed)
}

/// spec 044 FR9: whether the work of the session bound to this thread is for no one any more: its client is gone ([`Session::interrupt`]), or it's over ([`over`]), and what it left runs on.
pub fn interrupted() -> bool {
    CURRENT.with(|c| {
        let is_so = |s: &Arc<Session>| s.interrupted.load(Ordering::Acquire) || s.stop.gone();
        c.borrow().as_ref().is_some_and(is_so)
    })
}

/// spec 044 OQ2: how many sessions were made and how many freed (a session's cells go with it),
/// and how many tasks carry a session: what a long-lived process keeps of the sessions it ran.
pub fn census() -> (u64, u64, usize) {
    let tasks = TASKS
        .iter()
        .map(|m| lock(m).as_ref().map_or(0, HashMap::len))
        .sum();
    (
        NEXT_ID.load(Ordering::Relaxed) - 1,
        FREED.load(Ordering::Relaxed),
        tasks,
    )
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// spec 044: this process runs sessions. Called before the builtin initialization, whose cells
/// become the global ones.
pub fn enable() {
    crate::stop::prepare();
    // (spec 010 FR120: one module after another, and some of what each makes stays)
    slean_base::mem::for_the_process_by(crate::alloc::for_the_process);
    ENABLED.store(true, Ordering::Relaxed);
    CARRY.store(true, Ordering::Relaxed);
    TRACKING.store(true, Ordering::Relaxed);
}

/// Whether this process runs sessions.
pub fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

/// Whether cells created now are global ones ([`enable`] to [`freeze`]):
/// [`crate::object::lean_st_mk_ref`] then takes a reference to each, for good, and notes it
/// ([`note_pristine`]).
#[inline(always)]
pub(crate) fn tracking() -> bool {
    TRACKING.load(Ordering::Relaxed)
        || (TRACKING_THREADS.load(Ordering::Relaxed) > 0
            && THREAD_TRACKING.with(core::cell::Cell::get))
}

/// Number of threads currently inside [`run_pristine_tracking`] (zero after lazy frontend init,
/// keeping the common `tracking()` check one relaxed atomic load).
static TRACKING_THREADS: AtomicUsize = AtomicUsize::new(0);
static PRISTINE_TRACK_LOCK: Mutex<()> = Mutex::new(());

thread_local! {
    /// Whether this thread alone is tracking newly created cells into `PRISTINE`
    /// ([`run_pristine_tracking`]), without affecting concurrent sessions on other threads.
    static THREAD_TRACKING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// The cell or thunk at `cell` was created while [`tracking`], a reference taken to it for good (so that no
/// later one gets its address, which would then pass for global).
#[cold]
pub(crate) fn note_pristine(cell: usize) {
    lock(&PRISTINE).push(cell);
}

/// spec 044 FR2: runs `f` unbound on this thread with thread-scoped global-cell tracking enabled,
/// so lazy deferred frontend initialization (`slean-lake`'s `ensure_frontend`, spec 031 FR85 +
/// spec 044 DEC-8) records ONLY cells allocated by this initializing thread into `PRISTINE` —
/// never cells allocated concurrently by live sessions (`lake_session` or its tasks) on other
/// threads. Call [`freeze`] inside `f` to seal the recorded cells.
pub fn run_pristine_tracking<R>(f: impl FnOnce() -> R) -> R {
    let _serial = lock(&PRISTINE_TRACK_LOCK);
    let _unbound = Bound::new(None);
    struct Guard(bool);
    impl Drop for Guard {
        fn drop(&mut self) {
            THREAD_TRACKING.with(|t| t.set(self.0));
            TRACKING_THREADS.fetch_sub(1, Ordering::Release);
        }
    }
    TRACKING_THREADS.fetch_add(1, Ordering::Acquire);
    let prev = THREAD_TRACKING.with(|t| t.replace(true));
    let _guard = Guard(prev);
    // (what's made here is the process's)
    slean_base::mem::for_the_process(f)
}

/// spec 044 FR61: what was made while [`tracking`] that sessions can't share and have none of their own of: a task, a promise, or an object of the runtime's that
/// isn't known to be the same for everybody ([`is_everyones`]). Noted as it's made, by what it's called: the last one.
static UNSHARED: Mutex<Option<&'static str>> = Mutex::new(None);
/// The classes of [`is_everyones`].
static EVERYONES: Mutex<Vec<usize>> = Mutex::new(Vec::new());

/// Something was made while [`tracking`] that's [`UNSHARED`].
#[cold]
pub(crate) fn note_unshared(what: &'static str) {
    *lock(&UNSHARED) = Some(what);
}

/// spec 044 FR61: an object of `class` holds nothing that one session could change and another see, or keeps it by the session.
pub fn is_everyones(class: *mut lean_external_class) {
    let mut all = lock(&EVERYONES);
    if !all.contains(&(class as usize)) {
        all.push(class as usize);
    }
}

/// An external object of `class` was made while [`tracking`].
#[cold]
pub(crate) fn note_external(class: *mut lean_external_class) {
    if !lock(&EVERYONES).contains(&(class as usize)) {
        note_unshared("an object of the runtime's");
    }
}

/// spec 044 FR61: `f`, which makes something in the pristine phase that all sessions will begin with, and what it made on the way that they couldn't share, if anything.
pub fn made_for_all<R>(f: impl FnOnce() -> R) -> (R, Option<&'static str>) {
    *lock(&UNSHARED) = None;
    let r = f();
    let foreign = slean_base::natives::foreign_code().then_some("a native library");
    (r, lock(&UNSHARED).take().or(foreign))
}

/// Runs `f` with no session bound to the calling thread.
pub fn run_unbound<R>(f: impl FnOnce() -> R) -> R {
    let _unbound = Bound::new(None);
    f()
}

/// spec 044 FR2: ends the pristine phase: every cell created since [`enable`] is a global cell from
/// now on, marked multi-threaded with what it holds (sessions on other threads read its value and
/// count references to it). Returns how many there are.
///
/// spec 044 FR60: and a thunk that nobody has asked yet is one as such a cell is. It and its function are never freed.
pub fn freeze() -> usize {
    TRACKING.store(false, Ordering::Relaxed);
    let all = std::mem::take(&mut *lock(&PRISTINE));
    // SAFETY: each is kept alive by the reference that was taken when it was made.
    let is_thunk = |c: &usize| unsafe { lean_is_thunk(*c as *mut lean_object) };
    let (thunks, cells): (Vec<usize>, Vec<usize>) = all.into_iter().partition(is_thunk);
    for &c in &cells {
        let c = c as *mut lean_object;
        // SAFETY: a cell kept alive by the reference `lean_st_mk_ref` took; its header's
        // `m_other` is a cell's (zero but for this mark), written before any session exists.
        unsafe {
            (*c).m_other |= GLOBAL_CELL;
            crate::object::lean_mark_mt(c);
        }
    }
    for t in thunks {
        let t = t as *mut lean_object;
        // SAFETY: as above; a thunk's `m_other` is used for nothing else. Its function is there or its value is, but for one that a task is running now: that one stays as it is.
        unsafe {
            let its = &*lean_to_thunk(t);
            let f = its.m_closure.load(Ordering::Acquire);
            if its.m_value.load(Ordering::Acquire).is_null() && !f.is_null() {
                // (Each by itself: what's in a thunk that threads share already isn't looked at from there. And without a wait for the tasks and promises that the function
                // holds, which `lean_mark_persistent` waits for: one may have no end, and whoever is told of it by `made_for_all` hears it after this.)
                crate::object::freeze_persistent(t);
                crate::object::freeze_persistent(f);
                AtomicU8::from_ptr(&raw mut (*t).m_other).fetch_or(GLOBAL_CELL, Ordering::Release);
            }
        }
    }
    cells.len()
}

/// spec 044 FR8: a session's own current directory: its path, and which directory it is
/// ([`Dir::id`]), so that one removed since is known to be gone, as `getcwd` knows it.
#[derive(Clone)]
struct Dir {
    path: std::path::PathBuf,
    id: Option<Place>,
    /// That the session is in there, until its run is over: so Windows lets nobody remove it.
    is_in: Option<Arc<slean_os::files::Entered>>,
}

impl Dir {
    /// Which directory is at `path`, where the system says it.
    fn id(path: &std::path::Path) -> std::io::Result<Option<Place>> {
        slean_base::file::look(path, true).map(|at| Place::of(&at))
    }
}

/// What runs of a session's work (spec 044 FR39): the five below, and [`A_TASK`] for each of its tasks that's queued or runs. One that waits for another task or for a promise
/// isn't counted: nothing of it runs, and nothing may ever let it run. All of it is one word, on a line of the processors' caches of its own: many threads run a module's tasks at
/// once, and each task changes it twice. (proofs/LifeInOneWord.lean)
#[derive(Default)]
#[repr(align(128))]
struct Life(AtomicU64);
/// The session ended ([`Session::end`]).
const ENDED: u64 = 1;
/// The thread that runs the session goes on, in a session ended without it: a run that left ([`leave`]) or exited, or whose process was killed, goes on until its code has returned.
const RUNS_ON: u64 = 2;
/// That thread is done with the session ([`Session::run_over`]).
const DONE: u64 = 4;
/// spec 010 FR91: the system has refused a thread for something of it since somebody last did what nobody comes for ([`Session::wait_idle`]).
const REFUSED: u64 = 8;
/// It had ended and nothing of it ran any more: so nothing of it ever does ([`Session::release`]). What the word counts from then on says nothing.
const OVER: u64 = 16;
const A_TASK: u64 = 32;

impl Life {
    fn is(&self) -> u64 {
        self.0.load(Ordering::SeqCst)
    }

    /// Changes it by `to`, in one step. What it was.
    fn changes(&self, to: impl Fn(u64) -> u64) -> u64 {
        let changed = self
            .0
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |life| Some(to(life)));
        changed.unwrap_or_else(|life| life)
    }
}

/// A session: what one module's run keeps for itself (spec 044).
pub struct Session {
    id: u64,
    /// How many regions had been freed as it began ([`slean_base::regions::generation`]).
    since: u64,
    /// spec 010 FR116: whose work it is that its threads share out.
    run: Arc<desks::Run>,
    /// The session's own cell for each global cell it used, and its own thunk for each global one ([`thunk_of`]), by the global one's address, one
    /// reference held to each.
    cells: Mutex<HashMap<usize, usize>>,
    /// The values of [`SessionLocal`]s, by the address of the `SessionLocal`.
    locals: Mutex<HashMap<usize, Arc<dyn Any + Send + Sync>>>,
    /// The session's standard streams (`IO.FS.Stream` objects, one reference held each; 0: the
    /// process's).
    streams: [AtomicUsize; 3],
    /// The code `IO.Process.exit` ended the session with.
    exit: Mutex<Option<i32>>,
    /// When `true`, `IO.Process.exit` passes through to the real process exit instead of unwinding
    /// (used by `slean-lake`'s top-level CLI session, which runs across an `extern "C"` boundary).
    pass_through_exit: AtomicBool,
    /// The C streams under the session's standard streams ([`Session::capture`]), flushed by
    /// [`Session::flush_streams`] (0: none).
    files: [AtomicUsize; 3],
    /// What runs of the session's work, and whether its run is over ([`Session::end`]).
    life: Life,
    /// Whether it's one of [`LEFT_OVER`] ([`Session::says_what_is_left`]).
    is_left_over: Mutex<bool>,
    /// Signalled, with that lock held, when none of the session's tasks is queued or runs any more.
    idle: slean_base::sync::Condvar,
    /// The references handed to the session ([`hold`]), released when it ends.
    held: Mutex<Vec<usize>>,
    /// spec 044 FR8: per-session environment variable overrides (`Some(v)` set, `None` unset);
    /// variables absent here fall through to the process environment.
    env: Mutex<HashMap<String, Option<String>>>,
    /// What slean tells the session alone: variables that its programs don't find, and that nobody inherits ([`slean_base::env::Of::Told`]).
    told: Mutex<HashMap<String, String>>,
    /// spec 044 FR8: the session's own current directory, once it set one
    /// (`IO.Process.setCurrentDir`); until then the process's, which it starts in (FR23).
    cwd: Mutex<Option<Dir>>,
    /// spec 044 FR8: the scheduling priorities the session gave its process and its threads
    /// ([`set_priority`]).
    priorities: Mutex<Vec<(u64, i32)>>,
    /// spec 044 FR8: the title of its process, once there is one.
    pub(crate) title: Mutex<Option<crate::uv::sys::Title>>,
    /// spec 044 FR8: the tool the session is a run of ([`Session::run_as`]).
    tool: OnceLock<&'static str>,
    /// spec 044 FR9: whether the session is canceled ([`Session::interrupt`]).
    interrupted: AtomicBool,
    /// spec 044 FR10: how the session was stopped, if it was ([`crate::stop`]).
    stop: crate::stop::State,
    /// spec 010 FR77: how many workers stock Lean has for its tasks, if it is a module's ([`Session::workers`]);
    /// -1 where it isn't one, and 0 for `-j0`.
    workers: AtomicI64,
    /// Its tasks.
    pub(crate) queue: OnceLock<Arc<crate::task_queue::Queue>>,
    /// spec 044 FR57: how much of a stack its `lean` was told to use (`--tstack`), 0 where it wasn't.
    stack: AtomicUsize,
    /// spec 044 FR57: how large a stack its code asked for (`setThreadStackSize`), for the threads of its dedicated tasks; 0 where it didn't.
    asked_stack: AtomicUsize,
    /// spec 010 FR101: who says what it has to say.
    reports: crate::reporting::Reports,
    /// spec 044 FR48: whether other runs share the process ([`Session::shares_process`]).
    shares: AtomicBool,
    /// spec 044 FR58: the task manager's workers that ran something of it, and the threads of the desks.
    ran_on: Mutex<RanOn>,
    /// spec 044 FR58: its own share of what it leaves, until it's over; then whether somebody still has one.
    share: Mutex<(Option<Arc<Share>>, Weak<Share>)>,
    /// spec 044 FR48: [`STAYS`], [`MAY_LEAVE`], [`WRITES`] or [`LEFT`].
    place: AtomicU8,
    /// spec 044 FR62: whether it leaves before it runs code of its file's own, or changes something outside ([`Session::only_imports_run`]).
    only_imports: AtomicBool,
    /// What it left for.
    left_for: slean_base::sync::OnceLock<&'static str>,
    /// spec 044 FR41: where its effects are noted ([`crate::runs`]; 0: nowhere).
    effects_at: AtomicUsize,
    own_files: crate::runs::OwnFiles,
    open_files: Arc<crate::open_files::OpenFiles>,
    /// Whether it has had a socket ([`may_have_a_socket`]).
    had_a_socket: AtomicBool,
}

/// [`Session::place`]: the run goes on in this process to its end.
const STAYS: u8 = 0;
/// [`Session::place`]: what runs it can run it from the start in a process of its own, as it has
/// changed nothing outside.
const MAY_LEAVE: u8 = 1;
/// [`Session::place`]: it does.
const LEFT: u8 = 2;
/// spec 044 FR62: a run that changes nothing outside is about to write its result: nobody else has it leave any more, so whoever waits for its end finds that file whole. It still leaves by itself, before
/// it would change anything.
const WRITES: u8 = 3;

thread_local! {
    /// The session bound to this thread.
    static CURRENT: RefCell<Option<Arc<Session>>> = const { RefCell::new(None) };
    /// What [`acts`] counts.
    static ACTS: core::cell::Cell<(u64, u64)> = const { core::cell::Cell::new((0, 0)) };
}

/// What this thread did so far that a kept result of it wouldn't do again: how many tasks it made for a
/// session, and how often its Lean code reached outside Lean ([`crate::observe`]).
pub fn acts() -> (u64, u64) {
    ACTS.with(|a| a.get())
}

/// This thread's Lean code reached outside Lean ([`acts`]).
pub(crate) fn reached_outside() {
    ACTS.with(|a| a.set((a.get().0, a.get().1 + 1)));
}

impl Session {
    /// A new session, with the process's streams.
    pub fn new() -> Arc<Session> {
        slean_base::env::runs_have_their_own(slean_base::env::OfTheRun {
            variable: env_var,
            told,
        });
        let share = Arc::new(Share::default());
        let others = Arc::downgrade(&share);
        Arc::new_cyclic(|me: &std::sync::Weak<Session>| Session {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            since: slean_base::regions::generation(),
            run: {
                let me = me.clone();
                desks::Run::new(move || Some(Arc::new(Work(me.upgrade()?)) as Arc<dyn desks::Runs>))
            },
            cells: Mutex::new(HashMap::new()),
            locals: Mutex::new(HashMap::new()),
            streams: [
                AtomicUsize::new(0),
                AtomicUsize::new(0),
                AtomicUsize::new(0),
            ],
            exit: Mutex::new(None),
            pass_through_exit: AtomicBool::new(false),
            files: [
                AtomicUsize::new(0),
                AtomicUsize::new(0),
                AtomicUsize::new(0),
            ],
            life: Life::default(),
            is_left_over: Mutex::default(),
            idle: slean_base::sync::Condvar::new(),
            held: Mutex::new(Vec::new()),
            env: Mutex::new(HashMap::new()),
            told: Mutex::new(HashMap::new()),
            cwd: Mutex::new(None),
            priorities: Mutex::new(Vec::new()),
            title: Mutex::new(None),
            tool: OnceLock::new(),
            interrupted: AtomicBool::new(false),
            stop: crate::stop::State::new(),
            workers: AtomicI64::new(-1),
            queue: OnceLock::new(),
            stack: AtomicUsize::new(0),
            asked_stack: AtomicUsize::new(0),
            reports: crate::reporting::Reports::default(),
            shares: AtomicBool::new(false),
            ran_on: Mutex::default(),
            share: Mutex::new((Some(share), others)),
            place: AtomicU8::new(STAYS),
            only_imports: AtomicBool::new(false),
            left_for: slean_base::sync::OnceLock::new(),
            effects_at: AtomicUsize::new(0),
            own_files: crate::runs::OwnFiles::new(),
            open_files: Default::default(),
            had_a_socket: AtomicBool::new(false),
        })
    }

    /// spec 044 FR8: the session is a run of `tool`, another of the toolchain's than the process: a
    /// module that Lake elaborates in its own process is one of `lean`. `IO.appPath` is that tool's.
    pub fn run_as(&self, tool: &'static str) {
        let _ = self.tool.set(tool);
    }

    /// Marks this session as the process's own top-level CLI session so `IO.Process.exit` exits
    /// the process cleanly (running process exit hooks) instead of unwinding through `extern "C"`.
    pub fn set_pass_through_exit(&self) {
        self.pass_through_exit.store(true, Ordering::Relaxed);
    }

    /// spec 044 FR48: the session's run is one of several that share this process: what it needs of a
    /// process and can't have a part of here, it leaves for (`may_leave`: its host then runs it
    /// again in a process of its own), or has in another way.
    pub fn shares_process(&self, may_leave: bool) {
        self.shares.store(true, Ordering::Release);
        let place = if may_leave { MAY_LEAVE } else { STAYS };
        self.place.store(place, Ordering::Release);
    }

    /// spec 044 FR62: the session may leave, and does so before any code runs that its file has itself, and before it changes anything outside. So only what its imports
    /// brought runs here beside others: no memory is written that isn't its own, as code of any kind could do, and nothing that it did is done twice.
    pub fn only_imports_run(&self) {
        self.shares_process(true);
        self.only_imports.store(true, Ordering::Release);
    }

    /// spec 010 FR58: the session's `lean` was given `-j n`: what its threads spread takes at most `n` of them.
    pub(crate) fn set_threads(&self, n: usize) {
        self.run.keep_to(n);
    }

    /// spec 010 FR116: whose work it is that its threads hand in.
    pub fn as_a_run(&self) -> &Arc<desks::Run> {
        &self.run
    }

    /// spec 044 FR57: the session's `lean` was given `--tstack`: a thread of Lean's that begins to work for it from now on uses `size` bytes of its
    /// stack at most.
    pub(crate) fn set_stack(&self, size: usize) {
        self.stack.store(size, Ordering::Relaxed);
    }

    /// spec 044 FR57: the session's code asks for a stack of `size` bytes for each thread that starts from now on.
    pub(crate) fn ask_for_stack(&self, size: usize) {
        self.asked_stack.store(size, Ordering::Relaxed);
    }

    /// What it asked for last ([`Session::ask_for_stack`]), 0 where it didn't.
    pub(crate) fn asked_stack(&self) -> usize {
        self.asked_stack.load(Ordering::Relaxed)
    }

    /// spec 010 FR77: the session is a module's, whose `lean` has `n` workers in stock Lean.
    pub(crate) fn set_workers(&self, n: u32) {
        self.workers.store(i64::from(n), Ordering::Relaxed);
        if let Some(q) = self.queue.get() {
            q.may_have(n);
        }
    }

    /// How many workers stock Lean has for the session's tasks, if it is a module's.
    pub(crate) fn workers(&self) -> Option<u32> {
        u32::try_from(self.workers.load(Ordering::Relaxed)).ok()
    }

    /// spec 044 FR48: whether other runs share the process.
    pub(crate) fn shares(&self) -> bool {
        self.shares.load(Ordering::Acquire)
    }

    /// spec 044 FR48: the run changes something outside, or writes its result: it goes on here to
    /// its end. `false` when it left: it must not. (One that changes nothing outside here, spec 044 FR62, leaves now, if it hasn't yet.)
    pub(crate) fn stays(&self) -> bool {
        if self.only_imports.load(Ordering::Acquire) {
            return !self.leaves("a change outside");
        }
        self.place
            .compare_exchange(MAY_LEAVE, STAYS, Ordering::AcqRel, Ordering::Acquire)
            != Err(LEFT)
    }

    /// spec 044 FR39: whether the session is over, as [`over`] says it of the one bound to this thread.
    pub fn is_over(&self) -> bool {
        self.stop.gone()
    }

    /// spec 044 FR9: cancels the session (its client went away): `IO.checkCanceled` is true from
    /// then on in its own thread and its tasks, so that its elaboration stops at the next check.
    pub fn interrupt(&self) {
        self.interrupted.store(true, Ordering::Release);
    }

    /// spec 044 FR8: overrides environment variables for this session (seen by `IO.getEnv`,
    /// `UV.System.osGetenv`, and children spawned with `inheritEnv = true`, without mutating the
    /// process environment). What slean tells a run by one of its own is seen by slean alone.
    pub fn set_env(&self, vars: impl IntoIterator<Item = (String, String)>) {
        for (k, v) in vars {
            match slean_base::env::is_one_of_slean_s_to_a_run(&k) {
                true => drop(lock(&self.told).insert(k, v)),
                false => drop(lock(&self.env).insert(k, Some(v))),
            }
        }
    }

    /// spec 044 FR8: marks environment variable `name` as unset within this session.
    pub fn unset_env(&self, name: impl Into<String>) {
        lock(&self.env).insert(name.into(), None);
    }

    /// spec 044 FR39: the session's run is over, as a `lean` process is at its `exit`: what it printed
    /// is flushed, it changes nothing outside it any more ([`over`]), and nobody waits for its
    /// tasks. Those that are queued or run go on, on threads the other sessions don't need
    /// ([`crate::task::end_session`]); after the last of them, or here, the session lets go of what it holds
    /// ([`Session::release`]).
    pub fn end(self: &Arc<Self>) {
        if self.close() {
            crate::task::end_session(self);
        }
    }

    /// spec 044 FR10: ends a session that was stopped, by the thread that waited for it. What it
    /// buffered was written by the thread that stopped it, or is lost with it
    /// ([`Session::last_words`]).
    pub(crate) fn end_stopped(self: &Arc<Self>) {
        // (what of its work isn't over never will be: whoever waits for some of it in another session is told)
        self.run.is_lost();
        self.drop_output();
        self.end_input();
        self.lets_go_of_what_is_open(self.stop.how().is_some_and(|how| how.writes_streams()));
        self.end_without_its_thread();
    }

    /// spec 044 FR8: whoever wants to remove the directory that it's in may.
    fn is_in_no_directory(&self) {
        if let Some(dir) = &mut *lock(&self.cwd) {
            dir.is_in = None;
        }
    }

    /// spec 044 FR46: its files, pipes and sockets are let go of, whatever its own threads still do with them; what the C streams of the files hold is written first where they're to be `flush`ed.
    fn lets_go_of_what_is_open(&self, flush: bool) {
        self.is_in_no_directory();
        self.open_files.let_go(flush);
        // (it was said before that the session is over, and who opens one says so before he asks that)
        core::sync::atomic::fence(Ordering::SeqCst);
        if self.had_a_socket.load(Ordering::Relaxed) {
            crate::uv::event_loop::lets_go_of(self.id);
        }
    }

    /// spec 044 FR39: waits, for at most `timeout`, until none of the session's tasks is queued or runs,
    /// once its own run returned: what the end of a program whose `main` returns waits for
    /// (`~task_manager`). Whether none is left. A task that waits for a promise isn't waited for: stock
    /// Lean's manager has it in no queue, and nothing may ever resolve the promise.
    ///
    /// spec 010 FR91, FR116: what it handed in and nobody comes for, as the system gives no thread, this does.
    pub fn wait_idle(self: &Arc<Self>, timeout: Option<std::time::Duration>) -> bool {
        // (what it waits for may need this thread's place)
        desks::rests(|| self.is_idle_within(timeout))
    }

    fn is_idle_within(self: &Arc<Self>, timeout: Option<std::time::Duration>) -> bool {
        let deadline = timeout.map(|t| std::time::Instant::now() + t);
        // (that was told to nobody before)
        self.life.changes(|life| life | REFUSED);
        let mut held = lock(&self.is_left_over);
        while self.active() {
            if self.life.changes(|life| life & !REFUSED) & REFUSED != 0 {
                drop(held);
                {
                    let _bound = task_enter(Some(self));
                    desks::does_what_nobody_comes_for();
                }
                held = lock(&self.is_left_over);
                continue;
            }
            held = match deadline {
                None => self.idle.wait(held).unwrap_or_else(|e| e.into_inner()),
                Some(d) => {
                    let left = d.saturating_duration_since(std::time::Instant::now());
                    if left.is_zero() {
                        return false;
                    }
                    self.idle
                        .wait_timeout(held, left)
                        .unwrap_or_else(|e| e.into_inner())
                        .0
                }
            };
        }
        true
    }

    /// spec 044 FR39: from now on the session changes nothing outside it: what it wrote stays, what it
    /// writes goes nowhere, its input ends, and its other effects fail ([`over`]). `false`, when it
    /// was stopped before: whoever waits for it ends it ([`Session::end_stopped`]).
    fn close(&self) -> bool {
        if self.stop.how().is_some() {
            return false;
        }
        if self.stop.left() {
            return true;
        }
        self.flush_streams();
        let over = self.stop.set_over();
        if over {
            self.drop_output();
            self.end_input();
            self.lets_go_of_what_is_open(true);
        }
        over
    }

    /// The session ended ([`Session::end`]): how many of its tasks are queued or run. `None` when it had
    /// ended.
    pub(crate) fn set_ended(&self) -> Option<usize> {
        let was = self.life.changes(|life| life | ENDED);
        if was & ENDED != 0 {
            return None;
        }
        self.says_what_is_left();
        Some((was / A_TASK) as usize)
    }

    /// One of the session's tasks can run now. Whether it may: once the session is over ([`Session::release`]) none does, and this one isn't counted.
    #[must_use]
    pub(crate) fn task_queued(&self) -> bool {
        let was = self.life.0.fetch_add(A_TASK, Ordering::SeqCst);
        if was & OVER != 0 {
            self.life.0.fetch_sub(A_TASK, Ordering::SeqCst);
            return false;
        }
        if was & ENDED != 0 {
            // (each says it, not the first one alone: another one's word may still be on its way, and nobody may wait for this task)
            self.says_what_is_left();
        }
        true
    }

    /// One of the session's tasks ran, or never will: whether the session ended, it was the last, and
    /// no thread is stuck in it ([`Session::release`] is the caller's to call then).
    pub(crate) fn task_ran(&self) -> bool {
        let is = self.life.0.fetch_sub(A_TASK, Ordering::SeqCst) - A_TASK;
        if is >= A_TASK {
            return false;
        }
        self.says_what_is_left();
        is & (ENDED | RUNS_ON) == ENDED && !self.stop.stuck()
    }

    /// The calling thread has ended the session, or one of its tasks can run though it has ended, or nothing of it runs any more: so [`LEFT_OVER`] counts it or doesn't, as it
    /// is by now, and whoever waits looks again. (Of several that come here at once the last one comes after all of their changes, and with that lock held nobody is between his
    /// look and his sleep.)
    fn says_what_is_left(&self) {
        {
            let mut is_counted = lock(&self.is_left_over);
            let life = self.life.is();
            let counts = life & (ENDED | OVER) == ENDED && life >= A_TASK;
            match (std::mem::replace(&mut *is_counted, counts), counts) {
                (false, true) => _ = LEFT_OVER.fetch_add(1, Ordering::AcqRel),
                (true, false) => _ = LEFT_OVER.fetch_sub(1, Ordering::AcqRel),
                _ => {}
            }
        }
        self.idle.notify_all();
    }

    /// The session's run left, was stopped or has exited: the session ends now, and lets go of what it holds only after its thread is
    /// done too ([`Session::run_over`]). That one makes tasks as before, and nobody else may give up a task that is being made
    /// ([`crate::task::abandon_tasks`]).
    pub(crate) fn end_without_its_thread(self: &Arc<Self>) {
        // (unless that thread is done: then it ended the session itself, but for one that was stopped)
        let was = self.life.changes(|life| match life & (ENDED | DONE) {
            0 => life | RUNS_ON,
            _ => life,
        });
        if was & (ENDED | DONE) == 0 {
            // (it may stop on its way, holding what others wait for)
            crate::stop::watch();
        }
        crate::task::end_session(self);
    }

    /// The thread that ran the session is done with it, and ends it unless that was done.
    pub(crate) fn run_over(self: &Arc<Self>) {
        let was = self.life.changes(|life| (life | DONE) & !RUNS_ON);
        let ran_on = was & (ENDED | RUNS_ON) == ENDED | RUNS_ON;
        if ran_on && was < A_TASK && !self.stop.stuck() {
            self.release();
        } else {
            self.end();
        }
    }

    /// Whether nothing of the session runs, once it ended: it can let go of what it holds.
    pub(crate) fn all_over(&self) -> bool {
        let life = self.life.is();
        life & OVER != 0 || life < A_TASK && life & RUNS_ON == 0 && !self.stop.stuck()
    }

    /// Whether something of the session still runs though it has ended, a task or the thread that ran it, or stays where it is for good. (For who has the session, or finds that nobody has it any more: then nothing does.)
    pub fn runs_on(&self) -> bool {
        self.has_ended() && !self.all_over()
    }

    /// Whether the session ended ([`Session::set_ended`]). (Where it ends right after this, what's queued then begins at once, beside the others:
    /// `Queue::leaves`.)
    pub(crate) fn has_ended(&self) -> bool {
        self.life.is() & ENDED != 0
    }

    /// Whether any of the session's tasks is queued or runs.
    pub(crate) fn active(&self) -> bool {
        let life = self.life.is();
        life & OVER == 0 && life >= A_TASK
    }

    /// spec 044 FR39: the session ended and nothing of it runs any more, as whoever calls this was told: from now on it's over, its tasks that wait never run
    /// ([`crate::task::abandon_tasks`]), and it lets go of what it holds, with them the promises they
    /// wait for. Called without a lock of the task manager's. That's a module's whole environment, and freed by others
    /// (FR47): the module's answer waits for this.
    pub(crate) fn release(self: &Arc<Self>) {
        // (since then somebody may have let one of its tasks run: that one's end comes back here. So it's asked in the step that says it, which one alone takes)
        let is_over = |life| life < A_TASK && life & (ENDED | RUNS_ON | OVER) == ENDED;
        let was = self.life.changes(|life| match is_over(life) {
            true => life | OVER,
            false => life,
        });
        if !is_over(was) {
            return;
        }
        let of_tasks = crate::task::abandon_tasks(self);
        let workers = lock(&self.ran_on).clone();
        let left = Left {
            workers: workers.clone(),
            ..self.let_go(of_tasks)
        };
        // spec 044 FR58: it's freed once its workers have let go of what they remember of it
        let share = lock(&self.share).0.take();
        match &share {
            Some(share) => {
                share.takes(left);
                share.ends();
            }
            None => crate::ended::keep(left),
        }
        // (what a desks' thread remembers of it went as that last lay down or began something of another run)
        crate::task::tell_workers(&workers.of_tasks, crate::task::FORGETS);
    }

    /// What tasks of the session held that never run, since it's over: freed as all that it held is.
    pub(crate) fn lets_go_of(&self, of_tasks: Vec<usize>) {
        crate::ended::keep(Left {
            objects: vec![Kept::since(self.since, Objects(of_tasks))],
            ..Left::default()
        });
    }

    /// The session's own cells, the objects handed to it ([`hold`]) and its streams, which it holds no more, and `of_tasks`, what its tasks held.
    fn let_go(&self, of_tasks: Vec<usize>) -> Left {
        for f in &self.files {
            f.store(0, Ordering::Release);
        }
        let cells: Vec<usize> = lock(&self.cells).drain().map(|(_, c)| c).collect();
        let held = std::mem::take(&mut *lock(&self.held));
        let streams = self.streams.iter().map(|s| s.swap(0, Ordering::AcqRel));
        let all = of_tasks.into_iter().chain(cells).chain(held);
        Left {
            objects: vec![Kept::since(self.since, Objects(all.collect()))],
            streams: vec![Objects(streams.collect())],
            ..Left::default()
        }
    }

    /// The session's number, unique in the process (never 0).
    pub fn id(&self) -> u64 {
        self.id
    }

    /// spec 044 FR7: the session's standard stream `i` (0 input, 1 output, 2 error) is `stream`.
    ///
    /// # Safety
    /// `stream` is a live `IO.FS.Stream` object, whose reference the session takes.
    pub unsafe fn set_stream(&self, i: usize, stream: *mut lean_object) {
        // SAFETY: the session's streams are read from any of its threads: multi-threaded; the old
        // stream's reference is the session's.
        unsafe {
            crate::object::lean_mark_mt(stream);
            let old = self.streams[i].swap(stream as usize, Ordering::AcqRel);
            if old != 0 {
                lean_dec(old as *mut lean_object);
            }
        }
    }

    /// spec 044 FR7: the session's standard stream `i` (0 input, 1 output, 2 error) reads from or
    /// writes to `file`, through a C stream of its own; what it writes to its output is there once
    /// [`Session::flush_streams`] ran, what it writes to its error at once.
    pub fn capture(
        &self,
        i: usize,
        file: impl Into<slean_os::descriptors::Owned>,
    ) -> std::io::Result<()> {
        let own = slean_os::descriptors::Descriptor::of(file)?;
        let f = crate::io::stream_over(own, if i == 0 { c"rb" } else { c"wb" });
        let f = f.map_err(|_| std::io::Error::last_os_error())?;
        // SAFETY: the handle object takes the stream, the session the handle's
        // stream object.
        unsafe {
            // The session's standard error is unbuffered, as C's `stderr` is: what it prints
            // (`dbg_trace`, `IO.eprintln`) reaches the client before the session's next output.
            if i == 2 {
                libc::setvbuf(f, std::ptr::null_mut(), libc::_IONBF, 0);
            }
            let stream = crate::io::stream_of_file(f);
            self.set_stream(i, stream);
            self.files[i].store(f as usize, Ordering::Release);
        }
        Ok(())
    }

    /// The C stream under the session's standard stream `i` ([`Session::capture`]), if it has one of
    /// its own.
    pub(crate) fn file(&self, i: usize) -> Option<core::ptr::NonNull<libc::FILE>> {
        core::ptr::NonNull::new(self.files[i].load(Ordering::Acquire) as *mut libc::FILE)
    }

    /// Flushes the C streams under the session's standard output and error ([`Session::capture`]).
    /// Not its input's: a thread reading it holds that stream's lock until its read returns (spec
    /// 044 FR10: an exit from a task flushed it, and waited for the worker's next message).
    pub fn flush_streams(&self) {
        for f in &self.files[1..] {
            let f = f.load(Ordering::Acquire);
            if f != 0 {
                // SAFETY: a C stream the session's handle object keeps open while the session
                // lives.
                unsafe { crate::io::flushes(f as *mut libc::FILE) };
            }
        }
    }

    /// spec 044 FR10: what the session writes from now on to its captured standard output and
    /// error goes nowhere: their descriptors are pointed at the null device (a process prints nothing
    /// after its exit); what it wrote before stays where it went once flushed. (Allocates nothing: [`crate::stop::stop`].)
    pub(crate) fn drop_output(&self) {
        [1, 2]
            .into_iter()
            .filter_map(|i| self.fd(i))
            .for_each(slean_os::descriptors::point_at_null);
    }

    /// spec 044 FR10: a read of the session's captured standard input ends at once, as the
    /// process's exit ends it ([`slean_os::descriptors::ends_its_input`]).
    fn end_input(&self) {
        self.fd(0)
            .into_iter()
            .for_each(slean_os::descriptors::ends_its_input);
    }

    /// The descriptor under the session's standard stream `i`, if it has one of its own.
    fn fd(&self, i: usize) -> Option<i32> {
        // SAFETY: a C stream the session's handle object keeps open while the session lives.
        self.file(i)
            .map(|f| unsafe { crate::io::fd_of(f.as_ptr()) })
    }

    /// spec 044 FR10: how the session was stopped, and who waits for it ([`crate::stop`]).
    pub(crate) fn stop(&self) -> &crate::stop::State {
        &self.stop
    }

    pub(crate) fn effects_at(&self) -> usize {
        self.effects_at.load(Ordering::Acquire)
    }

    pub(crate) fn note_effects_at(&self, at: usize) {
        self.effects_at.store(at, Ordering::Release);
    }

    /// spec 044 FR46: what the session has open.
    pub(crate) fn open_files(&self) -> &Arc<crate::open_files::OpenFiles> {
        &self.open_files
    }

    pub(crate) fn own_files(&self) -> &crate::runs::OwnFiles {
        &self.own_files
    }

    pub(crate) fn reports(&self) -> &crate::reporting::Reports {
        &self.reports
    }

    /// spec 044 FR10: the last a stopped session prints: `message` to its standard error, then, when
    /// its process would have written that at its end (`flush`), what its standard output buffers. No
    /// lock is waited for and nothing allocated: a buffer another thread holds is left alone.
    pub(crate) fn last_words(&self, mut message: &[u8], flush: bool) {
        let file = |i: usize| self.files[i].load(Ordering::Acquire) as *mut libc::FILE;
        // SAFETY: C streams the session's handle objects keep open while the session lives; the
        // error's is unbuffered ([`Session::capture`]), so that its descriptor is written straight;
        // `message` is read within its length.
        unsafe {
            let fd = self.fd(2).unwrap_or(2);
            while !message.is_empty() {
                let writes = || libc::write(fd, message.as_ptr().cast(), message.len() as _);
                let n = slean_os::descriptors::uses(fd, writes);
                if n <= 0 {
                    break;
                }
                message = &message[n as usize..];
            }
            if flush && !file(1).is_null() {
                slean_os::descriptors::flush(file(1).cast());
            }
        }
    }

    /// The session's standard stream `i` (borrowed: the session holds it while it lives), or
    /// `None` for the process's.
    pub(crate) fn stream(&self, i: usize) -> Option<*mut lean_object> {
        let s = self.streams[i].load(Ordering::Acquire) as *mut lean_object;
        (!s.is_null()).then_some(s)
    }

    /// The session's own cell for the global cell `r` (borrowed: the session holds it), made on
    /// first use with the value `r` holds then.
    fn cell(&self, r: *mut lean_object) -> *mut lean_object {
        let mut cells = lock(&self.cells);
        if let Some(&c) = cells.get(&(r as usize)) {
            return c as *mut lean_object;
        }
        // spec 044 FR11: a cell whose initializer draws what each session must draw again starts
        // from a value of its own
        let fresh = lock(&FRESH)
            .iter()
            .find(|(g, _)| *g == r as usize)
            .map(|&(_, f)| f);
        // SAFETY: `r` is a global cell, multi-threaded and alive for good, which no session writes;
        // its value is read with a new reference (or a fresh owned value is made), which the new
        // cell takes. The new cell is multi-threaded: the session's tasks share it.
        let c = unsafe {
            // read with no session bound: the global cell's own value
            let v = match fresh {
                Some(f) => f(),
                None => {
                    let _unbound = Bound::new(None);
                    crate::object::lean_st_ref_get(r)
                }
            };
            let c = crate::object::lean_st_mk_ref(v);
            crate::object::lean_mark_mt(c);
            c
        };
        cells.insert(r as usize, c as usize);
        c
    }

    /// The session's own thunk for the global thunk `t` (borrowed: the session holds it), made on first use with the function that `t` has.
    fn thunk(&self, t: *mut lean_object) -> *mut lean_object {
        let mut cells = lock(&self.cells);
        if let Some(&own) = cells.get(&(t as usize)) {
            return own as *mut lean_object;
        }
        // SAFETY: `t` is a thunk that's never freed, nor its function (`freeze`). Only a thread without a session takes that out, whose thunk it is then.
        let own = unsafe {
            let f = (*lean_to_thunk(t)).m_closure.load(Ordering::Acquire);
            if f.is_null() {
                return t;
            }
            lean_inc(f);
            let own = lean_mk_thunk(f);
            crate::object::lean_mark_mt(own);
            own
        };
        cells.insert(t as usize, own as usize);
        own
    }

    /// Runs `f` with this session bound to the calling thread (and to the tasks `f` creates):
    /// `Ok` with its result, or the panic that ended it early, which ends only the session (spec
    /// 044 FR10; an exit ends it without unwinding, [`end_by_exit`]). Fires [`on_session_switch`] hooks when this thread last ran
    /// another session (spec 044 FR3, matching `task_enter` for reused pool threads).
    pub fn run<R>(self: &Arc<Session>, f: impl FnOnce() -> R) -> Result<R, Ended> {
        CARRY.store(true, Ordering::Relaxed);
        switch_thread_to(Some(self));
        let _bound = Bound::new(Some(self.clone()));
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
            Ok(r) => Ok(r),
            Err(p) => Err(Ended::Panic(
                p.downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "a panic".to_string()),
            )),
        }
    }

    /// The exit code `IO.Process.exit` ended the session with, if it did.
    pub fn exit_code(&self) -> Option<i32> {
        *lock(&self.exit)
    }
}

/// How a session's run ended early.
#[derive(Debug, PartialEq, Eq)]
pub enum Ended {
    /// Its Lean code exited with this code ([`end_by_exit`], [`Session::exit_code`]).
    Exit(i32),
    /// A panic, with its message.
    Panic(String),
    /// What would have ended its process ([`crate::stop::stop`]): its message is written.
    Stopped(crate::stop::Stop),
    /// It needs a process of its own ([`leave`]), and is to start over there: what it printed is
    /// dropped, and it changed nothing.
    Left,
}

impl Drop for Session {
    fn drop(&mut self) {
        FREED.fetch_add(1, Ordering::Relaxed);
        // spec 044 OQ2, FR47: nothing runs its work any more (its last task ended), whatever its runner
        // waited for: what it holds goes, and what other crates keep for it
        let left = Left {
            id: Some(self.id),
            locals: std::mem::take(&mut *lock(&self.locals)),
            workers: std::mem::take(&mut *lock(&self.ran_on)),
            ..self.let_go(Vec::new())
        };
        // (perhaps with a lock of the task manager's held, so nobody is told here)
        let (own, others) = std::mem::take(&mut *lock(&self.share));
        if let Some(own) = own {
            own.ends();
            crate::ended::keep(left);
        } else if let Some(share) = others.upgrade() {
            share.takes(left);
        } else {
            crate::ended::keep(left);
        }
    }
}

/// A binding of a session (or of none) to the calling thread, undone when dropped, and how much of its stack the thread had before.
pub(crate) struct Bound(
    Option<Arc<Session>>,
    Option<slean_base::stack::Before>,
    // (what the thread was in, for the desks: spec 010 FR116)
    Option<desks::In>,
    // (whether what it made was for the process: spec 010 FR120)
    bool,
);

impl Bound {
    fn new(s: Option<Arc<Session>>) -> Bound {
        let run = desks::In::from(s.as_ref().map(|s| s.run.clone()));
        Bound::with(s, run)
    }

    fn with(s: Option<Arc<Session>>, run: desks::In) -> Bound {
        let its = s.as_ref().map(|s| (s.id, s.stack.load(Ordering::Relaxed)));
        // (the process's own command lasts as long as the process, and any other session's run doesn't)
        let stays = s
            .as_ref()
            .is_some_and(|s| s.pass_through_exit.load(Ordering::Relaxed));
        let was_for_all = crate::alloc::for_the_process(Some(stays));
        let (old, was_in) = rebind(s, run);
        let before = match its {
            // (what goes on for the same session has what is left of its own, and what no session's is, of whatever is there)
            Some((id, size)) if old.as_ref().is_none_or(|old| old.id != id) => begin_on(size),
            _ => None,
        };
        Bound(old, before, Some(was_in), was_for_all)
    }
}

/// spec 044 FR57: the calling thread begins to work for a session whose `lean` was told to use `size` bytes of stack (0: it wasn't). A thread
/// of Lean's has that much from here on, as one has there that is started for this. Any other has a stack for what it does, there too.
fn begin_on(size: usize) -> Option<slean_base::stack::Before> {
    // (all that there is, too, on a thread that has just what the session's code asked for)
    let whole = size == 0 || crate::init::is_the_runs();
    let most = if whole { usize::MAX } else { size };
    crate::init::on_lean_stack().then(|| slean_base::stack::keep_to(most))
}

/// spec 044 FR57: the bound session has read its command line, and its shell begins here, on a thread of Lean's that was bound to it before
/// ([`Bound`] gives the thread its stack back).
#[cfg(feature = "lean-lib")]
pub(crate) fn shell_begins() {
    if let Some(size) = stack() {
        let _ = begin_on(size);
    }
}

/// spec 044 FR57: how much of a stack the bound session's `lean` was told to use, if it was.
pub(crate) fn stack() -> Option<usize> {
    let size = CURRENT.with(|c| Some(c.borrow().as_ref()?.stack.load(Ordering::Relaxed)))?;
    (size != 0).then_some(size)
}

/// Binds `s`, or no session, to the calling thread, which is in `run` then: the binding it replaces, and what it was in.
fn rebind(s: Option<Arc<Session>>, run: desks::In) -> (Option<Arc<Session>>, desks::In) {
    let id = s.as_ref().map_or(0, |s| s.id);
    // spec 044 FR10: what a signal handler reads names a session `CURRENT` holds, or none
    crate::stop::bound(std::ptr::null());
    let here = s.as_ref().map_or(std::ptr::null(), Arc::as_ptr);
    let old = CURRENT.with(|c| std::mem::replace(&mut *c.borrow_mut(), s));
    crate::stop::bound(here);
    slean_base::session_cache::follow(id);
    (old, desks::in_run(run))
}

impl Drop for Bound {
    fn drop(&mut self) {
        if let Some(before) = self.1 {
            slean_base::stack::back(before);
        }
        let was_in = self.2.take().expect("there until this");
        drop(rebind(self.0.take(), was_in));
        crate::alloc::for_the_process(Some(self.3));
    }
}

/// Binds the session `s` to the calling thread until the result is dropped.
pub fn bind(s: Arc<Session>) -> impl Drop {
    Bound::new(Some(s))
}

/// `f`, to run on a thread of its own in the calling thread's session (spec 044 FR4): what a thread that
/// has none keeps, it keeps for the process.
pub fn carry<T>(f: impl FnOnce() -> T) -> impl FnOnce() -> T {
    let session = current();
    move || {
        // (whoever starts it waits for it, in no `rests`: so it's there besides those that the run was given, spec 010 FR116)
        let beside = |s: Arc<Session>| {
            let run = desks::In::beside(Some(s.run.clone()));
            Bound::with(Some(s), run)
        };
        let _bound = session.map(beside);
        f()
    }
}

/// spec 010 FR116: a session as the desks see it. What was handed in for it and isn't over has this, and so the session.
struct Work(Arc<Session>);

impl desks::Runs for Work {
    fn within(&self, f: &mut dyn FnMut()) {
        let _bound = task_enter(Some(&self.0));
        f();
    }

    // (as one of its tasks: the session keeps what it holds until all of them are over)
    fn is_begun(&self) -> bool {
        self.0.task_queued()
    }

    fn is_done(&self) {
        if self.0.task_ran() {
            self.0.release();
        }
    }

    fn is_refused(&self) {
        self.0.life.changes(|life| life | REFUSED);
        self.0.says_what_is_left();
    }
}

/// What the desks' threads need of the runtime, said once.
pub(crate) fn desks_know_the_runtime() {
    #[cfg(unix)]
    desks::as_a_stack_changes(crate::stack_overflow::note_stack);
    desks::counts_heartbeats(
        crate::alloc::get_num_heartbeats,
        crate::alloc::set_heartbeats,
    );
    desks::as_one_leaves(a_desk_leaves);
    desks::as_one_lets_go(a_desk_lets_go);
    desks::knows_what_tasks_leave(crate::task::workers_left);
}

/// Whether a session is bound to the calling thread.
pub fn bound() -> bool {
    CURRENT.with(|c| c.borrow().is_some())
}

/// The tool the calling thread's session is a run of, when that is not the process's own
/// ([`Session::run_as`]).
pub fn tool() -> Option<&'static str> {
    current()?.tool.get().copied()
}

/// The session bound to the calling thread.
pub fn current() -> Option<Arc<Session>> {
    CURRENT.with(|c| c.borrow().clone())
}

/// The number of the session bound to the calling thread, 0 for none (slean-ir's interpreter keeps
/// `[init]` values and caches per session).
pub fn bound_session_id() -> u64 {
    bound_id().unwrap_or(0)
}

/// spec 044 OQ2: the bound session takes the reference `o` (an object's address), released when
/// the session ends; with none bound the reference is kept for good.
///
/// # Safety
/// `o` is an owned reference to a live object, or a scalar.
pub unsafe fn hold(o: usize) {
    take(o)
}

/// spec 044 FR5: [`hold`] for the value of an `[init]` declaration, which the session's threads share from
/// here on. It first waits for the tasks the value holds, as stock Lean does where it makes such a value the
/// process's (`mark_persistent`): so a file waits, as it imports, for a task an import's initializer
/// started, and what that prints is the file's.
///
/// # Safety
/// `o` is an owned reference to a live object, or a scalar.
pub unsafe fn hold_init(o: usize) {
    let v = o as *mut lean_object;
    if !lean_is_scalar(v) {
        // SAFETY: the caller's reference, kept over both calls.
        unsafe {
            crate::object::wait_for_tasks_in(v);
            crate::object::lean_mark_mt(v);
        }
    }
    take(o)
}

/// [`hold`] for the runtime's own callers, whose `o` is an owned reference by their ABI
/// (`Runtime.forget`'s argument, [`crate::object::lean_runtime_forget`]).
pub(crate) fn take(o: usize) {
    if let Some(s) = current() {
        lock(&s.held).push(o);
    }
}

/// spec 044 FR3: the cell a read or write of `r` uses: `r` itself, unless it is a global cell and
/// a session is bound, whose own cell for it it is then.
///
/// # Safety
/// `r` is a live reference cell.
#[inline(always)]
pub(crate) unsafe fn cell_of(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: a live cell (the caller's contract).
    if unsafe { crate::cell_reads::marks(r) }.load(Ordering::Relaxed) & GLOBAL_CELL == 0 {
        return r;
    }
    cell_of_global(r)
}

/// spec 044 FR60: the thunk that whoever asks for the value of `t` uses: `t` itself, unless it is one that was there before the sessions and had no value then, and a session is
/// bound, whose own thunk for it it is. That one runs the same function once for the session, and has its value, which `t` never gets.
///
/// # Safety
/// `t` is a live thunk.
#[inline(always)]
pub unsafe fn thunk_of(t: *mut lean_object) -> *mut lean_object {
    // SAFETY: a live thunk (the caller's contract), whose `m_other` is written before there are sessions.
    if unsafe { AtomicU8::from_ptr(&raw mut (*t).m_other) }.load(Ordering::Relaxed) & GLOBAL_CELL
        == 0
    {
        return t;
    }
    current().map_or(t, |s| s.thunk(t))
}

fn cell_of_global(r: *mut lean_object) -> *mut lean_object {
    match current() {
        Some(s) => s.cell(r),
        None => r,
    }
}

/// spec 044 FR10: `IO.Process.exit` or `IO.Process.forceExit` called by Lean code in a session
/// (that is not its process's own command, [`Session::set_pass_through_exit`]): the session ends
/// as a process would, without unwinding (Rust's unwinding stops at the Lean ABI's `extern "C"`
/// frames, and aborted the process): its first exit code recorded, its output flushed and from
/// then on dropped (a process prints nothing after its exit), a read of its input ended (a
/// language server's worker exits from a task, its main thread waiting for its next message), its
/// tasks canceled. The caller
/// returns an IO error, which ends its Lean code as it propagates, unless that goes on all the same; what runs the session
/// reports the recorded code (`Session::exit_code`) and waits for none of its threads ([`crate::stop::run_apart`]). `false`, nothing done, without such a session.
pub fn end_by_exit(code: i32) -> bool {
    let Some(s) = current() else {
        return false;
    };
    if s.pass_through_exit.load(Ordering::Relaxed) {
        return false;
    }
    crate::reporting::before_the_end();
    lock(&s.exit).get_or_insert(code);
    if s.close() {
        s.stop.exits();
    }
    true
}

/// spec 044 FR48: the code running here needs `what` belongs to a whole process. `true` when its run
/// leaves this one, to start over in a process of its own: from now on nothing it does counts, and the
/// caller returns an error, which ends its Lean code as it propagates. `false` when it goes on here: it
/// has the process to itself, it changed something outside already, or nobody can run it elsewhere
/// ([`shares_process`] tells the first from the others).
pub fn leave(what: &'static str) -> bool {
    current().is_some_and(|s| s.leaves(what))
}

/// spec 044 FR62: [`leave`] for a run that lets only its imports' code run here ([`Session::only_imports_run`]); `false`, nothing done, for any other.
pub fn leaves_before(what: &'static str) -> bool {
    runs_only_imports() && leave(what)
}

/// Whether `stream` is the bound session's own standard output or error ([`Session::capture`]).
pub(crate) fn prints_to_its_own(stream: *mut libc::FILE) -> bool {
    let is_its = |s: &Arc<Session>| {
        let files = &s.files[1..];
        files
            .iter()
            .any(|f| f.load(Ordering::Acquire) == stream as usize)
    };
    CURRENT.with(|c| c.borrow().as_ref().is_some_and(is_its))
}

/// spec 044 FR62: whether the run bound to this thread lets only its imports' code run here ([`Session::only_imports_run`]).
pub fn runs_only_imports() -> bool {
    CURRENT.with(|c| {
        let c = c.borrow();
        c.as_ref()
            .is_some_and(|s| s.only_imports.load(Ordering::Acquire))
    })
}

impl Session {
    /// [`leave`] of this session by a thread that does nothing of its work: one whose time is up leaves so. It counts as one of the session's tasks meanwhile, so nobody lets
    /// go of what the session has, its streams above all. `false`, nothing done, once the session has ended. (Whether the run really ends so, or was over at that very moment, says
    /// whoever waits for it: [`crate::stop::run_apart`].)
    pub fn is_told_to_leave(self: &Arc<Self>, what: &'static str) -> bool {
        let one_more = |life| match life & ENDED {
            0 => life + A_TASK,
            _ => life,
        };
        if self.life.changes(one_more) & ENDED != 0 {
            return false;
        }
        let leaves = self.leaves_from(MAY_LEAVE, what);
        if self.task_ran() {
            self.release();
        }
        leaves
    }

    /// [`leave`] of this session, by a thread that works for it.
    fn leaves(&self, what: &'static str) -> bool {
        self.leaves_from(MAY_LEAVE, what) || self.leaves_from(WRITES, what)
    }

    /// The session leaves if that's its `place`. Whether it has left.
    fn leaves_from(&self, place: u8, what: &'static str) -> bool {
        match self
            .place
            .compare_exchange(place, LEFT, Ordering::AcqRel, Ordering::Acquire)
        {
            Ok(_) => {
                let _ = self.left_for.set(what);
                self.drop_output();
                self.end_input();
                self.stop.leave();
                self.lets_go_of_what_is_open(false);
                true
            }
            Err(place) => place == LEFT,
        }
    }

    /// spec 044 FR48: what the run left the process for ([`leave`]).
    pub fn left_for(&self) -> &'static str {
        self.left_for.get().copied().unwrap_or("?")
    }
}

/// spec 044 FR43: the runs that share a process with code of the process's own.
struct Sharing {
    runs: usize,
    /// Whether that code has a native library, or is about to: no other run may share the process.
    closed: bool,
    /// The last one that asked whether two of them are beside each other ([`has_company`]).
    alone: Weak<Session>,
}

static SHARING: Mutex<Sharing> = Mutex::new(Sharing {
    runs: 0,
    closed: false,
    alone: Weak::new(),
});
/// Whether two of them were seen beside each other. (An import asks for each of its parsers, and 176 of them at once.)
static MET: AtomicBool = AtomicBool::new(false);
static SHARING_LESS: slean_base::sync::Condvar = slean_base::sync::Condvar::new();

/// A run's place in a process that it shares with the process's own code ([`share_process`]).
pub struct Shared(());

impl Drop for Shared {
    fn drop(&mut self) {
        lock(&SHARING).runs -= 1;
        SHARING_LESS.notify_all();
    }
}

/// spec 044 FR43: a run is about to start in this process, beside code of the process's own (Lake's, a
/// lakefile's), until the place it is given is dropped. `None` once that code has loaded a native
/// library ([`alone`]): the run would find its functions, and starts elsewhere.
pub fn share_process() -> Option<Shared> {
    let mut sharing = lock(&SHARING);
    if sharing.closed {
        return None;
    }
    sharing.runs += 1;
    Some(Shared(()))
}

/// spec 012 FR5: whether two of a build's files have run beside each other in this process so far, the one bound to this thread among them. A file makes
/// something for others only from then on: until then it has nobody to share with, and a build whose files run one behind the other never has.
pub fn has_company() -> bool {
    let Some(me) = current().filter(|s| s.shares()) else {
        return false;
    };
    if MET.load(Ordering::Relaxed) {
        return true;
    }
    let mut sharing = lock(&SHARING);
    let other = sharing.alone.upgrade();
    let runs = |s: &Arc<Session>| !Arc::ptr_eq(s, &me) && !s.is_over();
    let met = other.as_ref().is_some_and(runs);
    MET.fetch_or(met, Ordering::Relaxed);
    sharing.alone = Arc::downgrade(&me);
    // (the other one goes with no lock held: this may be all that's left of it)
    drop(sharing);
    drop(other);
    met
}

/// spec 044 FR43: `load`, by which code of the process's own opens a native library for the whole
/// process: once the runs that share the process are over. From then on none starts in it.
pub fn alone<R>(load: impl FnOnce() -> R) -> R {
    let runs = {
        let mut sharing = lock(&SHARING);
        sharing.closed = true;
        sharing.runs
    };
    if runs > 0 {
        crate::task::blocking_always(|| {
            let mut sharing = lock(&SHARING);
            while sharing.runs > 0 {
                sharing = SHARING_LESS
                    .wait(sharing)
                    .unwrap_or_else(|e| e.into_inner());
            }
        });
    }
    load()
}

/// spec 044 FR48: whether [`leave`] would have the run bound to this thread leave.
pub fn may_leave() -> bool {
    current().is_some_and(|s| s.place.load(Ordering::Acquire) == MAY_LEAVE)
}

/// spec 044 FR48: whether the run bound to this thread shares the process with others.
pub fn shares_process() -> bool {
    CURRENT.with(|c| c.borrow().as_ref().is_some_and(|s| s.shares()))
}

/// spec 044 FR48: the run bound to this thread is about to write its result. `false` when it left
/// ([`leave`]) or was stopped: it writes nothing. (One that changes nothing outside here, spec 044 FR62, has none that it writes: it goes on as it is.)
pub fn writes_result() -> bool {
    let goes_on = |s: &Session| s.only_imports.load(Ordering::Acquire) || s.stays();
    current().is_none_or(|s| goes_on(&s) && !s.stop.gone())
}

/// spec 044 FR62: the run bound to this thread is about to write the file that it's there for, slean's own code behind its last command. `false` when it's over. One that changes nothing outside here goes on to its end
/// from now on, whoever tells it to leave.
pub(crate) fn writes_its_own() -> bool {
    let goes_on = |s: &Session| {
        let place =
            s.place
                .compare_exchange(MAY_LEAVE, WRITES, Ordering::AcqRel, Ordering::Acquire);
        place != Err(LEFT)
    };
    let may = |s: &Session| !s.only_imports.load(Ordering::Acquire) || goes_on(s);
    current().is_none_or(|s| may(&s) && !s.stop.gone())
}

/// spec 044 FR39: whether the session bound to this thread is over ([`Session::end`], [`end_by_exit`]): a
/// process of its own would be gone, so what its tasks still do changes nothing outside it.
pub fn over() -> bool {
    CURRENT.with(|c| c.borrow().as_ref().is_some_and(|s| s.stop.gone()))
}

/// spec 044 FR46: whether the code running here may open a socket: not once its session is over, whose sockets are closed then. The caller holds the event-loop lock, which whoever closes them takes after the session is over.
pub(crate) fn may_have_a_socket() -> bool {
    CURRENT.with(|c| {
        let of = c.borrow();
        let Some(s) = of.as_ref().filter(|s| s.stop.ends_alone()) else {
            return true;
        };
        s.had_a_socket.store(true, Ordering::Relaxed);
        core::sync::atomic::fence(Ordering::SeqCst);
        !s.stop.gone()
    })
}

/// spec 044 FR39: how many sessions ended with tasks that still run ([`left_over`]).
static LEFT_OVER: AtomicUsize = AtomicUsize::new(0);

/// spec 044 FR39: whether tasks of a session that ended still run: nobody waits for them, the process's
/// end neither.
pub(crate) fn left_over() -> bool {
    LEFT_OVER.load(Ordering::Acquire) > 0
}

/// spec 044 FR7: writes `bytes` to the bound session's captured standard error ([`Session::capture`])
/// and flushes it, as Lean's runtime writes to `std::cerr`: `false`, nothing written, when no session
/// is bound or it captured none (the caller writes to the process's). A served run's uncaught
/// exception, its profile and its panics' backtraces went to the server's standard error.
pub(crate) fn write_stderr(bytes: &[u8]) -> bool {
    let Some(s) = current() else {
        return false;
    };
    let f = s.files[2].load(Ordering::Acquire);
    if f == 0 {
        return false;
    }
    let f = f as *mut libc::FILE;
    // SAFETY: a C stream the session's handle object keeps open while the session lives; `bytes`
    // is read within its length.
    unsafe {
        let its = crate::io::fd_of(f);
        let writes = || libc::fwrite(bytes.as_ptr().cast(), 1, bytes.len(), f);
        slean_os::descriptors::uses(its, writes);
        crate::io::flushes(f);
    }
    true
}

/// spec 044 FR7: flushes the bound session's captured output and error, as the process's are
/// flushed before a write to `std::cerr`: `false` when no session is bound or it captured neither
/// (the caller flushes the process's).
pub(crate) fn flush_current() -> bool {
    let Some(s) = current() else {
        return false;
    };
    if s.files[1..].iter().all(|f| f.load(Ordering::Acquire) == 0) {
        return false;
    }
    s.flush_streams();
    true
}

/// spec 044 FR10: whether the session bound to this thread ended by an exit ([`end_by_exit`]).
#[cfg(feature = "lean-lib")]
pub(crate) fn exited() -> bool {
    current().is_some_and(|s| s.exit_code().is_some())
}

/// spec 044 FR4: the sessions of the tasks created while one was bound, by the task's address, in
/// shards ([`shard`]), so that the task manager's threads creating, entering and finishing the
/// tasks of a worker's many sessions at once seldom wait on one another (one lock was every task's,
/// with a worker's 64 sessions running on its threads).
static TASKS: [Mutex<Option<HashMap<usize, Arc<Session>>>>; SHARDS] =
    [const { Mutex::new(None) }; SHARDS];

/// How many shards [`TASKS`] has.
const SHARDS: usize = 64;

/// The shard of [`TASKS`] that holds the task at address `task` (a small object, 8-byte aligned:
/// the bits above spread the tasks).
fn shard(task: usize) -> &'static Mutex<Option<HashMap<usize, Arc<Session>>>> {
    &TASKS[(task >> 3) % SHARDS]
}

/// A task was created on this thread: it carries the session bound here, if any. Only a process
/// that ever bound a session looks ([`CARRY`]; spec 044: no shared counter's cache line moves
/// with each task).
#[inline(always)]
pub(crate) fn task_created(task: usize) {
    if CARRY.load(Ordering::Relaxed) {
        task_created_slow(task);
    }
}

#[cold]
fn task_created_slow(task: usize) {
    if let Some(s) = current() {
        ACTS.with(|a| a.set((a.get().0 + 1, a.get().1)));
        // (what a task freed without notice at the same address left goes with it)
        let old = lock(shard(task))
            .get_or_insert_with(HashMap::new)
            .insert(task, s);
        drop(old);
    }
}

/// The session `task` was created in; none in a process that runs no sessions.
pub(crate) fn of_task(task: usize) -> Option<Arc<Session>> {
    if !CARRY.load(Ordering::Relaxed) {
        return None;
    }
    lock(shard(task))
        .as_ref()
        .and_then(|m| m.get(&task).cloned())
}

/// The unfinished tasks created in `s`, as each was found there: any of them may end, die and be freed since.
pub(crate) fn tasks_of(s: &Arc<Session>) -> Vec<usize> {
    let of = |shard: &'static Mutex<Option<HashMap<usize, Arc<Session>>>>| {
        let all = lock(shard);
        let its = all.iter().flatten().filter(|(_, of)| Arc::ptr_eq(of, s));
        its.map(|(&t, _)| t).collect::<Vec<usize>>()
    };
    TASKS.iter().flat_map(of).collect()
}

/// Whether an unfinished task created in `s` is at the address `task`.
pub(crate) fn is_of(task: usize, s: &Arc<Session>) -> bool {
    let all = lock(shard(task));
    let its = all.as_ref().and_then(|m| m.get(&task));
    its.is_some_and(|its| Arc::ptr_eq(its, s))
}

/// The closure of a task created in the session `s` ([`of_task`]) is about to run on this thread: binds the
/// session, or none, until the returned binding is dropped; `None` (nothing to bind or undo) in a
/// process that runs no sessions.
pub(crate) fn task_enter(s: Option<&Arc<Session>>) -> Option<Bound> {
    if !CARRY.load(Ordering::Relaxed) {
        return None;
    }
    // spec 044 FR3: a thread that last ran another session's work drops what it keeps for itself
    // (its caches, keyed by the objects of that session's run) before running this one's
    if s.is_some() {
        switch_thread_to(s);
    }
    // (Lean's threads for a run's tasks are there besides those that the run was given for slean's own work)
    let run = desks::In::beside(s.map(|s| s.run.clone()));
    Some(Bound::with(s.cloned(), run))
}

/// This thread runs something of `s` next, or has nothing to run.
fn switch_thread_to(s: Option<&Arc<Session>>) {
    let id = s.map_or(0, |s| s.id);
    let last = LAST_SESSION.with(|l| l.replace(id));
    if last == id {
        return;
    }
    // (dropped once this thread has let go of what it remembers of it)
    let worker = crate::task::this_worker();
    let desk = desks::this_one();
    let _share = (worker.is_some() || desk.is_some()).then(|| {
        if let Some(s) = s {
            let mut ran_on = lock(&s.ran_on);
            ran_on.of_tasks.extend(worker);
            ran_on.of_desks.extend(desk);
        }
        let next = s.and_then(|s| lock(&s.share).0.clone());
        SHARE_OF_LAST.with(|l| l.replace(next))
    });
    if last != 0 {
        // spec 044 FR7, FR9: what Lean code sets of its thread, and the heartbeats it counted there
        crate::io::forget_streams();
        crate::alloc::set_heartbeats(0);
        // (a value's memory stays as long as somebody can ask whether it's there)
        LOCALS.with(|l| l.borrow_mut().clear());
        for f in SWITCH_HOOKS.get().into_iter().flatten() {
            f();
        }
    }
}

/// spec 010 FR116: a thread of the desks takes a piece of another session next, or one of none: it lets go of what it would let go of as it's bound to that ([`task_enter`]): what it
/// remembers of its last session, and what its session caches have of the process's own. (What goes then may run a program's code, a `sync` task that waited for it: so that's asked
/// again until nothing of a session's is there.)
fn a_desk_leaves() {
    loop {
        switch_thread_to(None);
        slean_base::session_cache::start_over();
        if LAST_SESSION.get() == 0 {
            return;
        }
    }
}

/// spec 044 FR58, spec 010 FR116: a thread of the desks has done what there was, or was told that others have freed what it made: it lets go of what it has ready for any other session
/// besides ([`a_desk_leaves`]), and gives its free memory back, as at a thread's end.
fn a_desk_lets_go() {
    crate::task::run_idle_hooks();
    for f in SLEEP_HOOKS.get().into_iter().flatten() {
        f();
    }
    // (once more: it was done before these)
    a_desk_leaves();
    // (what a deep piece used of the stack)
    crate::stack_overflow::give_back_stack();
    crate::second_stack::give_back();
    crate::alloc::collect_all_free();
}

/// spec 044 FR58: this worker, which has nothing to run, lets go of what it remembers of the session whose work it last ran, if that has ended,
/// and of what it has ready for any other, which lies between what the session made.
pub(crate) fn forget_the_ended() {
    if SHARE_OF_LAST.with(|l| l.borrow().as_ref().is_none_or(|s| s.is_over())) {
        switch_thread_to(None);
        for f in SLEEP_HOOKS.get().into_iter().flatten() {
            f();
        }
    }
}

thread_local! {
    /// The session whose work this thread last ran ([`task_enter`]), 0 for none.
    static LAST_SESSION: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    /// spec 044 FR58: a task manager's worker's share of what that session leaves.
    static SHARE_OF_LAST: RefCell<Option<Arc<Share>>> = const { RefCell::new(None) };
}

/// What a worker that sleeps drops besides once the last session that it ran something of has ended ([`on_sleep_after_a_session`]).
static SLEEP_HOOKS: OnceLock<Vec<fn()>> = OnceLock::new();

/// spec 044 FR58: `hooks` run on a worker that sleeps, or is about to, when the last session that it ran something of has ended: each drops what the
/// thread keeps ready for whatever it runs next. Set once, before any session runs.
pub fn on_sleep_after_a_session(hooks: Vec<fn()>) {
    let _ = SLEEP_HOOKS.set(hooks);
}

/// What a thread drops when it starts running another session's work ([`on_session_switch`]).
static SWITCH_HOOKS: OnceLock<Vec<fn()>> = OnceLock::new();

/// spec 044 FR3: `hooks` run on a thread that starts running a session's task after running
/// another session's (a task manager's worker): each drops a cache the thread keeps for itself.
/// Set once, before any session runs.
pub fn on_session_switch(hooks: Vec<fn()>) {
    let _ = SWITCH_HOOKS.set(hooks);
}

/// The task is resolved or freed: it carries its session no more.
#[inline(always)]
pub(crate) fn task_finished(task: usize) {
    if CARRY.load(Ordering::Relaxed) {
        task_finished_slow(task);
    }
}

#[cold]
fn task_finished_slow(task: usize) {
    let s = lock(shard(task)).as_mut().and_then(|m| m.remove(&task));
    drop(s); // (the shard's lock released first)
}

/// spec 044 FR13: a value kept per session: the bound session's own, made with `Default` at its
/// first use there, or else the process's.
pub struct SessionLocal<T: Default + Send + Sync + 'static> {
    process: OnceLock<Arc<T>>,
}

impl<T: Default + Send + Sync + 'static> SessionLocal<T> {
    pub const fn new() -> Self {
        SessionLocal {
            process: OnceLock::new(),
        }
    }

    /// The bound session's value, or the process's.
    pub fn get(&'static self) -> Arc<T> {
        match self.session_value() {
            Some(v) => v
                .downcast::<T>()
                .unwrap_or_else(|_| unreachable!("a SessionLocal's value has its type")),
            None => self.of_process().clone(),
        }
    }

    /// The process's value, whether a session is bound or not.
    pub fn of_process(&self) -> &Arc<T> {
        self.process.get_or_init(|| Arc::new(T::default()))
    }

    /// `f` on the bound session's value, or on the process's: as [`SessionLocal::get`], without
    /// taking a reference (the value a thread used last is found without a lock).
    pub fn with<R>(&'static self, f: impl FnOnce(&T) -> R) -> R {
        let key = self as *const Self as usize;
        let Some(sid) = bound_id() else {
            return f(self.of_process());
        };
        let hit = LOCALS.with(|l| {
            l.borrow()
                .iter()
                .find(|e| e.0 == key && e.1 == sid)
                .and_then(|e| e.2.upgrade())
        });
        let v = match hit {
            Some(v) => v,
            None => match self.session_value() {
                Some(v) => v,
                None => return f(self.of_process()),
            },
        };
        f(v.downcast_ref::<T>()
            .unwrap_or_else(|| unreachable!("a SessionLocal's value has its type")))
    }

    /// The bound session's value, made on first use, kept as this thread's last value of `self`.
    fn session_value(&'static self) -> Option<Arc<dyn Any + Send + Sync>> {
        let key = self as *const Self as usize;
        let sid = bound_id()?;
        let hit = LOCALS.with(|l| {
            l.borrow()
                .iter()
                .find(|e| e.0 == key && e.1 == sid)
                .and_then(|e| e.2.upgrade())
        });
        if hit.is_some() {
            return hit;
        }
        let s = current()?;
        let v = lock(&s.locals)
            .entry(key)
            .or_insert_with(|| Arc::new(T::default()) as Arc<dyn Any + Send + Sync>)
            .clone();
        LOCALS.with(|l| {
            let mut l = l.borrow_mut();
            match l.iter_mut().find(|e| e.0 == key) {
                Some(e) => *e = (key, sid, Arc::downgrade(&v)),
                None => slean_base::mem::with_room(&mut *l).push((key, sid, Arc::downgrade(&v))),
            }
        });
        Some(v)
    }
}

thread_local! {
    /// spec 044 FR2: each session-local's value this thread used last (by the session-local's
    /// address), with the session it is that session's (a session's id is never reused): no lock
    /// on the way to it again. The session alone keeps it (FR47): held here, a module's kernel stores
    /// stayed with every thread that had worked for it, until that thread worked for another one.
    #[allow(clippy::type_complexity)]
    static LOCALS: core::cell::RefCell<Vec<(usize, u64, Weak<dyn Any + Send + Sync>)>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// The id of the session bound to this thread.
fn bound_id() -> Option<u64> {
    CURRENT.with(|c| c.borrow().as_ref().map(|s| s.id))
}

/// Whether `a` and `b` name the same variable.
fn is_name(a: &str, b: &str) -> bool {
    slean_os::is_one_variable(a.as_ref(), b.as_ref())
}

/// spec 044 FR8: returns `Some(val)` when the bound session overrides environment variable `name`
/// (`Some(Some(v))` set, `Some(None)` unset), or `None` to fall through to the process environment.
pub fn env_var(name: &str) -> Option<Option<String>> {
    CURRENT.with(|c| {
        let guard = c.borrow();
        let s = guard.as_ref()?;
        let e = lock(&s.env);
        let its = e.get(name).or_else(|| match cfg!(windows) {
            true => Some(e.iter().find(|(had, _)| is_name(had, name))?.1),
            false => None,
        });
        its.cloned()
    })
}

/// What slean has told the bound session by its own variable `name` ([`Session::set_env`]).
fn told(name: &str) -> Option<String> {
    CURRENT.with(|c| lock(&c.borrow().as_ref()?.told).get(name).cloned())
}

/// spec 044 FR11: a session's own cell for the global cell `r` starts from `fresh()` (an owned
/// value), never from the value `r` holds: `r`'s initializer draws something each session draws
/// again, as a fresh process would (`IO.stdGenRef`'s seed, from `IO.getRandomBytes`). Registering
/// `r` again replaces its function.
pub fn fresh_per_session(r: *mut lean_object, fresh: fn() -> *mut lean_object) {
    let mut v = lock(&FRESH);
    v.retain(|(g, _)| *g != r as usize);
    v.push((r as usize, fresh));
}

/// spec 044 FR8: the bound session's own current directory, once it set one; `None` when no
/// session is bound or it still shares the process's.
pub fn current_dir() -> Option<std::path::PathBuf> {
    CURRENT.with(|c| {
        let guard = c.borrow();
        let s = guard.as_ref()?;
        lock(&s.cwd).as_ref().map(|d| d.path.clone())
    })
}

/// spec 044 FR8: the current directory as `getcwd` answers it: the bound session's own, once it set
/// one, an error when that directory was removed since; else the process's.
pub fn getcwd() -> std::io::Result<std::path::PathBuf> {
    let own = CURRENT.with(|c| c.borrow().as_ref().and_then(|s| lock(&s.cwd).clone()));
    let Some(d) = own else {
        return std::env::current_dir();
    };
    if Dir::id(&d.path)? != d.id {
        return Err(std::io::Error::from_raw_os_error(libc::ENOENT));
    }
    Ok(d.path)
}

/// spec 044 FR8: the bound session, if it stands for a process of its own: it's not the one of this process's own command
/// ([`Session::set_pass_through_exit`]).
pub(crate) fn of_a_process() -> Option<Arc<Session>> {
    current().filter(|s| !s.pass_through_exit.load(Ordering::Relaxed))
}

/// spec 044 FR8: the scheduling priority that the bound session gave `id`, its own process or a thread of it.
pub(crate) fn priority(id: u64) -> Option<i32> {
    CURRENT.with(|c| {
        let c = c.borrow();
        let set = lock(&c.as_ref()?.priorities);
        set.iter().find(|(i, _)| *i == id).map(|(_, p)| *p)
    })
}

/// spec 044 FR8: the bound session's own process, or a thread of it, `id` has the scheduling priority `p`.
pub(crate) fn set_priority(id: u64, p: i32) {
    CURRENT.with(|c| {
        if let Some(s) = c.borrow().as_ref() {
            let mut set = lock(&s.priorities);
            set.retain(|(i, _)| *i != id);
            set.push((id, p));
        }
    });
}

/// spec 044 FR8: `path` in the bound session's own current directory, when the session set one and
/// `path` is relative; `None` when the process's directory resolves it.
pub fn resolve(path: &std::path::Path) -> Option<std::path::PathBuf> {
    if path.is_absolute() || path.as_os_str().is_empty() {
        return None;
    }
    current_dir().map(|d| d.join(path))
}

/// spec 044 FR8: `IO.Process.setCurrentDir path` in the bound session, which never changes the
/// process's directory (every session's): `path`, against the session's current directory, must
/// name a directory it may enter, as `chdir` checks, and the session's directory becomes the
/// name that `getcwd` would report after `chdir`: its real one, and on Windows the one that it was given, whole. `Some(Err(errno))` as `chdir` fails (on Windows the number that `GetLastError` gives);
/// `None` when no session is bound (the caller changes the process's directory).
pub fn change_dir(path: &[u8]) -> Option<Result<(), i32>> {
    let s = current()?;
    // (Windows' own numbers there, as Lean's runtime gives them: ERROR_INVALID_NAME, ERROR_DIRECTORY)
    let [no_name, no_directory] = match cfg!(windows) {
        true => [123, 267],
        false => [libc::ENOENT, libc::ENOTDIR],
    };
    let errno = |e: std::io::Error| e.raw_os_error().unwrap_or(libc::EIO);
    let r = (|| {
        if path.is_empty() {
            return Err(no_name);
        }
        let own = lock(&s.cwd).as_ref().map(|d| d.path.clone());
        let here = match own {
            Some(d) => d,
            None => std::env::current_dir().map_err(errno)?,
        };
        let target = here.join(&*crate::io::os_str(path));
        let real = match cfg!(windows) {
            // (by its parts, without a stroke at the end)
            true => std::path::absolute(&target).map(|p| p.components().collect()),
            false => std::fs::canonicalize(&target),
        };
        let real: std::path::PathBuf = real.map_err(errno)?;
        if !std::fs::metadata(&real).map_err(errno)?.is_dir() {
            return Err(no_directory);
        }
        let is_in = slean_os::files::enter(&real).map_err(errno)?;
        let id = Dir::id(&real).map_err(errno)?;
        let is_in = Some(Arc::new(is_in));
        *lock(&s.cwd) = Some(Dir {
            path: real,
            id,
            is_in,
        });
        if s.is_over() {
            s.is_in_no_directory();
        }
        Ok(())
    })();
    Some(r)
}

/// spec 044 FR8: writes an environment variable override into the bound session (preventing
/// process-wide `setenv`/`unsetenv` while sessions run). Returns `true` when a session handled it.
pub fn set_current_env(name: String, value: Option<String>) -> bool {
    CURRENT.with(|c| {
        let guard = c.borrow();
        let Some(s) = guard.as_ref() else {
            return false;
        };
        let mut its = lock(&s.env);
        // (Windows' names are the same in capitals and small letters, and a variable keeps the name that it has)
        let had = its.keys().find(|had| is_name(had, &name)).cloned();
        its.insert(had.unwrap_or(name), value);
        true
    })
}

/// spec 044 FR8: returns the bound session's environment overrides for child process spawning
/// (`IO.Process.spawn` with `inheritEnv = true`), or empty when unbound or no overrides exist.
pub fn current_env_overrides() -> Vec<(String, Option<String>)> {
    CURRENT.with(|c| {
        let guard = c.borrow();
        let Some(s) = guard.as_ref() else {
            return Vec::new();
        };
        let e = lock(&s.env);
        if e.is_empty() {
            return Vec::new();
        }
        e.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
    })
}

impl<T: Default + Send + Sync + 'static> Default for SessionLocal<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::session_cache::Fresh as _;

    slean_base::session_cache! {
        /// A test cache: the numbers pushed on this thread for the bound session.
        static PUSHED: RefCell<Vec<u64>> = RefCell::new(Vec::new());
        static LAST: core::cell::Cell<u64> = core::cell::Cell::new(7);
    }

    fn pushed() -> Vec<u64> {
        PUSHED.with_fresh(|c| c.borrow().clone())
    }

    fn push(n: u64) {
        PUSHED.with_fresh(|c| c.borrow_mut().push(n));
    }

    /// spec 044 FR39: four threads have a task of a session each, and queue and end others beside it, while the session's run leaves, or not, waits for them and is
    /// over, one before the other or the other way round. What the session holds stays there until the last of all these is over, and goes then; and whoever waits for its tasks goes on.
    #[test]
    fn a_session_lets_go_once_nothing_of_it_runs() {
        for round in 0..400 {
            let (leaves, waits_first) = (round % 2 == 0, round % 4 < 2);
            let s = Session::new();
            let has_let_go = || lock(&s.share).0.is_none();
            let go = std::sync::Barrier::new(5);
            slean_base::sync::scope(|scope| {
                for _ in 0..4 {
                    assert!(s.task_queued());
                    scope.spawn(|| {
                        go.wait();
                        for _ in 0..20 {
                            assert!(s.task_queued());
                            assert!(!s.task_ran() && !has_let_go());
                        }
                        if s.task_ran() {
                            s.release();
                        }
                    });
                }
                go.wait();
                if leaves {
                    s.end_without_its_thread();
                }
                if !waits_first {
                    s.run_over();
                }
                assert!(s.wait_idle(Some(std::time::Duration::from_secs(20))));
            });
            if waits_first {
                assert!(!has_let_go(), "{round}: its thread goes on");
                s.run_over();
            }
            assert!(has_let_go() && !*lock(&s.is_left_over), "{round}");
        }
    }

    /// spec 003 FR22: a session cache keeps its value while the thread runs one session's work,
    /// and starts over when it runs another's: in `Session::run`, after it, and under `bind`.
    #[test]
    fn session_caches_start_over_in_each_session() {
        push(1);
        LAST.with_fresh(|c| c.set(1));
        assert_eq!(pushed(), [1]);
        let (a, b) = (Session::new(), Session::new());
        assert_eq!(
            a.run(|| {
                let fresh = pushed();
                push(2);
                push(3);
                (fresh, pushed(), LAST.with_fresh(|c| c.get()))
            }),
            Ok((vec![], vec![2, 3], 7))
        );
        // back to the process's work: what session `a` cached is gone
        assert_eq!(pushed(), Vec::<u64>::new());
        push(4);
        // the same session again in a nested run keeps the thread's values
        assert_eq!(
            b.run(|| {
                push(5);
                b.run(pushed).unwrap()
            }),
            Ok(vec![5])
        );
        {
            let _bound = bind(a.clone());
            assert_eq!(pushed(), Vec::<u64>::new());
            push(6);
            assert_eq!(pushed(), [6]);
        }
        assert_eq!(pushed(), Vec::<u64>::new());
    }

    /// spec 003 FR22: a task carrying another session's work starts with fresh caches, and the
    /// thread's own work after it too.
    #[test]
    fn a_task_of_another_session_starts_with_fresh_caches() {
        ENABLED.store(true, Ordering::Relaxed);
        let s = Session::new();
        // an address standing for a task's: the sessions' task table only keys by it
        let task = Box::into_raw(Box::new(0u64)) as usize;
        s.run(|| task_created(task)).unwrap();
        push(1);
        {
            let _entered = task_enter(of_task(task).as_ref());
            assert_eq!(pushed(), Vec::<u64>::new());
            push(2);
            assert_eq!(pushed(), [2]);
        }
        assert_eq!(pushed(), Vec::<u64>::new());
        task_finished(task);
        // SAFETY: the box made above, no longer named by the task table.
        drop(unsafe { Box::from_raw(task as *mut u64) });
    }

    /// spec 044 FR13: a session-local value is the bound session's own, and the process's outside
    /// any session.
    #[test]
    fn session_locals_are_per_session() {
        static COUNT: SessionLocal<AtomicUsize> = SessionLocal::new();
        COUNT.get().fetch_add(1, Ordering::Relaxed);
        let (a, b) = (Session::new(), Session::new());
        a.run(|| COUNT.get().fetch_add(10, Ordering::Relaxed))
            .unwrap();
        a.run(|| COUNT.get().fetch_add(10, Ordering::Relaxed))
            .unwrap();
        b.run(|| COUNT.get().fetch_add(100, Ordering::Relaxed))
            .unwrap();
        assert_eq!(COUNT.get().load(Ordering::Relaxed), 1);
        assert_eq!(a.run(|| COUNT.get().load(Ordering::Relaxed)), Ok(20));
        assert_eq!(b.run(|| COUNT.get().load(Ordering::Relaxed)), Ok(100));
        // the value a thread used last, found again without the session's lock, is still the
        // bound session's
        let read = || COUNT.with(|c| c.load(Ordering::Relaxed));
        assert_eq!(a.run(read), Ok(20));
        assert_eq!(b.run(read), Ok(100));
        assert_eq!(a.run(read), Ok(20));
        assert_eq!(read(), 1);
        // and goes with the session, not with the thread (FR47)
        let kept = a.run(|| Arc::downgrade(&COUNT.get())).unwrap();
        assert!(kept.upgrade().is_some());
        drop(a);
        while kept.upgrade().is_some() {
            std::thread::yield_now();
        }
    }

    /// spec 044 FR10: a panic in a session ends its run, with the message, and leaves the thread's
    /// binding as it was.
    #[test]
    fn a_panic_ends_only_its_session() {
        let s = Session::new();
        let r: Result<(), Ended> = s.run(|| panic!("in the session"));
        assert_eq!(r, Err(Ended::Panic("in the session".into())));
        assert_eq!(bound_session_id(), 0);
        assert_eq!(s.run(bound_session_id), Ok(s.id()));
    }

    /// spec 044 FR7: what the runtime writes straight to standard error (an uncaught exception, a
    /// profile, a panic's backtrace) goes to the bound session's own (a served run's went to the
    /// server's), its output flushed first; with no session bound, to the process's.
    #[test]
    fn a_raw_write_to_stderr_is_the_session_s() {
        let path =
            std::env::temp_dir().join(format!("slean-session-stderr-{}", std::process::id()));
        let c = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
        // SAFETY: a fresh C stream on the test's own file, closed below once no session holds it.
        let f = unsafe { libc::fopen(c.as_ptr(), c"wb".as_ptr()) };
        assert!(!f.is_null());
        let s = Session::new();
        s.files[2].store(f as usize, Ordering::Release);
        assert_eq!(
            s.run(|| crate::object::cerr(b"uncaught exception: x\n")),
            Ok(())
        );
        s.files[2].store(0, Ordering::Release);
        // SAFETY: the stream opened above, which nothing uses any more.
        unsafe { libc::fclose(f) };
        assert_eq!(std::fs::read(&path).unwrap(), b"uncaught exception: x\n");
        let _ = std::fs::remove_file(&path);
        assert!(!write_stderr(b""), "no session bound");
    }

    /// spec 044 FR10: Lean code's exit ends its session without unwinding: the first code kept,
    /// the session canceled; with no session bound, or for the process's own command's session,
    /// nothing is done (the process exits).
    #[test]
    fn an_exit_ends_its_session_without_unwinding() {
        assert!(!end_by_exit(3));
        let s = Session::new();
        assert_eq!(
            s.run(|| {
                assert!(end_by_exit(3));
                assert!(end_by_exit(4));
                interrupted()
            }),
            Ok(true)
        );
        assert_eq!(s.exit_code(), Some(3));
        let lake = Session::new();
        lake.set_pass_through_exit();
        assert_eq!(lake.run(|| end_by_exit(5)), Ok(false));
        assert_eq!(lake.exit_code(), None);
    }

    /// spec 044 FR8: a session that is a run of another tool than the process has that tool's path; one
    /// that is not (Lake's own), and the process, the process's.
    #[test]
    fn a_session_runs_as_its_own_tool() {
        let path = || crate::io::program_path("/toolchain/bin/lake".into());
        let (module, lakes) = (Session::new(), Session::new());
        module.run_as("lean");
        assert_eq!(module.run(path), Ok("/toolchain/bin/lean".into()));
        assert_eq!(lakes.run(path), Ok("/toolchain/bin/lake".into()));
        assert_eq!(path(), std::path::Path::new("/toolchain/bin/lake"));
    }

    /// spec 044 FR9: a session's cancellation is its own: interrupting one session cancels its
    /// thread, never another session's, nor a thread with no session bound.
    #[test]
    fn an_interrupt_cancels_only_its_session() {
        let a = Session::new();
        let b = Session::new();
        a.interrupt();
        assert_eq!(a.run(interrupted).ok(), Some(true));
        assert_eq!(b.run(interrupted).ok(), Some(false));
        assert!(!interrupted());
    }

    /// spec 010 FR19, spec 044: a session alive is running, so the C library's heap is not trimmed
    /// under the process's other sessions.
    #[test]
    fn a_live_session_is_running() {
        let s = Session::new();
        assert!(running());
        drop(s);
    }

    /// spec 044 OQ2: the session end hook runs once for a session, when it is freed: not while a
    /// task still holds it (here a second reference, as a task's binding is) after its runner
    /// dropped its own, and soon after that. What the session kept itself is gone by then.
    #[test]
    fn a_session_s_end_hook_runs_when_it_is_freed() {
        /// The sessions that the hook ran with, and whether what this test's kept was gone by then.
        static ENDED: Mutex<Vec<(u64, bool)>> = Mutex::new(Vec::new());
        static GONE: AtomicBool = AtomicBool::new(false);
        #[derive(Default)]
        struct Kept;
        impl Drop for Kept {
            fn drop(&mut self) {
                GONE.store(true, Ordering::SeqCst);
            }
        }
        static KEPT: SessionLocal<Kept> = SessionLocal::new();
        fn record(id: Option<u64>) {
            let is = id.map(|id| (id, GONE.load(Ordering::SeqCst)));
            ENDED.lock().unwrap().extend(is);
        }
        on_session_end(record);
        let ends = |id: u64| {
            let all = ENDED.lock().unwrap();
            let its = all.iter().filter(|e| e.0 == id);
            its.map(|e| e.1).collect::<Vec<bool>>()
        };
        let pause = || desks::rests(|| std::thread::sleep(std::time::Duration::from_millis(5)));
        let s = Session::new();
        let id = s.id;
        let task = s.clone();
        s.run(|| drop(KEPT.get())).unwrap();
        drop(s);
        pause();
        assert_eq!(ends(id), [], "a task still holds the session");
        drop(task);
        while ends(id).is_empty() {
            pause();
        }
        pause();
        assert_eq!(ends(id), [true], "once, and after what it kept is freed");
    }

    /// spec 044 FR8: sessions read their own environment overrides through `IO.getEnv` without
    /// mutating the process environment or interfering with concurrent sessions.
    #[test]
    fn sessions_read_their_own_environment() {
        const VAR: &str = "TEST_FR8_SESSION_ENV";
        let a = Session::new();
        let b = Session::new();
        a.set_env([(VAR.to_string(), "alpha".to_string())]);
        b.set_env([(VAR.to_string(), "beta".to_string())]);

        let read_env = || {
            // SAFETY: allocates a fresh Lean string for `VAR`, passes it borrowed to
            // `lean_io_getenv`, reads the returned `Option String` (`none` = scalar 0, `some s` =
            // ctor 1 field 0), and releases both objects.
            unsafe {
                let key = crate::string::lean_mk_string_from_bytes(VAR.as_ptr().cast(), VAR.len());
                let raw = crate::io::lean_io_getenv(key);
                crate::lean::lean_dec(key);
                let out = if crate::lean::lean_is_scalar(raw) {
                    None
                } else {
                    let s = crate::lean::lean_ctor_get(raw, 0);
                    let bytes = crate::lean::lean_string_bytes(s);
                    let end = bytes.iter().position(|&c| c == 0).unwrap_or(bytes.len());
                    Some(String::from_utf8_lossy(&bytes[..end]).into_owned())
                };
                crate::lean::lean_dec(raw);
                out
            }
        };

        assert_eq!(read_env(), None, "unbound thread sees process env");
        assert_eq!(a.run(&read_env), Ok(Some("alpha".into())));
        assert_eq!(b.run(&read_env), Ok(Some("beta".into())));
        // Mutating inside session `a` affects only `a`, never `b` or the process.
        a.run(|| {
            assert!(set_current_env(VAR.to_string(), Some("alpha2".into())));
            assert_eq!(read_env(), Some("alpha2".into()));
            assert!(set_current_env(VAR.to_string(), None));
            assert_eq!(read_env(), None);
        })
        .unwrap();
        assert_eq!(b.run(&read_env), Ok(Some("beta".into())));
        assert_eq!(read_env(), None);
    }

    /// spec 007 FR12: what slean tells a session by one of its own variables the session's code finds by no name and in no list, and no process that it starts has it; slean itself finds it there, and in no other session.
    #[test]
    fn a_session_is_told_what_none_of_its_programs_finds() {
        use slean_base::env::SLEAN_INTERNAL_MADE_AT as AT;
        let (a, b) = (Session::new(), Session::new());
        let its = [(AT.name, "M.slean.new"), ("TEST_FR12_ITS_OWN", "seen")];
        a.set_env(its.map(|(name, value)| (name.to_string(), value.to_string())));
        let finds = |name: &str| {
            let of_all = current_env_overrides().into_iter();
            let of_all = of_all.filter(|(k, _)| k == name).find_map(|(_, v)| v);
            // (by its name, and among those that a process gets which the session starts)
            [env_var(name).flatten(), of_all]
        };
        a.run(|| {
            assert_eq!(AT.text().as_deref(), Some("M.slean.new"));
            assert_eq!(finds(AT.name), [None, None]);
            assert_eq!(
                finds("TEST_FR12_ITS_OWN"),
                ["seen"; 2].map(|v| Some(v.into()))
            );
        })
        .unwrap();
        b.run(|| assert!(!AT.is_set())).unwrap();
        assert!(!AT.is_set());
    }

    /// spec 044 FR11: a global cell registered with [`fresh_per_session`] gives each session a
    /// cell of its own from a fresh value (as `IO.stdGenRef`'s seed, drawn again per session),
    /// while the global cell keeps its value and an unregistered cell's sessions copy it.
    #[test]
    fn sessions_seed_their_own_generator() {
        use std::sync::atomic::AtomicUsize;
        static DRAWS: AtomicUsize = AtomicUsize::new(100);
        fn fresh() -> *mut lean_object {
            lean_box(DRAWS.fetch_add(1, Ordering::Relaxed))
        }
        // SAFETY: two new global cells, multi-threaded and kept for good, holding scalars; each
        // read returns a scalar (no reference to release).
        let (seeded, plain) = unsafe {
            let a = crate::object::lean_st_mk_ref(lean_box(7));
            crate::object::lean_mark_mt(a);
            let b = crate::object::lean_st_mk_ref(lean_box(9));
            crate::object::lean_mark_mt(b);
            (a, b)
        };
        fresh_per_session(seeded, fresh);
        let (s1, s2) = (Session::new(), Session::new());
        // the value of the session's own cell for `r` (read with no session bound: the cell's own)
        let read = |s: &Arc<Session>, r: *mut lean_object| {
            let c = s.cell(r);
            // SAFETY: `c` is a cell the session holds, holding a scalar (no reference to release).
            lean_unbox(unsafe { crate::object::lean_st_ref_get(c) })
        };
        let (a1, a2) = (read(&s1, seeded), read(&s2, seeded));
        assert!(
            a1 >= 100 && a2 >= 100 && a1 != a2,
            "each session draws its own: {a1} {a2}"
        );
        assert_eq!(read(&s1, seeded), a1, "a session keeps the cell it drew");
        assert_eq!(
            (read(&s1, plain), read(&s2, plain)),
            (9, 9),
            "others copy the global value"
        );
        // SAFETY: the global cell, read with no session bound: a scalar.
        assert_eq!(
            lean_unbox(unsafe { crate::object::lean_st_ref_get(seeded) }),
            7
        );
    }

    /// spec 044 FR8: a session's `IO.Process.setCurrentDir` moves only its own current directory:
    /// `IO.currentDir`, relative paths given to the file-system primitives and a process it spawns
    /// follow it, while another session and the process keep theirs.
    #[test]
    fn sessions_resolve_relative_paths_in_their_own_directory() {
        let root = std::env::temp_dir().join(format!("slean-fr8-cwd-{}", std::process::id()));
        let (da, db) = (root.join("a"), root.join("b"));
        std::fs::create_dir_all(&da).unwrap();
        std::fs::create_dir_all(&db).unwrap();
        let process_dir = std::env::current_dir().unwrap();
        let lean_str = |t: &str| {
            // SAFETY: a fresh Lean string of `t`'s bytes.
            unsafe { crate::string::lean_mk_string_from_bytes(t.as_ptr().cast(), t.len()) }
        };
        let read_str = |o: *mut crate::lean::lean_object| {
            // SAFETY: `o` is a Lean string.
            let b = unsafe { crate::lean::lean_string_bytes(o) };
            let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
            String::from_utf8_lossy(&b[..end]).into_owned()
        };
        // `IO.Process.setCurrentDir d`: whether it succeeded
        let set_dir = |d: &str| {
            let p = lean_str(d);
            // SAFETY: `p` is passed borrowed and released after; the result is an `EStateM.Result`
            // (ctor 0: ok), released after its tag is read.
            unsafe {
                let r = crate::io::lean_io_process_set_current_dir(p);
                let ok = crate::lean::lean_ptr_tag(r) == 0;
                crate::lean::lean_dec(r);
                crate::lean::lean_dec(p);
                ok
            }
        };
        // `IO.currentDir`
        let cur = || {
            // SAFETY: the result is an `EStateM.Result` whose ok value (field 0) is a string.
            unsafe {
                let r = crate::io::lean_io_current_dir();
                let s = read_str(crate::lean::lean_ctor_get(r, 0));
                crate::lean::lean_dec(r);
                s
            }
        };
        // `System.FilePath.pathExists rel`
        let exists = |rel: &str| crate::io::path_exists(rel.as_bytes());
        // (Windows says the name that it was given)
        let canon = |p: &std::path::Path| match cfg!(windows) {
            true => p.display().to_string(),
            false => std::fs::canonicalize(p).unwrap().display().to_string(),
        };
        std::fs::write(da.join("only-in-a"), b"a").unwrap();
        let (a, b) = (Session::new(), Session::new());
        a.run(|| {
            assert!(set_dir(&da.display().to_string()));
            assert_eq!(cur(), canon(&da));
            assert!(
                exists("only-in-a"),
                "a relative path is the session's directory's"
            );
            // relative to the session's own directory, `..` included
            assert!(set_dir("../b/"));
            assert_eq!(cur(), canon(&db));
            assert!(!exists("only-in-a") && exists("../a/only-in-a"));
            // chdir's errors, or the numbers of `SetCurrentDirectoryW`'s (the IO error objects are Init's, not linked into unit tests)
            let [none, no_directory, unnamed] = match cfg!(windows) {
                true => [2, 267, 123],
                false => [libc::ENOENT, libc::ENOTDIR, libc::ENOENT],
            };
            assert_eq!(change_dir(b"no-such-directory"), Some(Err(none)));
            assert_eq!(change_dir(b"../a/only-in-a"), Some(Err(no_directory)));
            assert_eq!(change_dir(b""), Some(Err(unnamed)));
            assert_eq!(cur(), canon(&db));
            // a directory removed since, or another one made in its place, is gone, as `getcwd` says; and Windows lets nobody remove
            // the one that somebody is in
            let c = root.join("c");
            std::fs::create_dir(&c).unwrap();
            assert!(set_dir("../c"));
            assert!(getcwd().is_ok());
            let removed = std::fs::remove_dir(&c).map_err(|e| e.raw_os_error());
            let gone = |r: std::io::Result<std::path::PathBuf>| r.unwrap_err().raw_os_error();
            match cfg!(windows) {
                true => {
                    // (ERROR_SHARING_VIOLATION)
                    assert_eq!(removed, Err(Some(32)));
                    assert!(std::fs::rename(&c, root.join("d")).is_err());
                    assert_eq!(cur(), canon(&c));
                }
                false => {
                    assert_eq!(removed, Ok(()));
                    assert_eq!(gone(getcwd()), Some(libc::ENOENT));
                }
            }
            assert!(set_dir(&da.display().to_string()));
            // (it's in another one now)
            assert!(!c.exists() || std::fs::remove_dir(&c).is_ok());
        })
        .unwrap();
        b.run(|| {
            assert_eq!(
                cur(),
                process_dir.display().to_string(),
                "b keeps the process's directory"
            );
            assert!(!exists("only-in-a"));
        })
        .unwrap();
        a.run(|| assert_eq!(cur(), canon(&da), "a keeps its own across runs"))
            .unwrap();
        assert_eq!(
            std::env::current_dir().unwrap(),
            process_dir,
            "the process never moves"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 044 FR2, FR3: `Session::run` fires `on_session_switch` hooks when a reused thread
    /// moves from one session to another, and `run_pristine_tracking` enables `tracking()` ONLY
    /// on the initializing thread (never on concurrent threads running live sessions).
    #[test]
    fn session_run_fires_switch_hooks_and_pristine_tracking_is_thread_scoped() {
        thread_local! {
            static LOCAL_SWITCHES: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
        }
        fn hook() {
            LOCAL_SWITCHES.with(|c| c.set(c.get() + 1));
        }
        // Only assert count if no other test in this binary already registered `SWITCH_HOOKS`.
        on_session_switch(vec![hook]);
        let ours = SWITCH_HOOKS
            .get()
            .is_some_and(|hs| hs.iter().any(|&h| core::ptr::fn_addr_eq(h, hook as fn())));

        let a = Session::new();
        let b = Session::new();
        // Run on a dedicated thread so `LAST_SESSION` and `LOCAL_SWITCHES` start at 0.
        let count = slean_base::thread::spawn(move || {
            a.run(|| ()).unwrap();
            assert_eq!(LOCAL_SWITCHES.with(core::cell::Cell::get), 0);
            b.run(|| ()).unwrap();
            LOCAL_SWITCHES.with(core::cell::Cell::get)
        })
        .join()
        .unwrap();
        if ours {
            assert_eq!(
                count, 1,
                "switching A -> B in Session::run fires hooks once"
            );
        }

        // Thread-scoped pristine tracking: a concurrent thread must NOT see `tracking() == true`
        // while this thread is inside `run_pristine_tracking`.
        let barrier_in = std::sync::Arc::new(std::sync::Barrier::new(2));
        let barrier_out = std::sync::Arc::new(std::sync::Barrier::new(2));
        let bi = barrier_in.clone();
        let bo = barrier_out.clone();
        let peer_saw = slean_base::thread::spawn(move || {
            bi.wait();
            let seen = tracking();
            bo.wait();
            seen
        });
        let self_saw = run_pristine_tracking(|| {
            assert!(!bound(), "run_pristine_tracking runs unbound");
            barrier_in.wait();
            let s = tracking();
            barrier_out.wait();
            s
        });
        assert!(self_saw, "initializing thread sees tracking() == true");
        assert!(!tracking(), "tracking() resets after run_pristine_tracking");
        assert!(
            !peer_saw.join().unwrap(),
            "concurrent threads must NOT see tracking() == true during run_pristine_tracking"
        );
    }
}

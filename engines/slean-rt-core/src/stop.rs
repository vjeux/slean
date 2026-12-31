//! spec 044 FR10: what ends a process ends only its session, in a process that runs sessions.
//!
//! An internal panic, a size no machine has, a Rust panic, a stack overflow and a failed check end
//! Lean's process. In a process that runs many sessions (a `lake build`, its workers) they ended
//! every module it was working on, and the build itself. [`stop`] ends the session bound to the
//! failing thread instead: it records how, wakes the thread that waits for the session
//! ([`run_apart`]), which reports it, and leaves the failing thread where it is, for good.
//!
//! What says that memory may be wrong still ends the process: a fatal signal, an abort of the C
//! library's, a panic in the allocator; and so does a machine out of memory.
//!
//! **Why the other sessions stay right.** A thread that stops at any instruction and never runs
//! again is a thread the scheduler never picks again. What it holds locked stays locked, so nobody
//! sees it half done, and a protocol without locks that is right under every schedule is right
//! under this one (for the allocator, alloc-proof's `inv_reachable`: its invariants hold in every
//! reachable state, no theorem supposes that a thread moves again). Two things follow:
//!
//! - Nothing may run on that thread afterwards that uses what it may have left half done: [`stop`]
//!   allocates nothing, frees nothing and takes no lock, and the thread never ends, since its exit
//!   would hand over its half-changed heap. What is left to do, its runner does.
//! - Others may wait for it for ever: [`watch`] ends the process then, as a fatal signal does. It
//!   can't see who waits for a lock of the C library's: a thread stopped in that library's code
//!   ends the process at once ([`in_system_code`]), and the process's exit takes none
//!   ([`crate::ending::process_exit`]).

use crate::session::{Ended, Session};
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use slean_base::desks::{self, Kind};
use slean_base::sync::{Mutex, OnceLock};
use std::cell::Cell;
use std::sync::Arc;
use std::time::Duration;

/// How a session was stopped: as a process that exits with a status, or one a signal kills. (On Windows it's one that ends with this number, an exception's.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Exit(u8),
    Signal(i32),
}

/// As `abort` ends a process.
pub const ABORTED: Stop = Stop::Signal(slean_os::fault::ABORT);

impl Stop {
    /// The exit code a shell shows for it.
    pub fn code(self) -> i32 {
        match self {
            Stop::Exit(code) => i32::from(code),
            Stop::Signal(signal) => slean_base::exit_code::of_signal(signal),
        }
    }

    /// Whether a process that ends so writes what its C streams still hold.
    pub(crate) fn writes_streams(self) -> bool {
        match self {
            Stop::Exit(_) => true,
            Stop::Signal(_) => self == ABORTED && slean_os::ABORT_WRITES_STREAMS,
        }
    }
}

/// How a session ends, as the thread that waits for it sees it.
pub(crate) struct State {
    /// 0 while the session runs; [`OVER`] once its run was over, [`LEFT`] once it left; or how it was
    /// stopped before that: 1 + the status, or 257 + the signal ([`as_a_number`]). Written once.
    how: AtomicU64,
    /// Whether the session has ended by an exit, and what it had printed is written ([`State::exits`]).
    exited: AtomicBool,
    /// Whether a thread of the session has said why it ends, or is saying it.
    said: AtomicBool,
    /// Whether a thread of the session stays where it is for good, with what it holds.
    stuck: AtomicBool,
    /// What became of the thread that runs the session: 0, [`DONE`] or [`LOST`].
    main: AtomicU8,
    /// The thread waiting in [`run_apart`]: none, and the session can't be stopped.
    runner: OnceLock<std::thread::Thread>,
}

/// [`State::how`]: the run ended by itself, or by its exit.
const OVER: u64 = u64::MAX;
/// [`State::how`]: the run starts over in another process ([`crate::session::leave`]).
const LEFT: u64 = u64::MAX - 1;

/// What [`State::how`] is for a session stopped so.
fn as_a_number(how: Stop) -> u64 {
    match how {
        Stop::Exit(code) => 1 + u64::from(code),
        Stop::Signal(signal) => 257 + u64::from(signal.cast_unsigned()),
    }
}
/// [`State::main`]: the thread ended.
const DONE: u8 = 1;
/// [`State::main`]: the thread is one that stays where it is.
const LOST: u8 = 2;

impl State {
    pub(crate) const fn new() -> State {
        State {
            how: AtomicU64::new(0),
            exited: AtomicBool::new(false),
            said: AtomicBool::new(false),
            stuck: AtomicBool::new(false),
            main: AtomicU8::new(0),
            runner: OnceLock::new(),
        }
    }

    /// How the session was stopped, if it was.
    pub(crate) fn how(&self) -> Option<Stop> {
        match self.how.load(Ordering::Acquire) {
            0 | OVER | LEFT => None,
            // fits: written from a `u8`
            n @ 1..=256 => Some(Stop::Exit((n - 1) as u8)),
            // fits: written from an `i32`
            n => Some(Stop::Signal(((n - 257) as u32).cast_signed())),
        }
    }

    /// Writes how the session ended, unless it had ended: how it did.
    fn end(&self, how: u64) -> u64 {
        let set = self
            .how
            .compare_exchange(0, how, Ordering::AcqRel, Ordering::Acquire);
        set.map_or_else(|before| before, |_| how)
    }

    /// The session's run is over: `false` when it was stopped before.
    pub(crate) fn set_over(&self) -> bool {
        self.end(OVER) == OVER
    }

    /// The session is over by its exit ([`crate::session::end_by_exit`]), and what it had printed is written: whoever waits for it goes on, whatever its threads still do.
    pub(crate) fn exits(&self) {
        self.exited.store(true, Ordering::Release);
        if let Some(runner) = self.runner.get() {
            runner.unpark();
        }
    }

    /// The session's run starts over in another process, unless it ended before.
    pub(crate) fn leave(&self) {
        self.end(LEFT);
        if let Some(runner) = self.runner.get() {
            runner.unpark();
        }
    }

    /// The process that stands for the session's ended of `signal`: so does the session, unless it had
    /// ended.
    pub(crate) fn killed(&self, signal: i32) {
        self.end(as_a_number(Stop::Signal(signal)));
        if let Some(runner) = self.runner.get() {
            runner.unpark();
        }
    }

    /// Whether the session's run starts over in another process.
    pub(crate) fn left(&self) -> bool {
        self.how.load(Ordering::Acquire) == LEFT
    }

    /// Whether the session ended, one way or the other: a process of its own would be gone.
    pub(crate) fn gone(&self) -> bool {
        self.how.load(Ordering::Acquire) != 0
    }

    /// Whether the session ends as a process does, on a thread of its own ([`run_apart`]).
    pub(crate) fn ends_alone(&self) -> bool {
        self.runner.get().is_some()
    }

    /// Whether a thread of the session stays where it is for good: it may be in the middle of
    /// anything the session has, so nothing of it is let go, and no task of it starts, which might
    /// wait for what that thread holds.
    pub(crate) fn stuck(&self) -> bool {
        self.stuck.load(Ordering::Acquire)
    }
}

thread_local! {
    /// The session bound to this thread, which [`crate::session`]'s own binding keeps alive. A plain
    /// cell, so that reading it in a signal handler initializes nothing.
    static HERE: Cell<*const Session> = const { Cell::new(core::ptr::null()) };
    /// Whether this thread is at a session's run ([`run_apart`]).
    static MAIN: Cell<bool> = const { Cell::new(false) };
}

/// The session bound to this thread changed.
pub(crate) fn bound(s: *const Session) {
    HERE.with(|h| h.set(s));
}

/// The session bound to this thread, which stays bound while the caller uses it. For a signal
/// handler too.
pub(crate) fn session_here<'a>() -> Option<&'a Session> {
    let s = HERE.try_with(Cell::get).unwrap_or(core::ptr::null());
    // SAFETY: the session bound to this thread, which its binding keeps alive: the binding ends on
    // this thread, which is here.
    unsafe { s.as_ref() }
}

/// Set once the process must end whatever fails next ([`fatal`]).
static FATAL: AtomicBool = AtomicBool::new(false);

/// From now on a failure ends the process: what failed may have left shared memory half changed.
pub(crate) fn fatal() {
    FATAL.store(true, Ordering::SeqCst);
}

/// How many threads of this process stay where they are for good.
static STOPPED: AtomicUsize = AtomicUsize::new(0);

/// Whether a thread of this process stays where it is for good.
pub fn any() -> bool {
    STOPPED.load(Ordering::Relaxed) != 0
}

/// spec 044 FR10: ends the session bound to this thread as `how` would end its process, `message`
/// written to its standard error, and never returns. Returns when no session is bound that can end
/// alone (the process's own command, a session its caller's thread runs), or the thread holds a lock
/// of the allocator's, which every other thread comes for, or makes what others wait for ([`crate::making`]), or one whose waits [`watch`] can't see
/// ([`slean_base::sync::unseen`]): the process ends then. Where that's a build's, with other modules' runs in it, it goes on in a new process
/// (spec 044 FR51), whatever way this one would have ended: an exit with a status would end them all.
///
/// The thread may have been stopped at any instruction, the allocator's among them, and this may
/// run in a signal handler: it allocates and frees nothing and takes no lock.
pub(crate) fn stop(how: Stop, message: &[u8]) {
    let ends_alone = |_: &&Session| {
        !FATAL.load(Ordering::SeqCst)
            && !crate::alloc::locked_here()
            && !crate::making::makes_here()
            && !slean_base::sync::holds_unseen()
    };
    let Some((s, runner)) = session_here().and_then(|s| Some((s, s.stop().runner.get()?))) else {
        return;
    };
    if !ends_alone(&s) {
        // (it returns where no build goes on)
        crate::runs::fatal(slean_os::fault::ABORT, true);
        return;
    }
    let state = s.stop();
    if matches!(how, Stop::Exit(_)) && !state.gone() {
        crate::reporting::before_the_end();
    }
    // Before the session ends, so that whoever ends it lets go of nothing.
    state.stuck.store(true, Ordering::Release);
    crate::runs::stopped(s.effects_at());
    // (before it's counted: whoever sees the count looks after this)
    desks::is_lost();
    STOPPED.fetch_add(1, Ordering::Release);
    // The first failure is how the session ended. A task that goes on after its run was over (FR39), and one that
    // fails after the first or beside it, ends nothing and says nothing: its process would be gone.
    let is_over = matches!(state.how.load(Ordering::Acquire), OVER | LEFT);
    let is_first = !is_over && !state.said.swap(true, Ordering::AcqRel);
    if is_first {
        s.last_words(message, how.writes_streams());
        // (a process prints nothing after its end: the thread that runs the session goes on once it's told, and says that its run
        // failed)
        s.drop_output();
    }
    // (How it ended is known before this thread, which may be the one that runs the session, is lost. The first says it
    // in a moment, unless it can't: nobody reads its standard error, or its stack ended as it said it, and it's this
    // very thread.)
    let begun = std::time::Instant::now();
    while !is_first && !state.gone() && begun.elapsed() < Duration::from_secs(2) {
        std::thread::sleep(Duration::from_millis(1));
    }
    state.end(as_a_number(how));
    if MAIN.try_with(Cell::get).unwrap_or(false) {
        state.main.store(LOST, Ordering::Release);
    }
    runner.unpark();
    crate::stack_overflow::leave()
}

/// Leaves the calling thread where it is, for good.
pub(crate) fn stay() -> ! {
    slean_os::sleeps_for_good()
}

/// spec 044 FR10, spec 010 FR116: runs `f` with `s` bound as a piece of work that one of slean's threads does from the bottom of its stack, ends the session there
/// ([`Session::end`]), its tasks canceled when it failed or exited, and waits for both: what `f` returned, or how the session ended early. When
/// the session is stopped ([`stop`]), on that thread or on one of its tasks', or has exited there ([`crate::session::end_by_exit`]), this returns whatever that thread still does, which may never
/// come back. (Another thread has this one's place while it waits.) `Err` when no thread could begin it.
pub fn run_apart<R: Send + 'static>(
    s: &Arc<Session>,
    f: impl FnOnce() -> R + Send + 'static,
) -> std::io::Result<Result<R, Ended>> {
    let me = std::thread::current();
    let _ = s.stop().runner.set(me.clone());
    let result = Arc::new(Mutex::new(None));
    let is_begun = Arc::new(AtomicBool::new(false));
    let piece = {
        let (s, result, is_begun) = (s.clone(), result.clone(), is_begun.clone());
        let kind = Kind::a_run(crate::init::a_runs_stack());
        desks::later(kind, move || {
            is_begun.store(true, Ordering::Release);
            MAIN.set(true);
            let r = crate::init::on_a_runs_stack(|| s.run(f));
            *result.lock().unwrap_or_else(|e| e.into_inner()) = Some(r);
            s.run_over();
            MAIN.set(false);
            s.stop().main.store(DONE, Ordering::Release);
            me.unpark();
        })
    };
    let state = s.stop();
    let result = || result.try_lock().ok().and_then(|mut r| r.take());
    desks::rests(|| {
        loop {
            // (asked before the session's end is looked at: the piece ends by itself right after that)
            let is_over = piece.is_over();
            let is_refused = is_over && !is_begun.load(Ordering::Acquire);
            let main = state.main.load(Ordering::Acquire);
            if let Some(how) = state.how() {
                // the thread stays behind: it may be the one that failed, or wait for that one
                watch();
                s.end_stopped();
                return Ok(Err(Ended::Stopped(how)));
            }
            let exit = || Err(Ended::Exit(s.exit_code().unwrap_or(1)));
            let has_left = state.left();
            if has_left || main != LOST && state.exited.load(Ordering::Acquire) {
                // the piece ends by itself, its work canceled; nobody waits for it, and what it gives counts for nothing
                s.as_a_run().gives_its_places();
                s.end_without_its_thread();
                return Ok(match has_left {
                    true => Err(Ended::Left),
                    false => exit(),
                });
            }
            if main == DONE {
                let _ = piece.try_get();
                return Ok(result().expect("the run's result, written before it was done"));
            }
            if main == LOST {
                // it failed on its way out, its run over: by an exit, or with a result
                watch();
                s.as_a_run().is_lost();
                crate::task::end_session(s);
                let given = result().filter(|_| s.exit_code().is_none());
                return Ok(given.unwrap_or_else(exit));
            }
            if is_refused {
                return Err(std::io::Error::other(slean_base::thread::REFUSED));
            }
            // (over, and its end not said yet: its thread was stopped, which says so in a moment, and wakes this one)
            if !is_over {
                piece.wakes_me();
            }
            std::thread::park();
        }
    })
}

/// How long a thread may wait for what another holds, once a session was stopped.
const STALL: u64 = 10;

/// spec 044 FR42: from now on, once a session was stopped, looks every second for a thread that waits
/// for a lock, a one-time initializer or another thread's work, and ends the process, as a fatal
/// signal does, when one has waited [`STALL`] seconds: the stopped thread holds it, for good.
pub(crate) fn watch() {
    static WATCHES: AtomicBool = AtomicBool::new(false);
    if WATCHES.swap(true, Ordering::Relaxed) {
        return;
    }
    let watch = || {
        // (the seconds waited count from the first look)
        let mut seen = 0;
        while !any() || slean_base::sync::seconds_waited() < STALL {
            std::thread::sleep(Duration::from_secs(1));
            // (a session's helper may stop after its end, while somebody waits for what it was at)
            let stopped = STOPPED.load(Ordering::Acquire);
            if stopped != seen {
                seen = stopped;
                slean_base::desks::looks_again();
            }
        }
        end_process(
            "slean: a thread has waited 10 seconds for what a stopped session holds: the process ends",
        )
    };
    let thread = slean_base::thread::Builder::new().name("stall-watch".into());
    // (nobody would notice, and all could wait for good)
    thread.spawn(watch).unwrap_or_else(|e| no_thread(&e));
}

/// spec 010 FR91: the end of the process where the system refuses a thread that nothing goes on without, in stock Lean's
/// words, which ends so for any that's refused. A panic would end one session, and leave the others waiting for what its thread was at.
pub(crate) fn no_thread(e: &std::io::Error) -> ! {
    // (the system's words, without the number that Rust adds)
    let e = e.to_string();
    let e = e.split(" (os error ").next().unwrap_or(&e);
    let what = format!("{}: {e}", slean_base::thread::REFUSED);
    end_process(&slean_base::panic::uncaught_says("lean::exception", &what))
}

fn end_process(why: &str) -> ! {
    fatal();
    let why = format!("{why}\n");
    // (not through a stream: a stopped thread may hold its lock)
    slean_os::says(why.as_bytes());
    // (as `abort` raises it)
    crate::runs::fatal(slean_os::fault::ABORT, false);
    slean_os::abort()
}

/// The code of the libraries the process started with, the C library's first of all: where each part
/// begins and ends.
static SYSTEM_CODE: slean_base::sync::OnceLock<Vec<core::ops::Range<usize>>> =
    slean_base::sync::OnceLock::new();

/// Whether the instruction at `pc` is one of [`SYSTEM_CODE`]'s: a thread there may hold a lock that
/// [`watch`] can't see others wait for (`malloc`'s, a C stream's). For a signal handler, too.
pub(crate) fn in_system_code(pc: usize) -> bool {
    let all = SYSTEM_CODE.get();
    all.is_some_and(|all| all.iter().any(|part| part.contains(&pc)))
}

/// Notes [`SYSTEM_CODE`]: the code of all but the process's program and the object with this one.
fn note_system_code() {
    let here = note_system_code as *const () as usize;
    let others = slean_os::objects::objects().into_iter().skip(1);
    let code = others.filter(|o| !o.has(here)).flat_map(|o| o.code);
    let _ = SYSTEM_CODE.set(code.collect());
}

/// Sets up a process that will run sessions, before it runs one.
pub(crate) fn prepare() {
    note_system_code();
    // A setting read by the first thread that needs it would keep the others waiting for good, were
    // that thread stopped then.
    crate::alloc::read_settings();
    crate::open_files::prepare();
    slean_base::panic::set_session_end(slean_base::panic::SessionEnd {
        report,
        aborts: || stop(ABORTED, b""),
    });
}

/// A Rust panic's report, written to the bound session's standard error (`false`: none is bound).
/// One in the allocator may have left the thread's heap half changed, and the report was made on
/// it: the process ends.
fn report(report: &[u8], file: &str) -> bool {
    if file.ends_with("slean-rt-core/src/alloc.rs") {
        fatal();
        return false;
    }
    crate::session::write_stderr(report)
}

/// Ends the process with `code`, once what its streams buffer is written, in a process with a
/// stopped thread, which may hold what `exit` waits for (a C stream's lock, std's of its own): the
/// streams get two seconds.
pub(crate) fn exit(code: i32) -> ! {
    let flush = slean_base::thread::Builder::new().spawn(|| {
        use std::io::Write as _;
        let _ = std::io::stdout().flush();
        crate::io::flush_std_streams();
    });
    if let Ok(flush) = flush {
        let until = std::time::Instant::now() + Duration::from_secs(2);
        while !flush.is_finished() && std::time::Instant::now() < until {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    crate::ending::force_exit(code)
}

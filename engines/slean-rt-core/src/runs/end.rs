//! The end of a build whose process a module's run has broken, and how it goes on in a new one ([`crate::runs`]).

use super::noted::{
    Entry, GOES_ON, GOING_ON, INPUT_READ, NAMES, NOTES, STARTED_OVER, STARTER, SUSPECT,
    TARGETS_EFFECTS, TIMES, TO_THEIR_END, entry_at, goes_to_its_end, table, table_there,
};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, AtomicUsize, Ordering};
use slean_base::sync::OnceLock;
use slean_os::next::Next;
use slean_os::programs::{self, Known, Programs};
use slean_os::says;
use slean_os::wake::Wake;
use std::io::IsTerminal as _;
use std::time::{Duration, Instant};

/// Adds 1 to `count`, which the end of a build reads; in a build that ends, the calling thread stays where it is, and what
/// it was about to do isn't counted. It counts first and asks then: the build's end sees each count of a thread that goes on,
/// as that one asked before the build began to end. (And it asks before: a count that's taken back can be seen meanwhile.)
pub(super) fn unless_ending(count: &AtomicU64) {
    stay_if_ending();
    count.fetch_add(1, Ordering::SeqCst);
    if ENDING.load(Ordering::SeqCst) {
        count.fetch_sub(1, Ordering::SeqCst);
        crate::stop::stay()
    }
}

/// Has the build start nothing more, and ends the processes of its runs ([`set_up`]).
static BEFORE: OnceLock<fn()> = OnceLock::new();

/// [`set_up`] is done.
static READY: AtomicBool = AtomicBool::new(false);
/// The build ends.
static ENDING: AtomicBool = AtomicBool::new(false);
/// The signal it ends by, or Windows' exception.
static SIGNAL: AtomicI32 = AtomicI32::new(0);
/// The entry of the run that broke the process, 0 for none in particular.
static CRASHED: AtomicUsize = AtomicUsize::new(0);

/// Wakes [`end`]'s thread: said by [`fatal`], which a signal's handler may call.
static WAKE: OnceLock<Wake> = OnceLock::new();
/// Wakes [`end_late`]'s, once the end has begun.
static BEGUN: OnceLock<Wake> = OnceLock::new();

/// How long [`BEFORE`] may take: the build ends then all the same.
const BEFORE_LIMIT: Duration = Duration::from_secs(60);
/// How long the build's end waits for what goes [`to_its_end`]: a download can take minutes.
const TO_THEIR_END_LIMIT: Duration = Duration::from_secs(300);

/// When [`set_up`] was called.
static SET_UP: OnceLock<Instant> = OnceLock::new();
/// How long after that what the build's end is at has to be over, in milliseconds.
static UNTIL: AtomicU64 = AtomicU64::new(0);

/// How long ago that was.
fn since() -> u64 {
    // fits: milliseconds of a build
    SET_UP
        .get()
        .map_or(0, |begun| begun.elapsed().as_millis() as u64)
}

/// What the build's end is at from now on may take so long ([`end_late`]).
fn at_most(limit: Duration) {
    UNTIL.store(since() + limit.as_millis() as u64, Ordering::Release);
}

/// spec 044 FR40, FR51: from now on, when a module's run breaks the process, `before` runs (the build starts
/// nothing more, the processes of its modules end), and the build goes on in a process that takes this one's place, or
/// ends, saying whose run it was.
pub fn set_up(before: fn()) {
    let Some(table) = table().filter(|_| BEFORE.set(before).is_ok()) else {
        return;
    };
    let _ = SET_UP.set(Instant::now());
    let more = format!("{}={}:", STARTED_OVER.name, table.shared.name());
    let starter = STARTER.get().map(String::as_str);
    if let Some(next) = Next::new(slean_base::env::all(), &more, starter) {
        let _ = NEXT.set(next);
    }
    for wake in [&WAKE, &BEGUN] {
        match slean_base::starts::alone(Wake::new) {
            Some(its) => _ = wake.set(its),
            None => return,
        }
    }
    let begins = |(name, f): (&str, fn())| {
        let thread = slean_base::thread::Builder::new().name(name.into());
        thread.spawn(f).is_ok()
    };
    if ![("crashed", end as fn()), ("crashed-late", end_late)]
        .into_iter()
        .all(begins)
    {
        return;
    }
    slean_os::fault::before_the_end(|signal| {
        slean_base::crash::note_signal(signal);
        fatal(signal, true);
    });
    READY.store(true, Ordering::Release);
}

/// spec 044 FR40: the process cannot go on, because of `signal`, raised by the run this thread works
/// for (`own`) or by none in particular: the build ends ([`end`]), and this never returns; or it
/// returns, and the process ends as it would: it is not set up for that, or no run is going on. May
/// run in a signal handler, on a thread stopped anywhere: allocates nothing, takes no lock. (On Windows it's the number of an exception.)
pub(crate) fn fatal(signal: i32, own: bool) {
    if !READY.load(Ordering::Acquire) || GOING_ON.load(Ordering::Acquire) == 0 {
        return;
    }
    if ENDING.swap(true, Ordering::SeqCst) {
        if ENDER.with(|e| e.get()) {
            // what comes before the end can't be done
            say_and_exit()
        }
        crate::stop::stay()
    }
    if own
        && let Some(at) = crate::stop::session_here().map(|s| s.effects_at())
        && at != 0
    {
        CRASHED.store(at, Ordering::Release);
        // SAFETY: an entry of a table.
        unsafe { entry_at(at) }
            .signal
            .store(signal, Ordering::Release);
    }
    SIGNAL.store(signal, Ordering::Release);
    if !WAKE.get().is_some_and(Wake::up) {
        // (somebody else's code has closed it)
        say_and_exit()
    }
    crate::stop::stay()
}

/// In a build that ends, the calling thread stays where it is.
pub(super) fn stay_if_ending() {
    if ENDING.load(Ordering::SeqCst) {
        crate::stop::stay()
    }
}

thread_local! {
    /// Whether this is [`end`]'s thread.
    static ENDER: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// The thread that ends the build, once [`fatal`] wakes it.
fn end() {
    ENDER.with(|e| e.set(true));
    if !WAKE.get().is_some_and(Wake::waits) {
        // (somebody else's code has closed it: a run that breaks the process ends it)
        READY.store(false, Ordering::Release);
        return;
    }
    slean_os::fault::takes_signals();
    at_most(BEFORE_LIMIT);
    let _ = BEGUN.get().is_some_and(Wake::up);
    // from here on no failure ends only its session
    crate::stop::fatal();
    note_the_modules();
    if let Some(before) = BEFORE.get() {
        before();
        crate::io::flush_stdout_without_waiting();
        // (for a process of a module's that was starting)
        before();
    }
    wait_for_what_goes_to_its_end();
    start_over();
    say_and_exit()
}

/// The thread that ends the build where [`end`]'s takes too long: what it waits for may be a broken run's, for good.
fn end_late() {
    if BEGUN.get().is_some_and(Wake::waits) {
        while since() < UNTIL.load(Ordering::Acquire) {
            a_moment();
        }
        say_and_exit()
    }
}

/// A thread of the run whose effects are noted at `at` (0: of none) was stopped, and stays where it is.
pub(crate) fn stopped(at: usize) {
    if at != 0 {
        // SAFETY: an entry of a table.
        unsafe { entry_at(at) }.stopped.store(1, Ordering::Release);
    }
}

/// spec 044 FR51: each module whose run was going on in this process, or was stopped in it and may hold what another waits
/// for, may be the one that broke it. It has a process of its own from now on ([`super::BROKE`]): in the process this
/// build goes on in, and in the next build. Only system calls, on what was made before.
fn note_the_modules() {
    let Some(table) = table_there() else {
        return;
    };
    for (e, note) in table.entries.iter().zip(&NOTES) {
        // SAFETY: null, or one that's kept for the process's life.
        let note = unsafe { note.load(Ordering::Acquire).as_ref() };
        let suspect =
            e.taken.load(Ordering::Acquire) == GOES_ON || e.stopped.load(Ordering::Acquire) != 0;
        if let Some(note) = note.filter(|_| suspect) {
            e.taken.store(SUSPECT, Ordering::Release);
            note.has(super::BROKE);
        }
    }
}

/// How often a build may start over. Each time at least one more module has a process of its own, where it can't end the
/// build again; this many are enough to say that something else is wrong.
const AT_MOST: u32 = 50;

/// What this process was started with, for the one that the build goes on in.
static NEXT: OnceLock<Next> = OnceLock::new();

/// Waits for what goes [`to_its_end`]: as long as a program is at work, and 10 s without one, as a thread may wait for
/// what a broken run holds.
fn wait_for_what_goes_to_its_end() {
    at_most(TO_THEIR_END_LIMIT);
    let begun = Instant::now();
    let (mut had_one, mut is_said) = (begun, false);
    while TO_THEIR_END.load(Ordering::SeqCst) != 0 && had_one.elapsed() < 10 * A_SECOND {
        if NEEDED.any_goes_on() {
            had_one = Instant::now();
        }
        if !is_said && begun.elapsed() >= A_SECOND {
            says(b"slean: a module's run broke this build's process, which waits for what Lake is fetching or unpacking.\n");
            is_said = true;
        }
        a_moment();
    }
}

/// Why the build can't go on in a new process, if there's a reason that its user can know.
fn why_not() -> Option<&'static [u8]> {
    if TARGETS_EFFECTS.load(Ordering::SeqCst) != 0 {
        Some(b"a target that isn't done had changed files or started a program")
    } else if TO_THEIR_END.load(Ordering::SeqCst) != 0 {
        Some(b"what Lake was fetching or unpacking isn't whole")
    } else if INPUT_READ.load(Ordering::Acquire) {
        Some(b"it had read its standard input")
    } else {
        None
    }
}

/// spec 044 FR51: the build goes on in a process that takes this one's place and is started as it was; what is built stays
/// built. Returns where it can't ([`why_not`]). Uses only what [`set_up`] made.
fn start_over() {
    let times = TIMES.load(Ordering::Acquire) + 1;
    let (Some(next), Some(table)) = (NEXT.get(), table_there()) else {
        return;
    };
    if why_not().is_some() || times > AT_MOST {
        return;
    }
    say_whose("slean: ", "ended this build's process");
    says(b" The build goes on in a new one, where the modules that were running have one each.\n");
    // (nobody waits for them any more)
    end_programs();
    next.takes_its_place(Digits::of(times, 10).text(), table.shared.file());
}

/// A number's digits, made without allocating.
struct Digits([u8; 10], usize);

impl Digits {
    fn of(mut n: u32, base: u32) -> Digits {
        let mut d = Digits([0; 10], 10);
        loop {
            d.1 -= 1;
            // fits: a digit
            d.0[d.1] = b"0123456789abcdef"[(n % base) as usize];
            n /= base;
            if n == 0 {
                return d;
            }
        }
    }

    fn text(&self) -> &[u8] {
        &self.0[self.1..]
    }
}

/// The programs this process reads the output of or waits for.
static NEEDED: Programs = Programs::new();

/// spec 044 FR40: this process needs the program `its` that it started: to read what it prints, or its end.
/// The build's end ends it.
pub(crate) fn needs(its: Known) {
    if READY.load(Ordering::Acquire) {
        NEEDED.takes(its);
    }
}

/// The program `its` is about to be waited for: it is [needed](needs) until it ends, and no more once
/// what it's known by can be another's.
pub(crate) fn before_reaping(its: Known, block: bool) {
    if !READY.load(Ordering::Acquire) {
        return;
    }
    if block {
        needs(its);
    }
    if programs::has_ended(its, block) {
        NEEDED.lets_go(its);
    }
}

/// Nobody in this process wants to know of the program `its` any more. (On Windows, where a program is known by a handle: that's closed now.)
#[cfg(windows)]
pub(crate) fn is_let_go(its: Known) {
    if READY.load(Ordering::Acquire) {
        NEEDED.lets_go(its);
    }
}

/// How many threads are starting a program ([`starting`]).
static STARTING: AtomicU64 = AtomicU64::new(0);

/// The calling thread is starting a program, until this is dropped: by then it's one of [`NEEDED`] if it's to be.
pub(crate) struct Starting;

/// spec 044 FR51: the calling thread starts a program, which the build's end is to know of. In a build that ends it stays
/// here, unless what it does goes [`to_its_end`].
pub(crate) fn starting() -> Starting {
    match goes_to_its_end() {
        true => _ = STARTING.fetch_add(1, Ordering::SeqCst),
        false => unless_ending(&STARTING),
    }
    Starting
}

impl Drop for Starting {
    fn drop(&mut self) {
        STARTING.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Has the programs this process needs end, and gives them a second: the next build starts them again,
/// beside them if they went on.
fn end_programs() {
    let for_a_second = |goes_on: fn() -> bool| {
        let begun = Instant::now();
        while goes_on() && begun.elapsed() < A_SECOND {
            a_moment();
        }
    };
    for_a_second(|| STARTING.load(Ordering::SeqCst) != 0);
    NEEDED.end();
    for_a_second(|| NEEDED.any_goes_on());
}

const A_SECOND: Duration = Duration::from_secs(1);

/// Sleeps 10 ms, or several times as long: how long something has taken is the clock's to say. (macOS lets a process that has much to do sleep on.)
fn a_moment() {
    std::thread::sleep(Duration::from_millis(10));
}

/// Says whose run it was that `ended` the build or its process, and by which signal. A signal handler may call it.
fn say_whose(start: &str, ended: &str) {
    // (behind what Lake says on a terminal of what is running)
    if std::io::stderr().is_terminal() {
        says(b"\n");
    }
    let at = CRASHED.load(Ordering::Acquire);
    let of = |e: &Entry| core::ptr::from_ref(e) as usize == at;
    let entry = table_there().and_then(|t| t.entries.iter().position(of));
    let name = entry.map(|i| NAMES[i].load(Ordering::Acquire));
    says(start.as_bytes());
    if let Some(name) = name.filter(|n| !n.is_null()) {
        // SAFETY: a C string kept for the process's life.
        says(unsafe { core::ffi::CStr::from_ptr(name) }.to_bytes());
        says(b": ");
    }
    says(b"a module's run ");
    says(ended.as_bytes());
    let (what, base) = slean_os::fault::SAID;
    says(what.as_bytes());
    // (fits: a signal, or the 32 bits of an exception)
    says(Digits::of(SIGNAL.load(Ordering::Acquire) as u32, base).text());
    says(b").");
}

/// Says which module's run ended the build, ends the programs it needs, and the process with status 1, as a
/// build one of whose modules failed. A signal handler may call it.
fn say_and_exit() -> ! {
    say_whose("error: ", "ended this build");
    if let Some(why) = why_not() {
        says(b" It isn't started over, as ");
        says(why);
        says(b".");
    }
    says(b" What was left isn't built: the next `lake build` goes on from here.\n");
    end_programs();
    crate::ending::force_exit(1)
}

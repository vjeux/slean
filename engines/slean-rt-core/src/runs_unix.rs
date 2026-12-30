//! [`crate::runs`] on Linux and macOS, where `lake build` runs modules as sessions.

use super::Before;
use core::ffi::{c_char, c_int};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};
use slean_base::env::Var;
use slean_base::sync::OnceLock;
use slean_os::shared::Shared;
use std::ffi::{CString, OsString};
use std::time::{Duration, Instant};

/// One run of [`Table`].
#[repr(C)]
struct Entry {
    /// 0 while no run has it, else [`GOES_ON`], [`ENDED`] or [`SUSPECT`].
    taken: AtomicU32,
    /// The fatal signal the run raised, 0 for none.
    signal: AtomicU32,
    /// Whether a thread of the run was stopped, and stays where it is with what it holds ([`stopped`]).
    stopped: AtomicU32,
    /// How many changes outside the run made, or was about to make ([`effect`]).
    effects: AtomicU64,
    /// What the run is of ([`key`]).
    key: AtomicU64,
}

const GOES_ON: u32 = 1;
/// The run ended, and had changed something outside, or was stopped.
const ENDED: u32 = 2;
/// The run may have broken its process, one that others shared.
const SUSPECT: u32 = 3;

/// What a run is known by in a build that starts over: the start of its name's hash.
fn key(name: &str) -> u64 {
    let whole = slean_base::hash::digest(name.as_bytes());
    u64::from_le_bytes(whole[..8].try_into().expect("8 bytes"))
}

/// How many runs the table holds: those going on, and those that ended after an effect.
const ENTRIES: usize = 1 << 16;

/// The build's runs, in memory that the processes share which the build starts for them (its untouched pages cost nothing).
#[derive(Clone, Copy)]
struct Table {
    entries: &'static [Entry; ENTRIES],
    shared: Shared,
}

impl Table {
    const SIZE: usize = size_of::<[Entry; ENTRIES]>();

    fn of(shared: Shared) -> Table {
        // SAFETY: memory of that size from a page's start on, which stays; every bit pattern is a valid `Entry`, whose fields are atomics.
        let entries = unsafe { &*(shared.at as *const [Entry; ENTRIES]) };
        Table { entries, shared }
    }

    /// The one that this process was told of by that name, and that went along with it.
    fn named(name: &str) -> Option<Table> {
        Shared::of(name, Table::SIZE).map(Table::of)
    }
}

/// The variable that names the table to a process the build starts, with which it goes along: its name, and
/// `:<entry>` when the process is one run.
const RUNS: Var = slean_base::env::SLEAN_INTERNAL_RUNS;
/// The variable that names it to the process a build goes on in, which starts it over: `<name>:<times>`, with how
/// often the build has started over.
const STARTED_OVER: Var = slean_base::env::SLEAN_INTERNAL_STARTED_OVER;
/// The process's table: the one it made, or the one of the build that started it.
static TABLE: OnceLock<Option<Table>> = OnceLock::new();

/// The run this process is, in a process the build started for one module.
static OWN_RUN: AtomicPtr<Entry> = AtomicPtr::new(core::ptr::null_mut());

/// A new table of this process.
fn new_table() -> Option<Table> {
    Shared::new(Table::SIZE).map(Table::of)
}

/// The table the variable [`RUNS`] names, of the build that started this process, and the entry of
/// this process's run.
fn table_of_the_build(value: &str) -> Option<(Table, Option<usize>)> {
    let (name, entry) = match value.split_once(':') {
        Some((name, entry)) => (name, Some(entry.parse().ok()?)),
        None => (value, None),
    };
    Some((Table::named(name)?, entry))
}

/// What the build that started this process says about its runs ([`super::read_environment`]).
pub(super) fn read_environment() {
    use super::take;
    if let Some(value) = take(RUNS)
        && let Some((table, entry)) = table_of_the_build(&value)
    {
        let _ = TABLE.set(Some(table));
        if let Some(e) = entry.and_then(|i| table.entries.get(i)) {
            OWN_RUN.store(core::ptr::from_ref(e).cast_mut(), Ordering::Release);
            super::writes_outputs_of(&std::env::args().collect::<Vec<_>>());
        }
    }
    if let Some(value) = take(STARTED_OVER) {
        go_on(&value);
    }
}

/// How often this build has started over ([`STARTED_OVER`]).
static TIMES: AtomicU32 = AtomicU32::new(0);

/// This process goes on with a build that another one, whose place it took, began: `value` says where the runs are.
fn go_on(value: &str) -> Option<()> {
    let (name, times) = value.split_once(':')?;
    let (table, times) = (Table::named(name)?, times.parse().ok()?);
    // (the programs that ended with the process before ([`end_programs`]) are this one's children, whom nobody else waits for: it has started none yet)
    // SAFETY: a status that nobody reads.
    while unsafe { libc::waitpid(-1, core::ptr::null_mut(), libc::WNOHANG) } > 0 {}
    // (what had changed nothing runs again)
    for e in table.entries {
        let taken = if e.effects.load(Ordering::Acquire) != 0 {
            ENDED
        } else if e.taken.load(Ordering::Acquire) == SUSPECT {
            SUSPECT
        } else {
            0
        };
        e.stopped.store(0, Ordering::Release);
        e.taken.store(taken, Ordering::Release);
    }
    TABLE.set(Some(table)).ok()?;
    TIMES.store(times, Ordering::Release);
    Some(())
}

/// spec 044 FR51: what became of the run named `name` in the process whose build this one goes on with, if it isn't to run
/// here as others do.
pub fn before(name: &str) -> Option<Before> {
    if TIMES.load(Ordering::Acquire) == 0 {
        return None;
    }
    let (key, table) = (key(name), (*TABLE.get()?)?);
    let its = |state: u32| {
        table.entries.iter().find(|e| {
            e.taken.load(Ordering::Acquire) == state && e.key.load(Ordering::Acquire) == key
        })
    };
    // (one that has none again: it ran twice at least)
    let Some(e) = its(ENDED) else {
        return its(SUSPECT).map(|_| Before::Suspect);
    };
    Some(match e.signal.load(Ordering::Acquire) {
        0 => Before::Changed,
        // fits: a signal
        signal => Before::Crashed(signal as i32),
    })
}

/// A run of one of the build's modules, from before it starts until it ended.
pub struct Run {
    entry: &'static Entry,
    index: usize,
    table: Table,
}

/// How many [`Run`]s are going on.
static GOING_ON: AtomicU32 = AtomicU32::new(0);

/// spec 044 FR41: whether a run says itself, in the file in which it says what its imports hold ([`slean_base::imported`]), that it had no effects. Here the table has them.
pub(super) const SAYS_IT_ITSELF: bool = false;

/// Notes that a run named `name` starts (`None` without a table: the system refuses it). When it shares this
/// process, `note` is where to say that it was going on when the process broke. In a build that ends it never returns.
pub fn run(name: &str, note: Option<&std::path::Path>) -> Option<Run> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    stay_if_ending();
    let table = (*TABLE.get_or_init(new_table))?;
    let first = NEXT.fetch_add(1, Ordering::Relaxed) as usize;
    let (index, entry) = (0..ENTRIES)
        .map(|i| (first + i) % ENTRIES)
        .map(|i| (i, &table.entries[i]))
        .find(|(_, e)| {
            e.taken
                .compare_exchange(0, GOES_ON, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
        })?;
    entry.signal.store(0, Ordering::Relaxed);
    entry.key.store(key(name), Ordering::Release);
    // (never freed: a signal handler's thread may read them)
    let keep = |s: &[u8]| CString::new(s).map_or(core::ptr::null_mut(), CString::into_raw);
    NAMES[index].store(keep(name.as_bytes()), Ordering::Release);
    let note = note.map_or(core::ptr::null_mut(), |n| {
        keep(n.as_os_str().as_encoded_bytes())
    });
    NOTES[index].store(note, Ordering::Release);
    GOING_ON.fetch_add(1, Ordering::AcqRel);
    Some(Run {
        entry,
        index,
        table,
    })
}

impl Run {
    /// Whether the run had effects.
    pub fn had_effects(&self) -> bool {
        self.entry.effects.load(Ordering::Acquire) != 0
    }

    /// The variable, with its value, that tells a process of slean's started for this run to note
    /// its effects here. (The table goes along with a program that `IO.Process.spawn` gives it: [`goes_along`].)
    pub fn variable(&self) -> (&'static str, String) {
        let name = self.table.shared.name();
        (RUNS.name, format!("{name}:{}", self.index))
    }

    /// The run's place in the table, for a process that serves many runs ([`goes_along_with_a_worker`]).
    pub fn index(&self) -> usize {
        self.index
    }

    /// The run is one whose effects can't be known (another program's): it is taken to have some.
    pub fn is_unknown(&self) {
        self.entry.effects.store(1, Ordering::Release);
    }

    /// Notes the effects of the session `s` as this run's.
    pub fn notes(&self, s: &crate::session::Session) {
        s.note_effects_at(core::ptr::from_ref(self.entry) as usize);
    }
}

impl Drop for Run {
    /// The run ended: one without effects may be run again whatever comes, and is forgotten.
    fn drop(&mut self) {
        stay_if_ending();
        GOING_ON.fetch_sub(1, Ordering::AcqRel);
        let was_stopped = self.entry.stopped.load(Ordering::Acquire) != 0;
        let taken = if self.had_effects() || was_stopped {
            ENDED
        } else {
            0
        };
        self.entry.taken.store(taken, Ordering::Release);
    }
}

/// Has the table go along with the process of slean's that `command` starts, which will serve many of the build's runs;
/// [`note_served`] then takes a run's [`Run::index`].
pub fn goes_along_with_a_worker(command: &mut std::process::Command) {
    if let Some(table) = *TABLE.get_or_init(new_table) {
        table.shared.goes_along_with(command);
        command.env(RUNS.name, table.shared.name());
    }
}

/// The table's file, for a program that's started with the variables `env`, if they tell it of this process's table: then it has to have that, too.
pub(crate) fn goes_along(env: &[(Vec<u8>, Option<Vec<u8>>)]) -> Option<c_int> {
    let is_told = env.iter().any(|(name, _)| name == RUNS.name.as_bytes());
    is_told.then(|| {
        TABLE
            .get()
            .copied()
            .flatten()
            .map(|table| table.shared.file())
    })?
}

/// Notes the effects of the session `s` as those of the run at `index` of the build that started
/// this process.
pub fn note_served(s: &crate::session::Session, index: usize) {
    let table = TABLE.get().copied().flatten();
    if let Some(e) = table.and_then(|t| t.entries.get(index)) {
        s.note_effects_at(core::ptr::from_ref(e) as usize);
    }
}

/// spec 044 FR41: the calling thread is about to change something outside the process (a file,
/// another process, the network), with the system call that follows: noted in the run it works for.
/// A thread of a session that was stopped or left, or of a build that ends, stays here: its process
/// would be gone.
pub fn effect() {
    let at = match crate::stop::session_here() {
        Some(s) => {
            // (`stays`: from now on its run can't start over elsewhere, FR48)
            if s.stop().how().is_some() || !s.stays() {
                crate::stop::stay()
            }
            if s.stop().gone() {
                // its run was over, and has no place in the table any more
                return;
            }
            s.effects_at()
        }
        None => OWN_RUN.load(Ordering::Acquire) as usize,
    };
    if at != 0 {
        // SAFETY: an entry of a table, which stays mapped.
        unless_ending(&unsafe { &*(at as *const Entry) }.effects);
    } else if TARGETS_RUN.load(Ordering::Acquire) {
        effect_of_a_target();
    }
}

/// Adds 1 to `count`, which the end of a build reads; in a build that ends, the calling thread stays where it is, and what
/// it was about to do isn't counted. It counts first and asks then: the build's end sees each count of a thread that goes on,
/// as that one asked before the build began to end. (And it asks before: a count that's taken back can be seen meanwhile.)
fn unless_ending(count: &AtomicU64) {
    stay_if_ending();
    count.fetch_add(1, Ordering::SeqCst);
    if ENDING.load(Ordering::SeqCst) {
        count.fetch_sub(1, Ordering::SeqCst);
        crate::stop::stay()
    }
}

// ---------------------------------------------------------------------------------------------
// What the build's targets change

/// Whether the build runs its targets: what the process itself changes from now on is a target's.
static TARGETS_RUN: AtomicBool = AtomicBool::new(false);

/// spec 044 FR51: from now on the files that the process itself changes and the programs it starts are those of the
/// build's targets, or of another part of a `lakefile.lean`: a script, a hook.
pub fn targets_run() {
    TARGETS_RUN.store(true, Ordering::Release);
}

/// How many changes outside the process itself made for a target that isn't done: by the code of a `lakefile.lean`, or
/// of Lake's for it. A target is done once its trace is written.
static TARGETS_EFFECTS: AtomicU64 = AtomicU64::new(0);

/// How many threads do work of Lake's own that is to be done to its end ([`to_its_end`]).
static TO_THEIR_END: AtomicU64 = AtomicU64::new(0);

/// What a thread does for the build.
#[derive(Clone, Copy, PartialEq)]
enum Does {
    /// A target's work, which has made so many of [`TARGETS_EFFECTS`].
    Target(u64),
    /// [`repeatable`] work.
    Again,
    /// What goes [`to_its_end`].
    ToItsEnd,
}

thread_local! {
    static DOES: core::cell::Cell<Does> = const { core::cell::Cell::new(Does::Target(0)) };
}

slean_base::noted! {
    pub(crate) fn note { does: cell(DOES) }
}

fn effect_of_a_target() {
    match DOES.with(core::cell::Cell::get) {
        Does::Target(n) => {
            unless_ending(&TARGETS_EFFECTS);
            DOES.with(|d| d.set(Does::Target(n + 1)));
        }
        Does::Again => stay_if_ending(),
        Does::ToItsEnd => {}
    }
}

/// The calling thread does something else than before until this is dropped: work of Lake's own.
pub struct OfLakes {
    before: Does,
    /// Whether it's one of [`TO_THEIR_END`].
    counted: bool,
}

/// spec 044 FR51: until the result is dropped, the calling thread does work of Lake's own that may stop anywhere and be done
/// again: it builds a module, whose own run is noted for itself, makes the directory of a file, removes what is to be
/// made, or writes down or saves in a cache what is done.
pub fn repeatable() -> OfLakes {
    let before = DOES.with(core::cell::Cell::get);
    if before != Does::ToItsEnd {
        DOES.with(|d| d.set(Does::Again));
    }
    OfLakes {
        before,
        counted: false,
    }
}

/// spec 044 FR51: until the result is dropped, the calling thread does work of Lake's own that may be done again, but not be
/// left half done, as the next build would take it for whole: an archive that `tar` unpacks, a file that `curl` puts in the
/// cache. The build's end waits for it.
pub fn to_its_end() -> OfLakes {
    let before = DOES.with(core::cell::Cell::get);
    let counted = before != Does::ToItsEnd;
    if counted {
        unless_ending(&TO_THEIR_END);
        DOES.with(|d| d.set(Does::ToItsEnd));
    }
    OfLakes { before, counted }
}

/// spec 044 FR51: until the result is dropped, the calling thread runs a task, whose work is its own and not that of whoever
/// had it run here, by resolving what it waited for.
pub(crate) fn of_a_task() -> OfLakes {
    OfLakes {
        before: DOES.with(|d| d.replace(Does::Target(0))),
        counted: false,
    }
}

/// Whether the calling thread's work goes [`to_its_end`], in a build that ends too.
pub fn goes_to_its_end() -> bool {
    DOES.with(core::cell::Cell::get) == Does::ToItsEnd
}

impl Drop for OfLakes {
    fn drop(&mut self) {
        DOES.with(|d| d.set(self.before));
        if self.counted {
            TO_THEIR_END.fetch_sub(1, Ordering::SeqCst);
        }
    }
}

/// spec 044 FR51: runs `f`, which builds a target and then writes its trace: once it did, another build finds the target
/// done, and nothing it changed is changed again.
pub fn until_traced<R, E>(f: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
    let Does::Target(before) = DOES.with(core::cell::Cell::get) else {
        return f();
    };
    DOES.with(|d| d.set(Does::Target(0)));
    let r = f();
    let Does::Target(here) = DOES.with(core::cell::Cell::get) else {
        unreachable!("each guard was dropped")
    };
    let left = if r.is_ok() { 0 } else { here };
    TARGETS_EFFECTS.fetch_sub(here - left, Ordering::SeqCst);
    DOES.with(|d| d.set(Does::Target(before + left)));
    r
}

/// Whether the process has read from its standard input, which the next one wouldn't find there again.
static INPUT_READ: AtomicBool = AtomicBool::new(false);

/// spec 044 FR51: the calling thread is about to read from the process's standard input.
pub(crate) fn reads_input() {
    INPUT_READ.store(true, Ordering::Release);
}

// ---------------------------------------------------------------------------------------------
// The build's end

/// Has the build start nothing more, and ends the processes of its runs ([`set_up`]).
static BEFORE: OnceLock<fn()> = OnceLock::new();

/// [`set_up`] is done.
static READY: AtomicBool = AtomicBool::new(false);
/// The build ends.
static ENDING: AtomicBool = AtomicBool::new(false);
/// The signal it ends by.
static SIGNAL: AtomicI32 = AtomicI32::new(0);
/// The entry of the run that broke the process, 0 for none in particular.
static CRASHED: AtomicUsize = AtomicUsize::new(0);
/// A C string kept for the process's life for each entry, or none.
type Texts = [AtomicPtr<c_char>; ENTRIES];
/// The name of the run each entry is of.
static NAMES: Texts = [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];
/// The file that says of the module of each entry's run, one in this process, that it's to have one of its own.
static NOTES: Texts = [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];

/// The two ends of a pipe: a byte in it wakes [`end`]'s thread, and a signal handler may write one.
static WAKE: [AtomicI32; 2] = [const { AtomicI32::new(-1) }; 2];

/// How long [`BEFORE`] may take, in seconds: the build ends then all the same.
const BEFORE_LIMIT: u32 = 60;
/// How long the build's end waits for what goes [`to_its_end`], in seconds: a download can take minutes.
const TO_THEIR_END_LIMIT: u32 = 300;

/// spec 044 FR40, FR51: from now on, when a module's run breaks the process, `before` runs (the build starts
/// nothing more, the processes of its modules end), and the build goes on in a process that takes this one's place, or
/// ends, saying whose run it was.
pub fn set_up(before: fn()) {
    if TABLE.get_or_init(new_table).is_none() || BEFORE.set(before).is_err() {
        return;
    }
    if let Some(command) = Command::of_this_process() {
        let _ = COMMAND.set(command);
    }
    let mut ends = [0; 2];
    if crate::os::pipe_cloexec(&mut ends, false) != 0 {
        return;
    }
    for (place, end) in WAKE.iter().zip(ends) {
        place.store(end, Ordering::Release);
    }
    let thread = slean_base::thread::Builder::new().name("crashed".into());
    if thread.spawn(end).is_err() {
        return;
    }
    // SAFETY: handlers that do what one may, installed once ([`BEFORE`] is set once).
    unsafe {
        // (`SIGSEGV` and `SIGBUS` have the stack overflow's handler, which calls [`fatal`]. On ARM64 a C compiler's trap is `SIGTRAP`.)
        for signal in [libc::SIGABRT, libc::SIGILL, libc::SIGFPE, libc::SIGTRAP] {
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_flags = libc::SA_ONSTACK;
            action.sa_sigaction = on_signal as *const () as usize;
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
    READY.store(true, Ordering::Release);
}

extern "C" fn on_signal(signal: c_int) {
    slean_base::crash::note_signal(signal);
    fatal(signal, true);
    // No run is going on: the process ends by it, as if nobody had handled it. (It wouldn't come again by itself where somebody has sent it, nor for a
    // trap on x86-64, whose instruction is behind the thread by then. This one waits until the handler has returned.)
    // SAFETY: async-signal-safe.
    unsafe {
        libc::signal(signal, libc::SIG_DFL);
        libc::raise(signal);
    }
}

/// spec 044 FR40: the process cannot go on, because of `signal`, raised by the run this thread works
/// for (`own`) or by none in particular: the build ends ([`end`]), and this never returns; or it
/// returns, and the process ends as it would: it is not set up for that, or no run is going on. May
/// run in a signal handler, on a thread stopped anywhere: allocates nothing, takes no lock.
pub(crate) fn fatal(signal: c_int, own: bool) {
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
        // SAFETY: an entry of a table, which stays mapped.
        let entry = unsafe { &*(at as *const Entry) };
        // fits: a signal
        entry.signal.store(signal as u32, Ordering::Release);
    }
    SIGNAL.store(signal, Ordering::Release);
    let to = WAKE[1].load(Ordering::Acquire);
    // SAFETY: the pipe that `set_up` made, and a byte.
    if unsafe { libc::write(to, b"!".as_ptr().cast(), 1) } != 1 {
        // (somebody else's code has closed it)
        say_and_exit()
    }
    crate::stop::stay()
}

/// In a build that ends, the calling thread stays where it is.
fn stay_if_ending() {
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
    extern "C" fn on_alarm(_: c_int) {
        say_and_exit()
    }
    // SAFETY: waits for a byte in the pipe `set_up` made; then installs a handler that only uses what
    // was made before, and asks for its signal.
    unsafe {
        let (from, mut byte) = (WAKE[0].load(Ordering::Acquire), 0u8);
        loop {
            match libc::read(from, (&raw mut byte).cast(), 1) {
                1 => break,
                -1 if crate::io::errno() == libc::EINTR => {}
                _ => {
                    // (somebody else's code has closed it: a run that breaks the process ends it)
                    READY.store(false, Ordering::Release);
                    return;
                }
            }
        }
        // (a C library's `abort` may have blocked the signals of all threads, not only of its own)
        let mut none: libc::sigset_t = core::mem::zeroed();
        libc::sigemptyset(&mut none);
        libc::pthread_sigmask(libc::SIG_SETMASK, &none, core::ptr::null_mut());
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = on_alarm as *const () as usize;
        libc::sigaction(libc::SIGALRM, &action, core::ptr::null_mut());
        libc::alarm(BEFORE_LIMIT);
    }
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

/// A thread of the run whose effects are noted at `at` (0: of none) was stopped, and stays where it is.
pub(crate) fn stopped(at: usize) {
    if at != 0 {
        // SAFETY: an entry of a table, which stays mapped.
        let entry = unsafe { &*(at as *const Entry) };
        entry.stopped.store(1, Ordering::Release);
    }
}

/// spec 044 FR51: each module whose run was going on in this process, or was stopped in it and may hold what another waits
/// for, may be the one that broke it. It has a process of its own from now on ([`super::BROKE`]): in the process this
/// build goes on in, and in the next build. Only system calls, on what was made before.
fn note_the_modules() {
    let Some(table) = TABLE.get().copied().flatten() else {
        return;
    };
    for (e, note) in table.entries.iter().zip(&NOTES) {
        let note = note.load(Ordering::Acquire);
        let suspect =
            e.taken.load(Ordering::Acquire) == GOES_ON || e.stopped.load(Ordering::Acquire) != 0;
        if suspect && !note.is_null() {
            e.taken.store(SUSPECT, Ordering::Release);
            // SAFETY: a C string kept for the process's life; the bytes of a slice.
            unsafe {
                let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_CLOEXEC;
                let fd = libc::open(note, flags, 0o666);
                if fd >= 0 {
                    libc::write(fd, super::BROKE.as_ptr().cast(), super::BROKE.len());
                    libc::close(fd);
                }
            }
        }
    }
}

/// How often a build may start over. Each time at least one more module has a process of its own, where it can't end the
/// build again; this many are enough to say that something else is wrong.
const AT_MOST: u32 = 50;

/// What the process that this build goes on in is started with, made while nothing is wrong.
struct Command {
    program: CString,
    /// The addresses of its arguments, C strings kept for the process's life, and 0.
    args: Vec<usize>,
    /// As [`Command::args`], its environment's entries, [`VARIABLE`] the last.
    variables: Vec<usize>,
    /// How that one begins: what follows is how often the build has started over.
    started_over: String,
    /// The descriptors that this process was started with, besides the standard three.
    inherited: Vec<c_int>,
    /// The signals blocked when it was set up.
    mask: libc::sigset_t,
}

static COMMAND: OnceLock<Command> = OnceLock::new();
/// Room for the next process's variable [`STARTED_OVER`].
static mut VARIABLE: [u8; 128] = [0; 128];

impl Command {
    /// The one that this process was started with.
    fn of_this_process() -> Option<Command> {
        let c_string = |s: OsString| {
            use std::os::unix::ffi::OsStringExt as _;
            CString::new(s.into_vec()).ok()
        };
        let table = (*TABLE.get()?)?;
        let program = c_string(std::env::current_exe().ok()?.into_os_string())?;
        let keep = |s: CString| s.into_raw().expose_provenance();
        let args = std::env::args_os().filter_map(c_string).map(keep);
        let entry = |(mut k, v): (OsString, OsString)| {
            k.push("=");
            k.push(v);
            c_string(k)
        };
        let variables = slean_base::env::all().filter_map(entry).map(keep);
        // (what the process opened itself is closed when a program starts)
        // SAFETY: reads a descriptor's flags.
        let kept = |fd: &c_int| *fd > 2 && unsafe { libc::fcntl(*fd, libc::F_GETFD) } == 0;
        let open = slean_os::start::open_files().ok()?.into_iter();
        // SAFETY: an all-zero signal set is valid; reads this thread's mask into it.
        let mask = unsafe {
            let mut mask: libc::sigset_t = core::mem::zeroed();
            libc::pthread_sigmask(libc::SIG_SETMASK, core::ptr::null(), &mut mask);
            mask
        };
        Some(Command {
            program,
            args: args.chain([0]).collect(),
            variables: variables
                .chain([(&raw const VARIABLE).expose_provenance(), 0])
                .collect(),
            started_over: format!("{}={}:", STARTED_OVER.name, table.shared.name()),
            inherited: open.filter(kept).collect(),
            mask,
        })
    }
}

/// Waits for what goes [`to_its_end`]: as long as a program is at work, and 10 s without one, as a thread may wait for
/// what a broken run holds.
fn wait_for_what_goes_to_its_end() {
    // SAFETY: asks for this process's signal.
    unsafe { libc::alarm(TO_THEIR_END_LIMIT) };
    let begun = Instant::now();
    let (mut had_one, mut is_said) = (begun, false);
    while TO_THEIR_END.load(Ordering::SeqCst) != 0 && had_one.elapsed() < 10 * A_SECOND {
        if programs().next().is_some() {
            had_one = Instant::now();
        }
        if !is_said && begun.elapsed() >= A_SECOND {
            write(b"slean: a module's run broke this build's process, which waits for what Lake is fetching or unpacking.\n");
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
    let (Some(c), Some(Some(table))) = (COMMAND.get(), TABLE.get()) else {
        return;
    };
    if why_not().is_some() || times > AT_MOST {
        return;
    }
    say_whose("slean: ", "ended this build's process");
    write(b" The build goes on in a new one, where the modules that were running have one each.\n");
    // (nobody waits for them any more)
    end_programs();
    // SAFETY: only system calls, on data made for the process's life. This thread alone writes `VARIABLE`, whose 128 bytes
    // have room for the variable's name, the table's of at most 27 letters, a number of ten digits and three signs.
    unsafe {
        let mut n = 0;
        let mut put = |b: &[u8]| {
            for b in b {
                (&raw mut VARIABLE).cast::<u8>().add(n).write(*b);
                n += 1;
            }
        };
        put(c.started_over.as_bytes());
        put(Digits::of(times).text());
        put(b"\0");
        libc::alarm(0);
        // (only what the process was started with, and the table, stay open)
        slean_os::start::none_goes_along(3);
        for &file in c.inherited.iter().chain([&table.shared.file()]) {
            slean_os::start::goes_along(file);
        }
        // (spec 031 FR149: it's started as this one was)
        slean_os::start::give_the_limit_back();
        libc::pthread_sigmask(libc::SIG_SETMASK, &c.mask, core::ptr::null_mut());
        let list = |v: &Vec<usize>| v.as_ptr().cast::<*const c_char>();
        libc::execve(c.program.as_ptr(), list(&c.args), list(&c.variables));
    }
}

/// A number's decimal digits, made without allocating.
struct Digits([u8; 10], usize);

impl Digits {
    fn of(mut n: u32) -> Digits {
        let mut d = Digits([0; 10], 10);
        loop {
            d.1 -= 1;
            // fits: a digit
            d.0[d.1] = b'0' + (n % 10) as u8;
            n /= 10;
            if n == 0 {
                return d;
            }
        }
    }

    fn text(&self) -> &[u8] {
        &self.0[self.1..]
    }
}

/// The programs this process reads the output of or waits for, by process id (0: a free place). One that has no
/// place isn't ended with the build.
static NEEDED: [AtomicI32; 1024] = [const { AtomicI32::new(0) }; 1024];

/// spec 044 FR40: this process needs the program `pid` it started: to read what it prints, or its end.
/// The build's end ends it.
pub(crate) fn needs(pid: libc::pid_t) {
    if READY.load(Ordering::Acquire) && !NEEDED.iter().any(|p| p.load(Ordering::Acquire) == pid) {
        let free = |p: &AtomicI32| {
            p.compare_exchange(0, pid, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
        };
        let _ = NEEDED.iter().any(free);
    }
}

/// The program `pid` is about to be waited for: it is [needed](needs) until it ends, and no more once its
/// number can be another's.
pub(crate) fn before_reaping(pid: libc::pid_t, block: bool) {
    if !READY.load(Ordering::Acquire) {
        return;
    }
    if block {
        needs(pid);
    }
    if ended(pid, block) {
        for p in &NEEDED {
            let _ = p.compare_exchange(pid, 0, Ordering::AcqRel, Ordering::Relaxed);
        }
    }
}

/// Whether the program `pid` ended (waiting for that when `block`): its number stays its own until it is
/// reaped.
fn ended(pid: libc::pid_t, block: bool) -> bool {
    let flags = libc::WEXITED | libc::WNOWAIT | if block { 0 } else { libc::WNOHANG };
    // SAFETY: `waitid` writes the local, plain bytes.
    unsafe {
        let mut info: libc::siginfo_t = core::mem::zeroed();
        // (fits: a process id)
        while libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, flags) != 0 {
            if crate::io::errno() != libc::EINTR {
                // somebody else reaped it
                return true;
            }
        }
        info.si_pid() == pid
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

/// The programs this process needs that go on.
fn programs() -> impl Iterator<Item = libc::pid_t> {
    let all = NEEDED.iter().map(|p| p.load(Ordering::Acquire));
    all.filter(|&pid| pid != 0 && !ended(pid, false))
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
    for pid in programs() {
        // SAFETY: a signal sent to a child of this process that wasn't reaped.
        unsafe { libc::kill(pid, libc::SIGTERM) };
    }
    for_a_second(|| programs().next().is_some());
}

const A_SECOND: Duration = Duration::from_secs(1);

/// Sleeps 10 ms, or several times as long: how long something has taken is the clock's to say. (macOS lets a process that has much to do sleep on.)
fn a_moment() {
    let moment = libc::timespec {
        tv_sec: 0,
        tv_nsec: 10_000_000,
    };
    // SAFETY: a local; what is left of an interrupted sleep isn't asked for.
    unsafe { libc::nanosleep(&moment, core::ptr::null_mut()) };
}

/// Writes to standard error, without any lock.
fn write(b: &[u8]) {
    // SAFETY: writes the bytes of a slice.
    unsafe { libc::write(2, b.as_ptr().cast(), b.len()) };
}

/// Says whose run it was that `ended` the build or its process, and by which signal. A signal handler may call it.
fn say_whose(start: &str, ended: &str) {
    // (behind what Lake says on a terminal of what is running)
    // SAFETY: asks about a descriptor.
    if unsafe { libc::isatty(2) } == 1 {
        write(b"\n");
    }
    let at = CRASHED.load(Ordering::Acquire);
    let of = |e: &Entry| core::ptr::from_ref(e) as usize == at;
    let entry = TABLE.get().copied().flatten().map(|t| t.entries);
    let entry = entry.and_then(|entries| entries.iter().position(of));
    let name = entry.map(|i| NAMES[i].load(Ordering::Acquire));
    write(start.as_bytes());
    if let Some(name) = name.filter(|n| !n.is_null()) {
        // SAFETY: a C string kept for the process's life.
        write(unsafe { core::ffi::CStr::from_ptr(name) }.to_bytes());
        write(b": ");
    }
    write(b"a module's run ");
    write(ended.as_bytes());
    write(b" (signal ");
    // fits: a signal
    write(Digits::of(SIGNAL.load(Ordering::Acquire) as u32).text());
    write(b").");
}

/// Says which module's run ended the build, ends the programs it needs, and the process with status 1, as a
/// build one of whose modules failed. A signal handler may call it.
fn say_and_exit() -> ! {
    say_whose("error: ", "ended this build");
    if let Some(why) = why_not() {
        write(b" It isn't started over, as ");
        write(why);
        write(b".");
    }
    write(b" What was left isn't built: the next `lake build` goes on from here.\n");
    end_programs();
    crate::ending::force_exit(1)
}

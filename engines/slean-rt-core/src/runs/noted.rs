//! The table in which a build's runs are noted, and what each of them and the build's targets change outside ([`crate::runs`]).

use super::Before;
use super::end::{stay_if_ending, unless_ending};
use core::ffi::c_char;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, Ordering};
use slean_base::env::Var;
use slean_base::sync::OnceLock;
use slean_os::files::Prepared;
use slean_os::shared::Shared;
use std::ffi::CString;

/// One run of [`Table`].
#[repr(C)]
pub(super) struct Entry {
    /// 0 while no run has it, else [`GOES_ON`], [`ENDED`] or [`SUSPECT`].
    pub(super) taken: AtomicU32,
    /// The fatal signal the run raised, or Windows' number for what it did; 0 for none.
    pub(super) signal: AtomicI32,
    /// Whether a thread of the run was stopped, and stays where it is with what it holds ([`super::stopped`]).
    pub(super) stopped: AtomicU32,
    /// How many changes outside the run made, or was about to make ([`effect`]).
    effects: AtomicU64,
    /// What the run is of ([`key`]).
    key: AtomicU64,
}

pub(super) const GOES_ON: u32 = 1;
/// The run ended, and had changed something outside, or was stopped.
const ENDED: u32 = 2;
/// The run may have broken its process, one that others shared.
pub(super) const SUSPECT: u32 = 3;

/// What a run is known by in a build that starts over: the start of its name's hash.
fn key(name: &str) -> u64 {
    let whole = slean_base::hash::digest(name.as_bytes());
    u64::from_le_bytes(whole[..8].try_into().expect("8 bytes"))
}

/// How many runs the table holds: those going on, and those that ended after an effect.
const ENTRIES: usize = 1 << 16;

/// The build's runs, in memory that the processes share which the build starts for them (its untouched pages cost nothing).
#[derive(Clone, Copy)]
pub(super) struct Table {
    pub(super) entries: &'static [Entry; ENTRIES],
    pub(super) shared: Shared,
}

// (whoever starts the next process has room for it)
const _: () = assert!(Table::SIZE <= slean_os::next::LEFT);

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
pub(super) const STARTED_OVER: Var = slean_base::env::SLEAN_INTERNAL_STARTED_OVER;
/// What the small program has said of itself that has started this one, on Windows, where that one starts the next one, too ([`slean_os::next`]).
pub(super) static STARTER: OnceLock<String> = OnceLock::new();
/// The process's table: the one it made, or the one of the build that started it.
static TABLE: OnceLock<Option<Table>> = OnceLock::new();

/// The run this process is, in a process the build started for one module.
static OWN_RUN: AtomicPtr<Entry> = AtomicPtr::new(core::ptr::null_mut());

/// This process's table, made now if there's none yet. `None` where the system refuses it.
pub(super) fn table() -> Option<Table> {
    *TABLE.get_or_init(|| Shared::new(Table::SIZE).map(Table::of))
}

/// The same, if there's one by now. For a signal's handler, too.
pub(super) fn table_there() -> Option<Table> {
    TABLE.get().copied().flatten()
}

/// The entry at the address `at`, which a run's effects are noted by.
///
/// # Safety
/// `at` is an entry of a table (they stay mapped).
pub(super) unsafe fn entry_at(at: usize) -> &'static Entry {
    // SAFETY: the caller's contract.
    unsafe { &*(at as *const Entry) }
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
    if let Some(told) = take(slean_base::env::SLEAN_INTERNAL_STARTER)
        && let Some(table) = slean_os::next::left(&told).and_then(Table::named)
    {
        // (it stays there when this process ends)
        let _ = TABLE.set(Some(table));
        let _ = STARTER.set(told);
    }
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
pub(super) static TIMES: AtomicU32 = AtomicU32::new(0);

/// This process goes on with a build that another one, whose place it took, began: `value` says where the runs are.
fn go_on(value: &str) -> Option<()> {
    let (name, times) = value.split_once(':')?;
    let there = table_there().filter(|table| table.shared.name() == name);
    let table = there.or_else(|| Table::named(name))?;
    let times = times.parse().ok()?;
    slean_os::programs::those_that_ended_before_go();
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
    if there.is_none() {
        TABLE.set(Some(table)).ok()?;
    }
    TIMES.store(times, Ordering::Release);
    Some(())
}

/// spec 044 FR51: what became of the run named `name` in the process whose build this one goes on with, if it isn't to run
/// here as others do.
pub fn before(name: &str) -> Option<Before> {
    if TIMES.load(Ordering::Acquire) == 0 {
        return None;
    }
    let (key, table) = (key(name), table_there()?);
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
        signal => Before::Crashed(slean_base::exit_code::of_signal(signal)),
    })
}

/// A run of one of the build's modules, from before it starts until it ended.
pub struct Run {
    entry: &'static Entry,
    index: usize,
    table: Table,
}

/// How many [`Run`]s are going on.
pub(super) static GOING_ON: AtomicU32 = AtomicU32::new(0);

/// A C string kept for the process's life for each entry, or none.
type Texts = [AtomicPtr<c_char>; ENTRIES];
/// The name of the run each entry is of.
pub(super) static NAMES: Texts = [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];
/// The file that says of the module of each entry's run, one in this process, that it's to have one of its own.
pub(super) static NOTES: [AtomicPtr<Prepared>; ENTRIES] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];

/// Notes that a run named `name` starts (`None` without a table: the system refuses it). When it shares this
/// process, `note` is where to say that it was going on when the process broke. In a build that ends it never returns.
pub fn run(name: &str, note: Option<&std::path::Path>) -> Option<Run> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    stay_if_ending();
    let table = table()?;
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
    // (neither is ever freed: a signal handler's thread may read them)
    let its_name = CString::new(name).map_or(core::ptr::null_mut(), CString::into_raw);
    NAMES[index].store(its_name, Ordering::Release);
    let note = note.and_then(Prepared::new).map(Box::new);
    let note = note.map_or(core::ptr::null_mut(), Box::into_raw);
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
    /// its effects here. (The table goes along with a program that `IO.Process.spawn` gives it: [`super::goes_along`].)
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
    if let Some(table) = table() {
        table.shared.goes_along_with(command);
        command.env(RUNS.name, table.shared.name());
    }
}

/// The table's file, for a program that's started with the variables `env`, if they tell it of this process's table: then it has to have that, too, where there's one ([`Shared::file`]).
pub fn goes_along(env: &[(Vec<u8>, Option<Vec<u8>>)]) -> Option<core::ffi::c_int> {
    let is_told = env.iter().any(|(name, _)| name == RUNS.name.as_bytes());
    is_told.then(table_there)??.shared.file()
}

/// Notes the effects of the session `s` as those of the run at `index` of the build that started
/// this process.
pub fn note_served(s: &crate::session::Session, index: usize) {
    if let Some(e) = table_there().and_then(|t| t.entries.get(index)) {
        s.note_effects_at(core::ptr::from_ref(e) as usize);
    }
}

static BEFORE_AN_EFFECT: OnceLock<fn()> = OnceLock::new();

/// Has `f` called before each [`effect`], by the thread that's about to have it: who has to end the run before it has any does so there (spec 043 FR39). Once a process.
pub fn before_an_effect(f: fn()) {
    let _ = BEFORE_AN_EFFECT.set(f);
}

/// spec 044 FR41: the calling thread is about to change something outside the process (a file,
/// another process, the network), with the system call that follows: noted in the run it works for.
/// A thread of a session that was stopped or left, or of a build that ends, stays here: its process
/// would be gone.
pub fn effect() {
    if let Some(before) = BEFORE_AN_EFFECT.get() {
        before();
    }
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
        // SAFETY: an entry of a table.
        unless_ending(&unsafe { entry_at(at) }.effects);
    } else if TARGETS_RUN.load(Ordering::Acquire) {
        effect_of_a_target();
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
pub(super) static TARGETS_EFFECTS: AtomicU64 = AtomicU64::new(0);

/// How many threads do work of Lake's own that is to be done to its end ([`to_its_end`]).
pub(super) static TO_THEIR_END: AtomicU64 = AtomicU64::new(0);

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
pub(super) static INPUT_READ: AtomicBool = AtomicBool::new(false);

/// spec 044 FR51: the calling thread is about to read from the process's standard input.
pub(crate) fn reads_input() {
    INPUT_READ.store(true, Ordering::Release);
}

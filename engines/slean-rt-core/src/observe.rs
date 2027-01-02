//! What Lean code reaches outside Lean, told to those who record it: the command being elaborated (spec 043
//! FR3, [`set_effect_hook`]) and the plan of a `lake build` (spec 031 FR106, [`Outside`]). Std only.

use slean_base::file::Seen;
use slean_base::observe::Event;
use std::path::Path;

/// What Lean code reached outside Lean ([`set_effect_hook`]).
#[derive(Clone, Copy, Debug)]
pub enum Effect<'a> {
    /// A file or directory opened for reading, or listed.
    Read(&'a [u8]),
    /// A process spawned.
    Spawn,
    /// Anything else ([`outside`]).
    Other,
}

/// Who writes down what a run asked (slean-rt's `asked`, spec 043 FR34): what Lean code reached outside Lean, where
/// that says what it was; that it was given the count of heartbeats, which is the process's; each count that slean's own
/// code takes, for it may put that into a context of Lean's, where a program can read it; into which theorem's proof
/// it looked, by the hash of the theorem's name; and that what comes of it can go by which of its threads is first.
#[derive(Clone, Copy)]
pub struct Asked {
    pub outside: fn(Option<&Event<'_>>),
    pub counted: fn(),
    pub count: fn(u64),
    pub proof: fn(u64),
    pub races: fn(),
}

static ASKED: slean_base::sync::OnceLock<Asked> = slean_base::sync::OnceLock::new();

/// Sets who is told ([`Asked`]).
pub fn set_asked(asked: Asked) {
    let _ = ASKED.set(asked);
}

/// Who hears of an object all of whose fields somebody reads at once (slean-ir's `field_reads`, spec 043 FR34).
#[derive(Clone, Copy)]
pub struct Whole {
    /// Whether anybody would hear of it. Any thread may ask, and nothing comes of it.
    pub is_told: unsafe fn(crate::lean::b_lean_obj_arg) -> bool,
    /// Tells of it.
    pub read: unsafe fn(crate::lean::b_lean_obj_arg),
}

static WHOLE: slean_base::sync::OnceLock<Whole> = slean_base::sync::OnceLock::new();

/// Sets who hears of it.
///
/// # Safety
/// Both functions are right for every live constructor's object all of whose fields hold what's live.
pub unsafe fn set_whole(whole: Whole) {
    let _ = WHOLE.set(whole);
}

/// spec 043 FR34: a function that goes through objects whatever they are, and copies them, compares them or writes them
/// into a file, is at the constructor's object `o`. Lean's code tells of a field that it reads where somebody watches
/// that. Here nobody asks for one, and all of them go along.
///
/// # Safety
/// `o` is a live constructor's object, all of whose fields hold what's live.
#[inline(always)]
pub unsafe fn goes_through(o: crate::lean::b_lean_obj_arg) {
    if let Some(whole) = WHOLE.get() {
        // SAFETY: the caller's word.
        unsafe { (whole.read)(o) }
    }
}

/// Whether [`goes_through`] would tell anybody of `o`: for a thread that works for whoever goes through it, and whose own
/// word would be nobody's.
///
/// # Safety
/// As [`goes_through`]'s.
#[inline(always)]
pub unsafe fn is_told_of(o: crate::lean::b_lean_obj_arg) -> bool {
    // SAFETY: the caller's word.
    WHOLE
        .get()
        .is_some_and(|whole| unsafe { (whole.is_told)(o) })
}

/// Whether anybody hears what a function of the runtime saw ([`Outside::is`]).
pub(crate) fn is_heard() -> bool {
    slean_base::observe::on() || ASKED.get().is_some()
}

/// Whether anybody writes down what a run asks.
#[inline]
pub fn asks() -> bool {
    ASKED.get().is_some()
}

/// The run looks into a theorem's proof ([`Asked::proof`]).
pub fn looks_into_a_proof(name: u64) {
    if let Some(asked) = ASKED.get() {
        (asked.proof)(name);
    }
}

/// Whom Lean code tells before it looks at what may be otherwise in a moment ([`looks_or_sleeps`]): set in a process that keeps a module's commands, and in no other.
static LOOKS_HOOK: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// Sets the hook called as [`looks_or_sleeps`] says.
pub fn set_looks_hook(hook: fn()) {
    let _ = LOOKS_HOOK.set(hook);
}

/// Whether anybody hears of that.
pub(crate) fn hears_of_looks() -> bool {
    LOOKS_HOOK.get().is_some()
}

/// spec 043 FR39: Lean code on this thread is about to sleep for a time, to wait for a child process, a pipe or a file's lock, or asks for the time, whether it's canceled, or whether a task has ended. So
/// whatever it waits for without a word to anybody, looking again and again or once after a while, it says so here first: code that does none of this and still looks for what another thread does burns a
/// processor for as long. (The hook may end the run.)
pub fn looks_or_sleeps() {
    if let Some(hook) = LOOKS_HOOK.get() {
        hook();
    }
}

/// Lean code makes a task, or asks if one has ended: what comes of that can go by which thread is first ([`Asked::races`]). (slean's own code makes its tasks by
/// functions of its own, `slean_io_as_task` and its like, and what comes of those doesn't.)
pub(crate) fn races() {
    // (the other one may look, and this one go by what it has done)
    slean_base::goes::now();
    if let Some(asked) = ASKED.get() {
        (asked.races)();
    }
}

/// The same of Lean code that calls one of Lean's functions for tasks (`reads = threads` in its `#[lean_export]`): those that are made until the guard drops are a program's.
pub fn about_tasks() -> slean_base::scoped::Set<bool> {
    races();
    crate::task_context::by_a_program()
}

/// Lean code is given the count of heartbeats.
pub(crate) fn counted() {
    if let Some(asked) = ASKED.get() {
        (asked.counted)();
    }
}

/// slean's own code takes the count of heartbeats: it's `count` now ([`Asked::count`]).
#[inline]
pub fn count_taken(count: u64) {
    if let Some(asked) = ASKED.get() {
        (asked.count)(count);
    }
}

/// spec 043 FR3: called whenever Lean code reaches anything outside Lean: slean-lean
/// records it as a read of the command being elaborated, whose result, or what it leaves outside,
/// then depends on more than its text and imports (`include_str`'s file, an `input_dir` a `#eval`
/// lists, the clock it prints, the file it writes). Set once at startup.
static EFFECT_HOOK: slean_base::sync::OnceLock<fn(Effect<'_>)> = slean_base::sync::OnceLock::new();

/// Sets the hook called with each [`Effect`] of Lean code.
pub fn set_effect_hook(hook: fn(Effect<'_>)) {
    let _ = EFFECT_HOOK.set(hook);
}

fn effect(e: Effect<'_>) {
    slean_base::step::spoils("something outside of Lean");
    slean_base::goes::now();
    if OWN.get() == Own::ForNobody {
        return;
    }
    // (slean's own code may ask the system for something as it makes them)
    if AGAIN.get() != Again::No
        && matches!(OWN.get(), Own::No | Own::ForLean(_))
        && let Some(hook) = AGAIN_HOOK.get()
    {
        hook();
    }
    crate::session::reached_outside();
    if let Some(hook) = EFFECT_HOOK.get() {
        hook(e);
    }
}

/// spec 043 FR39: whether a thread makes the calls again that a command made in the last build.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Again {
    #[default]
    No,
    /// In the place of that command, which is given back.
    GivenBack,
    /// Beside the file, to see what an edit changes: no command of it does that.
    Compared,
}

thread_local! {
    static AGAIN: std::cell::Cell<Again> = const { std::cell::Cell::new(Again::No) };
}

/// Who's called before such a call reaches anything outside Lean, or says something: set in a process that keeps a module's commands, and in no other.
static AGAIN_HOOK: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// Sets that hook, which may end the run.
pub fn set_again_hook(hook: fn()) {
    let _ = AGAIN_HOOK.set(hook);
}

/// spec 043 FR39: `f` makes such calls. A table's function of a program's can say something there, or a thunk that nobody has asked before: a panic, a line on a stream. In a build from nothing some command says that, and here none would, for
/// the thunk's value is there from then on. So the hook is called first. That's so in each task that `f` makes, too, wherever it runs, and in theirs ([`crate::task_context`]), and in nobody else's.
pub fn makes_again<T>(how: Again, f: impl FnOnce() -> T) -> T {
    // (what's done to compare something is that all the way down)
    let how = match AGAIN.get() {
        Again::No => how,
        outer => outer,
    };
    let _its = slean_base::scoped::set(&AGAIN, how);
    f()
}

/// Whether this thread does, or works for somebody who does.
pub fn is_made_again() -> Again {
    AGAIN.get()
}

/// This thread goes on with the work of somebody of whom `again` is said, until the guard drops: none where that's said of it already.
pub(crate) fn as_the_work_of(again: Again) -> Option<slean_base::scoped::Set<Again>> {
    (AGAIN.get() != again).then(|| slean_base::scoped::set(&AGAIN, again))
}

/// What one of Lean's functions, which slean has in Rust, reads for the Lean code that calls it: the port says so in its
/// `#[lean_export]` (`reads = place`), and its C entries tell ([`reads`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reads {
    /// The text of the file being elaborated, or where its lines begin.
    File,
    /// A place in it, by its byte.
    Place,
    /// A place in it, by its line.
    Line,
    /// Nothing that anybody can say: a program made an object persistent (`Runtime.markPersistent`), as only what was imported is
    /// otherwise, and what an initializer made, neither of which is looked through where a command keeps it (spec 043 FR28). Or a copy was
    /// refused since a thunk, a task or a promise had no value yet (`Runtime.deepCopy`), and it can have one the next time.
    Unseen,
    /// Whether one of its threads is through: a program asks if a task has ended ([`races`], [`looks_or_sleeps`]).
    Ended,
}

/// spec 043 FR23, FR24: called whenever Lean code asks one of Lean's functions for something of the file ([`Reads`]): a
/// function of Lean's own would load a field, which the interpreter tells of. Set once at startup.
static READS_HOOK: slean_base::sync::OnceLock<fn(Reads)> = slean_base::sync::OnceLock::new();

/// Sets the hook called with each [`Reads`] of Lean code.
pub fn set_reads_hook(hook: fn(Reads)) {
    let _ = READS_HOOK.set(hook);
}

/// Lean code asks for `what`.
#[inline]
pub fn reads(what: Reads) {
    if what == Reads::Ended {
        looks_or_sleeps();
        return races();
    }
    let moves = what == Reads::Place && MOVES.take();
    if let Some(hook) = READS_HOOK.get().filter(|_| !moves) {
        hook(what);
    }
}

thread_local! {
    /// The function of Lean's that's called next gives a place that only goes on ([`place_moves`]).
    static MOVES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// spec 043 FR35: the code that's about to call one of Lean's functions for a place in the file does nothing with it but hand it to a function
/// that says itself what's asked of it, or ask whether there's one. So nobody is told by the function that's called, which takes this
/// as it begins.
pub fn place_moves() {
    MOVES.set(true);
}

/// spec 031 FR106: what a function of the runtime reached outside Lean for the Lean code that called
/// it ([`outside`], [`open_read`], [`spawn`]), until the function says what it was. `lake build`'s plan
/// gives a run's answer again while all the run saw is as it was, so it has to know all of it. A
/// function that says it hands the observation over ([`Outside::is`]), or knows that an earlier one
/// covers it ([`Outside::known`]). One that says nothing drops this value, and that is what the plan
/// hears: something of which nothing is known, after which no answer is given again. (Unless slean's own
/// code called the function, and knows: [`own`], [`for_lean`].)
pub struct Outside(&'static core::panic::Location<'static>);

impl Outside {
    /// Whether anybody hears what it was ([`Outside::is`]).
    fn is_told(&self) -> bool {
        OWN.get() != Own::ForNobody && (slean_base::observe::on() || Outside::asked().is_some())
    }

    /// What the file at `path` is before the caller reads it by itself, for [`Outside::is_read`]. Nobody is asked if nobody hears of it: an import
    /// reads thousands of files.
    pub fn before_a_read(&self, path: &Path) -> BeforeARead {
        BeforeARead(self.is_told().then(|| Seen::at(path, true)))
    }

    /// It's the file at `path`, which was read since `before`. (If nobody was to hear of it then, whoever does by now hears that nothing is known.)
    pub fn is_read(self, path: &Path, before: BeforeARead) {
        if let BeforeARead(Some(is)) = before {
            let path = path.as_os_str().as_encoded_bytes();
            self.is(|| Event::Read { path, is });
        }
    }

    /// Who writes down what the run asked, if this call is the run's.
    fn asked() -> Option<&'static Asked> {
        ASKED
            .get()
            .filter(|_| matches!(OWN.get(), Own::No | Own::ForLean(_)))
    }

    /// It is `event`, which a plan holds.
    pub fn is<'a>(self, event: impl FnOnce() -> Event<'a>) {
        if self.is_told() {
            let event = event();
            if slean_base::observe::on() {
                slean_base::observe::emit(&event);
            }
            if let Some(asked) = Outside::asked() {
                (asked.outside)(Some(&event));
            }
        }
        self.known();
    }

    /// It is what an observation handed over before covers (the bytes of a file whose stamp the open
    /// gave).
    pub fn known(self) {
        core::mem::forget(self);
    }
}

/// What a file was before somebody read it, or that it wasn't asked ([`Outside::before_a_read`]).
pub struct BeforeARead(Option<Seen>);

/// The plan hears of something at `at` of which nothing is known.
fn unknown(at: &'static core::panic::Location<'static>) {
    if slean_base::observe::on() && matches!(OWN.get(), Own::No | Own::ForLean(_)) {
        slean_base::observe::emit(&Event::Unknown { at });
    }
}

/// The run is told: nobody knows of what it was that it reached.
impl Drop for Outside {
    fn drop(&mut self) {
        unknown(self.0);
        if let Some(asked) = Outside::asked() {
            (asked.outside)(None);
        }
    }
}

/// What slean's own code tells the Lean code that asked it something, of the metadata of a file at which it looks for that: never its times.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Told {
    /// Whether there's something, and of which kind.
    Kind,
    /// The same, and where there's no metadata, the system's word why.
    KindOrWhy,
}

/// Whose call this thread's one of a function of the runtime is.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum Own {
    /// Lean code's.
    #[default]
    No,
    /// slean's, for the Lean code that called it, which is told so much of it ([`for_lean`]).
    ForLean(Told),
    /// slean's ([`own`]).
    Slean,
    /// slean's, about a file that nobody else hears of ([`for_nobody`]).
    ForNobody,
}

thread_local! {
    static OWN: std::cell::Cell<Own> = const { std::cell::Cell::new(Own::No) };
}

slean_base::noted! {
    pub(crate) fn note { own: cell(OWN), moves: cell(MOVES), again: cell(AGAIN) }
}

/// spec 031 FR106: `f`, one call that slean's own code makes of a function of the runtime, which runs no
/// Lean code. What the function says it saw is an input of a build as ever; what it does not say is
/// none, for the code that calls it knows what it is: a lock Lake holds for itself, the files that an import reads.
/// (None of it is a question of the module that is elaborated, spec 043 FR34: what it imports is compared by itself.)
pub fn own<T>(f: impl FnOnce() -> T) -> T {
    as_the_call_of(Own::Slean, f)
}

/// The same for the Lean code that called slean's, and that's `told` so much of a file's metadata: what the function says it saw, that code saw, and what it saw
/// without a word of what it was, as well. (Until Dec 30, 2026 that was dropped here: a module that had tried to read `f/x`, where `f` is a file, had nothing of it in its record, and stayed as it was once `f` was a directory.)
pub fn for_lean<T>(told: Told, f: impl FnOnce() -> T) -> T {
    as_the_call_of(Own::ForLean(told), f)
}

/// What Lean code learns of a file's metadata by the call at hand, if that's not all of it.
pub(crate) fn told_alone() -> Option<Told> {
    match OWN.get() {
        Own::ForLean(told) => Some(told),
        _ => None,
    }
}

/// spec 043 FR3, FR34: `f`, what slean's own code does with a temporary file that it makes and takes away again (a solver's), and of which it tells nobody
/// anything: no command and no module has asked for something outside by that, or left something there. But where the system refuses it, what comes of that
/// says how the machine is, and may name the file: then it's told.
#[track_caller]
pub fn for_nobody<T, E>(f: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
    let r = as_the_call_of(Own::ForNobody, f);
    if r.is_err() {
        drop(outside());
    }
    r
}

/// Whether the file at `path` is one that was made [`for_nobody`], and is still there. What's in it then slean's own code has put there.
pub fn is_nobodys(path: &[u8]) -> bool {
    crate::runs::is_nobodys(path)
}

/// Whether this thread's call is one [`for_nobody`].
pub(crate) fn is_for_nobody() -> bool {
    OWN.get() == Own::ForNobody
}

/// slean's own code did something outside for the Lean code that called it, by no function of the runtime: left a file there, or went by the clock.
#[track_caller]
pub fn did_something_outside() {
    drop(outside());
}

fn as_the_call_of<T>(whose: Own, f: impl FnOnce() -> T) -> T {
    struct Restore(Own);
    impl Drop for Restore {
        fn drop(&mut self) {
            OWN.set(self.0);
        }
    }
    // (what's done for nobody is that all the way down)
    let whose = match OWN.get() {
        Own::ForNobody => Own::ForNobody,
        _ => whose,
    };
    let _restore = Restore(OWN.replace(whose));
    f()
}

/// The time `path` was last read was given to the caller, with the rest of its metadata.
pub(crate) fn accessed(path: &[u8], follow: bool, at: (i64, i64)) {
    if OWN.get() != Own::No {
        return;
    }
    let event = Event::Accessed { path, follow, at };
    if slean_base::observe::on() {
        slean_base::observe::emit(&event);
    }
    if let Some(asked) = Outside::asked() {
        (asked.outside)(Some(&event));
    }
}

/// spec 043 FR3: Lean code reaches outside Lean otherwise than by reading a file or directory
/// ([`open_read`]) or spawning a process ([`spawn`]): the rest of the file system, an open file,
/// the environment, the clock, randomness, another process, the network, standard error. Every
/// function of the runtime that asks the system for something, or changes something in it, calls
/// it first, and says what it was if it can ([`Outside`]); Lean's own references, tasks and
/// heartbeats are not outside.
#[track_caller]
pub fn outside() -> Outside {
    effect(Effect::Other);
    Outside(core::panic::Location::caller())
}

/// [`outside`], where what's asked for may be otherwise in a moment, or comes some time ([`looks_or_sleeps`]): the time, whether a process has ended, what the event loop has.
#[track_caller]
pub fn looks_outside() -> Outside {
    looks_or_sleeps();
    outside()
}

/// spec 031 FR106: Lean code got an object's address, as unsafe code can: another in each process, and
/// so no input a plan holds. (No effect of the command being elaborated, spec 043 FR3: Lean's own code
/// compares addresses to skip work, which changes no result.)
#[track_caller]
pub fn address() {
    unknown(core::panic::Location::caller());
}

/// A file opened for reading, or a directory listed (`path` as Lean code gave it).
#[track_caller]
pub fn open_read(path: &[u8]) -> Outside {
    effect(Effect::Read(path));
    Outside(core::panic::Location::caller())
}

/// A process was spawned.
#[track_caller]
pub fn spawn() -> Outside {
    effect(Effect::Spawn);
    Outside(core::panic::Location::caller())
}

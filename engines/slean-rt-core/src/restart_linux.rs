//! [`crate::restart`] on Linux, the one system whose slean runs modules as sessions.

use super::Left;
use core::ffi::{c_char, c_int};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};
use slean_base::sync::OnceLock;
use std::ffi::{CString, OsString};

/// One run of [`Table`].
#[repr(C)]
struct Entry {
    /// What the run is of ([`key`]), 0 for a free entry.
    key: AtomicU64,
    effects: AtomicU32,
    /// The fatal signal the run raised, 0 for none.
    signal: AtomicU32,
}

/// How many runs the table holds: those going on, and those that ended after an effect.
const ENTRIES: usize = 1 << 16;

/// How many of the build's own commands the table holds.
const COMMANDS: usize = 1 << 18;

/// What the processes of a build share.
#[repr(C)]
struct Shared {
    runs: [Entry; ENTRIES],
    /// The commands the build's targets started, by what they are ([`command`]), and how many.
    commands: [AtomicU64; COMMANDS],
    started: AtomicU64,
}

/// The build's runs, in shared memory (a memory file, whose untouched pages cost nothing).
#[derive(Clone, Copy)]
struct Table {
    entries: &'static [Entry; ENTRIES],
    shared: &'static Shared,
    /// Its memory file in the process that made it: `<process>:<descriptor>`.
    process: u32,
    fd: c_int,
}

/// The variable that names the table to a process the build starts: `<process>:<descriptor>`, and
/// `:<entry>` when the process is one run.
const RUNS: &str = "SLEAN_INTERNAL_RUNS";
/// The variable that names it to the process that replaces the build's: `<descriptor>:<signal>`.
const REPLACED: &str = "SLEAN_INTERNAL_REPLACED";

/// The process's table: the one it made, or the one of the build that started it.
static TABLE: OnceLock<Option<Table>> = OnceLock::new();

/// The run this process is, in a process the build started for one module.
static OWN_RUN: AtomicPtr<Entry> = AtomicPtr::new(core::ptr::null_mut());

/// What a run is known by: its name's hash, never 0.
fn key(name: &str) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    // (`DefaultHasher::new` hashes with fixed keys: the same in every process)
    let mut h = std::collections::hash_map::DefaultHasher::new();
    name.hash(&mut h);
    h.finish().max(1)
}

/// The memory file `fd`, mapped.
fn map(fd: c_int) -> Option<&'static Shared> {
    // SAFETY: a mapping of the file's own pages, shared and never unmapped, of the size the file
    // was given; every bit pattern is a valid `Shared`, whose fields are atomics.
    unsafe {
        let p = libc::mmap(
            core::ptr::null_mut(),
            size_of::<Shared>(),
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_SHARED,
            fd,
            0,
        );
        (p != libc::MAP_FAILED).then(|| &*(p as *const Shared))
    }
}

/// A new table of this process.
fn new_table() -> Option<Table> {
    // SAFETY: a new memory file, closed when a program starts, given its size and mapped.
    unsafe {
        let fd = libc::memfd_create(c"slean-runs".as_ptr(), libc::MFD_CLOEXEC);
        if fd < 0 || libc::ftruncate(fd, size_of::<Shared>() as libc::off_t) != 0 {
            return None;
        }
        let shared = map(fd)?;
        Some(Table {
            entries: &shared.runs,
            shared,
            process: std::process::id(),
            fd,
        })
    }
}

/// The table the variable [`RUNS`] names, of the build that started this process, and the entry of
/// this process's run.
fn table_of_the_build(value: &str) -> Option<(Table, Option<usize>)> {
    use std::os::fd::IntoRawFd as _;
    let mut parts = value.split(':');
    let process: u32 = parts.next()?.parse().ok()?;
    let fd: c_int = parts.next()?.parse().ok()?;
    let entry = parts.next().and_then(|n| n.parse().ok());
    let file = std::fs::File::options()
        .read(true)
        .write(true)
        .open(format!("/proc/{process}/fd/{fd}"))
        .ok()?;
    let shared = map(file.into_raw_fd())?;
    let table = Table {
        entries: &shared.runs,
        shared,
        process,
        fd,
    };
    Some((table, entry))
}

/// Takes the variable `name` out of the process's environment: its value.
fn take_variable(name: &str) -> Option<String> {
    let value = std::env::var(name).ok()?;
    // SAFETY: called as the process starts, before it has another thread.
    unsafe { std::env::remove_var(name) };
    Some(value)
}

/// Reads what the build that started this process, or the process this one replaces, says about its
/// runs: first thing in `main`, before another thread starts (the variables that say so are taken
/// out of the environment, which the programs this process starts inherit).
pub fn read_environment() {
    if let Some(value) = take_variable(RUNS)
        && let Some((table, entry)) = table_of_the_build(&value)
    {
        let _ = TABLE.set(Some(table));
        if let Some(e) = entry.and_then(|i| table.entries.get(i)) {
            OWN_RUN.store(core::ptr::from_ref(e).cast_mut(), Ordering::Release);
            super::writes_outputs_of(&std::env::args().collect::<Vec<_>>());
        }
    }
    if let Some(value) = take_variable(REPLACED) {
        let mut parts = value.split(':').map(str::parse::<c_int>);
        if let (Some(Ok(fd)), Some(Ok(signal))) = (parts.next(), parts.next())
            && let Some(shared) = map(fd)
        {
            // SAFETY: the descriptor this process was given, closed when a program starts.
            unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) };
            let process = std::process::id();
            let table = Table {
                entries: &shared.runs,
                shared,
                process,
                fd,
            };
            let started = shared.started.load(Ordering::Acquire).min(COMMANDS as u64) as usize;
            let started = shared.commands[..started].iter();
            let _ = STARTED_BEFORE.set(started.map(|c| c.load(Ordering::Acquire)).collect());
            let _ = TABLE.set(Some(table));
            REPLACES.store(signal, Ordering::Release);
        }
    }
}

/// The signal that ended the process this one replaces (0: it replaces none).
static REPLACES: AtomicI32 = AtomicI32::new(0);

/// The signal that ended the process this one replaces, in a build that started over.
pub fn replaced() -> Option<i32> {
    match REPLACES.load(Ordering::Acquire) {
        0 => None,
        signal => Some(signal),
    }
}

/// How the run named `name` ended in the process this one replaces, if it had effects.
pub fn left(name: &str) -> Option<Left> {
    replaced()?;
    let key = key(name);
    let table = (*TABLE.get()?)?;
    let e = table
        .entries
        .iter()
        .find(|e| e.key.load(Ordering::Acquire) == key && e.effects.load(Ordering::Acquire) != 0)?;
    Some(match e.signal.load(Ordering::Acquire) {
        0 => Left::Broken,
        signal => Left::Crashed(signal as i32),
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

/// Notes that a run named `name` starts (`None` without a table: another system than Linux). In a
/// build that is being replaced it never returns: the run is the next process's.
pub fn run(name: &str) -> Option<Run> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    stay_if_ending();
    let table = (*TABLE.get_or_init(new_table))?;
    let key = key(name);
    let first = NEXT.fetch_add(1, Ordering::Relaxed) as usize;
    let (index, entry) = (0..ENTRIES)
        .map(|i| (first + i) % ENTRIES)
        .map(|i| (i, &table.entries[i]))
        .find(|(_, e)| {
            e.key
                .compare_exchange(0, key, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
        })?;
    if let Ok(name) = CString::new(name) {
        // (never freed: a signal handler's thread may read it)
        NAMES[index].store(name.into_raw(), Ordering::Release);
    }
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
    /// its effects here.
    pub fn variable(&self) -> (&'static str, String) {
        let Table { process, fd, .. } = self.table;
        (RUNS, format!("{process}:{fd}:{}", self.index))
    }

    /// The run's place in the table, for a process that serves many runs ([`worker_variable`]).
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
        if !self.had_effects() {
            self.entry.signal.store(0, Ordering::Relaxed);
            self.entry.key.store(0, Ordering::Release);
        }
    }
}

/// The variable that tells a process of slean's, which will serve many of the build's runs, where
/// the table is; [`note_served`] then takes a run's [`Run::index`].
pub fn worker_variable() -> Option<(&'static str, String)> {
    let table = (*TABLE.get_or_init(new_table))?;
    Some((RUNS, format!("{}:{}", table.process, table.fd)))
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
/// A thread of a session that was stopped, or of a build being replaced, stays here: its process
/// would be gone.
pub fn effect() {
    let at = match crate::stop::session_here() {
        Some(s) => {
            if s.stop().how().is_some() {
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
    if at == 0 && TARGETS_RUN.load(Ordering::Acquire) {
        stay_if_ending();
        effect_of_a_target();
    }
    if at != 0 {
        stay_if_ending();
        // SAFETY: an entry of a table, which stays mapped.
        unsafe { &*(at as *const Entry) }
            .effects
            .store(1, Ordering::SeqCst);
    }
}

// ---------------------------------------------------------------------------------------------
// The commands of the build's targets

/// Whether the build runs its targets: what it starts from now on is a target's.
static TARGETS_RUN: AtomicBool = AtomicBool::new(false);

/// spec 044 FR47: from now on the commands the process itself starts are those of the build's targets.
pub fn targets_run() {
    TARGETS_RUN.store(true, Ordering::Release);
}

/// How many changes outside the process itself made for a target that isn't done: by the code of a
/// `lakefile.lean`, or of Lake's for it. A target is done once its trace is written.
static TARGETS_EFFECTS: AtomicU64 = AtomicU64::new(0);

thread_local! {
    /// What this thread does for the build: how many of [`TARGETS_EFFECTS`] are of the target it works
    /// on, or `None` for what counts as none ([`repeatable`]).
    static EFFECTS_HERE: core::cell::Cell<Option<u64>> = const { core::cell::Cell::new(Some(0)) };
}

fn effect_of_a_target() {
    if let Some(n) = EFFECTS_HERE.with(core::cell::Cell::get) {
        TARGETS_EFFECTS.fetch_add(1, Ordering::SeqCst);
        EFFECTS_HERE.with(|h| h.set(Some(n + 1)));
    }
}

/// The calling thread does what counts as no effect of a target, until this is dropped.
pub struct Repeatable(Option<u64>);

/// spec 044 FR47: until the result is dropped, the calling thread does work of Lake's own that may be done
/// again whatever it did: it builds a module, whose own run is noted for itself, or saves in a
/// cache what is done.
pub fn repeatable() -> Repeatable {
    Repeatable(EFFECTS_HERE.with(|h| h.replace(None)))
}

impl Drop for Repeatable {
    fn drop(&mut self) {
        EFFECTS_HERE.with(|h| h.set(self.0));
    }
}

/// spec 044 FR47: runs `f`, which builds a target and then writes its trace: once it did, another build
/// finds the target done, and nothing it changed is changed again.
pub fn until_traced<R, E>(f: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
    let before = EFFECTS_HERE.with(core::cell::Cell::get);
    let Some(before) = before else { return f() };
    EFFECTS_HERE.with(|h| h.set(Some(0)));
    let r = f();
    let here = EFFECTS_HERE.with(core::cell::Cell::get).unwrap_or(0);
    let left = if r.is_ok() { 0 } else { here };
    TARGETS_EFFECTS.fetch_sub(here - left, Ordering::SeqCst);
    EFFECTS_HERE.with(|h| h.set(Some(before + left)));
    r
}

/// The commands the targets started in the process this one replaces.
static STARTED_BEFORE: OnceLock<std::collections::HashSet<u64>> = OnceLock::new();

/// One of the build's commands that runs now.
struct Running {
    /// Its process, 0 for a free place.
    process: AtomicI32,
    /// The pipes the build reads its output and its error from, or -1.
    pipes: [AtomicI32; 2],
}

/// How many commands may run at once and be waited for by [`wait_for_commands`].
const AT_ONCE: usize = 4096;

static RUNNING: [Running; AT_ONCE] = [const {
    Running {
        process: AtomicI32::new(0),
        pipes: [const { AtomicI32::new(-1) }; 2],
    }
}; AT_ONCE];
/// How many places of [`RUNNING`] are taken.
static RUNNING_NOW: AtomicU32 = AtomicU32::new(0);
/// How many commands are being started.
static STARTING: AtomicU32 = AtomicU32::new(0);

/// A command of the build's own that is being started.
pub(crate) struct Starting(());

impl Drop for Starting {
    fn drop(&mut self) {
        STARTING.fetch_sub(1, Ordering::AcqRel);
    }
}

/// spec 044 FR41, FR47: the calling thread is about to start the program `what` says (its command line,
/// directory and environment). When a module's run is, that is an [`effect`] of it. When one of
/// the build's targets is, it is noted as that; `Err` when a target started the same command in
/// the process this one replaces: it isn't started again.
pub(crate) fn command(
    what: impl std::hash::Hash,
    environment: &[(Vec<u8>, Option<Vec<u8>>)],
) -> Result<Option<Starting>, &'static str> {
    use std::hash::{Hash as _, Hasher as _};
    let of_a_module = crate::stop::session_here().is_some_and(|s| s.stop().ends_alone());
    if of_a_module || !TARGETS_RUN.load(Ordering::Acquire) {
        effect();
        return Ok(None);
    }
    // (a module's own process is a run, noted as one)
    if environment.iter().any(|(name, _)| name == RUNS.as_bytes()) {
        return Ok(None);
    }
    let Some(table) = *TABLE.get_or_init(new_table) else {
        return Ok(None);
    };
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (what, environment).hash(&mut h);
    let key = h.finish();
    if STARTED_BEFORE.get().is_some_and(|b| b.contains(&key)) {
        return Err(
            "another module's run ended the process this build ran in, after a target had started this command: it is not started again in this build",
        );
    }
    STARTING.fetch_add(1, Ordering::SeqCst);
    let starting = Starting(());
    if ENDING.load(Ordering::SeqCst) {
        drop(starting);
        crate::stop::stay()
    }
    let at = table.shared.started.fetch_add(1, Ordering::AcqRel) as usize;
    if let Some(c) = table.shared.commands.get(at) {
        c.store(key, Ordering::Release);
    }
    Ok(Some(starting))
}

impl Starting {
    /// The command runs as `process`; the build reads what it prints from `pipes`.
    pub(crate) fn runs(self, process: c_int, pipes: [c_int; 2]) {
        for r in &RUNNING {
            let taken = r
                .process
                .compare_exchange(0, process, Ordering::AcqRel, Ordering::Relaxed);
            if taken.is_ok() {
                RUNNING_NOW.fetch_add(1, Ordering::AcqRel);
                for (to, fd) in r.pipes.iter().zip(pipes) {
                    to.store(fd, Ordering::Release);
                }
                return;
            }
        }
    }
}

/// The process `process` ended and was waited for: nobody uses its number any more. In a build that is
/// being replaced, the target that started it goes no further.
pub(crate) fn command_ended(process: c_int) {
    if RUNNING_NOW.load(Ordering::Acquire) == 0 {
        return;
    }
    let its = |r: &&Running| r.process.load(Ordering::Acquire) == process;
    if let Some(r) = RUNNING.iter().find(its) {
        r.pipes.iter().for_each(|p| p.store(-1, Ordering::Release));
        r.process.store(0, Ordering::Release);
        RUNNING_NOW.fetch_sub(1, Ordering::AcqRel);
        stay_if_ending();
    }
}

/// spec 044 FR47: waits for the commands the build's targets started: the process that replaces this
/// one couldn't, and what they do goes on until then. What they print is read, lest one waits for
/// a reader that this process's broken memory stopped. Allocates nothing, takes no lock.
fn wait_for_commands() {
    let pause = || std::thread::sleep(std::time::Duration::from_millis(10));
    // (one that a thread is starting: not for ever, that thread may wait for one that stopped)
    for _ in 0..200 {
        if STARTING.load(Ordering::SeqCst) == 0 {
            break;
        }
        pause();
    }
    let mut readers = [[-1; 2]; AT_ONCE];
    let mut waited = 0;
    loop {
        let mut left = false;
        for (r, readers) in RUNNING.iter().zip(&mut readers) {
            let process = r.process.load(Ordering::Acquire);
            if process <= 0 {
                continue;
            }
            // SAFETY: asks whether a child of this process ended, which stays for whoever waits for
            // it; writes a local.
            let ended = unsafe {
                let mut info: libc::siginfo_t = core::mem::zeroed();
                let how = libc::WEXITED | libc::WNOHANG | libc::WNOWAIT;
                let r = libc::waitid(libc::P_PID, process as libc::id_t, &mut info, how);
                r != 0 || info.si_pid() != 0
            };
            if !ended {
                left = true;
                for (reader, pipe) in readers.iter_mut().zip(&r.pipes) {
                    read_away(reader, pipe.load(Ordering::Acquire));
                }
            }
        }
        if !left {
            return;
        }
        if waited == 100 {
            let why = b"slean: a module's run ended this build's process: waiting for the commands its targets started\n";
            // SAFETY: writes the bytes of a constant.
            unsafe { libc::write(2, why.as_ptr().cast(), why.len()) };
        }
        waited += 1;
        pause();
    }
}

/// Reads what the pipe `pipe` has now, through the descriptor `reader` of its own, opened on first use:
/// one that never waits, whatever the pipe's other reader does.
fn read_away(reader: &mut c_int, pipe: c_int) {
    if *reader == -1 && pipe >= 0 {
        let mut path = [0u8; 32];
        let mut at = 0;
        let mut put = |b: u8| {
            path[at] = b;
            at += 1;
        };
        b"/proc/self/fd/".iter().for_each(|&b| put(b));
        put_number(&mut put, pipe);
        // SAFETY: a NUL-terminated path (the buffer's rest is zero).
        *reader = unsafe {
            let how = libc::O_RDONLY | libc::O_NONBLOCK | libc::O_CLOEXEC;
            libc::open(path.as_ptr().cast(), how)
        };
        if *reader == -1 {
            *reader = -2;
        }
    }
    let mut buf = [0u8; 4096];
    // SAFETY: reads into the local buffer, within its length.
    while *reader >= 0 && unsafe { libc::read(*reader, buf.as_mut_ptr().cast(), buf.len()) } > 0 {}
}

// ---------------------------------------------------------------------------------------------
// The replacement

/// What the process that replaces this one needs, made while nothing is wrong: a signal handler may
/// have to use it.
struct Command {
    program: CString,
    /// The addresses of its arguments, C strings kept for the process's life, and 0.
    args: Vec<usize>,
    /// As [`Command::args`], its environment's entries, [`VARIABLE`] the last.
    variables: Vec<usize>,
    /// The descriptors the process was started with, besides the standard three.
    inherited: Vec<c_int>,
    /// The signals blocked when it was set up.
    mask: libc::sigset_t,
    /// Has the build start nothing more, and ends the processes of its runs.
    before: fn(),
}

static COMMAND: OnceLock<Command> = OnceLock::new();

/// [`set_up`] is done.
static READY: AtomicBool = AtomicBool::new(false);
/// The build is being replaced.
static ENDING: AtomicBool = AtomicBool::new(false);
/// The signal it ends by.
static SIGNAL: AtomicI32 = AtomicI32::new(0);
/// Room for the next process's variable [`REPLACED`], whose signal is known only then.
static mut VARIABLE: [u8; 64] = [0; 64];

/// The entry of the run that broke the process, 0 for none in particular.
static CRASHED: AtomicUsize = AtomicUsize::new(0);
/// The name of the run each entry is of, a C string kept for the process's life.
static NAMES: [AtomicPtr<c_char>; ENTRIES] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];

/// spec 044 FR47: a target's own code had changed something, and isn't done: started over, the build would
/// run it again. It ends here instead, as one of whose modules one fails.
fn end_the_build(signal: c_int) -> ! {
    let write = |b: &[u8]| {
        // SAFETY: writes the bytes of a slice.
        unsafe { libc::write(2, b.as_ptr().cast(), b.len()) };
    };
    let first = TABLE.get().copied().flatten();
    let at = CRASHED.load(Ordering::Acquire);
    let entry = first.and_then(|t| {
        t.entries
            .iter()
            .position(|e| core::ptr::from_ref(e) as usize == at)
    });
    let name = entry.map(|i| NAMES[i].load(Ordering::Acquire));
    write(b"error: ");
    if let Some(name) = name.filter(|n| !n.is_null()) {
        // SAFETY: a C string kept for the process's life.
        write(unsafe { core::ffi::CStr::from_ptr(name) }.to_bytes());
        write(b": ");
    }
    write(b"a module's run ended this build's process (signal ");
    let mut digits = [0u8; 10];
    let mut n = 0;
    put_number(
        &mut |b| {
            digits[n] = b;
            n += 1;
        },
        signal,
    );
    write(&digits[..n]);
    write(b") after the code of a target that isn't done had changed files. The rest isn't built: the next `lake build` goes on from here.\n");
    // SAFETY: ends the process at once.
    unsafe { libc::_exit(1) }
}

/// Wakes [`replace`]'s thread; a semaphore, which a signal handler may post.
static mut WAKE: core::mem::MaybeUninit<libc::sem_t> = core::mem::MaybeUninit::uninit();

/// How long [`Command::before`] may take, in seconds: the process is replaced then all the same.
const BEFORE_LIMIT: u32 = 60;

/// spec 044 FR40: from now on, when a module's run breaks the process, `before` runs (the build starts
/// nothing more, the processes of its modules end), the commands of its targets are waited for,
/// `before` runs again, and the process's own command starts over in its place. Once: a process
/// that replaces another ends as any does.
pub fn set_up(before: fn()) {
    if replaced().is_some() || TABLE.get_or_init(new_table).is_none() {
        return;
    }
    let c_string = |s: OsString| {
        use std::os::unix::ffi::OsStringExt as _;
        CString::new(s.into_vec()).ok()
    };
    let program = std::env::current_exe().ok();
    let Some(program) = program.and_then(|p| c_string(p.into_os_string())) else {
        return;
    };
    let leak = |s: CString| s.into_raw().expose_provenance();
    let mut args: Vec<usize> = std::env::args_os().filter_map(c_string).map(leak).collect();
    args.push(0);
    let mut variables: Vec<usize> = std::env::vars_os()
        .filter_map(|(k, v)| {
            let mut entry = k;
            entry.push("=");
            entry.push(v);
            c_string(entry)
        })
        .map(leak)
        .collect();
    variables.push((&raw const VARIABLE).expose_provenance());
    variables.push(0);
    // (what the process opened itself is closed when a program starts)
    // SAFETY: reads a descriptor's flags.
    let kept = |fd: &c_int| *fd > 2 && unsafe { libc::fcntl(*fd, libc::F_GETFD) } == 0;
    let inherited = std::fs::read_dir("/proc/self/fd")
        .into_iter()
        .flatten()
        .filter_map(|e| e.ok()?.file_name().to_str()?.parse().ok())
        .filter(kept)
        .collect();
    // SAFETY: an all-zero signal set is valid; reads this thread's mask into it.
    let mask = unsafe {
        let mut mask: libc::sigset_t = core::mem::zeroed();
        libc::pthread_sigmask(libc::SIG_SETMASK, core::ptr::null(), &mut mask);
        mask
    };
    let command = Command {
        program,
        args,
        variables,
        inherited,
        mask,
        before,
    };
    // SAFETY: once ([`COMMAND`] is set once), before the thread and the handlers that use it.
    unsafe {
        if COMMAND.set(command).is_err()
            || libc::sem_init((&raw mut WAKE).cast(), 0, 0) != 0
            || std::thread::Builder::new()
                .name("restart".into())
                .spawn(replace)
                .is_err()
        {
            return;
        }
        // (`SIGSEGV` and `SIGBUS` have the stack overflow's handler, which calls [`fatal`])
        for signal in [libc::SIGABRT, libc::SIGILL, libc::SIGFPE] {
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_flags = libc::SA_ONSTACK;
            action.sa_sigaction = on_signal as *const () as usize;
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
    READY.store(true, Ordering::Release);
}

extern "C" fn on_signal(signal: c_int) {
    fatal(signal, true);
    // The process is not replaced: the signal comes again, and ends it.
    // SAFETY: async-signal-safe.
    unsafe { libc::signal(signal, libc::SIG_DFL) };
}

/// spec 044 FR40: the process cannot go on, because of `signal`, raised by the run this thread works
/// for (`own`) or by none in particular: it is replaced, and this never returns; or it returns, and
/// the process ends as it would: it is not set up for that, no run is going on, or it replaces
/// another already. May run in a signal handler, on a thread stopped anywhere: allocates nothing,
/// takes no lock.
pub(crate) fn fatal(signal: c_int, own: bool) {
    if !READY.load(Ordering::Acquire) || GOING_ON.load(Ordering::Acquire) == 0 {
        return;
    }
    if own
        && let Some(at) = crate::stop::session_here().map(|s| s.effects_at())
        && at != 0
    {
        CRASHED.store(at, Ordering::Release);
        // SAFETY: an entry of a table, which stays mapped.
        unsafe { &*(at as *const Entry) }
            .signal
            .store(signal as u32, Ordering::Release);
    }
    if ENDING.swap(true, Ordering::AcqRel) {
        if REPLACER.with(|r| r.get()) {
            // what comes before it can't be done
            replace_now()
        }
        crate::stop::stay()
    }
    SIGNAL.store(signal, Ordering::Release);
    // SAFETY: the semaphore `set_up` made.
    unsafe { libc::sem_post((&raw mut WAKE).cast()) };
    crate::stop::stay()
}

/// In a build that is being replaced, the calling thread stays where it is.
fn stay_if_ending() {
    if ENDING.load(Ordering::Acquire) {
        crate::stop::stay()
    }
}

thread_local! {
    /// Whether this is [`replace`]'s thread.
    static REPLACER: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// The thread that replaces the process, once [`fatal`] wakes it.
fn replace() {
    REPLACER.with(|r| r.set(true));
    extern "C" fn on_alarm(_: c_int) {
        replace_now()
    }
    // SAFETY: waits for the semaphore `set_up` made; then installs a handler that only uses what
    // was made before, and asks for its signal.
    unsafe {
        while libc::sem_wait((&raw mut WAKE).cast()) != 0 {}
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = on_alarm as *const () as usize;
        libc::sigaction(libc::SIGALRM, &action, core::ptr::null_mut());
    }
    // from here on no failure ends only its session
    crate::stop::fatal();
    let before = || {
        // SAFETY: asks for the signal handled above, and takes that back.
        unsafe { libc::alarm(BEFORE_LIMIT) };
        if let Some(c) = COMMAND.get() {
            (c.before)();
        }
        // SAFETY: as above.
        unsafe { libc::alarm(0) };
    };
    before();
    wait_for_commands();
    // (for a process of a module's that was starting)
    before();
    crate::io::flush_stdout_without_waiting();
    if TARGETS_EFFECTS.load(Ordering::SeqCst) != 0 {
        end_the_build(SIGNAL.load(Ordering::Acquire))
    }
    replace_now()
}

/// `execve`s the process's command in its place. Uses only what [`set_up`] made: a signal handler may
/// call it.
fn replace_now() -> ! {
    let signal = SIGNAL.load(Ordering::Acquire);
    // SAFETY: async-signal-safe calls, on data made for the process's life; `VARIABLE` is written
    // here only, with the same bytes whichever thread is here.
    unsafe {
        if let (Some(c), Some(Some(table))) = (COMMAND.get(), TABLE.get()) {
            write_variable(table.fd, signal);
            libc::alarm(0);
            // only what the process was started with, and the table, outlive it
            const CLOEXEC: u32 = 4;
            if libc::syscall(libc::SYS_close_range, 3u32, u32::MAX, CLOEXEC) != 0 {
                for fd in 3..65536 {
                    libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
                }
            }
            for &fd in c.inherited.iter().chain([&table.fd]) {
                libc::fcntl(fd, libc::F_SETFD, 0);
            }
            libc::pthread_sigmask(libc::SIG_SETMASK, &c.mask, core::ptr::null_mut());
            let list = |v: &Vec<usize>| v.as_ptr().cast::<*const c_char>();
            libc::execve(c.program.as_ptr(), list(&c.args), list(&c.variables));
        }
        // it can't be replaced: it ends of the signal
        libc::signal(signal, libc::SIG_DFL);
        libc::raise(signal);
        libc::_exit(128 + signal)
    }
}

/// Writes `<REPLACED>=<fd>:<signal>` to [`VARIABLE`].
///
/// # Safety
/// No other thread uses `VARIABLE`, but to write the same.
unsafe fn write_variable(fd: c_int, signal: c_int) {
    let mut n = 0;
    let mut put = |b: u8| {
        // SAFETY: the caller's contract; within the 64 bytes (a name of 23, two numbers of at most
        // 10 digits, three signs).
        unsafe { (&raw mut VARIABLE).cast::<u8>().add(n).write(b) };
        n += 1;
    };
    REPLACED.bytes().chain([b'=']).for_each(&mut put);
    put_number(&mut put, fd);
    put(b':');
    put_number(&mut put, signal);
    put(0);
}

/// The digits of `k`, which is not negative.
fn put_number(put: &mut dyn FnMut(u8), k: c_int) {
    let mut unit = 1_000_000_000;
    while unit > 1 && k / unit == 0 {
        unit /= 10;
    }
    while unit > 0 {
        // fits: a digit
        put(b'0' + (k / unit % 10) as u8);
        unit /= 10;
    }
}

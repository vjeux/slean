//! [`crate::runs`] on Linux, the one system whose slean runs modules as sessions.

use core::ffi::{c_char, c_int};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};
use slean_base::sync::OnceLock;
use std::ffi::CString;

/// One run of [`Table`].
#[repr(C)]
struct Entry {
    /// What the run is of ([`key`]), 0 for a free entry.
    key: AtomicU64,
    effects: AtomicU32,
}

/// How many runs the table holds: those going on, and those that ended after an effect.
const ENTRIES: usize = 1 << 16;

/// The build's runs, in shared memory (a memory file, whose untouched pages cost nothing).
#[derive(Clone, Copy)]
struct Table {
    entries: &'static [Entry; ENTRIES],
    /// Its memory file in the process that made it: `<process>:<descriptor>`.
    process: u32,
    fd: c_int,
}

/// The variable that names the table to a process the build starts: `<process>:<descriptor>`, and
/// `:<entry>` when the process is one run.
const RUNS: &str = "SLEAN_INTERNAL_RUNS";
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
fn map(fd: c_int) -> Option<&'static [Entry; ENTRIES]> {
    // SAFETY: a mapping of the file's own pages, shared and never unmapped, of the size the file
    // was given; every bit pattern is a valid `Entry`, whose fields are atomics.
    unsafe {
        let p = libc::mmap(
            core::ptr::null_mut(),
            size_of::<[Entry; ENTRIES]>(),
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_SHARED,
            fd,
            0,
        );
        (p != libc::MAP_FAILED).then(|| &*(p as *const [Entry; ENTRIES]))
    }
}

/// A new table of this process.
fn new_table() -> Option<Table> {
    // SAFETY: a new memory file, closed when a program starts, given its size and mapped.
    unsafe {
        let fd = libc::memfd_create(c"slean-runs".as_ptr(), libc::MFD_CLOEXEC);
        if fd < 0 || libc::ftruncate(fd, size_of::<[Entry; ENTRIES]>() as libc::off_t) != 0 {
            return None;
        }
        Some(Table {
            entries: map(fd)?,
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
    let table = Table {
        entries: map(file.into_raw_fd())?,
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

/// Reads what the build that started this process says about its runs: first thing in `main`, before another thread starts (the variables that say so are taken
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
/// build that ends it never returns.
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
/// A thread of a session that was stopped, or of a build that ends, stays here: its process
/// would be gone. `false` when the run left ([`crate::session::leave`]): it changes nothing, the run that
/// takes its place will.
#[must_use]
pub fn effect() -> bool {
    let at = match crate::stop::session_here() {
        Some(s) => {
            if s.stop().how().is_some() {
                crate::stop::stay()
            }
            // (`stays`: from now on its run can't start over, FR48)
            if !s.stays() {
                return false;
            }
            if s.stop().gone() {
                // its run was over, and has no place in the table any more
                return true;
            }
            s.effects_at()
        }
        None => OWN_RUN.load(Ordering::Acquire) as usize,
    };
    if at != 0 {
        stay_if_ending();
        // SAFETY: an entry of a table, which stays mapped.
        unsafe { &*(at as *const Entry) }
            .effects
            .store(1, Ordering::SeqCst);
    }
    true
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
/// The name of the run each entry is of, a C string kept for the process's life.
static NAMES: [AtomicPtr<c_char>; ENTRIES] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; ENTRIES];

/// Wakes [`end`]'s thread; a semaphore, which a signal handler may post.
static mut WAKE: core::mem::MaybeUninit<libc::sem_t> = core::mem::MaybeUninit::uninit();

/// How long [`BEFORE`] may take, in seconds: the build ends then all the same.
const BEFORE_LIMIT: u32 = 60;

/// spec 044 FR40: from now on, when a module's run breaks the process, `before` runs (the build starts
/// nothing more, the processes of its modules end), and the build ends, saying whose run it was.
pub fn set_up(before: fn()) {
    if TABLE.get_or_init(new_table).is_none() || BEFORE.set(before).is_err() {
        return;
    }
    // SAFETY: once ([`BEFORE`] is set once), before the thread and the handlers that use it.
    unsafe {
        if libc::sem_init((&raw mut WAKE).cast(), 0, 0) != 0
            || std::thread::Builder::new()
                .name("crashed".into())
                .spawn(end)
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
    // No run is going on: the signal comes again, and ends the process.
    // SAFETY: async-signal-safe.
    unsafe { libc::signal(signal, libc::SIG_DFL) };
}

/// spec 044 FR40: the process cannot go on, because of `signal`, raised by the run this thread works
/// for (`own`) or by none in particular: the build ends ([`end`]), and this never returns; or it
/// returns, and the process ends as it would: it is not set up for that, or no run is going on. May
/// run in a signal handler, on a thread stopped anywhere: allocates nothing, takes no lock.
pub(crate) fn fatal(signal: c_int, own: bool) {
    let here = || crate::stop::session_here().map(|s| s.effects_at());
    end_by(signal, if own { here() } else { None })
}

/// spec 044 FR52: the session `s` needs more memory than there is: the build ends by the name of its run, as by
/// [`fatal`].
pub fn out_of_memory(s: &crate::session::Session) {
    end_by(libc::SIGKILL, Some(s.effects_at()))
}

/// [`fatal`], because of the run whose effects are noted `at`.
fn end_by(signal: c_int, at: Option<usize>) {
    if !READY.load(Ordering::Acquire) || GOING_ON.load(Ordering::Acquire) == 0 {
        return;
    }
    if ENDING.swap(true, Ordering::AcqRel) {
        if ENDER.with(|e| e.get()) {
            // what comes before the end can't be done
            say_and_exit()
        }
        crate::stop::stay()
    }
    if let Some(at) = at {
        CRASHED.store(at, Ordering::Release);
    }
    SIGNAL.store(signal, Ordering::Release);
    // SAFETY: the semaphore `set_up` made.
    unsafe { libc::sem_post((&raw mut WAKE).cast()) };
    crate::stop::stay()
}

/// In a build that ends, the calling thread stays where it is.
fn stay_if_ending() {
    if ENDING.load(Ordering::Acquire) {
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
    // SAFETY: waits for the semaphore `set_up` made; then installs a handler that only uses what
    // was made before, and asks for its signal.
    unsafe {
        while libc::sem_wait((&raw mut WAKE).cast()) != 0 {}
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = on_alarm as *const () as usize;
        libc::sigaction(libc::SIGALRM, &action, core::ptr::null_mut());
        libc::alarm(BEFORE_LIMIT);
    }
    // from here on no failure ends only its session
    crate::stop::fatal();
    if let Some(before) = BEFORE.get() {
        before();
        crate::io::flush_stdout_without_waiting();
        // (for a process of a module's that was starting)
        before();
    }
    say_and_exit()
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

/// What learns that a program ended, before its number can be another's ([`on_end_of_program`]).
static ON_END: slean_base::sync::OnceLock<fn(libc::pid_t)> = slean_base::sync::OnceLock::new();

/// spec 044 FR52: `f` is called with the number of each program this process waits for, once it ended and
/// before it is reaped: whoever sends one signals does so no more when `f` returned. Set once.
pub fn on_end_of_program(f: fn(libc::pid_t)) {
    let _ = ON_END.set(f);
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
        if let Some(f) = ON_END.get() {
            f(pid);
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

/// Has the programs this process needs end, and gives them a second: the next build starts them again,
/// beside them if they went on.
fn end_programs() {
    let going_on = || {
        let all = NEEDED.iter().map(|p| p.load(Ordering::Acquire));
        all.filter(|&pid| pid != 0 && !ended(pid, false))
    };
    for pid in going_on() {
        // SAFETY: a signal sent to a child of this process that wasn't reaped.
        unsafe { libc::kill(pid, libc::SIGTERM) };
    }
    let moment = libc::timespec {
        tv_sec: 0,
        tv_nsec: 10_000_000,
    };
    for _ in 0..100 {
        if going_on().next().is_none() {
            break;
        }
        // SAFETY: a local; what is left of an interrupted sleep isn't asked for.
        unsafe { libc::nanosleep(&moment, core::ptr::null_mut()) };
    }
}

/// Says which module's run ended the build, ends the programs it needs, and the process with status 1, as a
/// build one of whose modules failed. A signal handler may call it.
fn say_and_exit() -> ! {
    let write = |b: &[u8]| {
        // SAFETY: writes the bytes of a slice.
        unsafe { libc::write(2, b.as_ptr().cast(), b.len()) };
    };
    let at = CRASHED.load(Ordering::Acquire);
    let of = |e: &Entry| core::ptr::from_ref(e) as usize == at;
    let entry = TABLE.get().copied().flatten().map(|t| t.entries);
    let entry = entry.and_then(|entries| entries.iter().position(of));
    let name = entry.map(|i| NAMES[i].load(Ordering::Acquire));
    write(b"error: ");
    if let Some(name) = name.filter(|n| !n.is_null()) {
        // SAFETY: a C string kept for the process's life.
        write(unsafe { core::ffi::CStr::from_ptr(name) }.to_bytes());
        write(b": ");
    }
    let signal = SIGNAL.load(Ordering::Acquire);
    if signal == libc::SIGKILL {
        write(b"this module needs more memory than there is, which ended this build");
    } else {
        write(b"a module's run ended this build (signal ");
        // fits: digits
        let digits = [b'0' + (signal / 10 % 10) as u8, b'0' + (signal % 10) as u8];
        write(&digits[usize::from(signal < 10)..]);
        write(b")");
    }
    write(b". What was left isn't built: the next `lake build` goes on from here.\n");
    end_programs();
    // SAFETY: ends the process at once.
    unsafe { libc::_exit(1) }
}

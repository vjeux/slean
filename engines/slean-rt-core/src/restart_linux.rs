//! [`crate::restart`] on Linux, the one system whose slean runs modules as sessions.

use super::Left;
use core::ffi::{c_char, c_int};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, Ordering};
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
    let entries = map(file.into_raw_fd())?;
    let table = Table {
        entries,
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
            && let Some(entries) = map(fd)
        {
            // SAFETY: the descriptor this process was given, closed when a program starts.
            unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) };
            let process = std::process::id();
            let table = Table {
                entries,
                process,
                fd,
            };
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
    if at != 0 {
        stay_if_ending();
        // SAFETY: an entry of a table, which stays mapped.
        unsafe { &*(at as *const Entry) }
            .effects
            .store(1, Ordering::SeqCst);
    }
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
    /// Has what is finished written, and the processes of the build's runs ended.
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

/// Wakes [`replace`]'s thread; a semaphore, which a signal handler may post.
static mut WAKE: core::mem::MaybeUninit<libc::sem_t> = core::mem::MaybeUninit::uninit();

/// How long what is finished may take to be written, in seconds: the process that replaces this one
/// starts then without the rest, which it builds again.
const WRITE_LIMIT: u32 = 60;

/// spec 044 FR40: from now on, when a module's run breaks the process, `before` runs (it has what is
/// finished written) and the process's own command starts over in its place. Once: a process that
/// replaces another ends as any does.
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
        // SAFETY: an entry of a table, which stays mapped.
        unsafe { &*(at as *const Entry) }
            .signal
            .store(signal as u32, Ordering::Release);
    }
    if ENDING.swap(true, Ordering::AcqRel) {
        if REPLACER.with(|r| r.get()) {
            // what is finished can't be written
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
        libc::alarm(WRITE_LIMIT);
    }
    // from here on no failure ends only its session
    crate::stop::fatal();
    if let Some(c) = COMMAND.get() {
        (c.before)();
    }
    crate::io::flush_stdout_without_waiting();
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
    let number = |put: &mut dyn FnMut(u8), k: c_int| {
        let mut unit = 1_000_000_000;
        while unit > 1 && k / unit == 0 {
            unit /= 10;
        }
        while unit > 0 {
            // fits: a digit
            put(b'0' + (k / unit % 10) as u8);
            unit /= 10;
        }
    };
    REPLACED.bytes().chain([b'=']).for_each(&mut put);
    number(&mut put, fd);
    put(b':');
    number(&mut put, signal);
    put(0);
}

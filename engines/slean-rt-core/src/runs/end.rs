//! The end of a build whose process a module's run has broken, and how it goes on in a new one ([`crate::runs`]), on Linux and macOS.

use super::noted::{
    Entry, GOES_ON, GOING_ON, INPUT_READ, NAMES, NOTES, STARTED_OVER, SUSPECT, TARGETS_EFFECTS,
    TIMES, TO_THEIR_END, entry_at, goes_to_its_end, table, table_there,
};
use core::ffi::{c_char, c_int};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, AtomicUsize, Ordering};
use slean_base::sync::OnceLock;
use std::ffi::{CString, OsString};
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

/// This process goes on with a build that another one, whose place it took, began. The programs that ended with that one ([`end_programs`]) are this one's children,
/// whom nobody else waits for: it has started none yet.
pub(super) fn begins_anew() {
    // SAFETY: a status that nobody reads.
    while unsafe { libc::waitpid(-1, core::ptr::null_mut(), libc::WNOHANG) } > 0 {}
}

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
    if table().is_none() || BEFORE.set(before).is_err() {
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
        // SAFETY: an entry of a table. (It fits: a signal.)
        unsafe { entry_at(at) }
            .signal
            .store(signal as u32, Ordering::Release);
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
        let table = table_there()?;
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
    let (Some(c), Some(table)) = (COMMAND.get(), table_there()) else {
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
        for file in c.inherited.iter().copied().chain(table.shared.file()) {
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
    let entry = table_there().and_then(|t| t.entries.iter().position(of));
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

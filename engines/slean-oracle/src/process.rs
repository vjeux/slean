//! Running one process: a timeout that kills its whole process group, its output captured to
//! a file, and its resource usage (wall time, CPU time and peak RSS from `wait4`, major faults
//! from `/proc/<pid>/stat` just before the child is reaped, and optionally retired
//! instructions from `perf stat`). The crate has no `unsafe` (SAFETY.md tier 3): limits and
//! namespaces a child needs are applied by a helper (`exec_helper_if_requested`) that the
//! child runs before `exec`ing the program, instead of a `pre_exec` hook.
//!
//! Adapted from lean-bench's `runner/src/measure.rs` (https://github.com/vjeux/lean-bench,
//! Apache-2.0, Copyright 2026 Christopher Chedeau).

use crate::toolchain::CRASHES;
#[cfg(unix)]
use nix::sys::signal::{Signal, killpg};
#[cfg(unix)]
use nix::unistd::Pid;
use serde::{Deserialize, Serialize};
use std::ffi::{OsStr, OsString};
use std::fs::File;
#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};
#[cfg(windows)]
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Process groups of the programs running now, so that a signal to the oracle stops them.
static RUNNING: Mutex<Vec<i32>> = Mutex::new(Vec::new());

/// Tracks a child that leads its own process group (`process_group(0)`), so a signal that stops
/// the oracle stops it too.
pub fn track_group(pgid: i32) {
    RUNNING.lock().unwrap().push(pgid);
}

/// Stops tracking a process group (its leader exited).
pub fn untrack_group(pgid: i32) {
    RUNNING.lock().unwrap().retain(|&p| p != pgid);
}

/// Kills a process group (the group a child leads: `process_group(0)` on Unix, `taskkill /T /F`
/// on Windows).
pub fn kill_group(pgid: i32) {
    #[cfg(unix)]
    {
        let _ = killpg(Pid::from_raw(pgid), Signal::SIGKILL);
    }
    #[cfg(windows)]
    {
        let _ = Command::new("taskkill")
            .args(["/PID", &pgid.to_string(), "/T", "/F"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

/// Ends this process with `code`, and with it all that it has started and what these have, whether or not in a group of their own.
pub fn end_all_and_exit(code: i32) -> ! {
    if let Ok(groups) = RUNNING.lock() {
        for &pgid in groups.iter() {
            kill_group(pgid);
        }
    }
    // (cargo's own, too, which has no group: it and its compilers would go on for minutes)
    let children = crate::tree::children_by_parent();
    let mut all = Vec::from_iter(i32::try_from(std::process::id()));
    while let Some(pid) = all.pop() {
        for &child in children.get(&pid).into_iter().flatten() {
            #[cfg(unix)]
            let _ = nix::sys::signal::kill(Pid::from_raw(child), Signal::SIGKILL);
            all.push(child);
        }
    }
    std::process::exit(code);
}

/// Makes SIGINT, SIGTERM and SIGHUP stop the running programs along with the oracle: a thread
/// waits for them, kills every running group and exits with 128 + the signal.
pub fn install_signal_handlers() {
    #[cfg(unix)]
    {
        use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
        let Ok(mut signals) = signal_hook::iterator::Signals::new([SIGINT, SIGTERM, SIGHUP]) else {
            return;
        };
        slean_base::thread::spawn(move || {
            if let Some(sig) = signals.forever().next() {
                if let Ok(groups) = RUNNING.lock() {
                    for &pgid in groups.iter() {
                        kill_group(pgid);
                    }
                }
                std::process::exit(128 + sig);
            }
        });
    }
}

/// The first argument that makes a binary act as the exec helper.
pub const EXEC_HELPER: &str = "__slean-oracle-exec";

/// spec 040 FR57: set when this binary can act as the exec helper (its `main` called
/// [`exec_helper_if_requested`]): on Linux every program then starts through the helper, which
/// has the kernel kill it when the oracle dies.
static HELPER_READY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 040 FR57: the resident memory a program the oracle runs may reach before its process
/// group is killed (`SLEAN_ORACLE_MAX_RSS_GB`, a decimal number of GiB; 16 by default: the
/// largest of Lean's tests peaks under 4 GiB on either side, and one runaway test reached
/// 37.8 GB on a shared box on Dec 14).
pub fn max_rss_kb() -> u64 {
    max_rss_kb_of(std::env::var("SLEAN_ORACLE_MAX_RSS_GB").ok().as_deref())
}

/// [`max_rss_kb`] from the variable's value.
pub fn max_rss_kb_of(value: Option<&str>) -> u64 {
    let gb = value
        .and_then(|v| v.trim().parse::<f64>().ok())
        .filter(|g| *g > 0.0)
        .unwrap_or(16.0);
    (gb * 1024.0 * 1024.0) as u64
}

/// The resident set (`VmRSS`, in KiB) a `/proc/<pid>/status` text gives.
pub fn rss_kb_of(status: &str) -> Option<u64> {
    status
        .lines()
        .find_map(|l| l.strip_prefix("VmRSS:"))
        .and_then(|v| v.split_whitespace().next())
        .and_then(|n| n.parse().ok())
}

/// Whether programs start through the exec helper (spec 040 FR57: they die with the oracle).
pub(crate) fn helper_ready() -> bool {
    cfg!(target_os = "linux") && HELPER_READY.load(std::sync::atomic::Ordering::Relaxed)
}

/// A process group the oracle started outside [`run`] (spec 040 FR86's workers), to be stopped
/// with the others on a signal.
pub(crate) fn note_running(pgid: i32) {
    RUNNING.lock().unwrap().push(pgid);
}

/// A process group of [`note_running`] that ended.
pub(crate) fn forget_running(pgid: i32) {
    RUNNING.lock().unwrap().retain(|&p| p != pgid);
}

/// This process's executable, to start again as a helper or subcommand. When the file was
/// replaced while running (a rebuild during a long run), Linux names it `<path> (deleted)`:
/// the new file at `<path>` is used then.
pub fn self_exe() -> std::io::Result<PathBuf> {
    let exe = std::env::current_exe()?;
    let s = exe.to_string_lossy();
    if let Some(original) = s.strip_suffix(" (deleted)") {
        let p = PathBuf::from(original);
        if p.is_file() {
            return Ok(p);
        }
    }
    Ok(exe)
}

/// Acts as the exec helper when the process was started as one (call it first in `main`, while
/// the process has a single thread): applies `--stack BYTES` (RLIMIT_STACK) and `--hosts FILE`
/// (a private user and mount namespace with FILE bound on /etc/hosts), then `exec`s the
/// program after `--`. Returns when the process is not a helper.
pub fn exec_helper_if_requested() {
    let args: Vec<OsString> = std::env::args_os().collect();
    crate::diff_shim::run_if_invoked(&args);
    if args.get(1).map(|a| a.as_os_str()) != Some(OsStr::new(EXEC_HELPER)) {
        HELPER_READY.store(true, std::sync::atomic::Ordering::Relaxed);
        return;
    }
    let e = exec_helper(&args[2..]);
    eprintln!("slean-oracle exec helper: {e}");
    std::process::exit(127);
}

fn exec_helper(args: &[OsString]) -> String {
    let mut i = 0;
    let mut stack: Option<u64> = None;
    let mut hosts: Option<PathBuf> = None;
    let mut parent: Option<i32> = None;
    while i < args.len() {
        match args[i].to_str() {
            Some("--die-with") => {
                match args
                    .get(i + 1)
                    .and_then(|a| a.to_str())
                    .and_then(|s| s.parse().ok())
                {
                    Some(p) => parent = Some(p),
                    None => return "--die-with needs the parent's process id".into(),
                }
                i += 2;
            }
            Some("--stack") => {
                match args
                    .get(i + 1)
                    .and_then(|a| a.to_str())
                    .and_then(|s| s.parse().ok())
                {
                    Some(n) => stack = Some(n),
                    None => return "--stack needs a number of bytes".into(),
                }
                i += 2;
            }
            Some("--hosts") => {
                match args.get(i + 1) {
                    Some(p) => hosts = Some(PathBuf::from(p)),
                    None => return "--hosts needs a file".into(),
                }
                i += 2;
            }
            Some("--") => {
                i += 1;
                break;
            }
            _ => return format!("unexpected argument {:?}", args[i]),
        }
    }
    let Some(program) = args.get(i) else {
        return "no program after --".into();
    };
    // spec 040 FR57: the kernel kills the program when the oracle that started it dies (a killed
    // `xtask` left 38 GB test processes running on a shared box, Dec 14). The parent may already
    // be gone by now: then the program does not start.
    #[cfg(target_os = "linux")]
    if let Some(p) = parent {
        if let Err(e) = nix::sys::prctl::set_pdeathsig(Some(Signal::SIGKILL)) {
            return format!("prctl(PR_SET_PDEATHSIG): {e}");
        }
        if nix::unistd::getppid().as_raw() != p {
            return format!("the oracle (process {p}) exited before the program started");
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = parent;
    #[cfg(unix)]
    if let Some(limit) = stack {
        use nix::sys::resource::{RLIM_INFINITY, Resource, getrlimit, setrlimit};
        let (_, max) = match getrlimit(Resource::RLIMIT_STACK) {
            Ok(r) => r,
            Err(e) => return format!("getrlimit: {e}"),
        };
        let cur = if max == RLIM_INFINITY {
            limit
        } else {
            limit.min(max)
        };
        if let Err(e) = setrlimit(Resource::RLIMIT_STACK, cur, max) {
            return format!("setrlimit: {e}");
        }
    }
    #[cfg(not(unix))]
    let _ = stack;
    // spec 035 FR7: the private `/etc/hosts` is Linux's (user and mount namespaces).
    #[cfg(not(target_os = "linux"))]
    if hosts.is_some() {
        return format!(
            "--hosts needs Linux user and mount namespaces (this is {})",
            std::env::consts::OS
        );
    }
    #[cfg(target_os = "linux")]
    if let Some(hosts) = hosts {
        use nix::mount::{MsFlags, mount};
        use nix::sched::{CloneFlags, unshare};
        let (uid, gid) = (nix::unistd::getuid(), nix::unistd::getgid());
        if let Err(e) = unshare(CloneFlags::CLONE_NEWUSER | CloneFlags::CLONE_NEWNS) {
            return format!("unshare: {e}");
        }
        for (path, text) in [
            ("/proc/self/setgroups", "deny".to_string()),
            ("/proc/self/uid_map", format!("{uid} {uid} 1")),
            ("/proc/self/gid_map", format!("{gid} {gid} 1")),
        ] {
            if let Err(e) = std::fs::write(path, text) {
                return format!("{path}: {e}");
            }
        }
        if let Err(e) = mount(
            None::<&str>,
            "/",
            None::<&str>,
            MsFlags::MS_REC | MsFlags::MS_PRIVATE,
            None::<&str>,
        ) {
            return format!("mount --make-rprivate /: {e}");
        }
        if let Err(e) = mount(
            Some(&hosts),
            "/etc/hosts",
            None::<&str>,
            MsFlags::MS_BIND,
            None::<&str>,
        ) {
            return format!("mount --bind {} /etc/hosts: {e}", hosts.display());
        }
    }
    #[cfg(unix)]
    {
        let mut cmd = Command::new(program);
        cmd.args(&args[i + 1..]);
        let Err(e) = once_written(|| Err::<std::convert::Infallible, _>(cmd.exec()));
        format!("exec {}: {e}", Path::new(program).display())
    }
    #[cfg(not(unix))]
    {
        match Command::new(program).args(&args[i + 1..]).status() {
            Ok(st) => std::process::exit(st.code().unwrap_or(1)),
            Err(e) => format!("spawn {}: {e}", Path::new(program).display()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Exit {
    Code(i32),
    Signal(i32),
    Timeout,
    /// Killed for passing the memory limit ([`max_rss_kb`], spec 040 FR57).
    Memory,
    /// Killed after its processes gained no CPU time and wrote nothing for [`STALL`] (spec 040
    /// FR89): a deadlock, reported with its processes' stacks instead of waiting out the timeout.
    Deadlock,
}

impl Exit {
    pub fn code(&self) -> Option<i32> {
        match self {
            Exit::Code(c) => Some(*c),
            _ => None,
        }
    }

    /// Whether the run was cut short by a limit (the time limit, or the memory limit of spec 040
    /// FR57, or a deadlock, FR89): an outcome of the machine (or of the moment) as much as of the
    /// program, never cached.
    pub fn limit(&self) -> bool {
        matches!(self, Exit::Timeout | Exit::Memory | Exit::Deadlock)
    }
}

impl std::fmt::Display for Exit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Exit::Code(c) => write!(f, "exit code {c}"),
            Exit::Signal(s) => write!(f, "killed by signal {s}"),
            Exit::Timeout => write!(f, "timed out"),
            Exit::Memory => write!(f, "killed past the memory limit"),
            Exit::Deadlock => write!(
                f,
                "deadlocked (no CPU time and no output for {} s)",
                STALL.as_secs()
            ),
        }
    }
}

/// spec 040 FR89: how long a watched run's processes may gain no CPU time and write nothing
/// before it is stopped as deadlocked (vjeux, Dec 20 16:45 PT: a JIT thread waiting on the
/// environment it was elaborating held a module for its whole hour).
pub const STALL: Duration = Duration::from_secs(60);

/// spec 040 FR89: how often the watchdog samples a run's progress at most (a third of its stall
/// limit when that is shorter).
const STALL_SAMPLE: Duration = Duration::from_secs(5);

/// spec 040 FR89: the CPU time a run may gain and still count as standing still, in clock ticks a
/// second (2 of a core's 100): what a deadlocked program's timers take. `lake build`'s monitor wakes
/// ten times a second, and with 2 ticks a sample it kept a deadlocked build running (Dec 21).
const IDLE_TICKS_PER_S: u64 = 2;

/// The clock ticks of CPU time a program standing still for `t` may have gained.
fn idle_ticks(t: Duration) -> u64 {
    2 + t.as_secs() * IDLE_TICKS_PER_S
}

/// spec 040 FR89: a measured run's progress: the CPU time of its processes (its tree and the groups
/// it started) and the size of what it writes.
struct Progress {
    root: i32,
    files: Vec<PathBuf>,
    groups: std::collections::BTreeSet<i32>,
    /// The CPU time at `since`, in clock ticks, and the sizes then.
    cpu: u64,
    sizes: Vec<u64>,
    since: Instant,
    /// How long the run may stand still ([`Spec::stall_after`]).
    limit: Duration,
}

impl Progress {
    fn new(root: i32, files: Vec<PathBuf>, limit: Duration) -> Progress {
        Progress {
            root,
            files,
            groups: Default::default(),
            cpu: 0,
            sizes: vec![],
            since: Instant::now(),
            limit,
        }
    }

    /// The run's processes.
    fn processes(&mut self) -> Vec<i32> {
        crate::tree::members(&crate::tree::scan(), self.root, &mut self.groups)
    }

    /// Samples the run: whether it has gained no CPU time and written nothing for [`STALL`], and none of its threads
    /// waited in the system at a sample (on a busy disk a directory took the file system 20 s, so that runs of stock
    /// Lean and slean's that started a program stood still for a minute, Dec 22).
    fn stalled(&mut self) -> bool {
        let sizes: Vec<u64> = self
            .files
            .iter()
            .map(|f| std::fs::metadata(f).map(|m| m.len()).unwrap_or(0))
            .collect();
        let processes = self.processes();
        let waits = processes
            .iter()
            .copied()
            .any(crate::tree::waits_in_the_system);
        let cpu: u64 = processes
            .into_iter()
            .map(|p| {
                let t = crate::tree::times(p);
                t.user_ticks + t.sys_ticks
            })
            .sum();
        let still = self.since.elapsed();
        if waits || sizes != self.sizes || cpu.abs_diff(self.cpu) > idle_ticks(still) {
            self.since = Instant::now();
            self.sizes = sizes;
            self.cpu = cpu;
            return false;
        }
        still >= self.limit
    }

    /// The stacks of the run's processes.
    fn stacks(&mut self) -> String {
        self.processes();
        let mut out = group_stacks(self.root);
        for g in self.groups.iter().copied() {
            let s = group_stacks(g);
            if !s.is_empty() && !out.contains(&s) {
                out.push_str(&s);
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Usage {
    pub wall_s: f64,
    pub user_s: f64,
    pub sys_s: f64,
    pub max_rss_kb: u64,
    /// Page faults that had to read from disk (`ru_majflt`).
    pub major_faults: u64,
    /// Retired user-space instructions, when measured with `perf stat`.
    pub instructions: Option<u64>,
    /// User-space cycles, measured with the instructions.
    #[serde(default)]
    pub cycles: Option<u64>,
    /// The 1-minute load average when the run started (spec 004 FR7: timing records the load of
    /// every run).
    #[serde(default)]
    pub load1: Option<f64>,
    /// How many processors everything else on the machine kept busy during the run, other containers of the host included (spec 004
    /// FR7: [`crate::machine::Moment::others`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub others: Option<crate::machine::Others>,
    /// spec 004 FR49: the peak summed `Pss_Anon` (KiB) of the run's whole tree, when it was watched
    /// ([`Spec::tree`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pss_anon_kb: Option<u64>,
}

impl Usage {
    /// The usage of something only timed.
    pub fn wall(t: Duration) -> Usage {
        Usage {
            wall_s: t.as_secs_f64(),
            user_s: 0.0,
            sys_s: 0.0,
            max_rss_kb: 0,
            major_faults: 0,
            instructions: None,
            cycles: None,
            load1: None,
            others: None,
            pss_anon_kb: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Outcome {
    pub exit: Exit,
    pub usage: Usage,
    /// Whether a process of slean's left a line in the run's [`Crashes`].
    pub crashed: bool,
}

impl Outcome {
    /// Whether what the run shows may be kept, and shown again in the place of another run: not where a limit cut it short, nor where a
    /// process of it crashed (spec 040 FR34), whatever the run made of that.
    pub fn may_be_kept(&self) -> bool {
        !self.exit.limit() && !self.crashed
    }
}

/// spec 004 FR86, FR88: the file in which slean's processes of one run say that they crashed, or ran on another toolchain. Whoever
/// asked this process for such lines gets them at the run's end.
struct Crashes(PathBuf);

static CRASHED: AtomicUsize = AtomicUsize::new(0);

/// In how many runs of this process's a process has crashed so far: whoever keeps what several runs showed together asks before the first
/// and after the last. (A crash of a run beside them counts, too: then nothing is kept that could be.)
pub(crate) fn crashed_runs() -> usize {
    CRASHED.load(Relaxed)
}

/// The [`Crashes`] of each program that [`spawn_piped`] started, by its process, and the file with what it says on its standard error.
static PIPED: Mutex<Vec<(i32, Crashes, PathBuf)>> = Mutex::new(Vec::new());

impl Crashes {
    /// The file at `path`, without what an earlier run left there.
    fn at(path: PathBuf) -> Crashes {
        let _ = std::fs::remove_file(&path);
        Crashes(path)
    }

    /// Tells the program `cmd` of it.
    fn tell(&self, cmd: &mut Command) {
        cmd.env(CRASHES, &self.0);
    }

    /// Whether there are any, once the processes have ended.
    fn end(self) -> bool {
        let any = self.end_for(std::env::var_os(CRASHES).as_deref().map(Path::new));
        CRASHED.fetch_add(usize::from(any), Relaxed);
        any
    }

    /// [`Crashes::end`], where `asked` is the file of whoever asked this process.
    fn end_for(self, asked: Option<&Path>) -> bool {
        let lines = std::fs::read(&self.0).unwrap_or_default();
        let _ = std::fs::remove_file(&self.0);
        if lines.is_empty() {
            return false;
        }
        if let Some(asked) = asked {
            use std::io::Write as _;
            let to = File::options().create(true).append(true).open(asked);
            // (who asks for crashes hears of one, this way or the other)
            if let Err(e) = to.and_then(|mut to| to.write_all(&lines)) {
                panic!("{}: {e}", asked.display());
            }
        }
        true
    }
}

/// How to run a program.
#[derive(Clone)]
pub struct Spec {
    pub program: PathBuf,
    pub args: Vec<OsString>,
    pub cwd: PathBuf,
    /// The file the program reads as its standard input (`None`: nothing to read).
    pub stdin: Option<PathBuf>,
    /// Variables to set (`Some`) or remove (`None`), on top of the oracle's environment.
    pub env: Vec<(OsString, Option<OsString>)>,
    pub timeout: Duration,
    /// Soft limit of the stack size in bytes (`ulimit -S -s`), if any.
    pub stack_limit: Option<u64>,
    /// Count instructions and cycles with `perf stat -e instructions:u,cycles:u`.
    pub perf: bool,
    /// spec 004 FR49: watch the run's whole tree (Linux): the usage's CPU time then holds the groups
    /// the run started, its `pss_anon_kb` the tree's peak; what it left running is ended.
    pub tree: bool,
    /// Run with this file as `/etc/hosts`: in a new user namespace (with the same user id) and
    /// mount namespace, where it is bind-mounted over `/etc/hosts`.
    pub hosts_file: Option<PathBuf>,
    /// The resident memory (KiB) past which the program's group is killed ([`max_rss_kb`]).
    pub max_rss_kb: u64,
    /// spec 040 FR89: how long a measured run may gain no CPU time and write nothing before it
    /// stops as deadlocked ([`STALL`]).
    pub stall_after: Duration,
}

impl Spec {
    pub fn new(program: impl Into<PathBuf>, cwd: impl Into<PathBuf>) -> Spec {
        Spec {
            program: program.into(),
            args: vec![],
            cwd: cwd.into(),
            stdin: None,
            env: vec![],
            timeout: Duration::from_secs(3600),
            stack_limit: None,
            perf: false,
            tree: false,
            hosts_file: None,
            max_rss_kb: max_rss_kb(),
            stall_after: STALL,
        }
    }

    pub fn arg(mut self, a: impl Into<OsString>) -> Spec {
        self.args.push(a.into());
        self
    }

    pub fn args<I, S>(mut self, args: I) -> Spec
    where
        I: IntoIterator<Item = S>,
        S: Into<OsString>,
    {
        self.args.extend(args.into_iter().map(Into::into));
        self
    }

    pub fn env(mut self, k: impl Into<OsString>, v: impl Into<OsString>) -> Spec {
        self.env.push((k.into(), Some(v.into())));
        self
    }

    pub fn env_remove(mut self, k: impl Into<OsString>) -> Spec {
        self.env.push((k.into(), None));
        self
    }

    pub fn timeout(mut self, t: Duration) -> Spec {
        self.timeout = t;
        self
    }

    /// What the program will be given as its variable `name`.
    pub fn variable(&self, name: &std::ffi::OsStr) -> Option<OsString> {
        match self.env.iter().rfind(|(k, _)| k == name) {
            Some((_, own)) => own.clone(),
            None => slean_base::env::of_the_process(name),
        }
    }

    /// The command line, for messages.
    pub fn display(&self) -> String {
        let mut s = self.program.display().to_string();
        for a in &self.args {
            s.push(' ');
            s.push_str(&a.to_string_lossy());
        }
        s
    }
}

/// `start`, tried again for up to five seconds while the system refuses to run the program since it's open for writing ("Text file busy").
/// One that this process wrote a moment ago can be: in a child that another thread starts just now and that hasn't begun its own program yet.
/// Any other error comes at once.
fn once_written<T>(mut start: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    let until = Instant::now() + Duration::from_secs(5);
    loop {
        match start() {
            Err(e)
                if e.kind() == std::io::ErrorKind::ExecutableFileBusy && Instant::now() < until =>
            {
                std::thread::sleep(Duration::from_millis(2));
            }
            started => return started,
        }
    }
}

/// Starts `spec` leading its own process group, its standard input and output piped (a language
/// server's), its standard error kept ([`said_by`]), for the caller to talk to and to end
/// ([`end_piped`]); the oracle's own end by a signal ends it too.
pub fn spawn_piped(spec: &Spec) -> Result<std::process::Child, String> {
    let mut cmd = Command::new(&spec.program);
    static STARTED: AtomicUsize = AtomicUsize::new(0);
    let (own, n) = (std::process::id(), STARTED.fetch_add(1, Relaxed));
    let of = |what: &str| std::env::temp_dir().join(format!("slean-oracle-{what}-{own}-{n}"));
    let errors = of("errors");
    let to = File::create(&errors).map_err(|e| format!("{}: {e}", errors.display()))?;
    cmd.args(&spec.args)
        .current_dir(&spec.cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(to);
    #[cfg(unix)]
    cmd.process_group(0);
    #[cfg(windows)]
    cmd.creation_flags(0x0000_0200); // CREATE_NEW_PROCESS_GROUP
    for (k, v) in &spec.env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    let crashes = Crashes::at(of("crashes"));
    crashes.tell(&mut cmd);
    let child = once_written(|| cmd.spawn())
        .map_err(|e| format!("cannot start {}: {e}", spec.display()))?;
    let pid = child.id() as i32;
    RUNNING.lock().unwrap().push(pid);
    PIPED.lock().unwrap().push((pid, crashes, errors));
    Ok(child)
}

/// The end of what a [`spawn_piped`] child has said on its standard error so far.
pub fn said_by(child: &std::process::Child) -> String {
    let pid = child.id() as i32;
    let piped = PIPED.lock().unwrap();
    let its = piped.iter().find(|(p, ..)| *p == pid);
    let said = its.map(|(.., errors)| std::fs::read(errors).unwrap_or_default());
    let said = said.unwrap_or_default();
    let end = &said[said.len().saturating_sub(4000)..];
    format!("{:?}", String::from_utf8_lossy(end))
}

/// Ends a [`spawn_piped`] child: waits up to `grace` for it to exit by itself, then kills its
/// group.
pub fn end_piped(child: &mut std::process::Child, grace: Duration) {
    let pid = child.id() as i32;
    let until = Instant::now() + grace;
    while Instant::now() < until && !matches!(child.try_wait(), Ok(Some(_))) {
        std::thread::sleep(Duration::from_millis(20));
    }
    if !matches!(child.try_wait(), Ok(Some(_))) {
        kill_group(pid);
        let _ = child.wait();
    }
    RUNNING.lock().unwrap().retain(|p| *p != pid);
    let mut piped = PIPED.lock().unwrap();
    if let Some(i) = piped.iter().position(|(p, ..)| *p == pid) {
        let (_, crashes, errors) = piped.swap_remove(i);
        crashes.end();
        let _ = std::fs::remove_file(errors);
    }
}

/// Runs `spec` with stdin closed and stdout and stderr both written to `log` (like
/// `> log 2>&1`), in its own process group so that a timeout kills the whole tree. A run that
/// gains no CPU time and writes nothing for [`STALL`] stops as deadlocked (spec 040 FR89).
pub fn run(spec: &Spec, log: &Path) -> Result<Outcome, String> {
    run_logged(spec, log, true)
}

/// [`run`], stopping a stalled run when `stall` (measured runs; never a setup step's network
/// wait, [`run_checked`]).
fn run_logged(spec: &Spec, log: &Path, stall: bool) -> Result<Outcome, String> {
    let out = File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let err = out.try_clone().map_err(|e| e.to_string())?;
    let watched = stall.then(|| vec![log.to_path_buf()]);
    run_with(spec, out, err, &log.with_extension("perf"), watched)
}

/// Like [`run`], with stdout written to `out` and stderr to `err`.
pub fn run_split(spec: &Spec, out: &Path, err: &Path) -> Result<Outcome, String> {
    let o = File::create(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let e = File::create(err).map_err(|e| format!("{}: {e}", err.display()))?;
    let watched = Some(vec![out.to_path_buf(), err.to_path_buf()]);
    run_with(spec, o, e, &err.with_extension("perf"), watched)
}

/// Major page faults of a child that exited and is not reaped yet (its own and those of the
/// children it waited for: `/proc/<pid>/stat` fields 12 and 13, what `wait4` reports).
fn zombie_major_faults(pid: i32) -> u64 {
    let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return 0;
    };
    // The command name (field 2) is parenthesized and may hold spaces: count after it.
    let Some((_, rest)) = stat.rsplit_once(')') else {
        return 0;
    };
    let fields: Vec<&str> = rest.split_whitespace().collect();
    // `rest` starts at field 3 (state): majflt is field 12, cmajflt field 13.
    let field = |n: usize| {
        fields
            .get(n - 3)
            .and_then(|f| f.parse::<u64>().ok())
            .unwrap_or(0)
    };
    field(12) + field(13)
}

fn run_with(
    spec: &Spec,
    out: File,
    err: File,
    perf_file: &Path,
    watched: Option<Vec<PathBuf>>,
) -> Result<Outcome, String> {
    // The program and its arguments, under `perf stat` when counting instructions.
    let (program, mut args): (OsString, Vec<OsString>) = if spec.perf {
        let mut a: Vec<OsString> = ["stat", "-x,", "-e", "instructions:u,cycles:u", "-o"]
            .iter()
            .map(OsString::from)
            .collect();
        a.push(perf_file.as_os_str().to_owned());
        a.push("--".into());
        a.push(spec.program.as_os_str().to_owned());
        a.extend(spec.args.iter().cloned());
        ("perf".into(), a)
    } else {
        (spec.program.as_os_str().to_owned(), spec.args.clone())
    };
    // A stack limit or a private /etc/hosts: the exec helper applies them in the child, then
    // runs the program (outside `perf stat`, so that its instructions aren't counted). On Linux,
    // in a binary that can act as the helper, every program starts through it, to die with the
    // oracle (spec 040 FR57).
    let die_with =
        cfg!(target_os = "linux") && HELPER_READY.load(std::sync::atomic::Ordering::Relaxed);
    let mut cmd = if spec.stack_limit.is_some() || spec.hosts_file.is_some() || die_with {
        let exe = self_exe().map_err(|e| format!("the oracle's binary: {e}"))?;
        let mut helper: Vec<OsString> = vec![EXEC_HELPER.into()];
        if die_with {
            helper.push("--die-with".into());
            helper.push(std::process::id().to_string().into());
        }
        if let Some(limit) = spec.stack_limit {
            helper.push("--stack".into());
            helper.push(limit.to_string().into());
        }
        if let Some(hosts) = &spec.hosts_file {
            helper.push("--hosts".into());
            helper.push(hosts.as_os_str().to_owned());
        }
        helper.push("--".into());
        helper.push(program);
        helper.append(&mut args);
        let mut c = Command::new(exe);
        c.args(helper);
        c
    } else {
        let mut c = Command::new(program);
        c.args(args);
        c
    };
    let input = match &spec.stdin {
        Some(p) => File::open(p)
            .map_err(|e| format!("{}: {e}", p.display()))?
            .into(),
        None => Stdio::null(),
    };
    cmd.current_dir(&spec.cwd)
        .stdin(input)
        .stdout(out)
        .stderr(err);
    #[cfg(unix)]
    cmd.process_group(0);
    #[cfg(windows)]
    cmd.creation_flags(0x0000_0200); // CREATE_NEW_PROCESS_GROUP
    for (k, v) in &spec.env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    let crashes = Crashes::at(perf_file.with_extension("crashes"));
    crashes.tell(&mut cmd);
    let load1 = crate::machine::load_average();
    let machine = crate::machine::Moment::now();
    let mut start = Instant::now();
    #[allow(unused_mut)]
    let mut child = once_written(|| {
        start = Instant::now();
        cmd.spawn()
    })
    .map_err(|e| format!("cannot start {}: {e}", spec.display()))?;
    let pid = child.id() as i32;
    RUNNING.lock().unwrap().push(pid);
    #[cfg(target_os = "linux")]
    let watch = spec.tree.then(|| crate::tree::Watch::start(pid));
    let (done_tx, done_rx) = mpsc::channel::<()>();
    let (fired_tx, fired_rx) = mpsc::channel::<()>();
    // spec 040 FR57: the watchdog also kills the group when the resident memory of the program, or of
    // a child of its (it is one of `perf stat`'s), passes [`max_rss_kb`] (Linux, read from `/proc` twice
    // a second).
    let timeout = spec.timeout;
    let (mem_tx, mem_rx) = mpsc::channel::<u64>();
    let cap = spec.max_rss_kb;
    let what = spec.display().to_string();
    let stacks_dir = spec.cwd.clone();
    // spec 040 FR89: a measured run's progress, sampled by the watchdog: its processes' CPU time and
    // its output's size.
    let (stall_tx, stall_rx) = mpsc::channel::<()>();
    let mut progress = watched
        .filter(|_| cfg!(target_os = "linux"))
        .map(|files| Progress::new(pid, files, spec.stall_after));
    // Three samples at least within the stall limit.
    let sample_every = STALL_SAMPLE.min(spec.stall_after / 3);
    let watchdog = slean_base::thread::spawn(move || {
        let started = Instant::now();
        let mut sampled = Instant::now();
        loop {
            let left = timeout.saturating_sub(started.elapsed());
            if left.is_zero() {
                // spec 040 FR62: where its processes are, before they go.
                let stacks = group_stacks(pid);
                if !stacks.is_empty() {
                    eprintln!(
                        "oracle: {} timed out after {} s; the stacks of its processes:\n{stacks}",
                        what,
                        timeout.as_secs()
                    );
                    let _ = std::fs::write(stacks_dir.join(TIMEOUT_STACKS_FILE), &stacks);
                }
                let _ = fired_tx.send(());
                kill_group(pid);
                return;
            }
            match done_rx.recv_timeout(left.min(Duration::from_millis(500))) {
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                _ => return,
            }
            if !cfg!(target_os = "linux") {
                continue;
            }
            let rss = crate::workers::family_rss_kb(pid);
            if rss.is_some_and(|r| r > cap) {
                let _ = mem_tx.send(rss.unwrap_or_default());
                kill_group(pid);
                return;
            }
            if sampled.elapsed() < sample_every {
                continue;
            }
            sampled = Instant::now();
            if let Some(p) = progress.as_mut()
                && p.stalled()
            {
                let stacks = p.stacks();
                eprintln!(
                    "oracle: {} deadlocked: no CPU time and no output for {} s; the stacks of its processes:\n{stacks}",
                    what,
                    STALL.as_secs()
                );
                let _ = std::fs::write(stacks_dir.join(TIMEOUT_STACKS_FILE), &stacks);
                let _ = stall_tx.send(());
                kill_group(pid);
                return;
            }
        }
    });
    // Wait for the exit without reaping, to read the major faults the child is done with, then
    // reap it with its resource usage.
    // (Linux: `waitid` with `WNOWAIT`; elsewhere the reap below waits, and no major faults are read.)
    #[cfg(target_os = "linux")]
    loop {
        use nix::sys::wait::{Id, WaitPidFlag, waitid};
        match waitid(
            Id::Pid(Pid::from_raw(pid)),
            WaitPidFlag::WEXITED | WaitPidFlag::WNOWAIT,
        ) {
            Ok(_) => break,
            Err(nix::errno::Errno::EINTR) => continue,
            Err(e) => {
                RUNNING.lock().unwrap().retain(|&p| p != pid);
                return Err(format!("waitid: {e}"));
            }
        }
    }
    let major_faults = zombie_major_faults(pid);
    // The tree's last sample while the exited program is not yet reaped.
    #[cfg(target_os = "linux")]
    let used = watch.map(crate::tree::Watch::finish);
    #[cfg(unix)]
    let (reaped, user_s, sys_s, max_rss_kb) = {
        use wait4::Wait4;
        match child.wait4() {
            Ok(r) => (
                Ok(r.status),
                r.rusage.utime.as_secs_f64(),
                r.rusage.stime.as_secs_f64(),
                r.rusage.maxrss / 1024,
            ),
            Err(e) => (Err(e), 0.0, 0.0, 0),
        }
    };
    #[cfg(not(unix))]
    let (reaped, user_s, sys_s, max_rss_kb) = (child.wait(), 0.0, 0.0, 0u64);
    let wall = start.elapsed();
    let machine_end = crate::machine::Moment::now();
    let _ = done_tx.send(());
    let _ = watchdog.join();
    // Make sure nothing the program left behind in its group keeps running.
    kill_group(pid);
    #[cfg(target_os = "linux")]
    if let Some(u) = &used {
        crate::tree::end(&u.groups);
    }
    // A watched run's CPU time holds the groups it started, which it never waited for.
    #[cfg(target_os = "linux")]
    let (user_s, sys_s, pss_anon_kb) = match &used {
        Some(u) => (
            user_s + u.groups_user_s,
            sys_s + u.groups_sys_s,
            Some(u.pss_anon_kb),
        ),
        None => (user_s, sys_s, None),
    };
    #[cfg(not(target_os = "linux"))]
    let pss_anon_kb: Option<u64> = None;
    RUNNING.lock().unwrap().retain(|&p| p != pid);
    let status = reaped.map_err(|e| format!("wait: {e}"))?;
    #[cfg(unix)]
    let sig_exit = status.signal().map(Exit::Signal);
    #[cfg(not(unix))]
    let sig_exit: Option<Exit> = None;
    let exit = if fired_rx.try_recv().is_ok() {
        Exit::Timeout
    } else if stall_rx.try_recv().is_ok() {
        Exit::Deadlock
    } else if mem_rx.try_recv().is_ok() {
        Exit::Memory
    } else if let Some(code) = status.code() {
        Exit::Code(code)
    } else if let Some(e) = sig_exit {
        e
    } else {
        Exit::Code(-1)
    };
    let (instructions, cycles) = if spec.perf {
        let text = std::fs::read_to_string(perf_file).unwrap_or_default();
        let _ = std::fs::remove_file(perf_file);
        (
            parse_perf_count(&text, "instructions"),
            parse_perf_count(&text, "cycles"),
        )
    } else {
        (None, None)
    };
    if spec.perf && instructions.is_none() && !exit.limit() {
        return Err(format!(
            "perf stat gave no instruction count for {}",
            spec.display()
        ));
    }
    Ok(Outcome {
        exit,
        crashed: crashes.end(),
        usage: Usage {
            wall_s: wall.as_secs_f64(),
            user_s,
            sys_s,
            max_rss_kb,
            major_faults,
            instructions,
            cycles,
            load1,
            others: machine.others(machine_end, user_s + sys_s),
            pss_anon_kb,
        },
    })
}

/// Whether `perf stat` can run here: it counts, and it says how the program ended (some versions exit
/// with 0 when a signal killed it).
pub fn perf_here() -> bool {
    static HERE: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *HERE.get_or_init(|| {
        let stat = |program: &[&str]| {
            Command::new("perf")
                .args(["stat", "-x,", "-e", "instructions:u"])
                .args(program)
                .stdin(Stdio::null())
                .output()
        };
        let counts = stat(&["true"]).is_ok_and(|o| {
            let counted = String::from_utf8_lossy(&o.stderr);
            o.status.success() && parse_perf_instructions(&counted).is_some()
        });
        counts && stat(&["sh", "-c", "kill -ABRT $$"]).is_ok_and(|o| !o.status.success())
    })
}

/// The `instructions:u` count from `perf stat -x,` output.
pub fn parse_perf_instructions(text: &str) -> Option<u64> {
    parse_perf_count(text, "instructions")
}

/// The count of the event `event` (`instructions`, `cycles`) from `perf stat -x,` output.
pub fn parse_perf_count(text: &str, event: &str) -> Option<u64> {
    text.lines().filter(|l| !l.starts_with('#')).find_map(|l| {
        let fields: Vec<&str> = l.split(',').collect();
        if fields.len() >= 3 && fields[2].split(':').next() == Some(event) {
            fields[0].parse::<u64>().ok()
        } else {
            None
        }
    })
}

/// Runs a command to completion and returns its output, failing with the output if it
/// fails. For setup steps (git, lake), not for measured runs: a setup step waiting on the
/// network is never taken for a deadlock.
pub fn run_checked(spec: &Spec, log: &Path, what: &str) -> Result<Outcome, String> {
    let o = run_logged(spec, log, false)?;
    if o.exit != Exit::Code(0) {
        return Err(format!(
            "{what} failed ({}): {}\nlog {}:\n{}",
            o.exit,
            spec.display(),
            log.display(),
            tail(log, 40)
        ));
    }
    Ok(o)
}

/// The last `n` lines of a file.
pub fn tail(path: &Path, n: usize) -> String {
    let text = std::fs::read(path).unwrap_or_default();
    let text = String::from_utf8_lossy(&text);
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program that's open for writing yet, as one that another thread has just written, is started once it isn't any more.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_that_was_written_a_moment_ago_starts() {
        use std::io::Write as _;
        let file = std::env::temp_dir().join(format!("slean-just-written-{}", std::process::id()));
        slean_test_env::script(&file, "#!/bin/sh\nexit 7\n");
        let mut open = std::fs::File::options().append(true).open(&file).unwrap();
        let busy = Command::new(&file).spawn().unwrap_err();
        assert_eq!(busy.kind(), std::io::ErrorKind::ExecutableFileBusy);
        let writer = slean_base::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(100));
            open.write_all(b"\n").unwrap();
        });
        let mut asked = 0;
        let started = once_written(|| {
            asked += 1;
            Command::new(&file).spawn()
        });
        let ended = started.unwrap().wait().unwrap();
        writer.join().unwrap();
        assert_eq!(ended.code(), Some(7));
        assert!(asked > 1);
        let mut asked = 0;
        let not_there = once_written(|| {
            asked += 1;
            Command::new(file.with_extension("not there")).spawn()
        });
        assert_eq!((asked, not_there.is_err()), (1, true));
        std::fs::remove_file(&file).unwrap();
    }

    /// spec 040 FR57: the memory limit is 16 GiB unless `SLEAN_ORACLE_MAX_RSS_GB` names another
    /// positive number, and a program's resident set is read from `/proc/<pid>/status`.
    #[test]
    fn the_memory_limit_and_resident_sets_are_read() {
        assert_eq!(max_rss_kb_of(None), 16 * 1024 * 1024);
        assert_eq!(max_rss_kb_of(Some("2.5")), 2_621_440);
        assert_eq!(max_rss_kb_of(Some("0")), 16 * 1024 * 1024);
        assert_eq!(max_rss_kb_of(Some("lots")), 16 * 1024 * 1024);
        let status = "Name:\tlean\nVmPeak:\t 9000 kB\nVmRSS:\t   12345 kB\nRssAnon:\t 100 kB\n";
        assert_eq!(rss_kb_of(status), Some(12345));
        assert_eq!(rss_kb_of("Name:\tzombie\nState:\tZ (zombie)\n"), None);
        assert!(Exit::Memory.limit() && Exit::Timeout.limit());
        assert!(!Exit::Code(0).limit() && !Exit::Signal(9).limit());
    }

    /// spec 040 FR62: a program killed at its timeout leaves the stacks of its processes in its
    /// working directory, naming where it was (positive control: a program that ends in time
    /// leaves none). Skipped without eu-stack.
    #[test]
    fn a_timed_out_program_leaves_its_stacks() {
        if Command::new("eu-stack").arg("--version").output().is_err() || !cfg!(target_os = "linux")
        {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-oracle-stacks-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let stacks = dir.join(TIMEOUT_STACKS_FILE);
        let _ = std::fs::remove_file(&stacks);
        let spec = Spec::new("sleep", &dir)
            .arg("1")
            .timeout(Duration::from_secs(30));
        assert_eq!(run(&spec, &dir.join("log")).unwrap().exit, Exit::Code(0));
        assert!(!stacks.exists());
        let spec = Spec::new("sleep", &dir)
            .arg("60")
            .timeout(Duration::from_secs(2));
        assert_eq!(run(&spec, &dir.join("log")).unwrap().exit, Exit::Timeout);
        let text = std::fs::read_to_string(&stacks).unwrap_or_default();
        assert!(text.contains("TID") && text.contains("sleep"), "{text}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR62: every place that a process's threads stand at is told, once, whatever the number of threads that wait at
    /// another: the first 80 lines that `eu-stack` said of a stuck `lake build` were threads that wait for work (Dec 23).
    #[test]
    fn every_place_a_thread_stands_at_is_told() {
        let thread = |n: usize, at: &[&str]| {
            let frames = at.iter().enumerate();
            let frames = frames.map(|(i, f)| format!("#{i:<2} 0x{:016x} {f}\n", 4096 * n + i));
            format!("TID {n}:\n{}", frames.collect::<String>())
        };
        let waits = ["syscall", "park_idle", "worker_main", "start_thread"];
        let mut said = "PID 1 - process\n".to_string();
        said += &thread(1, &["join", "main"]);
        for n in 2..90 {
            said += &thread(n, &waits);
        }
        said += &thread(90, &["the_one_that_matters", "start_thread"]);
        let deep: Vec<String> = (0..500).map(|i| format!("deep_{i}")).collect();
        said += &thread(91, &deep.iter().map(String::as_str).collect::<Vec<_>>());
        let told = super::threads_told_once(&said);
        assert!(told.starts_with("PID 1 - process\nTID 1:\n"), "{told}");
        assert!(told.contains("the_one_that_matters"), "{told}");
        assert!(
            told.contains("TID 2: and 87 more thread(s) at the same place\n"),
            "{told}"
        );
        assert_eq!(told.matches("park_idle").count(), 1, "{told}");
        assert!(
            told.contains(" deep_0\n") && told.contains(" deep_499\n"),
            "{told}"
        );
        assert!(
            told.contains("… [420 frames]") && told.lines().count() < 110,
            "{told}"
        );
    }

    /// spec 040 FR62: reading a killed program's stacks waits for no symbol server.
    #[cfg(target_os = "linux")]
    #[test]
    fn reading_stacks_asks_no_symbol_server() {
        let c = super::eu_stack(7);
        assert_eq!(c.get_args().collect::<Vec<_>>(), ["-p", "7"]);
        let removed = c
            .get_envs()
            .any(|(k, v)| k == "DEBUGINFOD_URLS" && v.is_none());
        assert!(removed, "{c:?}");
    }

    /// spec 040 FR89: a measured run whose processes gain no CPU time and write nothing for its
    /// stall limit stops as deadlocked, leaving its stacks in its working directory (where
    /// eu-stack exists); one that keeps computing, or keeps writing, runs into its timeout
    /// instead, and a setup step (`run_checked`) standing still is never stopped (positive
    /// controls).
    #[test]
    fn a_run_standing_still_stops_as_deadlocked() {
        if !cfg!(target_os = "linux") {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-oracle-stall-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // (each run in a directory of its own, all of them at once)
        let ends = |name: &str, script: &str, timeout_s: u64, checked: bool| {
            let dir = dir.join(name);
            std::fs::create_dir_all(&dir).unwrap();
            let mut spec = Spec::new("sh", &dir)
                .args(["-c", script])
                .timeout(Duration::from_secs(timeout_s));
            spec.stall_after = Duration::from_secs(3);
            let log = dir.join("log");
            match checked {
                true => run_checked(&spec, &log, "a setup step").unwrap(),
                false => run(&spec, &log).unwrap(),
            }
        };
        // A monitor that wakes twice a second, like Lake's, beside threads that wait for each other.
        let monitored = "while kill -0 $PPID; do sleep 0.5; done & sleep 60";
        std::thread::scope(|s| {
            s.spawn(|| {
                let o = ends("still", "sleep 60", 30, false);
                assert_eq!(o.exit, Exit::Deadlock);
                assert!(o.usage.wall_s < 15.0, "{}", o.usage.wall_s);
                if Command::new("eu-stack").arg("--version").output().is_ok() {
                    let stacks = dir.join("still").join(TIMEOUT_STACKS_FILE);
                    let text = std::fs::read_to_string(stacks).unwrap_or_default();
                    assert!(text.contains("sleep"), "{text}");
                }
            });
            for (name, script, timeout_s, checked, exit) in [
                ("monitored", monitored, 30, false, Exit::Deadlock),
                // (they end by themselves where this test was killed)
                (
                    "computes",
                    "while kill -0 $PPID; do :; done",
                    8,
                    false,
                    Exit::Timeout,
                ),
                (
                    "writes",
                    "while kill -0 $PPID; do echo x; sleep 1; done",
                    8,
                    false,
                    Exit::Timeout,
                ),
                ("setup", "sleep 6", 30, true, Exit::Code(0)),
            ] {
                let ends = &ends;
                s.spawn(move || {
                    assert_eq!(ends(name, script, timeout_s, checked).exit, exit, "{name}")
                });
            }
        });
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// [`a_run_that_waits_in_the_system_is_no_deadlock`]'s run: a program that starts another one, which waits to open the
    /// pipe `pipe` before it is there. The one that starts it waits for that in the system.
    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "the program that another test runs"]
    fn starts_a_program_that_waits_for_a_pipe() {
        use nix::spawn::{PosixSpawnAttr, PosixSpawnFileActions, posix_spawn};
        use nix::{fcntl::OFlag, sys::stat::Mode};
        let mut open = PosixSpawnFileActions::init().unwrap();
        open.add_open(0, "pipe", OFlag::O_RDONLY, Mode::empty())
            .unwrap();
        let (attr, none) = (PosixSpawnAttr::init().unwrap(), [c"true"; 0]);
        let _ = posix_spawn(c"/bin/true", &open, &attr, &[c"true"], &none);
    }

    /// spec 040 FR89: a run that stands still while the system works for one of its threads, or waits for a lock of its
    /// own, is no deadlock: it goes on to its timeout.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_run_that_waits_in_the_system_is_no_deadlock() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-waits-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let pipe = dir.join("pipe");
        nix::unistd::mkfifo(&pipe, nix::sys::stat::Mode::S_IRWXU).unwrap();
        let program = std::env::current_exe().unwrap();
        let test = "process::tests::starts_a_program_that_waits_for_a_pipe";
        let mut spec = Spec::new(program, &dir)
            .args(["--ignored", "--exact", test])
            .timeout(Duration::from_secs(10));
        spec.stall_after = Duration::from_secs(3);
        assert_eq!(run(&spec, &dir.join("log")).unwrap().exit, Exit::Timeout);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR57: a program past the memory limit, or a child of its, has its group killed and
    /// reports so (positive control: the same under a generous limit exits normally).
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_past_the_memory_limit_is_killed() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-mem-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // The program itself, or a child of what is started, as under `perf stat`.
        // (`true` last: a shell becomes its last command. In '…' the child itself reads what it holds: in "…" the shell around it did, for as
        // long as it took to start none, as nobody can be given so much; with dash that's over before anybody looks.)
        let large = r#"x=$(head -c 60000000 /dev/zero | tr "\000" x); sleep 4; true"#;
        let child = format!("sh -c '{large}'; true");
        for (args, perf) in [(large, false), (&child, false), (large, perf_here())] {
            let run = |limit_kb: u64| {
                let mut spec = Spec::new("sh", &dir)
                    .args(["-c", args])
                    .timeout(Duration::from_secs(30));
                (spec.max_rss_kb, spec.perf) = (limit_kb, perf);
                run(&spec, &dir.join("log")).unwrap().exit
            };
            assert_eq!(run(40 * 1024), Exit::Memory, "{args}");
            assert_eq!(run(16 * 1024 * 1024), Exit::Code(0), "{args}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn perf_output() {
        let text =
            "# started on Mon Dec  7 23:00:10 2026\n\n202302,,instructions:u,679540,100.00,,\n";
        assert_eq!(parse_perf_instructions(text), Some(202302));
        assert_eq!(
            parse_perf_instructions("<not counted>,,instructions:u,0,0.00,,\n"),
            None
        );
        let both = "202302,,instructions:u,679540,100.00,,\n99001,,cycles:u,679540,100.00,,\n";
        assert_eq!(parse_perf_count(both, "instructions"), Some(202302));
        assert_eq!(parse_perf_count(both, "cycles"), Some(99001));
        assert_eq!(parse_perf_count(text, "cycles"), None);
    }

    #[test]
    fn exit_codes_and_timeouts() {
        let dir = std::env::temp_dir();
        let log = dir.join(format!("slean-oracle-test-{}.log", std::process::id()));
        let o = run(&Spec::new("/usr/bin/false", &dir), &log).unwrap();
        assert_eq!(o.exit, Exit::Code(1));
        let o = run(
            &Spec::new("/bin/sleep", &dir)
                .arg("10")
                .timeout(Duration::from_millis(200)),
            &log,
        )
        .unwrap();
        assert_eq!(o.exit, Exit::Timeout);
        assert!(o.usage.wall_s < 5.0);
        let _ = std::fs::remove_file(&log);
    }

    /// spec 040 FR9: a child's own resource usage is recorded: CPU time and peak memory from
    /// wait4, and major page faults read before it is reaped. A copy of this test binary dropped
    /// from the page cache must fault when it runs.
    /// (Linux: major faults come from `/proc`, the cache drop from `posix_fadvise`.)
    #[cfg(target_os = "linux")]
    #[test]
    fn major_faults_and_usage_are_measured_per_child() {
        use nix::fcntl::{PosixFadviseAdvice, posix_fadvise};
        let dir = std::env::temp_dir().join(format!("slean-oracle-faults-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let copy = dir.join("program");
        std::fs::copy(std::env::current_exe().unwrap(), &copy).unwrap();
        let f = File::open(&copy).unwrap();
        f.sync_all().unwrap();
        posix_fadvise(&f, 0, 0, PosixFadviseAdvice::POSIX_FADV_DONTNEED).unwrap();
        drop(f);
        let log = dir.join("log");
        let o = run(&Spec::new(&copy, &dir).arg("--list"), &log).unwrap();
        assert_eq!(
            o.exit,
            Exit::Code(0),
            "{}",
            std::fs::read_to_string(&log).unwrap_or_default()
        );
        assert!(o.usage.major_faults > 0, "{:?}", o.usage);
        assert!(
            o.usage.max_rss_kb > 0 && o.usage.user_s + o.usage.sys_s > 0.0,
            "{:?}",
            o.usage
        );
        // Warm now: the same run reads (nearly) nothing from disk.
        let warm = run(&Spec::new(&copy, &dir).arg("--list"), &log).unwrap();
        assert!(
            warm.usage.major_faults < o.usage.major_faults,
            "{:?} then {:?}",
            o.usage,
            warm.usage
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR34: a run in which a process of slean's said that it crashed isn't kept, whatever the run made of that; the line goes on to
    /// whoever asked for such, and the next run doesn't meet it. (Shell scripts in slean's place.)
    #[cfg(unix)]
    #[test]
    fn a_run_in_which_a_process_crashed_is_not_kept() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-crash-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let sh = |script: &str| {
            let spec = Spec::new("sh", &dir).arg("-c").arg(script);
            spec.timeout(Duration::from_secs(60))
        };
        let crash = "(echo 'a test of the oracle: ended' >> $SLEAN_INTERNAL_CRASHES); exit 0";
        let before = crashed_runs();
        let o = run(&sh(crash), &dir.join("log")).unwrap();
        assert_eq!(
            (o.exit, o.crashed, o.may_be_kept()),
            (Exit::Code(0), true, false)
        );
        assert!(crashed_runs() > before);
        let o = run(&sh("exit 1"), &dir.join("log")).unwrap();
        assert_eq!((o.crashed, o.may_be_kept()), (false, true));
        let mut child = spawn_piped(&sh(crash)).unwrap();
        let pid = child.id() as i32;
        let its = |(p, ..): &&(i32, Crashes, PathBuf)| *p == pid;
        let errors = PIPED.lock().unwrap().iter().find(its).unwrap().2.clone();
        assert!(errors.is_file());
        let before = crashed_runs();
        end_piped(&mut child, Duration::from_secs(30));
        assert!(crashed_runs() > before, "a server's too");
        assert!(!errors.exists(), "what it said on its standard error");
        let (own, asked) = (dir.join("own"), dir.join("asked"));
        std::fs::write(&asked, "another\n").unwrap();
        for (line, left) in [("one\n", true), ("", false)] {
            let crashes = Crashes::at(own.clone());
            std::fs::write(&own, line).unwrap();
            assert_eq!(crashes.end_for(Some(&asked)), left);
        }
        assert_eq!(std::fs::read_to_string(&asked).unwrap(), "another\none\n");
        let left: Vec<_> = std::fs::read_dir(&dir).unwrap().collect();
        assert_eq!(left.len(), 2, "the log and what was asked for: {left:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// spec 040 FR62: the file a timed-out program's process stacks are written to, in its working
/// directory (the oracle reports them with the timeout).
pub const TIMEOUT_STACKS_FILE: &str = ".oracle-timeout-stacks";

/// `eu-stack` on `pid`, asking no debuginfod server for symbols: a machine whose `DEBUGINFOD_URLS`
/// names one that does not answer would hold it past its time (Dec 21).
fn eu_stack(pid: i32) -> Command {
    let mut c = Command::new("eu-stack");
    c.args(["-p", &pid.to_string()])
        .env_remove("DEBUGINFOD_URLS");
    c
}

/// spec 040 FR62: the stacks of the processes of group `pgid` (`eu-stack -p`, at most four
/// processes, shells last, every thread of each, those that stand at the same place once; empty without eu-stack or off
/// Linux), so that a hang names its spinning frame (runtime, Dec 15: a rare 99%-CPU hang of a test could not be
/// reproduced afterwards).
pub fn group_stacks(pgid: i32) -> String {
    if !cfg!(target_os = "linux") {
        return String::new();
    }
    let mut procs: Vec<(bool, i32)> = std::fs::read_dir("/proc")
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| {
            let pid: i32 = e.file_name().to_str()?.parse().ok()?;
            let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
            let (head, rest) = stat.rsplit_once(')')?;
            let comm = head.split_once('(')?.1;
            let pgrp: i32 = rest.split_whitespace().nth(2)?.parse().ok()?;
            (pgrp == pgid).then_some((matches!(comm, "bash" | "sh" | "dash"), pid))
        })
        .collect();
    procs.sort();
    let mut out = String::new();
    for (_, pid) in procs.into_iter().take(4) {
        let Ok(mut child) = eu_stack(pid)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::null())
            .spawn()
        else {
            return out;
        };
        let started = Instant::now();
        while child.try_wait().ok().flatten().is_none()
            && started.elapsed() < Duration::from_secs(20)
        {
            std::thread::sleep(Duration::from_millis(100));
        }
        let _ = child.kill();
        let Ok(o) = child.wait_with_output() else {
            continue;
        };
        out.push_str(&threads_told_once(&String::from_utf8_lossy(&o.stdout)));
    }
    out
}

/// What `eu-stack` said of a process, each stack once, with how many more threads have it: a build has a hundred
/// that wait for work, and the one that matters stands behind them. (Its first 80 lines were taken until Dec 23: of a
/// `lake build` that stood still they showed seven threads, all of them waiting for work.)
fn threads_told_once(said: &str) -> String {
    let mut told: Vec<(String, Vec<&str>, usize)> = Vec::new();
    let mut head = String::new();
    for l in said.lines() {
        if l.starts_with("TID ") {
            told.push((l.to_string(), Vec::new(), 0));
        } else {
            match told.last_mut() {
                // (deep in an elaborator a stack has thousands of frames, which say little beside its two ends)
                Some((_, frames, _)) => frames.push(l),
                None => head += &format!("{l}\n"),
            }
        }
    }
    // (the same places: a frame without its address)
    let places = |frames: &[&str]| -> Vec<String> {
        let place = |f: &&str| f.split_whitespace().skip(2).collect::<Vec<_>>().join(" ");
        frames.iter().map(place).collect()
    };
    let mut once: Vec<(String, Vec<&str>, usize)> = Vec::new();
    for (thread, frames, _) in told {
        let at = places(&frames);
        match once.iter_mut().find(|(_, f, _)| places(f) == at) {
            Some((_, _, more)) => *more += 1,
            None => once.push((thread, frames, 0)),
        }
    }
    let mut out = head;
    for (thread, frames, more) in once {
        out += &thread;
        if more > 0 {
            out += &format!(" and {more} more thread(s) at the same place");
        }
        out.push('\n');
        let ends = MOST_FRAMES / 2;
        for (i, f) in frames.iter().enumerate() {
            if i < ends || i + ends >= frames.len() {
                out += &format!("{f}\n");
            } else if i == ends {
                out += &format!("… [{} frames]\n", frames.len() - MOST_FRAMES);
            }
        }
    }
    out
}

/// How many frames of a stack are told: as many from each end.
const MOST_FRAMES: usize = 80;

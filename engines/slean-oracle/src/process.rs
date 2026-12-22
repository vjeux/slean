//! Running one process: a timeout that kills its whole process group, its output captured to
//! a file, and its resource usage (wall time, CPU time and peak RSS from `wait4`, major faults
//! from `/proc/<pid>/stat` just before the child is reaped, and optionally retired
//! instructions from `perf stat`). The crate has no `unsafe` (SAFETY.md tier 3): limits and
//! namespaces a child needs are applied by a helper (`exec_helper_if_requested`) that the
//! child runs before `exec`ing the program, instead of a `pre_exec` hook.
//!
//! Adapted from lean-bench's `runner/src/measure.rs` (https://github.com/vjeux/lean-bench,
//! Apache-2.0, Copyright 2026 Christopher Chedeau).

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
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Process groups of the programs running now, so that a signal to the oracle stops them.
static RUNNING: Mutex<Vec<i32>> = Mutex::new(Vec::new());

/// Callbacks run when a signal stops the oracle, before it exits (`cargo xtask push` releases
/// its push lock there).
#[allow(clippy::type_complexity)]
static AT_SIGNAL: Mutex<Vec<Box<dyn Fn() + Send>>> = Mutex::new(Vec::new());

/// Runs `f` when SIGINT, SIGTERM or SIGHUP stops the process (with [`install_signal_handlers`]).
pub fn at_signal(f: impl Fn() + Send + 'static) {
    AT_SIGNAL.lock().unwrap().push(Box::new(f));
}

/// Tracks a child that leads its own process group (`process_group(0)`), so a signal that stops
/// the oracle stops it too.
pub fn track_group(pgid: i32) {
    RUNNING.lock().unwrap().push(pgid);
}

/// Stops tracking a process group (its leader exited).
pub fn untrack_group(pgid: i32) {
    RUNNING.lock().unwrap().retain(|&p| p != pgid);
}

/// A deadline for every process this oracle starts from now on (`None`: none): a process
/// running at the deadline is killed and counts as timed out, and none starts after it. The
/// landing gate's check pass uses it as its wall-time budget (spec 004 FR2).
static DEADLINE: Mutex<Option<Instant>> = Mutex::new(None);

/// Sets or clears the run-wide deadline.
pub fn set_deadline(d: Option<Instant>) {
    *DEADLINE.lock().unwrap() = d;
}

/// The run-wide deadline, if any.
pub fn deadline() -> Option<Instant> {
    *DEADLINE.lock().unwrap()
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

/// Makes SIGINT, SIGTERM and SIGHUP stop the running programs along with the oracle: a thread
/// waits for them, kills every running group and exits with 128 + the signal.
pub fn install_signal_handlers() {
    #[cfg(unix)]
    {
        use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
        let Ok(mut signals) = signal_hook::iterator::Signals::new([SIGINT, SIGTERM, SIGHUP]) else {
            return;
        };
        std::thread::spawn(move || {
            if let Some(sig) = signals.forever().next() {
                if let Ok(groups) = RUNNING.lock() {
                    for &pgid in groups.iter() {
                        kill_group(pgid);
                    }
                }
                if let Ok(callbacks) = AT_SIGNAL.lock() {
                    for f in callbacks.iter() {
                        f();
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
        let e = Command::new(program).args(&args[i + 1..]).exec();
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

/// spec 040 FR89: a measured run's progress: the CPU time of its processes (its tree, the groups
/// it started, and the session servers listening in its runtime directory, which do a served
/// run's work while its `lean` waits) and the size of what it writes.
struct Progress {
    root: i32,
    runtime: Option<PathBuf>,
    /// The run's program, its binary's canonical path: only that binary's servers serve it.
    exe: Option<PathBuf>,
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
    fn new(
        root: i32,
        runtime: Option<PathBuf>,
        exe: Option<PathBuf>,
        files: Vec<PathBuf>,
        limit: Duration,
    ) -> Progress {
        Progress {
            root,
            runtime,
            exe,
            files,
            groups: Default::default(),
            cpu: 0,
            sizes: vec![],
            since: Instant::now(),
            limit,
        }
    }

    /// The run's processes: its tree's, then the session servers in its runtime directory.
    fn processes(&mut self) -> (Vec<i32>, Vec<i32>) {
        let rows = crate::tree::scan();
        let tree = crate::tree::members(&rows, self.root, &mut self.groups);
        let servers = match &self.runtime {
            Some(dir) => servers_under(&rows, dir, self.exe.as_deref()),
            None => vec![],
        };
        (tree, servers)
    }

    /// Samples the run: whether it has gained no CPU time and written nothing for [`STALL`].
    fn stalled(&mut self) -> bool {
        let sizes: Vec<u64> = self
            .files
            .iter()
            .map(|f| std::fs::metadata(f).map(|m| m.len()).unwrap_or(0))
            .collect();
        let (tree, servers) = self.processes();
        let cpu: u64 = tree
            .iter()
            .chain(&servers)
            .map(|&p| {
                let t = crate::tree::times(p);
                t.user_ticks + t.sys_ticks
            })
            .sum();
        let still = self.since.elapsed();
        if sizes != self.sizes || cpu.abs_diff(self.cpu) > idle_ticks(still) {
            self.since = Instant::now();
            self.sizes = sizes;
            self.cpu = cpu;
            return false;
        }
        still >= self.limit
    }

    /// The stacks of the run's processes and of the session servers serving it.
    fn stacks(&mut self) -> String {
        let (_, servers) = self.processes();
        let mut out = group_stacks(self.root);
        for g in servers.iter().copied().chain(self.groups.iter().copied()) {
            let s = group_stacks(g);
            if !s.is_empty() && !out.contains(&s) {
                out.push_str(&s);
            }
        }
        out
    }
}

/// spec 040 FR89: the session servers among `rows` listening under `runtime`
/// (`--slean-session-server <runtime>/slean/session-….sock`), each leading its own group, of the
/// binary `exe` when known.
fn servers_under(rows: &[crate::tree::Row], runtime: &Path, exe: Option<&Path>) -> Vec<i32> {
    let dir = runtime.join("slean");
    rows.iter()
        .filter(|r| r.pid == r.pgid)
        .filter_map(|r| {
            let cmd = std::fs::read(format!("/proc/{}/cmdline", r.pid)).ok()?;
            let args: Vec<&[u8]> = cmd.split(|&b| b == 0).collect();
            let i = args.iter().position(|a| *a == b"--slean-session-server")?;
            let sock = std::str::from_utf8(args.get(i + 1)?).ok()?;
            if !Path::new(sock).starts_with(&dir) {
                return None;
            }
            let same = exe.is_none_or(|e| {
                std::fs::read_link(format!("/proc/{}/exe", r.pid)).is_ok_and(|x| x == e)
            });
            same.then_some(r.pid)
        })
        .collect()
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
    /// spec 004 FR49: the peak summed `Pss_Anon` (KiB) of the run's whole tree, the session server
    /// it started included, when the run was watched ([`Spec::tree`]).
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
            pss_anon_kb: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Outcome {
    pub exit: Exit,
    pub usage: Usage,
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
    /// spec 004 FR49: watch the run's whole tree (Linux): a private `XDG_RUNTIME_DIR`, so that a
    /// `lean` starts a session server of its own (spec 044 FR23); the usage's CPU time then holds the
    /// groups the run started, its `pss_anon_kb` the tree's peak; what it left running is ended.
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

/// Starts `spec` leading its own process group, its standard input and output piped (a language
/// server's), its standard error discarded, for the caller to talk to and to end
/// ([`end_piped`]); the oracle's own end by a signal ends it too.
pub fn spawn_piped(spec: &Spec) -> Result<std::process::Child, String> {
    let mut cmd = Command::new(&spec.program);
    cmd.args(&spec.args)
        .current_dir(&spec.cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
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
    let child = cmd
        .spawn()
        .map_err(|e| format!("cannot start {}: {e}", spec.display()))?;
    RUNNING.lock().unwrap().push(child.id() as i32);
    Ok(child)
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
    // Past the run-wide deadline, nothing more starts: the run counts as timed out.
    if deadline().is_some_and(|d| Instant::now() >= d) {
        return Ok(Outcome {
            exit: Exit::Timeout,
            usage: Usage {
                wall_s: 0.0,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                pss_anon_kb: None,
            },
        });
    }
    // spec 004 FR49: a watched run's own runtime directory, so that the session server its `lean`
    // starts is its own (a short path: a socket's holds at most 107 bytes).
    #[cfg(target_os = "linux")]
    let runtime = spec.tree.then(|| {
        static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        PathBuf::from(format!("/tmp/slean-tree-{}-{n}", std::process::id()))
    });
    #[cfg(target_os = "linux")]
    if let Some(dir) = &runtime {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        cmd.env("XDG_RUNTIME_DIR", dir);
    }
    let load1 = crate::machine::load_average();
    let start = Instant::now();
    #[allow(unused_mut)]
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("cannot start {}: {e}", spec.display()))?;
    let pid = child.id() as i32;
    RUNNING.lock().unwrap().push(pid);
    #[cfg(target_os = "linux")]
    let watch = runtime.as_ref().map(|_| crate::tree::Watch::start(pid));
    let (done_tx, done_rx) = mpsc::channel::<()>();
    let (fired_tx, fired_rx) = mpsc::channel::<()>();
    // A run-wide deadline (the landing gate's check-pass budget) shortens the timeout.
    let timeout = match deadline() {
        Some(d) => spec
            .timeout
            .min(d.saturating_duration_since(Instant::now())),
        None => spec.timeout,
    };
    // spec 040 FR57: the watchdog also kills the group when the resident memory of the program, or of
    // a child of its (it is one of `perf stat`'s), passes [`max_rss_kb`] (Linux, read from `/proc` twice
    // a second).
    let (mem_tx, mem_rx) = mpsc::channel::<u64>();
    let cap = spec.max_rss_kb;
    let what = spec.display().to_string();
    let stacks_dir = spec.cwd.clone();
    // spec 040 FR89: a measured run's progress, sampled by the watchdog: its processes' CPU time
    // (the session servers serving from its runtime directory included) and its output's size.
    let (stall_tx, stall_rx) = mpsc::channel::<()>();
    #[cfg(target_os = "linux")]
    let runtime_dir: Option<PathBuf> = runtime.clone().or_else(|| {
        match spec.env.iter().rev().find(|(k, _)| k == "XDG_RUNTIME_DIR") {
            Some((_, v)) => v.clone().map(PathBuf::from),
            None => std::env::var_os("XDG_RUNTIME_DIR").map(PathBuf::from),
        }
    });
    #[cfg(not(target_os = "linux"))]
    let runtime_dir: Option<PathBuf> = None;
    let mut progress = watched.filter(|_| cfg!(target_os = "linux")).map(|files| {
        // The servers of this program's binary: other toolchains' servers in the same runtime
        // directory serve other runs.
        let exe = std::fs::canonicalize(&spec.program).ok();
        Progress::new(pid, runtime_dir, exe, files, spec.stall_after)
    });
    // Three samples at least within the stall limit.
    let sample_every = STALL_SAMPLE.min(spec.stall_after / 3);
    let watchdog = std::thread::spawn(move || {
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
    let _ = done_tx.send(());
    let _ = watchdog.join();
    // Make sure nothing the program left behind in its group keeps running.
    kill_group(pid);
    #[cfg(target_os = "linux")]
    if let (Some(dir), Some(u)) = (&runtime, &used) {
        crate::tree::end(&dir.join("slean"), &u.groups);
        let _ = std::fs::remove_dir_all(dir);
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
        usage: Usage {
            wall_s: wall.as_secs_f64(),
            user_s,
            sys_s,
            max_rss_kb,
            major_faults,
            instructions,
            cycles,
            load1,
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

    /// Tests that run processes hold this lock: the run-wide deadline is global.
    static PROCESS_TESTS: Mutex<()> = Mutex::new(());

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
        let _l = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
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
        let _l = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("slean-oracle-stall-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let stacks = dir.join(TIMEOUT_STACKS_FILE);
        let _ = std::fs::remove_file(&stacks);
        let sh = |script: &str, timeout_s: u64| {
            // A runtime directory of its own: no session server's CPU time counts for it.
            let mut spec = Spec::new("sh", &dir)
                .args(["-c", script])
                .env("XDG_RUNTIME_DIR", dir.join("run"))
                .timeout(Duration::from_secs(timeout_s));
            spec.stall_after = Duration::from_secs(3);
            spec
        };
        let log = dir.join("log");
        // A monitor that wakes twice a second, like Lake's, beside threads that wait for each other.
        let monitored = "while :; do sleep 0.5; done & sleep 60";
        for still in ["sleep 60", monitored] {
            let o = run(&sh(still, 30), &log).unwrap();
            assert_eq!(o.exit, Exit::Deadlock, "{still}");
        }
        let o = run(&sh("sleep 60", 30), &log).unwrap();
        assert_eq!(o.exit, Exit::Deadlock);
        assert!(o.usage.wall_s < 15.0, "{}", o.usage.wall_s);
        if Command::new("eu-stack").arg("--version").output().is_ok() {
            let text = std::fs::read_to_string(&stacks).unwrap_or_default();
            assert!(text.contains("sleep"), "{text}");
        }
        assert_eq!(
            run(&sh("while :; do :; done", 8), &log).unwrap().exit,
            Exit::Timeout
        );
        assert_eq!(
            run(&sh("while :; do echo x; sleep 1; done", 8), &log)
                .unwrap()
                .exit,
            Exit::Timeout
        );
        assert_eq!(
            run_checked(&sh("sleep 6", 30), &log, "a setup step")
                .unwrap()
                .exit,
            Exit::Code(0)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR89: a served run's session servers are the processes leading their own group
    /// whose `--slean-session-server` socket lies in its runtime directory, of its program's
    /// binary when that is known (positive controls: another directory or another binary finds
    /// none).
    #[test]
    fn a_runs_session_servers_are_found_by_their_socket() {
        if !cfg!(target_os = "linux") {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-oracle-servers-{}", std::process::id()));
        let sock = dir.join("slean/session-1.sock");
        let mut c = Command::new("sh");
        c.args(["-c", "sleep 30; true", "server"])
            .arg("--slean-session-server")
            .arg(&sock);
        #[cfg(unix)]
        c.process_group(0);
        let mut child = c.spawn().unwrap();
        let pid = child.id() as i32;
        std::thread::sleep(Duration::from_millis(200));
        let exe = std::fs::read_link(format!("/proc/{pid}/exe")).unwrap();
        let rows = crate::tree::scan();
        assert!(servers_under(&rows, &dir, None).contains(&pid));
        assert!(servers_under(&rows, &dir, Some(&exe)).contains(&pid));
        assert!(!servers_under(&rows, &dir, Some(Path::new("/nonexistent/lean"))).contains(&pid));
        assert!(!servers_under(&rows, &dir.join("elsewhere"), None).contains(&pid));
        let _ = child.kill();
        let _ = child.wait();
    }

    /// spec 040 FR57: a program past the memory limit, or a child of its, has its group killed and
    /// reports so (positive control: the same under a generous limit exits normally).
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_past_the_memory_limit_is_killed() {
        let _l = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir().join(format!("slean-oracle-mem-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // The program itself, or a child of what is started, as under `perf stat`.
        // (`true` last: a shell becomes its last command.)
        let large = "x=$(head -c 60000000 /dev/zero | tr '\\0' x); sleep 4; true";
        let child = format!("sh -c \"{large}\"; true");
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
        let _lock = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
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
        let _lock = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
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

    /// spec 004 FR2: the run-wide deadline (the gate's check-pass budget) kills a process still
    /// running at it, and nothing starts after it; both count as timed out.
    #[test]
    fn a_deadline_stops_processes() {
        let _lock = PROCESS_TESTS.lock().unwrap_or_else(|e| e.into_inner());
        let dir = std::env::temp_dir();
        let log = dir.join(format!("slean-oracle-deadline-{}.log", std::process::id()));
        set_deadline(Some(Instant::now() + Duration::from_millis(300)));
        let o = run(&Spec::new("/bin/sleep", &dir).arg("10"), &log).unwrap();
        assert_eq!(o.exit, Exit::Timeout);
        assert!(o.usage.wall_s < 5.0, "{:?}", o.usage);
        // Past the deadline: not started at all.
        let t = Instant::now();
        let o = run(&Spec::new("/usr/bin/true", &dir), &log).unwrap();
        assert_eq!(o.exit, Exit::Timeout);
        assert!(t.elapsed() < Duration::from_millis(100));
        set_deadline(None);
        let o = run(&Spec::new("/usr/bin/true", &dir), &log).unwrap();
        assert_eq!(o.exit, Exit::Code(0));
        let _ = std::fs::remove_file(&log);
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
/// processes, shells last, 80 lines each; empty without eu-stack or off Linux), so that a hang
/// names its spinning frame (runtime, Dec 15: a rare 99%-CPU hang of a test could not be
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
        let text = String::from_utf8_lossy(&o.stdout);
        out.push_str(&text.lines().take(80).collect::<Vec<_>>().join("\n"));
        out.push('\n');
    }
    out
}

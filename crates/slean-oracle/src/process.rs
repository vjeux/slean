//! Running one process: a timeout that kills its whole process group, its output captured to
//! a file, and its resource usage (wall time, CPU time, peak RSS and major faults from
//! `wait4`, and optionally retired instructions from `perf stat`).
//!
//! Adapted from lean-bench's `runner/src/measure.rs` (https://github.com/vjeux/lean-bench,
//! Apache-2.0, Copyright 2026 Christopher Chedeau).

use serde::{Deserialize, Serialize};
use std::ffi::OsString;
use std::fs::File;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Process groups of the programs running now, so that a signal to the oracle stops them.
static RUNNING: Mutex<Vec<libc::pid_t>> = Mutex::new(Vec::new());

extern "C" fn on_signal(sig: libc::c_int) {
    // SAFETY: kill and _exit are async-signal-safe; try_lock does not block.
    unsafe {
        if let Ok(groups) = RUNNING.try_lock() {
            for &pgid in groups.iter() {
                libc::kill(-pgid, libc::SIGKILL);
            }
        }
        libc::_exit(128 + sig);
    }
}

/// Makes SIGINT, SIGTERM and SIGHUP stop the running programs along with the oracle.
pub fn install_signal_handlers() {
    for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
        // SAFETY: installs a handler that only calls async-signal-safe functions.
        unsafe {
            libc::signal(sig, on_signal as *const () as libc::sighandler_t);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Exit {
    Code(i32),
    Signal(i32),
    Timeout,
}

impl Exit {
    pub fn code(&self) -> Option<i32> {
        match self {
            Exit::Code(c) => Some(*c),
            _ => None,
        }
    }
}

impl std::fmt::Display for Exit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Exit::Code(c) => write!(f, "exit code {c}"),
            Exit::Signal(s) => write!(f, "killed by signal {s}"),
            Exit::Timeout => write!(f, "timed out"),
        }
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
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Outcome {
    pub exit: Exit,
    pub usage: Usage,
}

/// How to run a program.
pub struct Spec {
    pub program: PathBuf,
    pub args: Vec<OsString>,
    pub cwd: PathBuf,
    /// Variables to set (`Some`) or remove (`None`), on top of the oracle's environment.
    pub env: Vec<(OsString, Option<OsString>)>,
    pub timeout: Duration,
    /// Soft limit of the stack size in bytes (`ulimit -S -s`), if any.
    pub stack_limit: Option<u64>,
    /// Count instructions and cycles with `perf stat -e instructions:u,cycles:u`.
    pub perf: bool,
    /// Run with this file as `/etc/hosts`: in a new user namespace (with the same user id) and
    /// mount namespace, where it is bind-mounted over `/etc/hosts`.
    pub hosts_file: Option<PathBuf>,
}

impl Spec {
    pub fn new(program: impl Into<PathBuf>, cwd: impl Into<PathBuf>) -> Spec {
        Spec {
            program: program.into(),
            args: vec![],
            cwd: cwd.into(),
            env: vec![],
            timeout: Duration::from_secs(3600),
            stack_limit: None,
            perf: false,
            hosts_file: None,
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

fn tv(t: libc::timeval) -> f64 {
    t.tv_sec as f64 + t.tv_usec as f64 / 1e6
}

/// Runs `spec` with stdin closed and stdout and stderr both written to `log` (like
/// `> log 2>&1`), in its own process group so that a timeout kills the whole tree.
pub fn run(spec: &Spec, log: &Path) -> Result<Outcome, String> {
    let out = File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let err = out.try_clone().map_err(|e| e.to_string())?;
    run_with(spec, out, err, &log.with_extension("perf"))
}

/// Like [`run`], with stdout written to `out` and stderr to `err`.
pub fn run_split(spec: &Spec, out: &Path, err: &Path) -> Result<Outcome, String> {
    let o = File::create(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let e = File::create(err).map_err(|e| format!("{}: {e}", err.display()))?;
    run_with(spec, o, e, &err.with_extension("perf"))
}

fn run_with(spec: &Spec, out: File, err: File, perf_file: &Path) -> Result<Outcome, String> {
    let mut cmd = if spec.perf {
        let mut c = Command::new("perf");
        c.arg("stat")
            .arg("-x,")
            .arg("-e")
            .arg("instructions:u,cycles:u")
            .arg("-o")
            .arg(perf_file)
            .arg("--")
            .arg(&spec.program)
            .args(&spec.args);
        c
    } else {
        let mut c = Command::new(&spec.program);
        c.args(&spec.args);
        c
    };
    cmd.current_dir(&spec.cwd)
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(err)
        .process_group(0);
    for (k, v) in &spec.env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    if let Some(limit) = spec.stack_limit {
        // SAFETY: setrlimit is async-signal-safe and touches no memory of the parent.
        unsafe {
            cmd.pre_exec(move || {
                let mut rl: libc::rlimit = std::mem::zeroed();
                if libc::getrlimit(libc::RLIMIT_STACK, &mut rl) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                rl.rlim_cur = if rl.rlim_max == libc::RLIM_INFINITY {
                    limit as libc::rlim_t
                } else {
                    (limit as libc::rlim_t).min(rl.rlim_max)
                };
                if libc::setrlimit(libc::RLIMIT_STACK, &rl) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    if let Some(hosts) = &spec.hosts_file {
        use std::os::unix::ffi::OsStrExt;
        let hosts = std::ffi::CString::new(hosts.as_os_str().as_bytes())
            .map_err(|_| "a hosts file path with a NUL byte".to_string())?;
        // SAFETY: getuid/getgid cannot fail.
        let (uid, gid) = unsafe { (libc::getuid(), libc::getgid()) };
        // Prepared before fork: the child only makes system calls.
        let uid_map = format!("{uid} {uid} 1");
        let gid_map = format!("{gid} {gid} 1");
        // SAFETY: the closure only calls async-signal-safe functions (unshare, open, write,
        // close, mount) on memory allocated before the fork.
        unsafe {
            cmd.pre_exec(move || {
                let fail = || Err(std::io::Error::last_os_error());
                if libc::unshare(libc::CLONE_NEWUSER | libc::CLONE_NEWNS) != 0 {
                    return fail();
                }
                for (path, text) in [
                    (c"/proc/self/setgroups", "deny"),
                    (c"/proc/self/uid_map", uid_map.as_str()),
                    (c"/proc/self/gid_map", gid_map.as_str()),
                ] {
                    let fd = libc::open(path.as_ptr(), libc::O_WRONLY);
                    if fd < 0 {
                        return fail();
                    }
                    let n = libc::write(fd, text.as_ptr().cast(), text.len());
                    libc::close(fd);
                    if n != text.len() as isize {
                        return fail();
                    }
                }
                let none = std::ptr::null();
                if libc::mount(
                    none,
                    c"/".as_ptr(),
                    none,
                    libc::MS_REC | libc::MS_PRIVATE,
                    none.cast(),
                ) != 0
                {
                    return fail();
                }
                if libc::mount(
                    hosts.as_ptr(),
                    c"/etc/hosts".as_ptr(),
                    none,
                    libc::MS_BIND,
                    none.cast(),
                ) != 0
                {
                    return fail();
                }
                Ok(())
            });
        }
    }
    let load1 = crate::machine::load_average();
    let start = Instant::now();
    let child = cmd
        .spawn()
        .map_err(|e| format!("cannot start {}: {e}", spec.display()))?;
    let pid = child.id() as libc::pid_t;
    RUNNING.lock().unwrap().push(pid);
    let (done_tx, done_rx) = mpsc::channel::<()>();
    let (fired_tx, fired_rx) = mpsc::channel::<()>();
    let timeout = spec.timeout;
    let watchdog = std::thread::spawn(move || {
        if let Err(mpsc::RecvTimeoutError::Timeout) = done_rx.recv_timeout(timeout) {
            let _ = fired_tx.send(());
            // SAFETY: plain syscall; the group is the child's own (process_group(0)).
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
            }
        }
    });
    let mut status: libc::c_int = 0;
    // SAFETY: rusage is plain old data.
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        // SAFETY: valid pointers to locals.
        let r = unsafe { libc::wait4(pid, &mut status, 0, &mut ru) };
        if r == pid {
            break;
        }
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::Interrupted {
            RUNNING.lock().unwrap().retain(|&p| p != pid);
            return Err(format!("wait4: {e}"));
        }
    }
    let wall = start.elapsed();
    let _ = done_tx.send(());
    let _ = watchdog.join();
    // The child is reaped; dropping the handle neither waits nor kills.
    drop(child);
    // Make sure nothing the program left behind in its group keeps running.
    // SAFETY: plain syscall on the (now leaderless) process group.
    unsafe {
        libc::kill(-pid, libc::SIGKILL);
    }
    RUNNING.lock().unwrap().retain(|&p| p != pid);
    let exit = if fired_rx.try_recv().is_ok() {
        Exit::Timeout
    } else if libc::WIFEXITED(status) {
        Exit::Code(libc::WEXITSTATUS(status))
    } else if libc::WIFSIGNALED(status) {
        Exit::Signal(libc::WTERMSIG(status))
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
    if spec.perf && instructions.is_none() && exit != Exit::Timeout {
        return Err(format!(
            "perf stat gave no instruction count for {}",
            spec.display()
        ));
    }
    Ok(Outcome {
        exit,
        usage: Usage {
            wall_s: wall.as_secs_f64(),
            user_s: tv(ru.ru_utime),
            sys_s: tv(ru.ru_stime),
            max_rss_kb: ru.ru_maxrss as u64,
            major_faults: ru.ru_majflt as u64,
            instructions,
            cycles,
            load1,
        },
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
/// fails. For setup steps (git, lake), not for measured runs.
pub fn run_checked(spec: &Spec, log: &Path, what: &str) -> Result<Outcome, String> {
    let o = run(spec, log)?;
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
        let o = run(&Spec::new("/bin/false", &dir), &log).unwrap();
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
}

//! spec 040 FR86: the slean side of the module corpora (`mathlib-modules`, `lean-modules`) runs its
//! modules in `lean --lake-worker` processes (spec 031 FR66: what slean's `lake build` runs its
//! modules in), long-lived processes that keep what earlier runs imported, instead of a new `lean`
//! per module. Every Mathlib module has an import set of its own, so a new process maps and
//! faults in thousands of region files again (Dec 17: the slean side's system time was 10.7× the
//! reference's, 40,232 s against 3,758 s over the 8,713 modules; one module imported cold took
//! 2.2 s, 2.15 s of it in the kernel, and 1.3 s with its imports in memory). A module's command line
//! goes to an idle worker of the same program, environment and directory as one JSON line (the
//! protocol of slean-driver's lake_worker.rs), and its exit code and output come back. A worker
//! that declines the module (a plugin, a process-wide option), dies, answers what is no answer, or
//! outlives the module's timeout or memory cap leaves the module to a `lean` of its own, as
//! before: the caller runs it.

use crate::process::{Exit, Outcome, Spec, Usage};
use crate::tree::{children_by_parent, ticks_per_second, times};
use std::collections::HashMap;
use std::ffi::OsString;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Condvar, Mutex, mpsc};
use std::time::{Duration, Instant};

/// How long a new worker may take to say it is `ready`.
const READY_TIMEOUT: Duration = Duration::from_secs(120);

struct Worker {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    pid: i32,
}

impl Worker {
    /// Ends a worker that may be stuck: its process group killed.
    fn kill(mut self) {
        crate::process::kill_group(self.pid);
        let _ = self.child.wait();
        crate::process::forget_running(self.pid);
    }

    /// Ends a worker between requests: its input closed (it ends at the end of it), then waited
    /// for, or killed when it does not end within a few seconds.
    fn finish(mut self) {
        drop(self.stdin.take());
        let until = Instant::now() + Duration::from_secs(10);
        while Instant::now() < until {
            if let Ok(Some(_)) = self.child.try_wait() {
                crate::process::forget_running(self.pid);
                return;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        self.kill();
    }
}

type Env = Vec<(OsString, Option<OsString>)>;

struct Pool {
    /// The program, environment and directory the workers run with: the first request's.
    with: Option<(PathBuf, Env, PathBuf)>,
    idle: Vec<Worker>,
    started: usize,
    next_id: u64,
    /// A worker failed to start (a `lean` without `--lake-worker`): none are tried again.
    unavailable: bool,
}

static POOL: Mutex<Pool> = Mutex::new(Pool {
    with: None,
    idle: Vec::new(),
    started: 0,
    next_id: 0,
    unavailable: false,
});
static IDLE: Condvar = Condvar::new();

/// The least memory (MiB) a worker retires past: a Mathlib module's run leaves about 1.2 GiB in a
/// worker (Dec 18, the full run), so a smaller budget retires it after about one module and the
/// reuse it exists for disappears (that run's workers had 1.5 GiB on a box with 67 GB free, and the
/// 8,713 modules took as long as in processes of their own).
const MIN_BUDGET_MIB: u64 = 3072;

/// The most memory (MiB) a worker grows to before it retires.
const MAX_BUDGET_MIB: u64 = 6144;

/// spec 040 FR86: how many workers run (at most `jobs`) and the memory (MiB) past which each
/// retires after its run (`lean --lake-worker <MiB>`): half of the memory available now, shared,
/// each worker getting at least [`MIN_BUDGET_MIB`] (fewer workers than `jobs` when it cannot) and
/// at most [`MAX_BUDGET_MIB`].
pub fn plan(jobs: usize) -> (usize, u64) {
    plan_for(jobs, crate::room::all() / crate::room::MIB)
}

/// [`plan`] for `avail_mib` of available memory.
pub fn plan_for(jobs: usize, avail_mib: u64) -> (usize, u64) {
    let jobs = jobs.max(1) as u64;
    let half = avail_mib / 2;
    let each = (half / jobs).clamp(MIN_BUDGET_MIB, MAX_BUDGET_MIB);
    let workers = (half / each).clamp(1, jobs);
    (workers as usize, each)
}

/// The plan of this process's workers, made once (the first module's run).
static PLAN: std::sync::OnceLock<(usize, u64)> = std::sync::OnceLock::new();

/// Runs `spec` in a worker (as many and as large as [`plan`] gives for `jobs`), its standard
/// output written to `out` and its error to `err`, as [`crate::process::run_split`] would; `None`
/// when no worker ran it (declined, broken, timed out, or a spec a worker cannot run: `perf`, a
/// stack limit, a private `/etc/hosts`): the caller runs it in a process of its own. The worker's
/// own messages go to `log`.
pub fn run(
    spec: &Spec,
    out: &Path,
    err: &Path,
    jobs: usize,
    log: &Path,
) -> Option<Result<Outcome, String>> {
    let (limit, budget_mib) = *PLAN.get_or_init(|| plan(jobs));
    if spec.perf || spec.stack_limit.is_some() || spec.hosts_file.is_some() {
        return None;
    }
    let (worker, id) = checkout(spec, limit, budget_mib, log)?;
    let args: Vec<String> = spec
        .args
        .iter()
        .map(|a| a.to_string_lossy().to_string())
        .collect();
    let req = request(id, &args, &spec.cwd.to_string_lossy());
    match exchange(worker, &req, id, spec.timeout, spec.max_rss_kb) {
        Done::Ran {
            worker,
            exit,
            stdout,
            stderr,
            retire,
            usage,
        } => {
            let wrote = std::fs::write(out, &stdout)
                .and_then(|()| std::fs::write(err, &stderr))
                .map_err(|e| format!("{}: {e}", out.display()));
            if retire {
                worker.finish();
                lost();
            } else {
                checkin(worker);
            }
            // (a crash ends the worker, and with it whatever ran there: the caller runs it again by itself)
            Some(wrote.map(|()| Outcome {
                exit: Exit::Code(exit),
                usage,
                crashed: false,
            }))
        }
        Done::Declined(worker) => {
            checkin(worker);
            None
        }
        Done::Lost => {
            lost();
            None
        }
    }
}

fn checkout(spec: &Spec, limit: usize, budget_mib: u64, log: &Path) -> Option<(Worker, u64)> {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    if pool.unavailable {
        return None;
    }
    let with = (spec.program.clone(), spec.env.clone(), spec.cwd.clone());
    match &pool.with {
        Some(w) if *w != with => return None,
        Some(_) => {}
        None => pool.with = Some(with),
    }
    loop {
        pool.next_id += 1;
        let id = pool.next_id;
        if let Some(w) = pool.idle.pop() {
            return Some((w, id));
        }
        if pool.started < limit.max(1) {
            pool.started += 1;
            drop(pool);
            return match start(spec, budget_mib, 1, log) {
                Some(w) => Some((w, id)),
                None => {
                    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
                    pool.unavailable = true;
                    pool.started = pool.started.saturating_sub(1);
                    IDLE.notify_all();
                    None
                }
            };
        }
        pool = IDLE.wait(pool).unwrap_or_else(|e| e.into_inner());
    }
}

fn checkin(w: Worker) {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.idle.push(w);
    IDLE.notify_one();
}

fn lost() {
    let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
    pool.started = pool.started.saturating_sub(1);
    IDLE.notify_one();
}

/// Ends every idle worker (the end of a corpus run): none outlives the run that started it.
pub fn shutdown() {
    let idle = {
        let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
        pool.started = pool.started.saturating_sub(pool.idle.len());
        std::mem::take(&mut pool.idle)
    };
    for w in idle {
        w.finish();
    }
}

/// Starts `lean --lake-worker <MiB> <N>` with the spec's program, environment and directory, through
/// the exec helper (spec 040 FR57: it dies with the oracle), and waits for its `ready`.
fn start(spec: &Spec, budget_mib: u64, at_once: usize, log: &Path) -> Option<Worker> {
    let budget = budget_mib.to_string();
    let mut cmd = if crate::process::helper_ready() {
        let mut c = Command::new(crate::process::self_exe().ok()?);
        c.arg(crate::process::EXEC_HELPER)
            .arg("--die-with")
            .arg(std::process::id().to_string())
            .arg("--")
            .arg(&spec.program);
        c
    } else {
        Command::new(&spec.program)
    };
    cmd.arg("--lake-worker")
        .arg(&budget)
        .arg(at_once.to_string())
        .current_dir(&spec.cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    if let Some(dir) = log.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    cmd.stderr(
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(log)
            .map(Stdio::from)
            .unwrap_or_else(|_| Stdio::null()),
    );
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut cmd, 0);
    for (k, v) in &spec.env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    let mut child = cmd.spawn().ok()?;
    let pid = child.id() as i32;
    crate::process::note_running(pid);
    let stdin = child.stdin.take();
    let stdout = child.stdout.take().map(BufReader::new);
    let (Some(stdin), Some(mut stdout)) = (stdin, stdout) else {
        crate::process::kill_group(pid);
        let _ = child.wait();
        crate::process::forget_running(pid);
        return None;
    };
    // The `ready` line, within READY_TIMEOUT (a watchdog kills the worker otherwise).
    let (tx, rx) = mpsc::channel::<()>();
    let watchdog = slean_base::thread::spawn(move || {
        if rx.recv_timeout(READY_TIMEOUT).is_err() {
            crate::process::kill_group(pid);
        }
    });
    let mut ready = String::new();
    let ok = matches!(stdout.read_line(&mut ready), Ok(n) if n > 0) && ready.trim_end() == "ready";
    let _ = tx.send(());
    let _ = watchdog.join();
    let w = Worker {
        child,
        stdin: Some(stdin),
        stdout,
        pid,
    };
    if !ok {
        w.kill();
        return None;
    }
    Some(w)
}

/// A request line of slean-driver's lake_worker.rs protocol: the module's command line (without
/// the program's name) and directory; no variables of its own (the worker's are the spec's).
pub fn request(id: u64, args: &[String], cwd: &str) -> String {
    serde_json::json!({"id": id, "argv": args, "cwd": cwd, "env": []}).to_string()
}

/// A worker's answer line.
#[derive(Debug, PartialEq, Eq)]
pub enum Answer {
    Ran {
        exit: i32,
        stdout: usize,
        stderr: usize,
        retire: bool,
        /// The run's peak resident set (KiB): the run child's VmHWM at its end, the worker's
        /// imported pages it touched included (spec 031 FR66).
        peak_kb: Option<u64>,
    },
    /// Why it isn't run there.
    Declined(String),
}

/// The answer `line` gives to request `id`, if it is one.
pub fn answer(line: &str, id: u64) -> Option<Answer> {
    any_answer(line).filter(|(to, _)| *to == id).map(|(_, a)| a)
}

/// The request that `line` answers, and the answer.
fn any_answer(line: &str) -> Option<(u64, Answer)> {
    let v: serde_json::Value = serde_json::from_str(line).ok()?;
    let id = v.get("id")?.as_u64()?;
    if let Some(why) = v.get("declined") {
        let why = why.as_str().unwrap_or_default().to_string();
        return Some((id, Answer::Declined(why)));
    }
    let len = |k: &str| v.get(k)?.as_u64().map(|n| n as usize);
    let ran = Answer::Ran {
        exit: i32::try_from(v.get("exit")?.as_i64()?).ok()?,
        stdout: len("stdout")?,
        stderr: len("stderr")?,
        retire: v.get("retire").and_then(serde_json::Value::as_bool) == Some(true),
        peak_kb: v.get("peak").and_then(serde_json::Value::as_u64),
    };
    Some((id, ran))
}

/// What a session of [`Alone`]'s says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// Its exit code, and what it wrote: its standard output, then its standard error.
    Ran { exit: i32, output: String },
    /// It isn't run there, and why: its `lean` wants a process of its own.
    Apart(String),
    /// The process ended, or took too long, before it answered.
    Lost,
}

/// spec 040 FR133: a worker of the caller's own, which retires for nothing: every session that's asked of it runs in one process, up to so many at a time.
pub struct Alone {
    worker: Option<Worker>,
    cwd: String,
    timeout: Duration,
    next_id: u64,
}

impl Alone {
    /// Starts it with the program, the environment and the directory of `spec`, for `at_once` sessions at a time. Its own messages go to `log`.
    pub fn start(spec: &Spec, at_once: usize, log: &Path) -> Result<Alone, String> {
        // (more than any machine has)
        const NO_BUDGET: u64 = 1 << 30;
        let worker = start(spec, NO_BUDGET, at_once, log)
            .ok_or_else(|| format!("{} --lake-worker doesn't start", spec.program.display()))?;
        Ok(Alone {
            worker: Some(worker),
            cwd: spec.cwd.to_string_lossy().into_owned(),
            timeout: spec.timeout,
            next_id: 0,
        })
    }

    /// Runs `lean` with each of these command lines, begun in their order, and waits for all of them: what each says.
    pub fn ask(&mut self, runs: Vec<Vec<String>>) -> Vec<Said> {
        let mut said = vec![Said::Lost; runs.len()];
        let Some(mut worker) = self.worker.take() else {
            return said;
        };
        let (Some(mut stdin), first) = (worker.stdin.take(), self.next_id) else {
            return said;
        };
        self.next_id += runs.len() as u64;
        let line = |(id, args): (u64, &Vec<String>)| request(id, args, &self.cwd);
        let lines: Vec<String> = (first..).zip(&runs).map(line).collect();
        // (written beside the reading: the worker reads no more than it runs, and its answers wait for a reader, too)
        let writer = slean_base::thread::spawn(move || {
            let written = lines.iter().try_for_each(|l| writeln!(stdin, "{l}"));
            written.and_then(|()| stdin.flush()).ok().map(|()| stdin)
        });
        let (pid, timeout) = (worker.pid, self.timeout);
        let (done, ended) = mpsc::channel::<()>();
        let watchdog = slean_base::thread::spawn(move || {
            if ended.recv_timeout(timeout) == Err(mpsc::RecvTimeoutError::Timeout) {
                crate::process::kill_group(pid);
            }
        });
        let mut one = || -> Option<()> {
            let mut line = String::new();
            worker.stdout.read_line(&mut line).ok()?;
            let (id, answer) = any_answer(line.trim_end())?;
            let its = said.get_mut(usize::try_from(id.checked_sub(first)?).ok()?)?;
            *its = match answer {
                Answer::Declined(why) => Said::Apart(why),
                Answer::Ran {
                    exit,
                    stdout,
                    stderr,
                    ..
                } => {
                    let mut wrote = vec![0; stdout + stderr];
                    worker.stdout.read_exact(&mut wrote).ok()?;
                    let output = String::from_utf8_lossy(&wrote).into_owned();
                    Said::Ran { exit, output }
                }
            };
            Some(())
        };
        let all = (0..runs.len()).all(|_| one().is_some());
        let _ = done.send(());
        let _ = watchdog.join();
        if !all {
            worker.kill();
            let _ = writer.join();
            return said;
        }
        worker.stdin = writer.join().ok().flatten();
        self.worker = Some(worker);
        said
    }

    /// Ends it.
    pub fn finish(mut self) {
        if let Some(worker) = self.worker.take() {
            worker.finish();
        }
    }
}

/// The largest resident set (KiB) among `pid` and its children: a worker runs each module in a
/// child it forks (spec 031 FR66), whose resident set is the module's (imported pages included), and
/// `perf stat` what it counts.
pub fn family_rss_kb(pid: i32) -> Option<u64> {
    let rss = |p: i32| {
        std::fs::read_to_string(format!("/proc/{p}/status"))
            .ok()
            .as_deref()
            .and_then(crate::process::rss_kb_of)
    };
    children_of(pid)
        .into_iter()
        .map(rss)
        .fold(rss(pid), Option::max)
}

/// The pids of `pid`'s children, from one scan of `/proc` shared by every worker's watchdog and
/// made at most once a second (kernels without CONFIG_PROC_CHILDREN have no
/// `/proc/<pid>/task/*/children`, so children are found by their parent).
fn children_of(pid: i32) -> Vec<i32> {
    type Scan = Option<(Instant, HashMap<i32, Vec<i32>>)>;
    static SCAN: Mutex<Scan> = Mutex::new(None);
    let mut s = SCAN.lock().unwrap_or_else(|e| e.into_inner());
    if s.as_ref()
        .is_none_or(|(at, _)| at.elapsed() >= Duration::from_secs(1))
    {
        *s = Some((Instant::now(), children_by_parent()));
    }
    s.as_ref()
        .and_then(|(_, m)| m.get(&pid).cloned())
        .unwrap_or_default()
}

enum Done {
    Ran {
        worker: Worker,
        exit: i32,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
        retire: bool,
        usage: Usage,
    },
    Declined(Worker),
    /// The worker is gone (killed, died, or answered nonsense).
    Lost,
}

/// One request and its answer. The usage of a run is the worker's CPU time and major faults
/// during it (its run child's included, once waited for); its `max_rss_kb` the run child's peak
/// resident set (the answer's `peak`). The memory cap holds for the largest of the worker and its
/// children.
fn exchange(mut w: Worker, req: &str, id: u64, timeout: Duration, max_rss_kb: u64) -> Done {
    let pid = w.pid;
    let before = times(pid);
    let load1 = crate::machine::load_average();
    let machine = crate::machine::Moment::now();
    let start = Instant::now();
    let (done_tx, done_rx) = mpsc::channel::<()>();
    let (fired_tx, fired_rx) = mpsc::channel::<()>();
    let watchdog = slean_base::thread::spawn(move || {
        let started = Instant::now();
        loop {
            let left = timeout.saturating_sub(started.elapsed());
            if left.is_zero() {
                let _ = fired_tx.send(());
                crate::process::kill_group(pid);
                return;
            }
            match done_rx.recv_timeout(left.min(Duration::from_millis(500))) {
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                _ => return,
            }
            if family_rss_kb(pid).is_some_and(|r| r > max_rss_kb) {
                let _ = fired_tx.send(());
                crate::process::kill_group(pid);
                return;
            }
        }
    });
    let answered = (|| -> Option<(Answer, Vec<u8>, Vec<u8>)> {
        let stdin = w.stdin.as_mut()?;
        writeln!(stdin, "{req}").ok()?;
        stdin.flush().ok()?;
        let mut line = String::new();
        if !matches!(w.stdout.read_line(&mut line), Ok(n) if n > 0) {
            return None;
        }
        let a = answer(line.trim_end(), id)?;
        let (mut out, mut err) = (vec![], vec![]);
        if let Answer::Ran { stdout, stderr, .. } = a {
            out.resize(stdout, 0);
            err.resize(stderr, 0);
            w.stdout.read_exact(&mut out).ok()?;
            w.stdout.read_exact(&mut err).ok()?;
        }
        Some((a, out, err))
    })();
    let wall = start.elapsed();
    let _ = done_tx.send(());
    let _ = watchdog.join();
    let fired = fired_rx.try_recv().is_ok();
    match answered {
        Some((
            Answer::Ran {
                exit,
                retire,
                peak_kb,
                ..
            },
            stdout,
            stderr,
        )) if !fired => {
            let after = times(pid);
            let tps = ticks_per_second();
            let user_s = after.user_ticks.saturating_sub(before.user_ticks) as f64 / tps;
            let sys_s = after.sys_ticks.saturating_sub(before.sys_ticks) as f64 / tps;
            // The run child's peak, else (a worker before it was reported) the worker's resident set.
            let rss = peak_kb.unwrap_or_else(|| {
                std::fs::read_to_string(format!("/proc/{pid}/status"))
                    .ok()
                    .as_deref()
                    .and_then(crate::process::rss_kb_of)
                    .unwrap_or(0)
            });
            let usage = Usage {
                wall_s: wall.as_secs_f64(),
                user_s,
                sys_s,
                max_rss_kb: rss,
                major_faults: after.major_faults.saturating_sub(before.major_faults),
                instructions: None,
                cycles: None,
                load1,
                others: machine.others(crate::machine::Moment::now(), user_s + sys_s),
                pss_anon_kb: None,
            };
            Done::Ran {
                worker: w,
                exit,
                stdout,
                stderr,
                retire,
                usage,
            }
        }
        Some((Answer::Declined(_), _, _)) if !fired => Done::Declined(w),
        _ => {
            w.kill();
            Done::Lost
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::{Times, times_of};

    /// spec 040 FR86: the request and answer lines of slean-driver's lake_worker.rs protocol; an
    /// answer to another request, a malformed one, or one with a negative length is no answer
    /// (positive controls).
    #[test]
    fn lake_worker_lines_are_read_and_written() {
        let r: serde_json::Value = serde_json::from_str(&request(
            7,
            &["A.lean".into(), "-o".into(), "A.olean".into()],
            "/w",
        ))
        .unwrap();
        assert_eq!(r["id"], 7);
        assert_eq!(r["argv"][2], "A.olean");
        assert_eq!(r["cwd"], "/w");
        assert_eq!(r["env"].as_array().map(Vec::len), Some(0));
        assert_eq!(
            answer(
                r#"{"id": 7, "exit": 1, "stdout": 12, "stderr": 0, "retire": true}"#,
                7
            ),
            Some(Answer::Ran {
                exit: 1,
                stdout: 12,
                stderr: 0,
                retire: true,
                peak_kb: None,
            })
        );
        assert_eq!(
            answer(
                r#"{"id": 7, "exit": 0, "stdout": 0, "stderr": 0, "peak": 1234567}"#,
                7
            ),
            Some(Answer::Ran {
                exit: 0,
                stdout: 0,
                stderr: 0,
                retire: false,
                peak_kb: Some(1234567),
            })
        );
        assert_eq!(
            answer(r#"{"id": 7, "declined": "a plugin"}"#, 7),
            Some(Answer::Declined("a plugin".into()))
        );
        assert_eq!(
            answer(r#"{"id": 8, "exit": 0, "stdout": 0, "stderr": 0}"#, 7),
            None
        );
        assert_eq!(answer("ready", 7), None);
        assert_eq!(
            answer(r#"{"id": 7, "exit": 0, "stdout": -1, "stderr": 0}"#, 7),
            None
        );
    }

    /// spec 040 FR86: a worker's CPU time and major faults during a run, from `/proc/<pid>/stat`
    /// (its children's included; a command name with spaces and parentheses read past).
    #[test]
    fn worker_times_are_read_from_proc() {
        let stat = "123 (lean (x) y) S 1 1 1 0 -1 4194304 500 0 7 2 300 40 5 6 20 0 9 0";
        assert_eq!(
            times_of(stat),
            Some(Times {
                user_ticks: 305,
                sys_ticks: 46,
                major_faults: 9
            })
        );
        assert_eq!(times_of("123 (lean) S 1"), None);
        let own = times(std::process::id() as i32);
        assert!(own.user_ticks + own.sys_ticks < u64::MAX);
    }

    /// spec 040 FR86: workers get half the available memory, each at least 3 GiB (fewer workers
    /// than jobs when it cannot: a smaller budget retires a worker after about one Mathlib module)
    /// and at most 6 GiB; at least one worker even on a box with almost nothing free.
    #[test]
    fn workers_are_planned_to_stay_warm() {
        // 161 GiB free, 24 jobs: 24 workers of 3.4 GiB.
        assert_eq!(plan_for(24, 161 * 1024), (24, 3434));
        // 67 GiB free (Dec 18's full run): 11 workers of 3 GiB, not 24 of 1.4 GiB.
        assert_eq!(plan_for(24, 67 * 1024), (11, 3072));
        // Plenty free: capped at 6 GiB each, `jobs` workers.
        assert_eq!(plan_for(8, 1024 * 1024), (8, 6144));
        // Almost nothing: one worker.
        assert_eq!(plan_for(24, 1024), (1, 3072));
        assert_eq!(plan_for(0, 64 * 1024), (1, 6144));
    }

    /// spec 040 FR86: the memory cap reads a worker's children (its module runs): a child the test
    /// spawns is listed among its children, and the family's largest resident set is at least the
    /// process's own (positive controls).
    #[test]
    fn a_workers_children_are_found() {
        let mut child = std::process::Command::new("sleep")
            .arg("5")
            .spawn()
            .unwrap();
        let me = std::process::id() as i32;
        let mine = children_by_parent().remove(&me).unwrap_or_default();
        assert!(mine.contains(&(child.id() as i32)), "{mine:?}");
        let own = std::fs::read_to_string("/proc/self/status")
            .ok()
            .as_deref()
            .and_then(crate::process::rss_kb_of)
            .unwrap();
        assert!(family_rss_kb(me).unwrap() >= own / 2);
        let _ = child.kill();
        let _ = child.wait();
    }
}

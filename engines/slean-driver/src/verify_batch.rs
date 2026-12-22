//! `slean verify-batch`: many independent Lean files checked at once, each as `lean <file>` checks
//! it (spec 033).
//!
//! Each file has a worker process of its own (`--worker`), so that nothing one file's code does
//! reaches another's answer (FR2): it imports the file's header (`Lean.Elab.processHeaderCore`)
//! and elaborates its commands on that environment (`Lean.Elab.process`, the command loop `lean` runs
//! after the header) on a task of Lean's thread pool. A file's verdict is the one `lean <file>` gives:
//! its errors, and whether a declaration uses `sorry`; `--strict` adds the axioms and the kernel's
//! check of everything the file declared (slean-lean's `env::claims`, FR12). The worker takes a list of
//! files, checked in turn by one process, for the parent's second run of a file that crashed it.

use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_base::sync::{Arc, Mutex, OnceLock};
use slean_snapshot::batch::header_key;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

const USAGE: &str = "usage: slean verify-batch [IN.jsonl | -] [--out OUT.jsonl] [--jobs N] [--timeout-ms T]
                          [--forbid-axioms] [--kernel-replay] [--strict] [--memory-limit-mb M]

Checks many independent Lean files, each in a process of its own, so that its answer is the one it
gets alone. Input: one JSON object per line, {\"id\": ..., \"code\": \"<a Lean file>\"} or {\"id\": ..., \"path\": \"<file>\"}. Output: one
JSON line per input, in input order:
  {\"id\", \"ok\", \"errors\", \"sorry\", \"declarations\", \"axioms\", \"messages\": [{\"severity\", \"line\", \"column\", \"text\"}], \"elapsedMs\"}
where ok means no error and no declaration using `sorry`, and declarations are the names of what the
file declared: a file whose theorem is not among them did not declare it. A summary goes to stderr.

  --jobs N        files checked at once (default: the machine's parallelism), fewer where their
                  imports would not fit in memory; the first file of each header is checked
                  alone, to see what its import takes
  --timeout-ms T  fail a file still running after T ms, on top of the `maxHeartbeats` limit
  --forbid-axioms a file that declares anything resting on an axiom beyond propext,
                  Classical.choice and Quot.sound (its `axioms`, always reported) is not ok
  --kernel-replay check everything the file declares again with the kernel, from the imported
                  environment, whatever options or metaprograms added it: also an `example`, and a
                  theorem that a later command takes out of the environment
  --strict        --forbid-axioms and --kernel-replay
  --memory-limit-mb M  fail a file whose process's own memory, beyond what its import took, goes
                  over M MB
  --out F         write the results to F instead of stdout

--strict checks proofs. It does not say that a file proves what its text seems to say (a file can
change what `theorem` means), and it does not contain a hostile program: a file's code runs as you
(`#eval`, metaprograms) and can reach its checker's memory and your files. Check files you do not
trust in a sandbox, and compare what they prove with `lake comparator`.
A file that imports modules itself (`importModules`) and declares something on them is refused: what
it declared cannot be judged from its own imports.";

/// One input file.
struct Snippet {
    id: Json,
    code: String,
}

/// What the worker process runs: its files, its parallelism, and where its results go.
struct Job {
    snippets: Vec<Snippet>,
    jobs: usize,
    results: Vec<Option<Json>>,
}

static JOB: OnceLock<Mutex<Option<Job>>> = OnceLock::new();

/// `--forbid-axioms`: a file whose declarations use an axiom beyond the standard ones is not `ok`.
static FORBID_AXIOMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--kernel-replay`: each file's constants are checked again by the kernel (spec 033 FR9).
static KERNEL_REPLAY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--memory-limit-mb`, in KiB (0: none): a worker whose private memory (`RssAnon` plus `VmSwap`)
/// goes over it is stopped, and the file that took it there found as a crash's is (spec 033 FR11).
static MEMORY_LIMIT_KB: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Worker processes started (one for the batch, more after a crash or a limit).
static WORKERS: AtomicUsize = AtomicUsize::new(0);

/// `--timeout-ms` in a worker, in ms (0: none): a file still running after it is interrupted in
/// place (spec 033 FR7, [`watch_deadlines`]).
static WORKER_TIMEOUT_MS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How long after its wall-clock limit a file interrupted in place may take to stop (its
/// elaboration's next interrupt check, its tasks' end) before its worker is stopped (spec 033
/// FR7): a quarter of the limit, at least 2 s.
fn grace(timeout: std::time::Duration) -> std::time::Duration {
    (timeout / 4).max(std::time::Duration::from_secs(2))
}

/// A worker's running files: each one's index among the worker's files, when it started, its
/// session (whose interruption stops its elaboration and its tasks), and whether it was
/// interrupted for running past the limit (spec 033 FR7).
struct Running {
    files: Vec<(usize, Instant, Arc<slean_rt::session::Session>, bool)>,
}

static RUNNING: Mutex<Running> = Mutex::new(Running { files: Vec::new() });

/// spec 033 FR7: a worker's watch of its files' wall-clock limit: a file still running `timeout`
/// after it started has its session interrupted (`IO.checkCanceled` true in its elaboration and
/// its tasks), so that it stops at its next check and fails as a timeout, the worker going on with
/// the other files.
fn watch_deadlines(timeout: std::time::Duration) {
    let _ = std::thread::Builder::new()
        .name("verify-batch-deadlines".into())
        .spawn(move || {
            loop {
                std::thread::sleep(std::time::Duration::from_millis(20));
                let mut r = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
                for (_, started, session, late) in r.files.iter_mut() {
                    if !*late && started.elapsed() >= timeout {
                        session.interrupt();
                        *late = true;
                    }
                }
            }
        });
}

/// How often a worker's memory is read against `--memory-limit-mb`.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(50);

/// A process's private memory, resident or swapped out (`RssAnon` plus `VmSwap` in
/// /proc/PID/status: spec 044 FR35's `slean_base::mem::anon_kib`), in KiB: imported modules'
/// mapped files are shared and not counted, and the pages the kernel swapped out still are (a
/// worker whose cold pages were swapped would otherwise pass the limit holding more).
pub(crate) fn anon_kb(pid: u32) -> Option<u64> {
    slean_base::mem::anon_kib(&std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?)
}

/// `slean verify-batch <args>`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    match run(args) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("slean verify-batch: {e}");
            2
        }
    }
}

fn run(args: &[String]) -> Result<i32, String> {
    let (mut input, mut out, mut jobs, mut worker) = (None, None, None, false);
    let mut timeout = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(0);
            }
            "--out" => out = Some(it.next().ok_or("--out needs a file")?.clone()),
            "--jobs" => {
                let n = it.next().ok_or("--jobs needs a number")?;
                jobs = Some(
                    n.parse::<usize>()
                        .map_err(|_| format!("--jobs: {n}"))?
                        .max(1),
                );
            }
            "--timeout-ms" => {
                let n = it.next().ok_or("--timeout-ms needs a number")?;
                let ms = n.parse::<u64>().map_err(|_| format!("--timeout-ms: {n}"))?;
                timeout = Some(std::time::Duration::from_millis(ms.max(1)));
            }
            // Internal: run one header group in this process (the parent splits the groups).
            "--worker" => worker = true,
            "--forbid-axioms" => FORBID_AXIOMS.store(true, Ordering::Relaxed),
            "--kernel-replay" => KERNEL_REPLAY.store(true, Ordering::Relaxed),
            "--memory-limit-mb" => {
                let n = it.next().ok_or("--memory-limit-mb needs a number")?;
                let mb = n
                    .parse::<u64>()
                    .map_err(|_| format!("--memory-limit-mb: {n}"))?;
                MEMORY_LIMIT_KB.store(mb.max(1) * 1024, Ordering::Relaxed);
            }
            "--strict" => {
                FORBID_AXIOMS.store(true, Ordering::Relaxed);
                KERNEL_REPLAY.store(true, Ordering::Relaxed);
            }
            s if s.starts_with("--") => return Err(format!("unknown flag {s}\n\n{USAGE}")),
            s => input = Some(s.to_string()),
        }
    }
    let jobs = jobs.unwrap_or_else(slean_base::concurrency::budget);
    let started = Instant::now();
    let snippets = read_snippets(input.as_deref().unwrap_or("-"))?;
    let n = snippets.len();
    let keys: Vec<String> = snippets.iter().map(|s| header_key(&s.code)).collect();
    let groups = slean_snapshot::batch::group_by_key(&keys);
    let results: Vec<Json> = if n == 0 {
        vec![]
    } else if worker {
        // A worker reports on stdout as it goes (`emit`); its parent assembles the results. A
        // file that crashes the worker leaves no core file (a multi-GB process each time).
        // 1, not 0: the kernel also skips a piped core helper (`core_pattern` starting with `|`)
        // for a limit of 1, which a limit of 0 does not stop.
        #[cfg(unix)]
        let _ = nix::sys::resource::setrlimit(nix::sys::resource::Resource::RLIMIT_CORE, 1, 1);
        // spec 033 FR7: the worker interrupts its own files past the limit.
        if let Some(t) = timeout {
            WORKER_TIMEOUT_MS.store(t.as_millis() as u64, Ordering::Relaxed);
            watch_deadlines(t);
        }
        run_here(snippets, jobs)?;
        return Ok(0);
    } else {
        run_alone_each(snippets, keys, jobs, timeout)?
    };
    let mut text = String::new();
    for r in &results {
        text.push_str(&r.to_string());
        text.push('\n');
    }
    match &out {
        Some(f) => std::fs::write(f, text).map_err(|e| format!("{f}: {e}"))?,
        None => std::io::stdout()
            .write_all(text.as_bytes())
            .map_err(|e| e.to_string())?,
    }
    if !worker {
        let ok = results.iter().filter(|r| r["ok"] == true).count();
        let secs = started.elapsed().as_secs_f64();
        eprintln!(
            "slean verify-batch: {n} files, {ok} ok, {} header group(s), {} worker(s), {secs:.2} s \
             ({:.1} files/s)",
            groups.len(),
            WORKERS.load(Ordering::Relaxed),
            n as f64 / secs.max(1e-9)
        );
    }
    Ok(0)
}

fn read_snippets(input: &str) -> Result<Vec<Snippet>, String> {
    let text = if input == "-" {
        let mut s = String::new();
        for l in std::io::stdin().lock().lines() {
            s.push_str(&l.map_err(|e| e.to_string())?);
            s.push('\n');
        }
        s
    } else {
        std::fs::read_to_string(input).map_err(|e| format!("{input}: {e}"))?
    };
    let mut out = vec![];
    for (k, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let v: Json = serde_json::from_str(line).map_err(|e| format!("line {}: {e}", k + 1))?;
        // A worker's first line is its parent's nonce (see `emit`).
        if out.is_empty()
            && let Some(n) = v.get("nonce").and_then(Json::as_str)
        {
            let _ = NONCE.set(n.to_string());
            continue;
        }
        let code = match (
            v.get("code").and_then(Json::as_str),
            v.get("path").and_then(Json::as_str),
        ) {
            (Some(c), _) => c.to_string(),
            (None, Some(p)) => std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?,
            _ => return Err(format!("line {}: neither `code` nor `path`", k + 1)),
        };
        out.push(Snippet {
            id: v.get("id").cloned().unwrap_or(json!(out.len())),
            code,
        });
    }
    Ok(out)
}

/// spec 033 FR2: each file checked in a worker process of its own, `jobs` of them at a time and no
/// more than the memory holds ([`Gate`]). Files that shared a process shared what Lean keeps in it: the
/// facts derived from an imported constant (its equations), the tables of linters, attributes and
/// elaborators. One file's code could so change another's verdict: a file that put a false equation in
/// that table made the next one's wrong proof pass (Dec 22, 2026).
fn run_alone_each(
    files: Vec<Snippet>,
    headers: Vec<String>,
    jobs: usize,
    timeout: Option<std::time::Duration>,
) -> Result<Vec<Json>, String> {
    let n = files.len();
    let batch = Arc::new((files, headers, Gate::new(), AtomicUsize::new(0)));
    let (tx, rx) = std::sync::mpsc::channel();
    for _ in 0..jobs.min(n) {
        let (batch, tx) = (batch.clone(), tx.clone());
        std::thread::spawn(move || {
            let (files, headers, gate, next) = &*batch;
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(s) = files.get(i) else { return };
                let place = gate.enter(&headers[i]);
                let r = run_worker_process(std::slice::from_ref(s), 1, timeout, &place)
                    .map(|r| r.into_iter().next().unwrap_or(Json::Null));
                if tx.send((i, r)).is_err() {
                    return;
                }
            }
        });
    }
    drop(tx);
    let mut results: Vec<Option<Json>> = vec![None; n];
    for (i, r) in rx {
        results[i] = Some(r?);
    }
    let all: Option<Vec<Json>> = results.into_iter().collect();
    all.ok_or_else(|| "a file was not checked".to_string())
}

/// The memory the workers may take at once: a worker reserves what its header's import took when it
/// was first measured, half of that again and [`FILE_KB`] for its file (or `--memory-limit-mb` in
/// place of those two), out of what was free at the start. The first file of a header, whose
/// import nobody measured yet (Mathlib's modules from a pack are about 4.5 GB), starts alone and
/// holds everything until its import is done.
struct Gate {
    room_kb: u64,
    state: Mutex<GateState>,
    changed: slean_base::sync::Condvar,
}

#[derive(Default)]
struct GateState {
    running: usize,
    reserved_kb: u64,
    /// What a file of each header reserves.
    known: std::collections::HashMap<String, u64>,
}

/// What a file's elaboration is taken to need beyond its import, in KiB.
const FILE_KB: u64 = 512 * 1024;

impl Gate {
    fn new() -> Gate {
        Gate {
            room_kb: slean_base::mem::available().map_or(u64::MAX, |b| b / 1024),
            state: Mutex::new(GateState::default()),
            changed: slean_base::sync::Condvar::new(),
        }
    }

    /// Waits until there is room for a file of this header.
    fn enter(&self, header: &str) -> Place<'_> {
        let mut s = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let kb = loop {
            let kb = s.known.get(header).copied().unwrap_or(self.room_kb);
            if s.running == 0 || s.reserved_kb.saturating_add(kb) <= self.room_kb {
                break kb;
            }
            s = self.changed.wait(s).unwrap_or_else(|e| e.into_inner());
        };
        s.running += 1;
        s.reserved_kb = s.reserved_kb.saturating_add(kb);
        Place {
            gate: self,
            header: header.to_string(),
            kb: AtomicU64::new(kb),
        }
    }
}

/// A running file's reservation, given back when it drops.
struct Place<'a> {
    gate: &'a Gate,
    header: String,
    kb: AtomicU64,
}

impl Place<'_> {
    /// The file's worker imported its header, which took `imported_kb`.
    fn imported(&self, imported_kb: u64) {
        let need = match MEMORY_LIMIT_KB.load(Ordering::Relaxed) {
            0 => imported_kb + imported_kb / 2 + FILE_KB,
            limit => imported_kb + limit,
        };
        let mut s = self.gate.state.lock().unwrap_or_else(|e| e.into_inner());
        let had = self.kb.swap(need, Ordering::Relaxed);
        s.reserved_kb = s.reserved_kb.saturating_sub(had).saturating_add(need);
        s.known.insert(self.header.clone(), need);
        self.gate.changed.notify_all();
    }
}

impl Drop for Place<'_> {
    fn drop(&mut self) {
        let mut s = self.gate.state.lock().unwrap_or_else(|e| e.into_inner());
        s.running -= 1;
        s.reserved_kb = s
            .reserved_kb
            .saturating_sub(self.kb.load(Ordering::Relaxed));
        self.gate.changed.notify_all();
    }
}

/// Runs files in child processes (`slean verify-batch
/// --worker`), so that a file that
/// brings its process down (a stack overflow, an abort) takes no other file with it: a worker
/// reports each file as it starts and finishes; when it dies, the files it had not started run
/// in a new worker, and the files it was running run one at a time in another, where the file
/// running when it dies again fails with "the checker crashed" (spec 033 FR6). With a
/// wall-clock limit, a file running past it stops its worker and fails as a timeout; the
/// worker's other files run again (FR7).
fn run_worker_process(
    group: &[Snippet],
    jobs: usize,
    timeout: Option<std::time::Duration>,
    place: &Place<'_>,
) -> Result<Vec<Json>, String> {
    let n = group.len();
    let mut results: Vec<Option<Json>> = (0..n).map(|_| None).collect();
    let mut pending: Vec<usize> = (0..n).collect();
    while !pending.is_empty() {
        let files: Vec<&Snippet> = pending.iter().map(|&i| &group[i]).collect();
        let run = run_worker_once(&files, jobs, timeout, place)?;
        for (k, r) in &run.done {
            results[pending[*k]] = Some(r.clone());
        }
        for &k in &run.timed_out {
            let i = pending[k];
            results[i] = Some(timeout_failure(&group[i].id, timeout));
        }
        let left: Vec<usize> = (0..pending.len())
            .filter(|k| !run.done.iter().any(|(d, _)| d == k) && !run.timed_out.contains(k))
            .collect();
        if left.is_empty() {
            break;
        }
        if run.killed {
            // The worker was stopped for a timeout: its other files are not suspects.
            pending = left.into_iter().map(|k| pending[k]).collect();
            continue;
        }
        let suspects: Vec<usize> = left
            .iter()
            .copied()
            .filter(|k| run.started.contains(k))
            .collect();
        if suspects.is_empty() && run.done.is_empty() {
            // The worker died before starting a file (the header, the runtime): every file fails.
            for &k in &left {
                let s = &group[pending[k]];
                results[pending[k]] = Some(failure(&s.id, &run.crash_message(), 0.0));
            }
            break;
        }
        // The suspects run one at a time in a worker (`--jobs 1`): when it dies, the one file it
        // was running is the culprit, and the files after it run in the next worker. One
        // import per crash, not one per suspect (a fast crash leaves every file the pool was
        // running as a suspect).
        let mut queue: Vec<usize> = suspects.iter().map(|&k| pending[k]).collect();
        while !queue.is_empty() {
            let files: Vec<&Snippet> = queue.iter().map(|&i| &group[i]).collect();
            let one = run_worker_once(&files, 1, timeout, place)?;
            for (q, r) in &one.done {
                results[queue[*q]] = Some(r.clone());
            }
            for &q in &one.timed_out {
                results[queue[q]] = Some(timeout_failure(&group[queue[q]].id, timeout));
            }
            let rest: Vec<usize> = (0..queue.len())
                .filter(|q| !one.done.iter().any(|(d, _)| d == q) && !one.timed_out.contains(q))
                .collect();
            if rest.is_empty() {
                break;
            }
            let culprits: Vec<usize> = if one.killed {
                vec![]
            } else {
                rest.iter()
                    .copied()
                    .filter(|q| one.started.contains(q))
                    .collect()
            };
            if culprits.is_empty() && !one.killed && one.done.is_empty() {
                for &q in &rest {
                    results[queue[q]] =
                        Some(failure(&group[queue[q]].id, &one.crash_message(), 0.0));
                }
                break;
            }
            for &q in &culprits {
                results[queue[q]] = Some(failure(&group[queue[q]].id, &one.crash_message(), 0.0));
            }
            queue = rest
                .into_iter()
                .filter(|q| !culprits.contains(q))
                .map(|q| queue[q])
                .collect();
        }
        pending = left
            .into_iter()
            .filter(|k| !suspects.contains(k))
            .map(|k| pending[k])
            .collect();
    }
    Ok(results
        .into_iter()
        .map(|r| r.unwrap_or(Json::Null))
        .collect())
}

fn timeout_failure(id: &Json, timeout: Option<std::time::Duration>) -> Json {
    let ms = timeout.map_or(0, |t| t.as_millis());
    failure(
        id,
        &format!("timeout: still running after {ms} ms"),
        ms as f64,
    )
}

/// What one worker process reported before it exited.
struct WorkerRun {
    done: Vec<(usize, Json)>,
    started: Vec<usize>,
    /// Files still running past the wall-clock limit when the worker was stopped.
    timed_out: Vec<usize>,
    /// Whether the worker was stopped (for a timeout) rather than dying on its own.
    killed: bool,
    /// Whether the worker was stopped for going over `--memory-limit-mb` (a crash, as far as
    /// finding the file that caused it goes).
    over_memory: bool,
    status: std::process::ExitStatus,
    stderr: String,
}

impl WorkerRun {
    fn crash_message(&self) -> String {
        if self.over_memory {
            return format!(
                "the checker went over the memory limit on this file ({} MB of private memory)",
                MEMORY_LIMIT_KB.load(Ordering::Relaxed) / 1024
            );
        }
        let tail: Vec<&str> = self.stderr.lines().rev().take(3).collect();
        let tail: Vec<&str> = tail.into_iter().rev().collect();
        format!(
            "the checker crashed on this file ({}){}",
            self.status,
            if tail.is_empty() {
                String::new()
            } else {
                format!(": {}", tail.join(" / "))
            }
        )
    }
}

/// One worker process on `files`: its reports read as they come, and the worker stopped when a
/// file runs past `timeout`.
fn run_worker_once(
    files: &[&Snippet],
    jobs: usize,
    timeout: Option<std::time::Duration>,
    place: &Place<'_>,
) -> Result<WorkerRun, String> {
    use std::io::Read;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    WORKERS.fetch_add(1, Ordering::Relaxed);
    let mut child = std::process::Command::new(exe)
        .args(["verify-batch", "--worker", "--jobs", &jobs.to_string(), "-"])
        .args(
            timeout
                .map(|t| ["--timeout-ms".to_string(), t.as_millis().to_string()])
                .into_iter()
                .flatten(),
        )
        .args(
            FORBID_AXIOMS
                .load(Ordering::Relaxed)
                .then_some("--forbid-axioms"),
        )
        .args(
            KERNEL_REPLAY
                .load(Ordering::Relaxed)
                .then_some("--kernel-replay"),
        )
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("verify-batch worker: {e}"))?;
    let nonce = fresh_nonce();
    let mut input = json!({"nonce": nonce}).to_string();
    input.push('\n');
    for s in files {
        input.push_str(&json!({"id": s.id, "code": s.code}).to_string());
        input.push('\n');
    }
    let mut stdin = child.stdin.take().ok_or("worker stdin")?;
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let mut stderr_pipe = child.stderr.take().ok_or("worker stderr")?;
    let stderr_reader = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stderr_pipe.read_to_string(&mut s);
        s
    });
    let stdout = child.stdout.take().ok_or("worker stdout")?;
    let (tx, rx) = std::sync::mpsc::channel::<String>();
    let stdout_reader = std::thread::spawn(move || {
        for line in std::io::BufReader::new(stdout).lines() {
            let Ok(line) = line else { break };
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    let (mut done, mut started, mut timed_out, mut killed) = (vec![], vec![], vec![], false);
    let (mut over_memory, mut last_memory_check) = (false, Instant::now());
    // The worker's private memory once it imported its header (spec 033 FR11).
    let mut imported_kb = 0u64;
    let mut running: Vec<(usize, Instant)> = vec![];
    loop {
        match rx.recv_timeout(std::time::Duration::from_millis(20)) {
            Ok(l) => {
                let Ok(v) = serde_json::from_str::<Json>(&l) else {
                    continue;
                };
                if v.get("nonce").and_then(Json::as_str) != Some(nonce.as_str()) {
                    continue;
                }
                if let Some(i) = v.get("start").and_then(Json::as_u64) {
                    started.push(i as usize);
                    running.push((i as usize, Instant::now()));
                } else if let Some(kb) = v.get("imported").and_then(Json::as_u64) {
                    imported_kb = kb;
                    place.imported(kb);
                } else if v.get("stop").is_some() {
                    // spec 033 FR7: a file interrupted past the limit whose tasks did not end
                    // within the grace period: the worker stops itself, its other files not
                    // suspects.
                    killed = true;
                } else if let (Some(i), Some(r)) =
                    (v.get("done").and_then(Json::as_u64), v.get("result"))
                {
                    running.retain(|(k, _)| *k != i as usize);
                    done.push((i as usize, r.clone()));
                }
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
        }
        // spec 033 FR7: the worker interrupts a file at the limit; one still running after the grace
        // period (an elaboration that checks for no interrupt) stops the worker.
        if let Some(t) = timeout
            && !killed
        {
            let late: Vec<usize> = running
                .iter()
                .filter(|(_, s)| s.elapsed() >= t + grace(t))
                .map(|(k, _)| *k)
                .collect();
            if !late.is_empty() {
                let _ = child.kill();
                killed = true;
                timed_out = late;
            }
        }
        let limit_kb = MEMORY_LIMIT_KB.load(Ordering::Relaxed);
        // (while files run: a header's import, which no file's memory is, is left out)
        if limit_kb > 0
            && !killed
            && !over_memory
            && !running.is_empty()
            && last_memory_check.elapsed() >= MEMORY_CHECK_EVERY
        {
            last_memory_check = Instant::now();
            if anon_kb(child.id()).is_some_and(|kb| kb.saturating_sub(imported_kb) > limit_kb) {
                let _ = child.kill();
                over_memory = true;
            }
        }
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    let _ = writer.join();
    let _ = stdout_reader.join();
    let stderr = stderr_reader.join().unwrap_or_default();
    // A file that finished as the worker was stopped is done, not late.
    timed_out.retain(|k| !done.iter().any(|(d, _)| d == k));
    Ok(WorkerRun {
        done,
        started,
        timed_out,
        killed,
        over_memory,
        status,
        stderr,
    })
}

/// The nonce a worker's parent gave it on its first stdin line. Each report carries it, and the
/// parent ignores lines without it: a checked file that writes to the worker's stdout (an
/// `#eval` going around Lean's stream isolation) cannot forge a verdict.
static NONCE: OnceLock<String> = OnceLock::new();

/// A fresh nonce for a worker (16 bytes of /dev/urandom, else the time and process id).
fn fresh_nonce() -> String {
    let bytes = std::fs::File::open("/dev/urandom").and_then(|mut f| {
        use std::io::Read;
        let mut b = [0u8; 16];
        f.read_exact(&mut b).map(|_| b)
    });
    match bytes {
        Ok(b) => b.iter().map(|x| format!("{x:02x}")).collect(),
        Err(_) => format!(
            "{:x}{:x}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        ),
    }
}

/// A worker's report line on stdout, written whole and flushed (the pool's threads share it),
/// with the parent's nonce.
fn emit(v: &Json) {
    static OUT: Mutex<()> = Mutex::new(());
    let _guard = OUT.lock().unwrap_or_else(|e| e.into_inner());
    let mut v = v.clone();
    v["nonce"] = json!(NONCE.get().map(String::as_str).unwrap_or(""));
    // A newline first: output a checked file left without one (an `#eval` writing to the real
    // stdout) ends there instead of running into this line.
    let mut line = format!("\n{v}");
    line.push('\n');
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(line.as_bytes());
    let _ = out.flush();
}

/// Runs one header group in this process: Lean starts as the `lean` executable does, imports the
/// header once and elaborates the files on the pool.
fn run_here(snippets: Vec<Snippet>, jobs: usize) -> Result<Vec<Json>, String> {
    // spec 011 FR32: every header group's import in this process
    slean_olean_abi::reader::share_regions();
    let n = snippets.len();
    let _ = JOB.set(Mutex::new(Some(Job {
        snippets,
        jobs,
        results: (0..n).map(|_| None).collect(),
    })));
    slean_frontend::set_up();
    // Native code of the packages, as the frontend loads it (spec 015 FR4).
    crate::aot::load_from_env();
    slean_olean_abi::externs::set_module_read_hook(crate::aot::note_import);
    // spec 017 FR48, spec 023 FR8: the files are elaborated as the command line elaborates a
    // module (`run_frontend`'s batch elaboration): a theorem's body is served from the proof-term
    // cache and stored there, and info trees no linter reads are dropped (a file's result is its
    // messages, which nothing here takes from an info tree).
    let _batch = slean_lean::elab::info_tree::batch::enter_batch(false, true);
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    let code = lean_obj::lean_main::run_lean_main_with_args(cargs, init, worker_main);
    let job = JOB
        .get()
        .and_then(|j| j.lock().ok()?.take())
        .ok_or("the worker lost its results")?;
    if code != 0 {
        return Err(format!("the worker exited with {code}"));
    }
    Ok(job
        .results
        .into_iter()
        .map(|r| r.unwrap_or(Json::Null))
        .collect())
}

/// What `lean_main` does before option processing (src/util/shell.cpp): Lean's runtime and
/// packages, the search path from `LEAN_PATH`, initializers enabled.
pub(crate) fn init(_builtin: u8) -> Obj {
    lean_obj::lean_main::lean_initialize(false);
    if let Err(e) = slean_lean::data::util::path::init_search_path_internal() {
        return lean_obj::closure::est_out(Err(e.into_obj()));
    }
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

/// A file split at the end of its header: the header's syntax and the byte offset where its
/// commands start.
struct Split {
    header: lean_types::init::prelude::TSyntax,
    header_messages: lean_types::lean::message::MessageLog,
    input_ctx: lean_types::lean::parser::types::InputContext,
    body_start: usize,
}

fn split_header(code: &str, file_name: &str) -> Result<Split, String> {
    let input_ctx = slean_lean::parser::safe::extension::ext_entries3::mk_input_context(
        LString::new(code),
        LString::new(file_name),
        true,
        PosRaw::mk(Nat::small(code.len())),
    );
    let r = slean_lean::parser::safe::module::parse_header(input_ctx.clone())
        .map(
            lean_obj::retype::<
                _,
                lean_types::Prod<
                    lean_types::init::prelude::TSyntax,
                    lean_types::Prod<
                        lean_types::lean::parser::module::ModuleParserState,
                        lean_types::lean::message::MessageLog,
                    >,
                >,
            >,
        )
        .map_err(|e| {
            slean_init::system::init::system::io_error::to_string(e)
                .as_str()
                .to_string()
        })?;
    let (header, mps, msgs) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    use lean_types::lean::parser::module::ModuleParserStateApi as _;
    let body_start = mps.pos().byte_idx().to_small().unwrap_or(0).min(code.len());
    Ok(Split {
        header,
        header_messages: msgs,
        input_ctx,
        body_start,
    })
}

/// The worker's Lean `main`: each group's header imported once, its files elaborated on the pool.
fn worker_main(_args: Obj) -> Result<Obj, Obj> {
    let (snippets, jobs) = {
        let mut job = JOB.get().expect("set").lock().expect("job");
        let job = job.as_mut().expect("job");
        (std::mem::take(&mut job.snippets), job.jobs)
    };
    let n = snippets.len();
    // The options `lean` runs a file with (`runFrontend`): trimmed command-line snapshots, and
    // asynchronous elaboration of proofs.
    let bool_value = || {
        slean_lean::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
            .get()
            .clone()
    };
    let opts = slean_lean::data::data::options::option_set_if_not_set(
        bool_value(),
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        slean_lean::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS
            .get()
            .clone(),
        lean_types::Boxed::new(true),
    );
    let opts = slean_lean::data::data::options::option_set_if_not_set(
        bool_value(),
        opts,
        slean_lean::lean_globals::lean::core_m::R_ASYNC
            .get()
            .clone(),
        lean_types::Boxed::new(true),
    );
    // the files by header, in the order of their groups' first files
    let mut groups: Vec<(String, Vec<usize>)> = Vec::new();
    for (i, s) in snippets.iter().enumerate() {
        let k = header_key(&s.code);
        match groups.iter_mut().find(|(g, _)| *g == k) {
            Some((_, idx)) => idx.push(i),
            None => groups.push((k, vec![i])),
        }
    }
    let mut results: Vec<Option<Json>> = (0..n).map(|_| None).collect();
    let mut snippets: Vec<Option<Snippet>> = snippets.into_iter().map(Some).collect();
    for (_, idx) in groups {
        let group: Vec<Snippet> = idx
            .iter()
            .map(|&i| snippets[i].take().expect("once"))
            .collect();
        match import_header(&group[0].code, &opts) {
            Err(e) => {
                for (s, &i) in group.iter().zip(&idx) {
                    let r = failure(&s.id, &e, 0.0);
                    emit(&json!({"done": i, "result": r}));
                    results[i] = Some(r);
                }
            }
            // spec 011 FR32, spec 033 FR2: a header whose imports lack a module whose initializers
            // ran in this worker (an earlier group's) would see what they did to process-wide
            // state: this worker stops, and its parent checks the files it did not start, this
            // group's first, in a new one.
            Ok(env)
                if slean_lean::compiler_ir::compiler::init_attr::foreign_inits_of(&env)
                    .is_some() =>
            {
                break;
            }
            Ok(env) => {
                // spec 033 FR11: what the header's import took, which the memory limit leaves
                // out (a pack's modules are built in the worker's own memory, not mapped).
                if let Some(kb) = anon_kb(std::process::id()) {
                    emit(&json!({"imported": kb}));
                }
                let m = group.len();
                let work = Arc::new(Work {
                    snippets: group,
                    ids: idx.clone(),
                    env: Shared::new(env),
                    opts: Shared::new(opts.clone()),
                    next: AtomicUsize::new(0),
                    results: Mutex::new((0..m).map(|_| None).collect()),
                });
                let tasks: Vec<lean_types::Task<Obj>> = (0..jobs.min(m))
                    .map(|_| {
                        let w = work.clone();
                        let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
                            w.drain();
                            lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
                        });
                        let t = slean_init::system::init::system::io::io_as_task(
                            act.into_obj(),
                            Nat::small(PRIO_MAX),
                        );
                        lean_types::Task::from_obj(t.into_obj())
                    })
                    .collect();
                for t in &tasks {
                    t.get();
                }
                let r = std::mem::take(&mut *work.results.lock().expect("results"));
                for (r, &i) in r.into_iter().zip(&idx) {
                    results[i] = r;
                }
            }
        }
    }
    if let Some(job) = JOB.get().expect("set").lock().expect("job").as_mut() {
        job.results = results;
    }
    Ok(Obj::boxed(0))
}

/// `Task.Priority.max`: the files run on the pool's threads, which live on.
const PRIO_MAX: usize = 8;

/// The group's header imported (`processHeaderCore`, as `lean` does for a file).
fn import_header(
    code: &str,
    opts: &lean_types::lean::data::options::Options,
) -> Result<lean_types::lean::environment::LeanEnvironment, String> {
    // Each import clears the flag a cold process sets once at start, whether it succeeds or not
    // (`withImporting`): set again for every group's header.
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    let split = split_header(code, "<batch>")?;
    let imports = slean_lean::elab::import::header_to_imports(split.header.clone(), true);
    let is_module = header_key(code).starts_with("module");
    let r = slean_lean::elab::import::process_header_core(
        slean_lean::elab::import::header_start_pos(&split.header),
        imports,
        is_module,
        opts.clone(),
        split.header_messages,
        split.input_ctx,
        1024,
        lean_obj::LArray::from_vec(vec![]),
        true,
        Name::str(Name::anonymous(), LString::new("_batch")),
        LOption::none(),
        Obj::boxed(0),
        LOption::some(split.header.clone()),
        LOption::none(),
    )
    .map_err(|e| {
        slean_init::system::init::system::io_error::to_string(e)
            .as_str()
            .to_string()
    })?;
    let (env, msgs) = (r.fst().clone(), r.snd().clone());
    let errors: Vec<String> = messages_of(&msgs, 0)
        .into_iter()
        .filter(|m| m["severity"] == "error")
        .map(|m| m["text"].as_str().unwrap_or("").to_string())
        .collect();
    if !errors.is_empty() {
        return Err(format!("header: {}", errors.join("; ")));
    }
    // and for the files' commands, which may import too (`#eval` of `importModules`)
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    Ok(env)
}

/// The files of a group, handed out in order to the pool's tasks.
struct Work {
    snippets: Vec<Snippet>,
    /// Each file's index among the worker's files (what its reports name).
    ids: Vec<usize>,
    env: Shared<lean_types::lean::environment::LeanEnvironment>,
    opts: Shared<lean_types::lean::data::options::Options>,
    next: AtomicUsize,
    results: Mutex<Vec<Option<Json>>>,
}

impl Work {
    fn drain(&self) {
        loop {
            let i = self.next.fetch_add(1, Ordering::Relaxed);
            let Some(s) = self.snippets.get(i) else {
                return;
            };
            emit(&json!({"start": self.ids[i]}));
            // spec 033 FR7: each file in a session of its own, which the worker's watch interrupts
            // (with the tasks the file starts) once it runs past the limit.
            let session = slean_rt::session::Session::new();
            let started = Instant::now();
            RUNNING
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .files
                .push((self.ids[i], started, session.clone(), false));
            // spec 006 FR13: each file in its own elaboration session, so that it starts with none
            // of the last file's memos on this thread.
            let r = session
                .run(|| {
                    // (the batch elaboration's flags are the session's own: spec 017 FR48's hits
                    // and stores, spec 023 FR8's dropped info trees, as in the worker's own)
                    let _batch = slean_lean::elab::info_tree::batch::enter_batch(false, true);
                    slean_lean::session::ElabSession::run(|| self.check(i, s))
                })
                .unwrap_or_else(|_| failure(&s.id, "internal error (panic)", 0.0));
            let late = {
                let mut running = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
                let at = running.files.iter().position(|f| f.0 == self.ids[i]);
                at.is_some_and(|k| running.files.remove(k).3)
            };
            let r = if late {
                let timeout =
                    std::time::Duration::from_millis(WORKER_TIMEOUT_MS.load(Ordering::Relaxed));
                let r = timeout_failure(&s.id, Some(timeout));
                // Its tasks, interrupted with it, end before the worker goes on; one that does
                // not stops the worker (a late task's writes are no other file's).
                if !session.wait_idle(Some(grace(timeout))) {
                    emit(&json!({"done": self.ids[i], "result": r}));
                    emit(&json!({"stop": true}));
                    std::process::exit(0);
                }
                r
            } else if let Some(code) = session.exit_code() {
                // spec 033 FR6: a file that ends its process (`IO.Process.exit` in `#eval`) fails
                // as a crash, its session ended and the worker going on.
                failure(
                    &s.id,
                    &format!("the checker crashed on this file (exit status: {code})"),
                    ms(started),
                )
            } else {
                r
            };
            // spec 044 FR39: what the file's tasks still do is no other file's
            session.end();
            emit(&json!({"done": self.ids[i], "result": r}));
            self.results.lock().expect("results")[i] = Some(r);
        }
    }

    /// One file's commands elaborated on the imported environment (`Lean.Elab.process`).
    fn check(&self, i: usize, s: &Snippet) -> Json {
        let started = Instant::now();
        let file_name = format!("<file {i}>");
        let split = match split_header(&s.code, &file_name) {
            Ok(x) => x,
            Err(e) => return failure(&s.id, &e, ms(started)),
        };
        let line_offset = s.code[..split.body_start].matches('\n').count();
        let body = &s.code[split.body_start..];
        // spec 033 FR12: what the file declares, also what its last environment lacks
        let claims = slean_lean::env::claims::Recording::of_process();
        let r = slean_lean::elab::frontend::process(
            LString::new(body),
            self.env.get().clone(),
            self.opts.get().clone(),
            LOption::some(LString::new(&file_name)),
        );
        let (env_after, msgs) = match r {
            Ok(p) => (p.fst().clone(), p.snd().clone()),
            Err(e) => {
                let e = slean_init::system::init::system::io_error::to_string(e);
                return failure(&s.id, e.as_str(), ms(started));
            }
        };
        let mut messages = messages_of(&msgs, line_offset);
        // `--kernel-replay`: what the file declared checked again by the kernel, from the imported
        // environment (`Lean.Kernel.Environment.replay`, as `leanchecker` does), whatever options
        // or metaprograms added it (`debug.skipKernelTC`, `addDecl` from `run_cmd`).
        let judged = slean_lean::env::claims::judge(
            self.env.get(),
            &env_after,
            &claims.finish(),
            KERNEL_REPLAY.load(Ordering::Relaxed),
        );
        if let Some(e) = judged.kernel {
            messages.push(json!({
                "severity": "error", "line": 1, "column": 0,
                "text": format!("kernel replay: {e}"),
            }));
        }
        let errors = messages.iter().filter(|m| m["severity"] == "error").count();
        let warned_sorry = messages.iter().any(|m| {
            m["severity"] == "warning"
                && m["text"].as_str().is_some_and(|t| {
                    t.contains("declaration uses `sorry`") || t.contains("declaration uses 'sorry'")
                })
        });
        let (axioms, uses_sorry_ax) = (judged.axioms, judged.sorry);
        let mut declarations: Vec<String> = judged
            .declarations
            .iter()
            .map(|n| {
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                    .as_str()
                    .to_string()
            })
            .collect();
        declarations.sort();
        // A declaration resting on `sorryAx` without the warning, in a file without errors: its
        // messages were dropped (`#guard_msgs (drop all) in` around a failed proof, which the
        // elaborator added with `sorry`), so `lean` reports nothing (spec 033 FR10).
        let hidden_sorry = errors == 0 && !warned_sorry && uses_sorry_ax;
        if hidden_sorry {
            messages.push(json!({
                "severity": "error", "line": 1, "column": 0,
                "text": "a declaration depends on `sorryAx`, through a declaration whose error or `sorry` warning no message reports",
            }));
        }
        let errors = errors + usize::from(hidden_sorry);
        let sorry = warned_sorry || hidden_sorry;
        json!({
            "id": s.id,
            "ok": errors == 0 && !sorry && (!FORBID_AXIOMS.load(Ordering::Relaxed) || axioms.is_empty()),
            "errors": errors,
            "sorry": sorry,
            "declarations": declarations,
            "axioms": axioms,
            "messages": messages,
            "elapsedMs": ms(started),
        })
    }
}

fn failure(id: &Json, error: &str, elapsed_ms: f64) -> Json {
    json!({
        "id": id,
        "ok": false,
        "errors": 1,
        "sorry": false,
        "messages": [{"severity": "error", "line": 1, "column": 0, "text": error}],
        "elapsedMs": elapsed_ms,
    })
}

fn ms(started: Instant) -> f64 {
    (started.elapsed().as_secs_f64() * 1e6).round() / 1e3
}

/// A message log as JSON, lines shifted down by `line_offset` (the header's lines).
fn messages_of(log: &lean_types::lean::message::MessageLog, line_offset: usize) -> Vec<Json> {
    use lean_types::lean::data::position::PositionApi as _;
    use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
    slean_lean::data::vocab::message::to_array(log)
        .iter()
        .map(|msg| {
            let severity = match msg.severity() {
                MessageSeverity::Error => "error",
                MessageSeverity::Warning => "warning",
                _ => "information",
            };
            json!({
                "severity": severity,
                "line": msg.pos().line().to_small().unwrap_or(0) + line_offset,
                "column": msg.pos().column().to_small().unwrap_or(0),
                "text": slean_lean::data::vocab::message_format::message_to_string(msg.data().clone()).as_str(),
            })
        })
        .collect()
}

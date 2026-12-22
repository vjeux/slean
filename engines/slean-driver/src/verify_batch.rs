//! `slean verify-batch`: many independent Lean files checked at once, each as `lean <file>` checks
//! it (spec 033).
//!
//! The files are sessions of one worker process (`--worker`, spec 044), so that nothing one file's Lean code
//! does reaches another's answer (FR2) and files with the same header share one import. Each imports its
//! header (`Lean.Elab.processHeaderCore`) and elaborates its commands on that environment
//! (`Lean.Elab.process`, the command loop `lean` runs after the header). A file that gets no answer there
//! is checked by a worker of its own. A file's verdict is the one `lean <file>` gives: its errors, and
//! whether a declaration uses `sorry`; `--strict` adds the axioms and the kernel's check of everything the
//! file declared (slean-lean's `env::claims`, FR12).

use lean_obj::{LString, Nat, Obj};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_base::sync::{Arc, Mutex, OnceLock};
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

const USAGE: &str = "usage: slean verify-batch [IN.jsonl | -] [--out OUT.jsonl] [--jobs N] [--timeout-ms T]
                          [--forbid-axioms] [--kernel-replay] [--strict] [--memory-limit-mb M]

Checks many independent Lean files, each with Lean state of its own, so that its answer is the one it
gets alone. Files with the same header share one import. Input: one JSON object per line, {\"id\": ..., \"code\": \"<a Lean file>\"} or {\"id\": ..., \"path\": \"<file>\"}. Output: one
JSON line per input, in input order:
  {\"id\", \"ok\", \"errors\", \"sorry\", \"declarations\", \"axioms\", \"messages\": [{\"severity\", \"line\", \"column\", \"text\"}], \"elapsedMs\"}
where ok means no error and no declaration using `sorry`, and declarations are the names of what the
file declared: a file whose theorem is not among them did not declare it. A summary goes to stderr.

  --jobs N        files checked at once (default: the machine's parallelism), fewer where they
                  would not fit in memory
  --timeout-ms T  fail a file still running after T ms, on top of the `maxHeartbeats` limit
  --forbid-axioms a file that declares anything resting on an axiom beyond propext,
                  Classical.choice and Quot.sound (its `axioms`, always reported) is not ok
  --kernel-replay check everything the file declares again with the kernel, from the imported
                  environment, whatever options or metaprograms added it: also an `example`, and a
                  theorem that a later command takes out of the environment
  --strict        --forbid-axioms and --kernel-replay
  --memory-limit-mb M  fail a file whose own memory, beyond what its import took, goes over M MB;
                  each file then has a process and an import of its own, which is slower
  --out F         write the results to F instead of stdout

--strict checks proofs. It does not say that a file proves what its text seems to say (a file can
change what `theorem` means), and it does not contain a hostile program: a file's code runs as you
(`#eval`, metaprograms) and can reach your files and the memory of its checker, which the other files share. Check
files you do not trust one a run, in a sandbox, and compare what they prove with `lake comparator`.
A file that imports modules itself (`importModules`) and declares something on them is refused: what
it declared cannot be judged from its own imports.";

/// One input file.
struct Snippet {
    id: Json,
    code: String,
}

/// The file of a worker that checks one, for its Lean `main` ([`alone_main`]).
static ALONE: Mutex<Option<Snippet>> = Mutex::new(None);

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
            // Internal: check the files in this process: one of them, or several as sessions.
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
    let mut headers = 0;
    let results: Vec<Json> = if n == 0 {
        vec![]
    } else if worker {
        // A worker reports on stdout as it goes (`emit`); its parent assembles the results. A
        // file that crashes the worker leaves no core file (a multi-GB process each time).
        // 1, not 0: the kernel also skips a piped core helper (`core_pattern` starting with `|`)
        // for a limit of 1, which a limit of 0 does not stop.
        #[cfg(unix)]
        let _ = nix::sys::resource::setrlimit(nix::sys::resource::Resource::RLIMIT_CORE, 1, 1);
        reports_apart();
        // spec 033 FR7: the worker interrupts its own files past the limit.
        if let Some(t) = timeout {
            WORKER_TIMEOUT_MS.store(t.as_millis() as u64, Ordering::Relaxed);
            watch_deadlines(t);
        }
        let code = run_here(snippets, jobs)?;
        // (as `lean --lake-worker` ends: what a file left running is not waited for)
        slean_rt::io::process_exit(code);
    } else {
        let imports: Vec<String> = snippets.iter().map(|s| imports_of(&s.code)).collect();
        headers = imports
            .iter()
            .collect::<std::collections::HashSet<_>>()
            .len();
        run_together(snippets, imports, jobs, timeout)?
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
            headers,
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

/// spec 033 FR2: the files checked as sessions of one worker process, `jobs` at a time, each with an import
/// of its own of what they share (spec 044 FR17), as `lake build` runs a package's modules. What Lean keeps
/// in a process (the facts derived from an imported constant, the tables of linters, attributes and
/// elaborators) is each session's own: files that shared them could change each other's verdicts
/// (Dec 22, 2026: a file that put a false equation there made the next one's wrong proof pass). A file
/// that brought the worker down, was running when it went, or needs a process of its own is checked
/// alone ([`run_alone_each`]), as every file is where processes have no sessions, or with a memory
/// limit, which is a process's.
fn run_together(
    files: Vec<Snippet>,
    headers: Vec<String>,
    jobs: usize,
    timeout: Option<std::time::Duration>,
) -> Result<Vec<Json>, String> {
    let n = files.len();
    let mut results: Vec<Option<Json>> = vec![None; n];
    let sessions = cfg!(all(target_os = "linux", feature = "slean-runtime"));
    // the files of one header after one another: the worker keeps the last few imports
    let mut first = std::collections::HashMap::new();
    for (i, h) in headers.iter().enumerate() {
        first.entry(h.as_str()).or_insert(i);
    }
    let mut pending: Vec<usize> = (0..n).collect();
    pending.sort_by_key(|&i| (first[headers[i].as_str()], i));
    while sessions && pending.len() > 1 && MEMORY_LIMIT_KB.load(Ordering::Relaxed) == 0 {
        let batch: Vec<&Snippet> = pending.iter().map(|&i| &files[i]).collect();
        let run = run_worker_once(&batch, jobs, timeout, None)?;
        for (k, r) in run.done {
            results[pending[k]] = Some(r);
        }
        for k in run.timed_out {
            results[pending[k]] = Some(timeout_failure(&files[pending[k]].id, timeout));
        }
        if run.begun.is_empty() {
            break; // it died of something else than a file
        }
        let begun: std::collections::HashSet<usize> = run.begun.into_iter().collect();
        pending = (0..pending.len())
            .filter(|k| !begun.contains(k))
            .map(|k| pending[k])
            .collect();
    }
    let left: Vec<usize> = (0..n).filter(|&i| results[i].is_none()).collect();
    let (mut alone, mut their_headers) = (vec![], vec![]);
    for (i, (f, h)) in files.into_iter().zip(headers).enumerate() {
        if results[i].is_none() {
            alone.push(f);
            their_headers.push(h);
        }
    }
    if !alone.is_empty() {
        let answers = run_alone_each(alone, their_headers, jobs, timeout)?;
        for (i, r) in left.into_iter().zip(answers) {
            results[i] = Some(r);
        }
    }
    let all: Option<Vec<Json>> = results.into_iter().collect();
    all.ok_or_else(|| "a file was not checked".to_string())
}

/// spec 033 FR2: each file checked in a worker process of its own, `jobs` of them at a time and no
/// more than the memory holds ([`Gate`]).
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
                let r = check_alone(s, timeout, &place);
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

/// One file checked in a worker process of its own (`slean verify-batch --worker`), so that one that brings
/// its process down (a stack overflow, an abort) takes no other with it and fails with "the checker
/// crashed" (spec 033 FR6), one still running past its wall-clock limit is stopped (FR7), and one's memory
/// is its process's (FR11).
fn check_alone(
    file: &Snippet,
    timeout: Option<std::time::Duration>,
    place: &Place<'_>,
) -> Result<Json, String> {
    let run = run_worker_once(&[file], 1, timeout, Some(place))?;
    if let Some((_, r)) = run.done.first() {
        return Ok(r.clone());
    }
    Ok(match run.timed_out.is_empty() {
        false => timeout_failure(&file.id, timeout),
        true => failure(&file.id, &run.crash_message(), 0.0),
    })
}

/// What a file imports, as Lean's parser of headers reads it: files that import the same share an
/// import, one after the other, and take the same memory for it ([`Gate`]), whatever their headers' spelling.
/// Nothing else goes by it: a file gets what it says itself.
fn imports_of(code: &str) -> String {
    use lean_types::lean::setup::{ImportApi as _, ModuleHeaderApi as _};
    let header = slean_lean::elab::parse_imports_fast::parse_imports_prime(
        LString::new(code),
        LString::new("<batch>"),
    );
    let Ok(header) = header else {
        return String::new();
    };
    let name = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
    let mut key = format!("module: {}", header.is_module());
    for i in header.imports().iter() {
        let how = (i.import_all(), i.is_exported(), i.is_meta());
        key.push_str(&format!("\n{} {how:?}", name(i.module()).as_str()));
    }
    key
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
    /// The files it began with, its import first.
    begun: Vec<usize>,
    /// Files still running past the wall-clock limit when the worker was stopped.
    timed_out: Vec<usize>,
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
    place: Option<&Place<'_>>,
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
    let stderr = Arc::new(Mutex::new(Vec::new()));
    let stderr_reader = std::thread::spawn({
        let stderr = stderr.clone();
        move || {
            let mut part = [0; 4096];
            while let Ok(n @ 1..) = stderr_pipe.read(&mut part) {
                let mut s = stderr.lock().unwrap_or_else(|e| e.into_inner());
                s.extend_from_slice(&part[..n]);
            }
        }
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
    let (mut done, mut begun, mut timed_out, mut killed) = (vec![], vec![], vec![], false);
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
                if let Some(i) = v.get("begin").and_then(Json::as_u64) {
                    begun.push(i as usize);
                } else if let Some(i) = v.get("start").and_then(Json::as_u64) {
                    running.push((i as usize, Instant::now()));
                } else if let Some(kb) = v.get("imported").and_then(Json::as_u64) {
                    imported_kb = kb;
                    if let Some(place) = place {
                        place.imported(kb);
                    }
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
    // (a program that a file started and left behind has the worker's standard error for as long as it runs)
    let ended = Instant::now();
    while !stderr_reader.is_finished() && ended.elapsed() < std::time::Duration::from_secs(1) {
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let stderr = stderr.lock().unwrap_or_else(|e| e.into_inner());
    let stderr = String::from_utf8_lossy(&stderr).into_owned();
    // A file that finished as the worker was stopped is done, not late.
    timed_out.retain(|k| !done.iter().any(|(d, _)| d == k));
    Ok(WorkerRun {
        done,
        begun,
        timed_out,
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

/// Where a worker's reports go: to its parent, over what was its standard output.
static REPORTS: Mutex<Option<std::fs::File>> = Mutex::new(None);

/// A worker's reports get a descriptor of their own, which no program that a file starts inherits, and its
/// standard output leads nowhere: the parent reads the reports to their end, and a program that had them
/// open, too, kept it waiting for as long as it ran.
fn reports_apart() {
    #[cfg(unix)]
    {
        use std::os::fd::AsFd;
        let own = std::io::stdout().as_fd().try_clone_to_owned();
        let null = std::fs::File::options().write(true).open("/dev/null");
        if let (Ok(own), Ok(null)) = (own, null)
            && nix::unistd::dup2_stdout(&null).is_ok()
        {
            *REPORTS.lock().unwrap_or_else(|e| e.into_inner()) = Some(own.into());
        }
    }
}

/// A worker's report, on a line of its own that is written whole, with the parent's nonce.
fn emit(v: &Json) {
    let mut v = v.clone();
    v["nonce"] = json!(NONCE.get().map(String::as_str).unwrap_or(""));
    // (after a newline: where reports go to the standard output, a file may have left a line open)
    let line = format!("\n{v}\n");
    match &mut *REPORTS.lock().unwrap_or_else(|e| e.into_inner()) {
        Some(own) => {
            let _ = own.write_all(line.as_bytes());
        }
        None => {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(line.as_bytes());
            let _ = out.flush();
        }
    }
}

/// How many imports the worker keeps for later files (spec 044 FR17): its files come sorted by header.
#[cfg(all(target_os = "linux", feature = "slean-runtime"))]
const BASES: usize = 2;

/// The worker's part: one file as the `lean` executable runs it, or several as sessions of this process,
/// `jobs` at a time. Returns the exit code.
fn run_here(mut snippets: Vec<Snippet>, jobs: usize) -> Result<i32, String> {
    // spec 011 FR32: every import in this process
    slean_olean_abi::reader::share_regions();
    if snippets.len() > 1 {
        return run_sessions(snippets, jobs);
    }
    *ALONE.lock().unwrap_or_else(|e| e.into_inner()) = snippets.pop();
    slean_frontend::set_up();
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    Ok(lean_obj::lean_main::run_lean_main_with_args(
        cargs, init, alone_main,
    ))
}

/// The Lean `main` of a worker with one file.
fn alone_main(_args: Obj) -> Result<Obj, Obj> {
    let file = ALONE.lock().unwrap_or_else(|e| e.into_inner()).take();
    let Some(s) = file else {
        return Ok(Obj::boxed(0));
    };
    let session = slean_rt::session::Session::new();
    // (the import is the process's, as `lean`'s: Lean's builtin tables are filled in it)
    let ended = match import(&s) {
        Ok(env) => session.run(|| elaborate(0, &s, env, &session)),
        Err(r) => Ok(r),
    };
    let r = answer(0, &s, &session, ended)
        .unwrap_or_else(|_| failure(&s.id, "internal error (panic)", 0.0));
    emit(&json!({"done": 0, "result": r}));
    // Neither the file's tasks nor its session's end are waited for: its answer is given.
    slean_rt::io::process_exit(0)
}

#[cfg(not(all(target_os = "linux", feature = "slean-runtime")))]
fn run_sessions(_: Vec<Snippet>, _: usize) -> Result<i32, String> {
    Err("this system's processes have no sessions".into())
}

/// The files as sessions of this process (spec 044 FR1), set up as a worker of `lake build` is. It takes no
/// further file once it holds the memory that was free at its start: the parent starts another.
#[cfg(all(target_os = "linux", feature = "slean-runtime"))]
fn run_sessions(snippets: Vec<Snippet>, jobs: usize) -> Result<i32, String> {
    crate::lake_worker::set_up()?;
    // spec 044 FR17: files that start together with one import wait for the first one's, and take it
    slean_lean::env::session_base::offer_repeated_imports(BASES);
    // (what `lean` does once it has read its arguments, `slean_rt::startup::run_shell`)
    slean_rt::io::lean_io_mark_end_initialization();
    slean_rt::task::lean_init_task_manager();
    let room_kb = slean_base::mem::available().map_or(u64::MAX, |b| b / 1024);
    let own_kb = || anon_kb(std::process::id()).unwrap_or(0);
    let n = snippets.len();
    let files: Vec<Arc<Snippet>> = snippets.into_iter().map(Arc::new).collect();
    let work = Arc::new((files, Mutex::new((0, 0)))); // (the next file, those running)
    let threads: Vec<_> = (0..jobs.min(n))
        .map(|_| {
            let work = work.clone();
            std::thread::spawn(move || {
                let (files, turn) = &*work;
                loop {
                    let i = {
                        let mut t = turn.lock().unwrap_or_else(|e| e.into_inner());
                        let (next, running) = *t;
                        if next == files.len() || running == 0 && next > 0 && own_kb() > room_kb {
                            return;
                        }
                        let taken = own_kb().max(running * FILE_KB);
                        if running > 0 && taken.saturating_add(FILE_KB) > room_kb {
                            drop(t);
                            std::thread::sleep(MEMORY_CHECK_EVERY);
                            continue;
                        }
                        *t = (next + 1, running + 1);
                        next
                    };
                    run_file(i, &files[i]);
                    turn.lock().unwrap_or_else(|e| e.into_inner()).1 -= 1;
                }
            })
        })
        .collect();
    for t in threads {
        let _ = t.join();
    }
    Ok(0)
}

/// File `i` of the worker checked as a session beside the others, and its answer reported. One that ends
/// otherwise than with an answer or by its own exit (a stack overflow), or that needs a process of its
/// own (spec 044 FR48), gets none: the parent checks it alone.
#[cfg(all(target_os = "linux", feature = "slean-runtime"))]
fn run_file(i: usize, s: &Arc<Snippet>) {
    emit(&json!({"begin": i}));
    let session = slean_rt::session::Session::new();
    let ended = run_beside(&session, {
        let (s, session) = (s.clone(), session.clone());
        move || match import(&s) {
            Ok(env) => elaborate(i, &s, env, &session),
            Err(r) => r,
        }
    });
    match answer(i, s, &session, ended) {
        Ok(r) => emit(&json!({"done": i, "result": r})),
        Err(why) => slean_base::logln!(
            "own-process",
            "file {} is checked alone: {why:?} {}",
            s.id,
            session.left_for()
        ),
    }
}

/// File `i`'s answer once its session ended: `ended`'s, unless it ran past its time limit or ended its
/// process.
fn answer(
    i: usize,
    s: &Snippet,
    session: &slean_rt::session::Session,
    ended: Result<Json, slean_rt::session::Ended>,
) -> Result<Json, slean_rt::session::Ended> {
    let run = {
        let mut running = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
        let at = running.files.iter().position(|f| f.0 == i);
        at.map(|k| running.files.remove(k))
    };
    if run.as_ref().is_some_and(|f| f.3) {
        let timeout = std::time::Duration::from_millis(WORKER_TIMEOUT_MS.load(Ordering::Relaxed));
        return Ok(timeout_failure(&s.id, Some(timeout)));
    }
    if let Some(code) = session.exit_code() {
        // spec 033 FR6: a file that ends its process (`IO.Process.exit` in `#eval`) fails as a crash
        let error = format!("the checker crashed on this file (exit status: {code})");
        return Ok(failure(&s.id, &error, run.map_or(0.0, |f| ms(f.1))));
    }
    ended
}

/// `f` as the session `session` on a thread of its own, beside others: its streams lead nowhere, since its
/// answer is its messages.
#[cfg(all(target_os = "linux", feature = "slean-runtime"))]
fn run_beside(
    session: &Arc<slean_rt::session::Session>,
    f: impl FnOnce() -> Json + Send + 'static,
) -> Result<Json, slean_rt::session::Ended> {
    use slean_rt::session::Ended;
    session.shares_process(true);
    for i in 0..3 {
        let null = std::fs::File::options()
            .read(true)
            .write(true)
            .open("/dev/null");
        let captured = null.and_then(|f| session.capture(i, f.into()));
        if captured.is_err() {
            return Err(Ended::Left);
        }
    }
    crate::lake_worker::run_session(session, f).unwrap_or(Err(Ended::Left))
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

/// The options `lean` runs a file with (`runFrontend`): trimmed command-line snapshots, and
/// asynchronous elaboration of proofs.
fn file_options() -> lean_types::lean::data::options::Options {
    use slean_lean::lean_globals::lean;
    [
        lean::core_m::CMDLINE_SNAPSHOTS.get(),
        lean::core_m::R_ASYNC.get(),
    ]
    .into_iter()
    .fold(lean::data::options::EMPTY.get().clone(), |opts, o| {
        slean_lean::data::data::options::option_set_if_not_set(
            lean::data::kv_map::INST_VALUE_BOOL.get().clone(),
            opts,
            o.clone(),
            lean_types::Boxed::new(true),
        )
    })
}

/// A file's header imported (`processHeaderCore`, as `lean` does), or the file's answer.
fn import(s: &Snippet) -> Result<LeanEnvironment, Json> {
    let env = import_header(&s.code, &file_options()).map_err(|e| failure(&s.id, &e, 0.0))?;
    // spec 033 FR11: what the import took, which the memory limit leaves out (a pack's modules are
    // built in the worker's own memory, not mapped)
    if let Some(kb) = anon_kb(std::process::id()) {
        emit(&json!({"imported": kb}));
    }
    Ok(env)
}

fn import_header(
    code: &str,
    opts: &lean_types::lean::data::options::Options,
) -> Result<LeanEnvironment, String> {
    let split = split_header(code, "<batch>")?;
    let imports = slean_lean::elab::import::header_to_imports(split.header.clone(), true);
    let is_module = slean_lean::elab::import::header_is_module(&split.header);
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

/// File `i`'s commands elaborated on its import (`Lean.Elab.process`), in `session`, which the worker's
/// watch interrupts, with the tasks the file starts, once it runs past the limit (spec 033 FR7).
fn elaborate(
    i: usize,
    s: &Snippet,
    env: LeanEnvironment,
    session: &Arc<slean_rt::session::Session>,
) -> Json {
    let started = Instant::now();
    emit(&json!({"start": i}));
    RUNNING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .files
        .push((i, started, session.clone(), false));
    // spec 017 FR48, spec 023 FR8: as the command line elaborates a module (`run_frontend`'s batch
    // elaboration): a theorem's body is served from the proof-term cache and stored there, and info
    // trees no linter reads are dropped (a file's result is its messages, which nothing here takes from
    // an info tree).
    let _batch = slean_lean::elab::info_tree::batch::enter_batch(false, true);
    // spec 006 FR13: none of another file's memos
    slean_lean::session::ElabSession::run(|| check(i, s, env, started))
}

fn check(i: usize, s: &Snippet, env: LeanEnvironment, started: Instant) -> Json {
    let file_name = format!("<file {i}>");
    let split = match split_header(&s.code, &file_name) {
        Ok(x) => x,
        Err(e) => return failure(&s.id, &e, ms(started)),
    };
    let line_offset = s.code[..split.body_start].matches('\n').count();
    let body = &s.code[split.body_start..];
    // spec 033 FR12: what the file declares, also what its last environment lacks
    let claims = slean_lean::env::claims::Recording::of_session();
    let r = slean_lean::elab::frontend::process(
        LString::new(body),
        env.clone(),
        file_options(),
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
        &env,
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 033 FR2: files with the same imports share a measure of their memory, whatever their headers'
    /// spelling; a comment hides no import and no `module` on its line.
    #[test]
    fn files_that_import_the_same_have_one_key() {
        let a = imports_of("import Mathlib\nimport Std\n\ntheorem t : True := trivial\n");
        let same = "/- a comment\n  more -/ import Mathlib\n-- note\nimport  Std\ndef x := 1\n";
        assert_eq!(a, imports_of(same));
        assert_ne!(a, imports_of("import Std\nimport Mathlib\n"));
        assert_ne!(a, imports_of("theorem t : True := trivial"));
        let commented = |rest: &str| imports_of(&format!("/- a comment -/ {rest}"));
        assert_ne!(commented("import A\n"), commented("import B\n"));
        assert_eq!(commented("import A\n"), imports_of("import A\n"));
        assert_ne!(commented("module\nimport A\n"), commented("import A\n"));
    }
}

//! `slean verify-batch`: many independent Lean files checked at once, each as `lean <file>` checks
//! it (spec 033).
//!
//! Each file has a worker process of its own (`--worker`), so that nothing one file's code does
//! reaches another's answer (FR2): it imports the file's header (`Lean.Elab.processHeaderCore`)
//! and elaborates its commands on that environment (`Lean.Elab.process`, the command loop `lean` runs
//! after the header) on a task of Lean's thread pool. A file's verdict is the one `lean <file>` gives:
//! its errors, and whether a declaration uses `sorry`; `--strict` adds the axioms and the kernel's
//! check of everything the file declared (slean-lean's `env::claims`, FR12).

use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_base::sync::{Arc, Mutex, OnceLock};
use slean_lean::env::add_decl::{AtWork, asks_for_unchecked};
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

/// The worker process's file.
static FILE: OnceLock<Snippet> = OnceLock::new();

/// `--forbid-axioms`: a file whose declarations use an axiom beyond the standard ones is not `ok`.
static FORBID_AXIOMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--kernel-replay`: each file's constants are checked again by the kernel (spec 033 FR9).
static KERNEL_REPLAY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--memory-limit-mb`, in KiB (0: none): a worker whose private memory (`RssAnon` plus `VmSwap`)
/// goes over it is stopped, and the file that took it there found as a crash's is (spec 033 FR11).
static MEMORY_LIMIT_KB: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Worker processes started (one a file, and one more for a file that crashed it).
static WORKERS: AtomicUsize = AtomicUsize::new(0);

/// `--timeout-ms` in a worker, in ms (0: none): a file still running after it is interrupted in
/// place (spec 033 FR7, [`watch_deadline`]).
static WORKER_TIMEOUT_MS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How long after its wall-clock limit a file interrupted in place may take to stop (its
/// elaboration's next interrupt check, its tasks' end) before its worker is stopped (spec 033
/// FR7): a quarter of the limit, at least 2 s.
fn grace(timeout: std::time::Duration) -> std::time::Duration {
    (timeout / 4).max(std::time::Duration::from_secs(2))
}

/// A worker's file as it runs: when it started, its session (whose interruption stops its elaboration and
/// its tasks), and whether it was interrupted for running past the limit (spec 033 FR7).
struct Running {
    started: Instant,
    session: Arc<slean_rt::session::Session>,
    late: bool,
}

static RUNNING: Mutex<Option<Running>> = Mutex::new(None);

/// spec 033 FR7: a worker's watch of its file's wall-clock limit: still running `timeout` after it started,
/// the file has its session interrupted (`IO.checkCanceled` true in its elaboration and its tasks), so that
/// it stops at its next check and fails as a timeout.
fn watch_deadline(timeout: std::time::Duration) {
    let _ = slean_base::thread::Builder::new()
        .name("verify-batch-deadline".into())
        .spawn(move || {
            loop {
                std::thread::sleep(std::time::Duration::from_millis(20));
                let mut r = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(r) = r.as_mut().filter(|r| !r.late)
                    && r.started.elapsed() >= timeout
                {
                    r.session.interrupt();
                    r.late = true;
                }
            }
        });
}

/// How often a worker's memory is read against `--memory-limit-mb`.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(50);

/// What the process `pid` holds of its own ([`slean_base::mem::held_by`]), in KiB: imported modules' mapped files are
/// shared and not counted, and the pages that are swapped out still are (a worker whose cold pages were swapped would
/// otherwise pass the limit holding more).
pub(crate) fn own_kb(pid: u32) -> Option<u64> {
    slean_base::mem::held_by(pid).map(|h| h.own >> 10)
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
    let headers: Vec<String> = snippets.iter().map(|s| imports_of(&s.code)).collect();
    let groups: std::collections::HashSet<String> = headers.iter().cloned().collect();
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
            watch_deadline(t);
        }
        for s in snippets {
            run_here(s)?;
        }
        return Ok(0);
    } else {
        run_alone_each(snippets, headers, jobs, timeout)?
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
    for k in 0..jobs.min(n) {
        let (batch, tx) = (batch.clone(), tx.clone());
        // A machine whose threads are all taken starts fewer of them (the files wait for those that run), and none is an error that says so,
        // not a panic (Dec 25, 2026: a batch on a full machine ended with one, and its caller read an older batch's answers).
        let started = slean_base::thread::Builder::new().spawn(move || {
            let (files, headers, gate, next) = &*batch;
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(s) = files.get(i) else { return };
                let place = gate.enter(&headers[i]);
                let r = run_alone(s, timeout, &place);
                if tx.send((i, r)).is_err() {
                    return;
                }
            }
        });
        match started {
            Ok(_) => {}
            Err(e) if k == 0 => return Err(format!("no thread could be started: {e}")),
            Err(_) => break,
        }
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
            room_kb: slean_base::mem::available() / 1024,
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

/// Checks a file in a process of its own (`slean verify-batch --worker`), so that one that brings its process
/// down (a stack overflow, an abort) takes no other file with it. A file its worker died on is run once
/// more, in another; when that one dies too, it fails with "the checker crashed" (spec 033 FR6). With a
/// wall-clock limit, a file running past it fails as a timeout (FR7).
fn run_alone(
    s: &Snippet,
    timeout: Option<std::time::Duration>,
    place: &Place<'_>,
) -> Result<Json, String> {
    let mut again = true;
    loop {
        let run = run_worker(s, timeout, place)?;
        if let Some(r) = run.done {
            return Ok(r);
        }
        if run.timed_out {
            return Ok(timeout_failure(&s.id, timeout));
        }
        // (one that died before it started the file, on the header or the runtime, would again)
        if !(run.started && std::mem::take(&mut again)) {
            return Ok(failure(&s.id, &run.crash_message(), 0.0));
        }
    }
}

/// What a file imports, as Lean's parser of headers reads it: files that import the same take the same
/// memory for it ([`Gate`]), whatever their headers' spelling. Nothing else goes by it: a file's worker imports
/// what the file itself says.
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

/// What a worker process reported before it exited.
struct WorkerRun {
    /// The file's result.
    done: Option<Json>,
    /// Whether the file started: its header was imported.
    started: bool,
    /// Whether the worker was stopped with the file still running past the wall-clock limit.
    timed_out: bool,
    /// Whether the worker was stopped for going over `--memory-limit-mb`.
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

/// One worker process on the file `s`: its reports read as they come, and the worker stopped when the file
/// runs past `timeout`.
fn run_worker(
    s: &Snippet,
    timeout: Option<std::time::Duration>,
    place: &Place<'_>,
) -> Result<WorkerRun, String> {
    use std::io::Read;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    WORKERS.fetch_add(1, Ordering::Relaxed);
    let mut worker = std::process::Command::new(exe);
    worker
        .args([crate::COMMAND, "verify-batch", "--worker", "-"])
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
        .stderr(std::process::Stdio::piped());
    let mut child = slean_base::thread::with_room(|| worker.spawn())
        .map_err(|e| format!("verify-batch worker: {e}"))?;
    let nonce = fresh_nonce();
    let mut input = json!({"nonce": nonce}).to_string();
    input.push('\n');
    input.push_str(&json!({"id": s.id, "code": s.code}).to_string());
    input.push('\n');
    let mut stdin = child.stdin.take().ok_or("worker stdin")?;
    let mut stderr_pipe = child.stderr.take().ok_or("worker stderr")?;
    let stdout = child.stdout.take().ok_or("worker stdout")?;
    let (tx, rx) = std::sync::mpsc::channel::<String>();
    let spawn = slean_base::thread::Builder::new;
    let threads = spawn()
        .spawn(move || stdin.write_all(input.as_bytes()))
        .and_then(|writer| {
            let stderr_reader = spawn().spawn(move || {
                let mut s = String::new();
                let _ = stderr_pipe.read_to_string(&mut s);
                s
            })?;
            let stdout_reader = spawn().spawn(move || {
                for line in std::io::BufReader::new(stdout).lines() {
                    let Ok(line) = line else { break };
                    if tx.send(line).is_err() {
                        break;
                    }
                }
            })?;
            Ok((writer, stderr_reader, stdout_reader))
        });
    let (writer, stderr_reader, stdout_reader) = match threads {
        Ok(t) => t,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("no thread could be started for a worker: {e}"));
        }
    };
    let (mut done, mut started, mut timed_out) = (None, None, false);
    let (mut over_memory, mut last_memory_check) = (false, Instant::now());
    // The worker's private memory once it imported its header (spec 033 FR11).
    let mut imported_kb = 0u64;
    loop {
        match rx.recv_timeout(std::time::Duration::from_millis(20)) {
            Ok(l) => {
                let Ok(v) = serde_json::from_str::<Json>(&l) else {
                    continue;
                };
                if v.get("nonce").and_then(Json::as_str) != Some(nonce.as_str()) {
                    continue;
                }
                if v.get("start").is_some() {
                    started = Some(Instant::now());
                } else if let Some(kb) = v.get("imported").and_then(Json::as_u64) {
                    imported_kb = kb;
                    place.imported(kb);
                } else if let Some(r) = v.get("result") {
                    done = Some(r.clone());
                }
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
        }
        // The file still runs (a header's import, which is no file's own time and memory, is left out).
        let Some(started) = started.filter(|_| done.is_none() && !timed_out && !over_memory) else {
            continue;
        };
        // spec 033 FR7: the worker interrupts its file at the limit; one still running after the grace
        // period (an elaboration that checks for no interrupt) has the worker stopped.
        if timeout.is_some_and(|t| started.elapsed() >= t + grace(t)) {
            let _ = child.kill();
            timed_out = true;
            continue;
        }
        let limit_kb = MEMORY_LIMIT_KB.load(Ordering::Relaxed);
        if limit_kb > 0 && last_memory_check.elapsed() >= MEMORY_CHECK_EVERY {
            last_memory_check = Instant::now();
            if own_kb(child.id()).is_some_and(|kb| kb.saturating_sub(imported_kb) > limit_kb) {
                let _ = child.kill();
                over_memory = true;
            }
        }
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    let _ = writer.join();
    let _ = stdout_reader.join();
    let stderr = stderr_reader.join().unwrap_or_default();
    Ok(WorkerRun {
        done,
        started: started.is_some(),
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

/// Runs the worker's file in this process: Lean starts as the `lean` executable does, imports the file's header
/// and elaborates the file on the pool.
fn run_here(snippet: Snippet) -> Result<(), String> {
    if FILE.set(snippet).is_err() {
        return Err("a worker checks one file".into());
    }
    slean_frontend::set_up();
    // spec 017 FR48: the files are elaborated as the command line elaborates a module (`run_frontend`'s batch elaboration): a
    // theorem's body is served from the proof-term cache and stored there (a file's result is its messages, which nothing here
    // takes from an info tree).
    let _batch = slean_lean::elab::info_tree::batch::enter_batch();
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    let code = lean_obj::lean_main::run_lean_main_with_args(cargs, init, worker_main);
    match code {
        0 => Ok(()),
        _ => Err(format!("the worker exited with {code}")),
    }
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
    let input_ctx = slean_lean::parser::safe::extension::mk_input_context(
        &LString::new(code),
        &LString::new(file_name),
        true,
        &PosRaw::mk(Nat::small(code.len())),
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

/// The worker's Lean `main`: its file's header imported, the file elaborated on the pool.
fn worker_main(_args: Obj) -> Result<Obj, Obj> {
    let s = FILE.get().expect("set");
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
    let env = match import_header(&s.code, &opts) {
        Ok(env) => env,
        Err(e) => {
            emit(&json!({"result": failure(&s.id, &e, 0.0)}));
            return Ok(Obj::boxed(0));
        }
    };
    // spec 033 FR11: what the header's import took, which the memory limit leaves out (a pack's modules
    // are built in the worker's own memory, not mapped).
    emit(&json!({"imported": slean_base::mem::held().own >> 10}));
    let work = Work {
        env: Shared::new(env),
        opts: Shared::new(opts),
    };
    let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
        work.run(s);
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let task =
        slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    lean_types::Task::<Obj>::from_obj(task.into_obj()).get();
    Ok(Obj::boxed(0))
}

/// `Task.Priority.max`: the file runs on one of the pool's threads.
const PRIO_MAX: usize = 8;

/// The header of the file `code` imported (`processHeaderCore`, as `lean` does).
fn import_header(
    code: &str,
    opts: &lean_types::lean::data::options::Options,
) -> Result<lean_types::lean::environment::LeanEnvironment, String> {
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
    // An import clears the flag that a process sets once at its start (`withImporting`): set again for the
    // file's commands, which may import too (`#eval` of `importModules`).
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    Ok(env)
}

/// What the worker's file is elaborated on.
struct Work {
    env: Shared<lean_types::lean::environment::LeanEnvironment>,
    opts: Shared<lean_types::lean::data::options::Options>,
}

impl Work {
    /// Checks the file and reports its result.
    fn run(&self, s: &Snippet) {
        emit(&json!({"start": true}));
        // spec 033 FR7: the file in a session of its own, which the worker's watch interrupts (with the tasks
        // the file starts) once it runs past the limit.
        let session = slean_rt::session::Session::new();
        let started = Instant::now();
        *RUNNING.lock().unwrap_or_else(|e| e.into_inner()) = Some(Running {
            started,
            session: session.clone(),
            late: false,
        });
        // spec 006 FR13: in an elaboration session, as every file.
        let r = session
            .run(|| {
                // (the batch elaboration's flag is the session's own: spec 017 FR48's hits and stores, as in the worker's own)
                let _batch = slean_lean::elab::info_tree::batch::enter_batch();
                slean_lean::session::ElabSession::run(|| self.check(s))
            })
            .unwrap_or_else(|_| failure(&s.id, "internal error (panic)", 0.0));
        let running = RUNNING.lock().unwrap_or_else(|e| e.into_inner()).take();
        let r = if running.is_some_and(|r| r.late) {
            let timeout =
                std::time::Duration::from_millis(WORKER_TIMEOUT_MS.load(Ordering::Relaxed));
            emit(&json!({"result": timeout_failure(&s.id, Some(timeout))}));
            // Its tasks, interrupted with it, may go on: the worker ends without them.
            slean_rt::ending::process_exit(0);
        } else if let Some(code) = session.exit_code() {
            // spec 033 FR6: a file that ends its process (`IO.Process.exit` in `#eval`) fails as a crash.
            failure(
                &s.id,
                &format!("the checker crashed on this file (exit status: {code})"),
                ms(started),
            )
        } else {
            r
        };
        session.end();
        emit(&json!({"result": r}));
    }

    /// One file's commands elaborated on the imported environment (`Lean.Elab.process`).
    fn check(&self, s: &Snippet) -> Json {
        let started = Instant::now();
        let file_name = "<file 0>";
        let split = match split_header(&s.code, file_name) {
            Ok(x) => x,
            Err(e) => return failure(&s.id, &e, ms(started)),
        };
        let line_offset = s.code[..split.body_start].matches('\n').count();
        let body = &s.code[split.body_start..];
        // spec 014 FR103: the text is at work until the answer is there, whose axioms go by what it asks for: each constant that
        // nobody checked is one. (With `--kernel-replay` the kernel checks them all.)
        let text = AtWork::file(|| asks_for_unchecked(&s.code, self.opts.get()));
        let replay = KERNEL_REPLAY.load(Ordering::Relaxed);
        let asks = text.as_ref().is_some_and(AtWork::asks);
        // spec 033 FR12: what the file declares, also what its last environment lacks
        let claims = slean_lean::env::claims::Recording::of_process();
        let r = slean_lean::elab::frontend::process(
            LString::new(body),
            self.env.get().clone(),
            self.opts.get().clone(),
            LOption::some(LString::new(file_name)),
        );
        let (env_after, msgs) = match r {
            Ok(p) => (p.fst().clone(), p.snd().clone()),
            Err(e) => {
                let e = slean_init::system::init::system::io_error::to_string(e);
                return failure(&s.id, e.as_str(), ms(started));
            }
        };
        let mut messages = messages_of(&msgs, line_offset);
        // spec 014 FR99, FR103, FR105: what `lean` asks at the end of a run, and that it's the batch's import still which the file's
        // declarations are judged over
        use slean_lean::env::module_data::{check_declared, check_goes_on};
        let end = check_goes_on(&env_after, self.env.get())
            .and_then(|()| check_declared(&env_after, Some(self.env.get()), asks));
        if let Err(e) = end {
            let e = slean_init::system::init::system::io_error::to_string(e);
            messages.push(json!({
                "severity": "error", "line": 1, "column": 0,
                "text": e.as_str(),
            }));
        }
        let _text = text.filter(|_| !replay);
        // `--kernel-replay`: what the file declared checked again by the kernel, from the imported
        // environment (`Lean.Kernel.Environment.replay`, as `leanchecker` does), whatever options
        // or metaprograms added it (`debug.skipKernelTC`, `addDecl` from `run_cmd`).
        let judged =
            slean_lean::env::claims::judge(self.env.get(), &env_after, &claims.finish(), replay);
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

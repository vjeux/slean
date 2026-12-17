//! `slean verify-batch`: many independent Lean files checked in one warm process (spec 033;
//! perf/OPPORTUNITIES.md's import-header pooling row, after the Kimina Lean Server,
//! arXiv:2504.21230).
//!
//! The files are grouped by their header (their imports), and one worker process checks every
//! group, one after another (spec 011 FR32): it imports each group's header once
//! (`Lean.Elab.processHeaderCore`, through the environment loader, which keeps the process's
//! imports and extends one when a header imports more modules after another's) and elaborates the
//! group's files' commands on the imported environment (`Lean.Elab.process`, the command loop
//! `lean` runs after the header) on tasks of Lean's thread pool, all of them sharing the
//! environment by reference. Each environment sees what its own imports registered (environment
//! extensions, spec 011 FR30; the registries initializers fill, FR32), as a process importing only
//! that header does. A file's verdict is the one `lean <file>` gives: its errors, and whether a
//! declaration uses `sorry`.

use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_snapshot_client::batch::header_key;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

const USAGE: &str = "usage: slean verify-batch [IN.jsonl | -] [--out OUT.jsonl] [--jobs N] [--timeout-ms T]
                          [--forbid-axioms] [--kernel-replay] [--strict] [--memory-limit-mb M]

Checks many independent Lean files in one warm process per header: each header (its imports) is
imported once, and the files' commands are elaborated on it in parallel. Input: one JSON object
per line, {\"id\": ..., \"code\": \"<a Lean file>\"} or {\"id\": ..., \"path\": \"<file>\"}. Output: one
JSON line per input, in input order:
  {\"id\", \"ok\", \"errors\", \"sorry\", \"axioms\", \"messages\": [{\"severity\", \"line\", \"column\", \"text\"}], \"elapsedMs\"}
where ok means no error and no declaration using `sorry`. A summary goes to stderr.

  --jobs N        files elaborated at once (default: the machine's parallelism)
  --timeout-ms T  fail a file still running after T ms (its worker is stopped; the others
                  run again), on top of the `maxHeartbeats` limit
  --forbid-axioms a file whose declarations use an axiom beyond propext, Classical.choice and
                  Quot.sound (its `axioms`, always reported) is not ok
  --kernel-replay check each file's constants again with the kernel, from the imported
                  environment, whatever options or metaprograms added them (as leanchecker)
  --strict        --forbid-axioms and --kernel-replay
  --memory-limit-mb M  stop a worker whose private memory goes over M MB; the file that took it
                  there fails, the others run again (as for a crash)
  --out F         write the results to F instead of stdout";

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

/// `--memory-limit-mb`, in KiB (0: none): a worker whose private memory (`RssAnon`) goes over it is
/// stopped, and the file that took it there found as a crash's is (spec 033 FR11).
static MEMORY_LIMIT_KB: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Worker processes started (one for the batch, more after a crash or a limit).
static WORKERS: AtomicUsize = AtomicUsize::new(0);

/// How often a worker's memory is read against `--memory-limit-mb`.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(50);

/// A process's private resident memory (`RssAnon` in /proc/PID/status), in KiB: imported
/// modules' mapped files are shared and not counted.
pub(crate) fn rss_anon_kb(pid: u32) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    s.lines()
        .find_map(|l| l.strip_prefix("RssAnon:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
}

/// The constants `after` added to the imported environment `imported`, replayed through the
/// kernel into it: the kernel's error, if one is not accepted.
fn replay_file(
    imported: &lean_types::lean::environment::LeanEnvironment,
    after: &lean_types::lean::environment::LeanEnvironment,
) -> Result<(), String> {
    use lean_containers::hash_map::HashMapExt as _;
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    let kenv = slean_lean::env::environment::to_kernel_env(after.clone());
    let constants = kenv.constants();
    let new_constants = lean_containers::phash_map::raw::foldl(
        constants.map2(),
        lean_types::lean_std::data::hash_map::basic::HashMap::<
            Name,
            lean_types::lean::declaration::ConstantInfo,
        >::empty(),
        |m, n, c| {
            m.insert(
                Name::cast_ref(n).clone(),
                lean_types::lean::declaration::ConstantInfo::cast_ref(c).clone(),
            )
        },
    );
    slean_lean::env::replay::kernel_replay(
        &new_constants,
        slean_lean::env::environment::to_kernel_env(imported.clone()),
    )
    .map(|_| ())
    .map_err(|e| {
        slean_init::system::init::system::io_error::to_string(e)
            .as_str()
            .to_string()
    })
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
    let jobs = jobs.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
    });
    let started = Instant::now();
    let snippets = read_snippets(input.as_deref().unwrap_or("-"))?;
    let n = snippets.len();
    let keys: Vec<String> = snippets.iter().map(|s| header_key(&s.code)).collect();
    let groups = slean_snapshot_client::batch::group_by_key(&keys);
    let results: Vec<Json> = if n == 0 {
        vec![]
    } else if worker {
        // A worker reports on stdout as it goes (`emit`); its parent assembles the results. A
        // file that crashes the worker leaves no core file (a multi-GB process each time).
        // 1, not 0: the kernel also skips a piped core helper (`core_pattern` starting with `|`)
        // for a limit of 1, which a limit of 0 does not stop.
        #[cfg(unix)]
        let _ = nix::sys::resource::setrlimit(nix::sys::resource::Resource::RLIMIT_CORE, 1, 1);
        run_here(snippets, jobs)?;
        return Ok(0);
    } else {
        // One worker process for every header group (spec 011 FR32), the groups one after
        // another (each uses every core): the files in group order, each group's header imported
        // once.
        let mut results: Vec<Option<Json>> = (0..n).map(|_| None).collect();
        let mut snippets: Vec<Option<Snippet>> = snippets.into_iter().map(Some).collect();
        let order: Vec<usize> = groups
            .iter()
            .flat_map(|(_, idx)| idx.iter().copied())
            .collect();
        let files: Vec<Snippet> = order
            .iter()
            .map(|&i| snippets[i].take().expect("once"))
            .collect();
        for (i, r) in order.iter().zip(run_worker_process(&files, jobs, timeout)?) {
            results[*i] = Some(r);
        }
        results
            .into_iter()
            .map(|r| r.unwrap_or(Json::Null))
            .collect()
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

/// Runs the batch's files (its header groups in order) in child processes (`slean verify-batch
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
) -> Result<Vec<Json>, String> {
    let n = group.len();
    let mut results: Vec<Option<Json>> = (0..n).map(|_| None).collect();
    let mut pending: Vec<usize> = (0..n).collect();
    while !pending.is_empty() {
        let files: Vec<&Snippet> = pending.iter().map(|&i| &group[i]).collect();
        let run = run_worker_once(&files, jobs, timeout)?;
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
            let one = run_worker_once(&files, 1, timeout)?;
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
) -> Result<WorkerRun, String> {
    use std::io::Read;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    WORKERS.fetch_add(1, Ordering::Relaxed);
    let mut child = std::process::Command::new(exe)
        .args(["verify-batch", "--worker", "--jobs", &jobs.to_string(), "-"])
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
        if let Some(t) = timeout
            && !killed
        {
            let late: Vec<usize> = running
                .iter()
                .filter(|(_, s)| s.elapsed() >= t)
                .map(|(k, _)| *k)
                .collect();
            if !late.is_empty() {
                let _ = child.kill();
                killed = true;
                timed_out = late;
            }
        }
        let limit_kb = MEMORY_LIMIT_KB.load(Ordering::Relaxed);
        if limit_kb > 0
            && !killed
            && !over_memory
            && last_memory_check.elapsed() >= MEMORY_CHECK_EVERY
        {
            last_memory_check = Instant::now();
            if rss_anon_kb(child.id()).is_some_and(|kb| kb > limit_kb) {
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
    link_ports();
    // Native code of the packages, as the frontend loads it (spec 015 FR4).
    crate::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(crate::aot::note_import);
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

/// The ports' entry points, as `slean_frontend::lean_main_with` references them: each keeps its
/// crate's code (and Rust-to-Rust slot entries, spec 016 FR26) in the link.
pub(crate) fn link_ports() {
    std::hint::black_box(slean_frontend::interpreter_entry_points());
    std::hint::black_box(slean_frontend::compacted_region_entry_points());
    std::hint::black_box(slean_frontend::import_image_entry_points());
    std::hint::black_box(slean_frontend::lean_entry_points());
    std::hint::black_box(slean_frontend::kernel_entry_points());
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

// spec 036 FR2: v4.37's `parseHeader inputCtx (startPos : String.Pos.Raw := 0)` takes the
// position to start at; its Lean source changed, so its port is held there and its compiled
// original runs. Declared here, not in slean-lean: a port crate invokes no version macro (spec
// 036 FR9). `slean repl` calls it too.
slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lean.Parser.parseHeader inputCtx startPos` (v4.37)
        #[slot]
        pub(crate) fn parse_header_at(
            input_ctx: lean_types::lean::parser::types::InputContext,
            start_pos: lean_types::init::prelude::PosRaw,
        ) -> core::result::Result<
            lean_types::Prod<
                lean_types::init::prelude::TSyntax,
                lean_types::Prod<
                    lean_types::lean::parser::module::ModuleParserState,
                    lean_types::lean::message::MessageLog,
                >,
            >,
            lean_types::init::system::io_error::Error,
        > = "l_Lean_Parser_parseHeader";
    }
}

fn split_header(code: &str, file_name: &str) -> Result<Split, String> {
    let input_ctx = slean_lean::parser::safe::extension::ext_entries3::mk_input_context(
        LString::new(code),
        LString::new(file_name),
        true,
        PosRaw::mk(Nat::small(code.len())),
    );
    // v4.37 adds `startPos := 0`.
    let r = slean_version::if_else_ge_4_37!({
        crate::verify_batch::parse_header_at(input_ctx.clone(), PosRaw::mk(Nat::small(0)))
    } else {
        slean_lean::parser::safe::module::parse_header(input_ctx.clone()).map(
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
    })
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
            Ok(env) => {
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
            // spec 006 FR13: each file in its own elaboration session, so that it starts with none
            // of the last file's memos on this thread.
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                slean_lean::session::ElabSession::run(|| self.check(i, s))
            }))
            .unwrap_or_else(|_| failure(&s.id, "internal error (panic)", 0.0));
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
        // `--kernel-replay`: the file's constants checked again by the kernel, from the imported
        // environment (`Lean.Kernel.Environment.replay`, as `leanchecker` does), whatever options
        // or metaprograms added them (`debug.skipKernelTC`, `addDecl` from `run_cmd`).
        if KERNEL_REPLAY.load(Ordering::Relaxed)
            && let Err(e) = replay_file(self.env.get(), &env_after)
        {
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
        let (axioms, uses_sorry_ax) = file_axioms(&env_after);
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
            "axioms": axioms,
            "messages": messages,
            "elapsedMs": ms(started),
        })
    }
}

/// The axioms the file's declarations depend on beyond Lean's standard ones (`propext`,
/// `Classical.choice`, `Quot.sound`; `sorryAx` is the `sorry` verdict): an `axiom` the file
/// declares, the axiom `native_decide` adds for its result, and so on (`Lean.collectAxioms` over the
/// constants the file added, imported ones read from their modules' precomputed entries).
fn file_axioms(env: &lean_types::lean::environment::LeanEnvironment) -> (Vec<String>, bool) {
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    const STANDARD: [&str; 4] = ["propext", "Classical.choice", "Quot.sound", "sorryAx"];
    let kenv = slean_lean::env::environment::to_kernel_env(env.clone());
    let constants = kenv.constants();
    let names: Vec<Name> =
        lean_containers::phash_map::raw::foldl(constants.map2(), Vec::new(), |mut v, n, _| {
            v.push(Name::cast_ref(n).clone());
            v
        });
    // `pure` for `collectAxioms`' continuation: the axioms themselves.
    let pure = lean_obj::closure::Closure::from_fn(2, |args| args[1].clone());
    let mut out = std::collections::BTreeSet::new();
    let mut sorry_ax = false;
    for c in names {
        let r = slean_lean::env::collect_axioms::generic::collect_lam_0(
            slean_lean::env::collect_axioms::generic::INST_INHABITED_STATE
                .get()
                .clone(),
            c.into_obj(),
            pure.clone().into_obj(),
            env.clone().into_obj(),
        );
        for a in lean_obj::LArray::<Name>::from_obj(r).iter() {
            let s =
                slean_init::core_data::init::data::to_string::name::name_to_string(a.clone(), true)
                    .as_str()
                    .to_string();
            if s == "sorryAx" {
                sorry_ax = true;
            } else if !STANDARD.contains(&s.as_str()) {
                out.insert(s);
            }
        }
    }
    (out.into_iter().collect(), sorry_ax)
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

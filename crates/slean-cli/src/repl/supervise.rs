//! Crash isolation for `slean repl` (spec 034 FR11). `slean repl` checks the requests in a worker
//! process (`slean repl --worker`, the in-process loop) behind this one, which runs no Lean code: it
//! reads requests as the reference does (`getLines`), forwards them, and copies each response
//! (the lines up to a blank line). A request carrying `"slean": {"isolate": true}` that kills
//! the worker (a stack overflow, an abort, a panic in ported code, the process exiting from
//! `#eval`) is answered with an error, and a new worker replays the session's earlier requests,
//! so that the session goes on, with its ids, as if the request had not been sent. Any other
//! request that kills the worker ends the session the way it ends the reference REPL's.

use std::io::{BufRead, BufReader, Write};
use std::os::unix::process::ExitStatusExt as _;
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

/// How often the worker's memory is read while a request with a memory limit runs.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(20);

/// A request as `getLines` read it: its trimmed lines joined, and the line that ended them (blank,
/// or what was left at the end of the input).
struct Query {
    lines: String,
    end: String,
}

impl Query {
    /// The request as the reference loop sees it.
    fn text(&self) -> String {
        format!("{}{}", self.lines, self.end)
    }
}

struct Worker {
    child: Arc<Mutex<Child>>,
    pid: u32,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl Worker {
    fn spawn(args: &[String]) -> Result<Worker, String> {
        let exe = std::env::current_exe().map_err(|e| format!("slean repl: {e}"))?;
        let mut child = Command::new(exe)
            .arg("repl")
            .arg("--worker")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("slean repl: cannot start its worker: {e}"))?;
        let stdin = child.stdin.take();
        let stdout = BufReader::new(
            child
                .stdout
                .take()
                .ok_or("slean repl: worker without stdout")?,
        );
        Ok(Worker {
            pid: child.id(),
            child: Arc::new(Mutex::new(child)),
            stdin,
            stdout,
        })
    }

    /// Sends a request so that the worker's `getLines` reads it as this process did: its lines
    /// joined, on one line, then the line that ended them, or the end of the input; its response
    /// (the lines up to and with the blank line after it), or `None` when the worker ended first.
    fn ask(&mut self, query: &Query) -> Option<String> {
        let stdin = self.stdin.as_mut()?;
        let mut text = String::new();
        if !query.lines.is_empty() {
            text.push_str(&query.lines);
            text.push('\n');
        }
        text.push_str(&query.end);
        if stdin
            .write_all(text.as_bytes())
            .and_then(|()| stdin.flush())
            .is_err()
        {
            return None;
        }
        if !query.end.ends_with('\n') {
            // The input ended there: so does the worker's.
            drop(self.stdin.take());
        }
        let mut response = String::new();
        loop {
            let mut line = String::new();
            match self.stdout.read_line(&mut line) {
                Ok(0) | Err(_) => return None,
                Ok(_) => {
                    let blank = line == "\n";
                    response.push_str(&line);
                    if blank {
                        return Some(response);
                    }
                }
            }
        }
    }

    /// Ends the worker's input and waits for it.
    fn finish(mut self) -> Option<ExitStatus> {
        drop(self.stdin.take());
        self.child
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .wait()
            .ok()
    }

    /// `ask`, the worker killed if its private memory goes over `limit_kb` meanwhile; whether it
    /// was.
    fn ask_within(&mut self, query: &Query, limit_kb: Option<u64>) -> (Option<String>, bool) {
        let Some(limit_kb) = limit_kb else {
            return (self.ask(query), false);
        };
        let done = Arc::new(AtomicBool::new(false));
        let over = Arc::new(AtomicBool::new(false));
        let watch = {
            let (done, over, child, pid) =
                (done.clone(), over.clone(), self.child.clone(), self.pid);
            std::thread::spawn(move || {
                while !done.load(Ordering::SeqCst) {
                    if crate::verify_batch::rss_anon_kb(pid).is_some_and(|kb| kb > limit_kb) {
                        over.store(true, Ordering::SeqCst);
                        let _ = child.lock().unwrap_or_else(|e| e.into_inner()).kill();
                        return;
                    }
                    std::thread::sleep(MEMORY_CHECK_EVERY);
                }
            })
        };
        let response = self.ask(query);
        done.store(true, Ordering::SeqCst);
        let _ = watch.join();
        (response, over.load(Ordering::SeqCst))
    }
}

/// Whether a worker that ended died of its request: killed by a signal (an abort, a stack
/// overflow, a segmentation fault) or exited with a code other than the loop's own (0 when the
/// input ends, 1 for an uncaught exception, which ends the session as in the reference).
fn crashed(status: &ExitStatus) -> bool {
    status.signal().is_some() || !matches!(status.code(), Some(0) | Some(1))
}

fn how(status: &ExitStatus) -> String {
    match (status.signal(), status.code()) {
        (Some(s), _) => format!("killed by signal {s}"),
        (None, Some(c)) => format!("exit code {c}"),
        (None, None) => "ended".into(),
    }
}

/// The answer to an isolated request that crashed its worker.
fn crash_response(status: &ExitStatus) -> String {
    format!(
        "{{\"slean\": {{\"crash\": true}},\n \"message\":\n {}}}\n\n",
        serde_json::Value::from(format!(
            "slean: the request crashed its checker ({}); the session goes on without it",
            how(status)
        ))
    )
}

/// A request's isolation (`"slean": {"isolate": true}`, or a memory limit, `"slean":
/// {"memoryLimitMb": n}`, which implies it): whether it is isolated, and its limit in MiB.
fn isolation(query: &str) -> (bool, Option<u64>) {
    let v = serde_json::from_str::<serde_json::Value>(query).ok();
    let s = v.as_ref().and_then(|v| v.get("slean"));
    let limit = s.and_then(|s| s.get("memoryLimitMb")?.as_u64());
    let isolate = s.and_then(|s| s.get("isolate")?.as_bool()) == Some(true);
    (isolate || limit.is_some(), limit)
}

/// The answer to an isolated request that went over its memory limit.
fn memory_response(limit_mb: u64) -> String {
    format!(
        "{{\"slean\": {{\"memoryLimit\": true}},\n \"message\":\n {}}}\n\n",
        serde_json::Value::from(format!(
            "slean: the request went over its memory limit of {limit_mb} MB; the session goes on \
             without it"
        ))
    )
}

/// Whether a request recorded nothing, so that a replay must skip it: one stopped at its time
/// limit (a replay could finish it and record what the session never had).
fn recorded_nothing(response: &str) -> bool {
    serde_json::from_str::<serde_json::Value>(response.trim())
        .ok()
        .and_then(|v| v.get("slean")?.get("timeout")?.as_bool())
        == Some(true)
}

/// Ends this process the way the worker ended: the same exit code, or the same signal (sent by
/// `kill`, the only way without `unsafe`; exit code 128 + the signal if that fails).
fn end_like(status: &ExitStatus) -> i32 {
    let _ = std::io::stdout().flush();
    if let Some(sig) = status.signal() {
        let _ = Command::new("kill")
            .arg(format!("-{sig}"))
            .arg(std::process::id().to_string())
            .status();
        return 128 + sig;
    }
    status.code().unwrap_or(1)
}

/// `slean repl <args>`: the session's requests through a worker; the exit code.
pub fn main(args: &[String]) -> i32 {
    match run(args) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("{e}");
            1
        }
    }
}

fn run(args: &[String]) -> Result<i32, String> {
    let mut worker = Worker::spawn(args)?;
    // The requests the worker holds the results of, with their responses, in order.
    let mut log: Vec<(Query, String)> = vec![];
    let stdin = std::io::stdin();
    let mut r = stdin.lock();
    let stdout = std::io::stdout();
    loop {
        let (lines, end) = super::get_lines_parts(&mut r).map_err(|e| e.to_string())?;
        let query = Query { lines, end };
        let text = query.text();
        if text.is_empty() {
            let status = worker.finish().ok_or("slean repl: the worker vanished")?;
            return Ok(end_like(&status));
        }
        if text.starts_with('#') || text.starts_with("--") {
            continue;
        }
        let (isolated, limit_mb) = isolation(&text);
        let (answer, over) = worker.ask_within(&query, limit_mb.map(|mb| mb.saturating_mul(1024)));
        if let Some(response) = answer {
            let mut out = stdout.lock();
            let _ = out.write_all(response.as_bytes());
            let _ = out.flush();
            if !recorded_nothing(&response) {
                log.push((query, response));
            }
            continue;
        }
        let status = worker.finish().ok_or("slean repl: the worker vanished")?;
        let answer = match limit_mb {
            Some(mb) if over => memory_response(mb),
            _ if isolated && crashed(&status) => crash_response(&status),
            // The session ends as the reference's does (the worker reported why on stderr).
            _ => return Ok(end_like(&status)),
        };
        {
            let mut out = stdout.lock();
            let _ = out.write_all(answer.as_bytes());
            let _ = out.flush();
        }
        worker = Worker::spawn(args)?;
        for (k, (q, original)) in log.iter().enumerate() {
            match worker.ask(q) {
                Some(again) if &again == original => {}
                Some(_) => eprintln!(
                    "slean repl: request {} of the session answered differently when replayed \
                     after a crash; its results may differ from the first time",
                    k + 1
                ),
                None => {
                    return Err(format!(
                        "slean repl: request {} of the session crashed when replayed after a \
                         crash; the session cannot go on",
                        k + 1
                    ));
                }
            }
        }
    }
}

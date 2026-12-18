//! The front process of `slean repl` (spec 034 FR6, FR11). `slean repl` checks the requests in a
//! worker process (`slean repl --worker`, the loop) behind this one, which runs no Lean code: it
//! reads requests as the reference does (`getLines`), forwards them as they come so that the
//! worker can check independent ones in parallel (FR6), and copies the responses in order.
//!
//! Sessions of a shared server (`SLEAN_REPL_SERVER=SOCKET`, spec 011 FR32): a session goes to the
//! server of its first header (one per header, a child of the server at SOCKET: [`lineage_server`]),
//! whose sessions share what they import; a request importing another header moves the session to a worker process of its
//! own, its earlier requests replayed there, as the reference REPL's one process per session holds
//! every header the session imported and nothing of another client's.
//!
//! Crash isolation (FR11): a request carrying `"slean": {"isolate": true}` (or `"memoryLimitMb":
//! m`, which implies it) runs alone in the worker; if it kills the worker (a stack overflow, an
//! abort, a panic in ported code, the process exiting from `#eval`), or the worker's private
//! memory goes over m MiB meanwhile, it is answered with an error, and a new worker replays the
//! session's earlier requests, so that the session goes on, with its ids, as if the request had
//! not been sent. When the worker dies while requests without isolation are pending, a new
//! worker replays the session and takes the pending requests one at a time, so that the session
//! ends exactly where and as the reference's would (the same output, exit code or signal).

use std::collections::VecDeque;
use std::io::{BufRead, BufReader, Write};
#[cfg(windows)]
use std::net::TcpStream as ReplStream;
#[cfg(unix)]
use std::os::unix::net::UnixStream as ReplStream;
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt as _;
#[cfg(windows)]
use std::os::windows::process::ExitStatusExt as _;
use std::process::{Child, Command, ExitStatus, Stdio};

pub(super) fn connect_repl(sock: &std::path::Path) -> std::io::Result<ReplStream> {
    #[cfg(unix)]
    {
        ReplStream::connect(sock)
    }
    #[cfg(windows)]
    {
        let addr = std::fs::read_to_string(sock)?;
        ReplStream::connect(addr.trim())
    }
}
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};

/// How often the worker's memory is read while a request with a memory limit runs.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(20);

/// A request as `getLines` read it: its trimmed lines joined, and the line that ended them (blank,
/// or what was left at the end of the input).
#[derive(Clone)]
struct Query {
    lines: String,
    end: String,
}

impl Query {
    /// The request as the reference loop sees it.
    fn text(&self) -> String {
        format!("{}{}", self.lines, self.end)
    }

    /// The bytes that make the worker's `getLines` read the same request: its lines joined, on
    /// one line, then the line that ended them; and whether the input ended there.
    fn wire(&self) -> (String, bool) {
        let mut text = String::new();
        if !self.lines.is_empty() {
            text.push_str(&self.lines);
            text.push('\n');
        }
        text.push_str(&self.end);
        (text, !self.end.ends_with('\n'))
    }
}

/// What the loop waits for: a request read, the input's end, or a worker's response or end
/// (tagged with the worker's generation, so that a dead worker's last words are ignored).
enum Event {
    Query(Query),
    InputEnd,
    InputError(String),
    Response(u64, String),
    WorkerEnd(u64),
}

/// What a worker is: a process of the session's own, or a session of a shared server
/// (`SLEAN_REPL_SERVER=SOCKET`, `slean repl --serve`), which tells how the session ended in a
/// last line.
enum Backend {
    /// No worker yet: a shared server's session connects to the server of its first header.
    Idle,
    Process {
        child: Arc<Mutex<Child>>,
        pid: u32,
    },
    Server {
        stream: ReplStream,
        end: Arc<Mutex<Option<super::serve::End>>>,
        ended: mpsc::Receiver<()>,
    },
}

struct Worker {
    backend: Backend,
    stdin: Option<Box<dyn Write + Send>>,
    generation: u64,
}

/// The shared server's socket, when sessions go to one (`SLEAN_REPL_SERVER`).
fn server_socket() -> Option<std::path::PathBuf> {
    std::env::var_os("SLEAN_REPL_SERVER")
        .filter(|s| !s.is_empty())
        .map(std::path::PathBuf::from)
}

/// A connection to the shared server at `sock`, starting one there (`slean repl --serve`, left
/// running for the next clients) when none answers.
fn connect_or_start(sock: &std::path::Path) -> Result<ReplStream, String> {
    if let Ok(s) = connect_repl(sock) {
        return Ok(s);
    }
    let exe = std::env::current_exe().map_err(|e| format!("slean repl: {e}"))?;
    // The server's own messages (a crash report) go to SOCKET.log: it outlives this client.
    let log = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(sock.with_extension("log"))
        .map_err(|e| format!("slean repl: {}.log: {e}", sock.display()))?;
    let mut cmd = Command::new(exe);
    cmd.args(["repl", "--serve"])
        .arg(sock)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(log)
        .spawn()
        .map_err(|e| {
            format!(
                "slean repl: cannot start a server at {}: {e}",
                sock.display()
            )
        })?;
    let started = std::time::Instant::now();
    loop {
        match connect_repl(sock) {
            Ok(s) => return Ok(s),
            Err(e) if started.elapsed() > std::time::Duration::from_secs(60) => {
                return Err(format!(
                    "slean repl: SLEAN_REPL_SERVER={}: {e}",
                    sock.display()
                ));
            }
            Err(_) => std::thread::sleep(std::time::Duration::from_millis(20)),
        }
    }
}

/// Reads a worker's responses (the lines up to a blank one) as events, and its end: the end of
/// its output, or the server's last line (recorded in `end`).
fn read_responses(
    output: impl std::io::Read + Send + 'static,
    generation: u64,
    tx: mpsc::Sender<Event>,
    end: Option<(Arc<Mutex<Option<super::serve::End>>>, mpsc::Sender<()>)>,
) {
    std::thread::spawn(move || {
        let mut r = BufReader::new(output);
        let mut response = String::new();
        loop {
            let mut line = String::new();
            let n = r.read_line(&mut line).unwrap_or(0);
            let last = (n == 0)
                .then_some(None)
                .or_else(|| super::serve::parse_end(&line).map(Some));
            if let Some(last) = last {
                if let Some((slot, done)) = &end {
                    *slot.lock().unwrap_or_else(|e| e.into_inner()) =
                        Some(last.unwrap_or(super::serve::End::Exit(
                            1,
                            Some("slean repl: the server ended the session".into()),
                        )));
                    let _ = done.send(());
                }
                let _ = tx.send(Event::WorkerEnd(generation));
                return;
            }
            let blank = line == "\n";
            response.push_str(&line);
            if blank {
                let r = std::mem::take(&mut response);
                if tx.send(Event::Response(generation, r)).is_err() {
                    return;
                }
            }
        }
    });
}

impl Worker {
    fn spawn(
        args: &[String],
        generation: u64,
        tx: &mpsc::Sender<Event>,
        server: Option<&std::path::Path>,
    ) -> Result<Worker, String> {
        if let Some(sock) = server {
            let stream = connect_or_start(sock)?;
            // This process's directory, against which the server finds the files requests name.
            let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
            (&stream)
                .write_all(format!("{}cwd {}\n", super::serve::END_MARK, cwd.display()).as_bytes())
                .map_err(|e| format!("slean repl: SLEAN_REPL_SERVER: {e}"))?;
            let output = stream.try_clone().map_err(|e| e.to_string())?;
            let input = stream.try_clone().map_err(|e| e.to_string())?;
            let end = Arc::new(Mutex::new(None));
            let (done, ended) = mpsc::channel();
            read_responses(output, generation, tx.clone(), Some((end.clone(), done)));
            return Ok(Worker {
                backend: Backend::Server { stream, end, ended },
                stdin: Some(Box::new(input)),
                generation,
            });
        }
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
        let stdout = child
            .stdout
            .take()
            .ok_or("slean repl: worker without stdout")?;
        read_responses(stdout, generation, tx.clone(), None);
        Ok(Worker {
            backend: Backend::Process {
                pid: child.id(),
                child: Arc::new(Mutex::new(child)),
            },
            stdin: stdin.map(|s| Box::new(s) as Box<dyn Write + Send>),
            generation,
        })
    }

    /// A shared server's session before its first request ([`Backend::Idle`]).
    fn idle() -> Worker {
        Worker {
            backend: Backend::Idle,
            stdin: None,
            generation: 0,
        }
    }

    /// Whether the session runs in a shared server (no process of its own to isolate in).
    fn shared(&self) -> bool {
        matches!(self.backend, Backend::Server { .. } | Backend::Idle)
    }

    /// Ends the worker's input (a server session's write side).
    fn close_input(&mut self) {
        drop(self.stdin.take());
        if let Backend::Server { stream, .. } = &self.backend {
            let _ = stream.shutdown(std::net::Shutdown::Write);
        }
    }

    /// Writes a request; false when the worker no longer reads.
    fn send(&mut self, q: &Query) -> bool {
        let (text, ends) = q.wire();
        let Some(stdin) = self.stdin.as_mut() else {
            return false;
        };
        let ok = stdin
            .write_all(text.as_bytes())
            .and_then(|()| stdin.flush())
            .is_ok();
        if ends {
            // The input ended there: so does the worker's.
            self.close_input();
        }
        ok
    }

    /// Ends the worker's input and waits for it: a process's status, or the one a server session
    /// tells (reporting its uncaught exception on stderr, as the process would have).
    fn finish(&mut self) -> Option<ExitStatus> {
        self.close_input();
        match &self.backend {
            #[cfg(unix)]
            Backend::Idle => Some(ExitStatus::from_raw(0)),
            #[cfg(windows)]
            Backend::Idle => Some(ExitStatus::from_raw(0)),
            Backend::Process { child, .. } => {
                child.lock().unwrap_or_else(|e| e.into_inner()).wait().ok()
            }
            Backend::Server { end, ended, .. } => {
                let _ = ended.recv();
                let end = end.lock().unwrap_or_else(|e| e.into_inner()).take();
                let super::serve::End::Exit(code, msg) =
                    end.unwrap_or(super::serve::End::Exit(1, None));
                if let Some(m) = msg {
                    eprintln!("uncaught exception: {m}");
                }
                #[cfg(unix)]
                let st = ExitStatus::from_raw((code & 0xff) << 8);
                #[cfg(windows)]
                let st = ExitStatus::from_raw(code as u32);
                Some(st)
            }
        }
    }

    /// Kills the worker if its private memory goes over `limit_kb` before `done` is set; the flag
    /// it raises then.
    fn watch_memory(&self, limit_kb: u64, done: Arc<AtomicBool>) -> Arc<AtomicBool> {
        let over = Arc::new(AtomicBool::new(false));
        let Backend::Process { child, pid } = &self.backend else {
            return over;
        };
        let (o, child, pid) = (over.clone(), child.clone(), *pid);
        std::thread::spawn(move || {
            while !done.load(Ordering::SeqCst) {
                if crate::verify_batch::rss_anon_kb(pid).is_some_and(|kb| kb > limit_kb) {
                    o.store(true, Ordering::SeqCst);
                    let _ = child.lock().unwrap_or_else(|e| e.into_inner()).kill();
                    return;
                }
                std::thread::sleep(MEMORY_CHECK_EVERY);
            }
        });
        over
    }
}

fn status_signal(status: &ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        status.signal()
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

/// Whether a worker that ended died of its request: killed by a signal (an abort, a stack
/// overflow, a segmentation fault) or exited with a code other than the loop's own (0 when the
/// input ends, 1 for an uncaught exception, which ends the session as in the reference).
fn crashed(status: &ExitStatus) -> bool {
    status_signal(status).is_some() || !matches!(status.code(), Some(0) | Some(1))
}

fn how(status: &ExitStatus) -> String {
    match (status_signal(status), status.code()) {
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

/// A request's isolation (`"slean": {"isolate": true}`, or a memory limit, `"slean":
/// {"memoryLimitMb": m}`, which implies it): whether it is isolated, and its limit in MiB.
fn isolation(text: &str) -> (bool, Option<u64>) {
    let v = serde_json::from_str::<serde_json::Value>(text).ok();
    let s = v.as_ref().and_then(|v| v.get("slean"));
    let limit = s.and_then(|s| s.get("memoryLimitMb")?.as_u64());
    let isolate = s.and_then(|s| s.get("isolate")?.as_bool()) == Some(true);
    (isolate || limit.is_some(), limit)
}

/// What a request imports anew ([`new_header`]).
enum Header {
    /// Its header's key (`header_key`: its `module`, `import` and like lines).
    Key(String),
    /// A pickled environment's or proof state's, which this process cannot read.
    Unknown,
}

/// What the request `text` imports anew: a command's or a file's header on no environment, or a
/// pickled environment's or proof state's (unknown here); `None` for a request on an environment or
/// a proof state the session holds.
fn new_header(text: &str) -> Option<Header> {
    let v: serde_json::Value = serde_json::from_str(text).ok()?;
    let on_env = v.get("env").is_some_and(|e| !e.is_null());
    if v.get("unpickleEnvFrom").is_some() || (v.get("unpickleProofStateFrom").is_some() && !on_env)
    {
        return Some(Header::Unknown);
    }
    if on_env {
        return None;
    }
    if let Some(cmd) = v.get("cmd").and_then(serde_json::Value::as_str) {
        return Some(Header::Key(slean_db::snapshot_client::batch::header_key(
            cmd,
        )));
    }
    let path = v.get("path").and_then(serde_json::Value::as_str)?;
    Some(match std::fs::read_to_string(path) {
        Ok(code) => Header::Key(slean_db::snapshot_client::batch::header_key(&code)),
        Err(_) => Header::Unknown,
    })
}

/// spec 011 FR32: the socket of the shared server of the header `key`: the server at `base`
/// (`SLEAN_REPL_SERVER`, started when none answers) asked for it ([`super::serve::LINEAGE`]), which
/// starts it as a child of its own.
fn lineage_server(base: &std::path::Path, key: &str) -> Result<std::path::PathBuf, String> {
    use std::io::Read as _;
    let mut stream = connect_or_start(base)?;
    let ask = format!("{}{}{key}\n", super::serve::END_MARK, super::serve::LINEAGE);
    stream
        .write_all(ask.as_bytes())
        .map_err(|e| format!("slean repl: SLEAN_REPL_SERVER: {e}"))?;
    let mut answer = String::new();
    stream
        .read_to_string(&mut answer)
        .map_err(|e| format!("slean repl: SLEAN_REPL_SERVER: {e}"))?;
    answer
        .strip_prefix(super::serve::END_MARK)
        .and_then(|a| a.strip_prefix(super::serve::AT))
        .map(|p| std::path::PathBuf::from(p.trim_end_matches('\n')))
        .ok_or_else(|| format!("slean repl: SLEAN_REPL_SERVER: {}", answer.trim()))
}

/// Whether a request recorded nothing, so that a replay must skip it: one stopped at its time
/// limit (a replay could finish it and record what the session never had).
fn recorded_nothing(response: &str) -> bool {
    serde_json::from_str::<serde_json::Value>(response.trim())
        .ok()
        .and_then(|v| v.get("slean")?.get("timeout")?.as_bool())
        == Some(true)
}

/// Ends this process the way the worker ended: the same exit code, or the same signal (raised in
/// this process; exit code 128 + the signal if that fails).
fn end_like(status: &ExitStatus) -> i32 {
    let _ = std::io::stdout().flush();
    #[cfg(unix)]
    if let Some(sig) = status.signal() {
        if let Ok(sig) = nix::sys::signal::Signal::try_from(sig) {
            let _ = nix::sys::signal::raise(sig);
        }
        return 128 + sig;
    }
    status.code().unwrap_or(1)
}

fn print(s: &str) {
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(s.as_bytes());
    let _ = out.flush();
}

/// `slean repl <args>`: the session's requests through a worker; the exit code.
pub fn main(args: &[String]) -> i32 {
    match Front::new(args).and_then(|mut f| f.run()) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("{e}");
            1
        }
    }
}

/// How a request that ran alone ended.
enum Alone {
    Answered(String),
    Ended(ExitStatus, bool),
}

struct Front<'a> {
    args: &'a [String],
    tx: mpsc::Sender<Event>,
    rx: mpsc::Receiver<Event>,
    worker: Worker,
    /// The shared server's socket (`SLEAN_REPL_SERVER`) while the session is a shared server's.
    server: Option<std::path::PathBuf>,
    /// The key of the header whose shared server the session is in ([`lineage_server`]).
    lineage: Option<String>,
    /// Requests read and not yet sent (behind one that must run alone).
    waiting: VecDeque<Query>,
    /// Requests sent and not yet answered, in order.
    sent: VecDeque<Query>,
    /// The requests the worker holds the results of, with their responses, in order.
    log: Vec<(Query, String)>,
    input_ended: bool,
    input_error: Option<String>,
}

impl<'a> Front<'a> {
    fn new(args: &'a [String]) -> Result<Front<'a>, String> {
        let (tx, rx) = mpsc::channel();
        let server = server_socket();
        let worker = match server {
            Some(_) => Worker::idle(),
            None => Worker::spawn(args, 0, &tx, None)?,
        };
        let input = tx.clone();
        std::thread::spawn(move || {
            let stdin = std::io::stdin();
            let mut r = stdin.lock();
            loop {
                match super::get_lines_parts(&mut r) {
                    Ok((lines, end)) => {
                        if lines.is_empty() && end.is_empty() {
                            let _ = input.send(Event::InputEnd);
                            return;
                        }
                        let q = Query { lines, end };
                        let t = q.text();
                        if t.starts_with('#') || t.starts_with("--") {
                            continue;
                        }
                        if input.send(Event::Query(q)).is_err() {
                            return;
                        }
                    }
                    Err(e) => {
                        let _ = input.send(Event::InputError(e.to_string()));
                        return;
                    }
                }
            }
        });
        Ok(Front {
            args,
            tx,
            rx,
            worker,
            server,
            lineage: None,
            waiting: VecDeque::new(),
            sent: VecDeque::new(),
            log: vec![],
            input_ended: false,
            input_error: None,
        })
    }

    /// Takes a non-worker event (a request or the input's end).
    fn note(&mut self, ev: Event) {
        match ev {
            Event::Query(q) => self.waiting.push_back(q),
            Event::InputEnd => self.input_ended = true,
            Event::InputError(e) => {
                self.input_ended = true;
                self.input_error = Some(e);
            }
            _ => {}
        }
    }

    fn respawn(&mut self) -> Result<(), String> {
        let generation = self.worker.generation + 1;
        let socket = match (&self.server, &self.lineage) {
            (Some(base), Some(key)) => Some(lineage_server(base, key)?),
            _ => None,
        };
        self.worker = Worker::spawn(self.args, generation, &self.tx, socket.as_deref())?;
        Ok(())
    }

    /// spec 011 FR32: readies the worker for `q`. A shared server's session connects to the server
    /// of its first header ([`lineage_server`]); a later request importing another header (or a
    /// pickled environment, whose header is unknown here) moves the session to a worker process of
    /// its own, the session's earlier requests replayed there, once the requests before it are
    /// answered. `false`: `q` waits for those answers.
    fn route(&mut self, q: &Query) -> Result<bool, String> {
        let Some(base) = self.server.clone() else {
            return Ok(true);
        };
        let header = new_header(&q.text());
        let key = match (&self.lineage, header) {
            (None, Some(Header::Key(k))) => k,
            (None, None) => slean_db::snapshot_client::batch::header_key(""),
            (Some(l), Some(Header::Key(k))) if *l == k => return Ok(true),
            (Some(_), None) => return Ok(true),
            (_, Some(_)) => {
                if !self.sent.is_empty() {
                    return Ok(false);
                }
                self.server = None;
                self.lineage = None;
                if self.log.is_empty() && matches!(self.worker.backend, Backend::Idle) {
                    self.respawn()?;
                } else {
                    let _ = self.worker.finish();
                    self.rebuild()?;
                }
                return Ok(true);
            }
        };
        self.lineage = Some(key.clone());
        let generation = self.worker.generation + 1;
        self.worker = Worker::spawn(
            self.args,
            generation,
            &self.tx,
            Some(&lineage_server(&base, &key)?),
        )?;
        Ok(true)
    }

    /// Sends `q` to the worker alone and waits for its answer or the worker's end (taking the
    /// requests read meanwhile), killing the worker if it goes over `limit_mb`.
    fn alone(&mut self, q: &Query, limit_mb: Option<u64>) -> Result<Alone, String> {
        let done = Arc::new(AtomicBool::new(false));
        let over = limit_mb.map(|mb| {
            self.worker
                .watch_memory(mb.saturating_mul(1024), done.clone())
        });
        let generation = self.worker.generation;
        let sent = self.worker.send(q);
        let result = loop {
            let ev = self.rx.recv().map_err(|e| format!("slean repl: {e}"))?;
            match ev {
                Event::Response(g, r) if g == generation => break Alone::Answered(r),
                Event::WorkerEnd(g) if g == generation => {
                    let status = self
                        .worker
                        .finish()
                        .ok_or("slean repl: the worker vanished")?;
                    let over = over.as_ref().is_some_and(|o| o.load(Ordering::SeqCst));
                    break Alone::Ended(status, over);
                }
                Event::Response(..) | Event::WorkerEnd(_) => {}
                other => self.note(other),
            }
        };
        done.store(true, Ordering::SeqCst);
        let _ = sent;
        Ok(result)
    }

    /// A new worker holding the session's results again: the logged requests replayed.
    fn rebuild(&mut self) -> Result<(), String> {
        self.respawn()?;
        let log = std::mem::take(&mut self.log);
        for (k, (q, original)) in log.iter().enumerate() {
            match self.alone(q, None)? {
                Alone::Answered(again) => {
                    if &again != original {
                        eprintln!(
                            "slean repl: request {} of the session answered differently when \
                             replayed after a crash; its results may differ from the first time",
                            k + 1
                        );
                    }
                }
                Alone::Ended(..) => {
                    return Err(format!(
                        "slean repl: request {} of the session crashed when replayed after a \
                         crash; the session cannot go on",
                        k + 1
                    ));
                }
            }
        }
        self.log = log;
        Ok(())
    }

    /// Runs `q` alone: its answer printed and logged; an isolated request that kills the worker
    /// answered with an error (the session rebuilt); a request without isolation that ends the
    /// worker ends the session: `Some(exit code)`.
    fn run_alone(&mut self, q: Query) -> Result<Option<i32>, String> {
        if !self.route(&q)? {
            return Err("slean repl: a request alone behind unanswered ones".into());
        }
        let (isolated, limit_mb) = isolation(&q.text());
        if isolated && self.worker.shared() {
            // A shared server has no process of this session's own to isolate the request in.
            print(&format!(
                "{{\"message\":\n {}}}\n\n",
                serde_json::Value::from(
                    "slean: `isolate` and `memoryLimitMb` need a worker process of the session's \
                     own, not a shared server (SLEAN_REPL_SERVER)"
                )
            ));
            return Ok(None);
        }
        match self.alone(&q, limit_mb)? {
            Alone::Answered(r) => {
                print(&r);
                if !recorded_nothing(&r) {
                    self.log.push((q, r));
                }
                Ok(None)
            }
            Alone::Ended(status, over) => {
                let answer = match limit_mb {
                    Some(mb) if over => memory_response(mb),
                    _ if isolated && crashed(&status) => crash_response(&status),
                    _ => return Ok(Some(end_like(&status))),
                };
                print(&answer);
                self.rebuild()?;
                Ok(None)
            }
        }
    }

    fn run(&mut self) -> Result<i32, String> {
        loop {
            // Requests without isolation go out as they come; one with isolation waits for the
            // ones before it and runs alone.
            while let Some(q) = self.waiting.front() {
                if isolation(&q.text()).0 {
                    if !self.sent.is_empty() {
                        break;
                    }
                    let q = self.waiting.pop_front().expect("a request");
                    if let Some(code) = self.run_alone(q)? {
                        return Ok(code);
                    }
                    continue;
                }
                let q = self.waiting.front().expect("a request").clone();
                if !self.route(&q)? {
                    break;
                }
                self.waiting.pop_front();
                self.worker.send(&q);
                self.sent.push_back(q);
            }
            if self.input_ended && self.waiting.is_empty() && self.sent.is_empty() {
                let status = self
                    .worker
                    .finish()
                    .ok_or("slean repl: the worker vanished")?;
                if let Some(e) = self.input_error.take() {
                    return Err(e);
                }
                return Ok(end_like(&status));
            }
            let ev = self.rx.recv().map_err(|e| format!("slean repl: {e}"))?;
            match ev {
                Event::Response(g, r) if g == self.worker.generation => {
                    let q = self
                        .sent
                        .pop_front()
                        .ok_or("slean repl: a response to no request")?;
                    print(&r);
                    if !recorded_nothing(&r) {
                        self.log.push((q, r));
                    }
                }
                Event::WorkerEnd(g) if g == self.worker.generation => {
                    let status = self
                        .worker
                        .finish()
                        .ok_or("slean repl: the worker vanished")?;
                    if !crashed(&status) || self.sent.is_empty() {
                        // An uncaught exception (the worker answered every request before it),
                        // or the input's end: as the reference.
                        return Ok(end_like(&status));
                    }
                    // A crash with requests pending: a new worker takes them one at a time, so
                    // that the one that crashes is known and everything before it is answered.
                    self.rebuild()?;
                    let pending: Vec<Query> = self.sent.drain(..).collect();
                    for q in pending {
                        if let Some(code) = self.run_alone(q)? {
                            return Ok(code);
                        }
                    }
                }
                Event::Response(..) | Event::WorkerEnd(_) => {}
                other => self.note(other),
            }
        }
    }
}

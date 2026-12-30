//! A minimal LSP client over a child process's standard streams: `Content-Length` framing,
//! requests matched to their responses, notifications kept, requests from the server answered.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

/// Why a request failed.
#[derive(Debug, Clone, PartialEq)]
pub enum LspError {
    /// Writing to or reading from the server failed.
    Io(String),
    /// No response in time.
    Timeout,
    /// The server closed its output.
    Closed,
    /// The server answered with a JSON-RPC error.
    Rpc { code: i64, message: String },
}

impl std::fmt::Display for LspError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LspError::Io(e) => write!(f, "I/O error: {e}"),
            LspError::Timeout => write!(f, "timed out waiting for the server"),
            LspError::Closed => write!(f, "the server exited"),
            LspError::Rpc { code, message } => write!(f, "error {code}: {message}"),
        }
    }
}

impl std::error::Error for LspError {}

/// Reads one `Content-Length`-framed message; `None` at the end of the stream.
pub fn read_message(r: &mut impl BufRead) -> std::io::Result<Option<Value>> {
    let mut len: Option<usize> = None;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end_matches(['\r', '\n']);
        if line.is_empty() {
            if len.is_some() {
                break;
            }
            continue;
        }
        if let Some(v) = line.strip_prefix("Content-Length:") {
            len = v.trim().parse().ok();
        }
    }
    let mut body = vec![0u8; len.unwrap_or(0)];
    r.read_exact(&mut body)?;
    serde_json::from_slice(&body)
        .map(Some)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

/// Writes one framed message.
pub fn write_message(w: &mut impl Write, v: &Value) -> std::io::Result<()> {
    let body = v.to_string();
    write!(w, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    w.flush()
}

/// A connection to a language server running as a child process.
pub struct LspClient {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Option<Value>>,
    next_id: u64,
    closed: bool,
    /// Notifications received so far, oldest first.
    pub notifications: Vec<Value>,
}

impl LspClient {
    /// Starts `program args…` in `cwd` with the extra environment `envs`; its standard error
    /// goes to `stderr_to` when given, else is discarded.
    pub fn spawn(
        program: &Path,
        args: &[&str],
        cwd: &Path,
        envs: &[(String, String)],
        stderr_to: Option<&Path>,
    ) -> std::io::Result<Self> {
        let stderr = match stderr_to {
            Some(p) => Stdio::from(std::fs::File::create(p)?),
            None => Stdio::null(),
        };
        let mut child = Command::new(program);
        let child = child
            .args(args)
            .current_dir(cwd)
            // The watchdog starts its file workers from `LEAN_SYSROOT`/`LEAN_WORKER_PATH` when
            // set (`findWorkerPath`): unset, the worker is the server's own binary.
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN_WORKER_PATH")
            .envs(envs.iter().map(|(k, v)| (k, v)))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(stderr);
        let mut child = slean_base::starts::spawn(child)?;
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        let (tx, rx) = channel();
        let reads = move || {
            let mut r = BufReader::new(stdout);
            loop {
                match read_message(&mut r) {
                    Ok(Some(v)) => {
                        if tx.send(Some(v)).is_err() {
                            return;
                        }
                    }
                    _ => {
                        let _ = tx.send(None);
                        return;
                    }
                }
            }
        };
        let thread = slean_base::desks::outside("lsp-client", "a language server's answers", reads);
        if let Err(e) = thread {
            // (nobody would hear what it says)
            let _ = child.kill();
            let _ = child.wait();
            return Err(e);
        }
        Ok(LspClient {
            child,
            stdin,
            rx,
            next_id: 1,
            closed: false,
            notifications: Vec::new(),
        })
    }

    /// The server's process id.
    pub fn pid(&self) -> u32 {
        self.child.id()
    }

    fn send(&mut self, v: &Value) -> Result<(), LspError> {
        write_message(&mut self.stdin, v).map_err(|e| LspError::Io(e.to_string()))
    }

    /// Sends a notification.
    pub fn notify(&mut self, method: &str, params: Value) -> Result<(), LspError> {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}))
    }

    /// Handles one incoming message: keeps notifications, answers the server's requests with
    /// `null`, and returns responses.
    fn dispatch(&mut self, msg: Value) -> Result<Option<Value>, LspError> {
        let has_method = msg.get("method").is_some();
        match (has_method, msg.get("id")) {
            (true, Some(id)) => {
                let id = id.clone();
                self.send(&json!({"jsonrpc": "2.0", "id": id, "result": null}))?;
                Ok(None)
            }
            (true, None) => {
                self.notifications.push(msg);
                Ok(None)
            }
            (false, _) => Ok(Some(msg)),
        }
    }

    fn recv(&mut self, deadline: Instant) -> Result<Value, LspError> {
        if self.closed {
            return Err(LspError::Closed);
        }
        let left = deadline.saturating_duration_since(Instant::now());
        match self.rx.recv_timeout(left) {
            Ok(Some(v)) => Ok(v),
            Ok(None) | Err(RecvTimeoutError::Disconnected) => {
                self.closed = true;
                Err(LspError::Closed)
            }
            Err(RecvTimeoutError::Timeout) => Err(LspError::Timeout),
        }
    }

    /// Sends a request and waits for its response.
    pub fn request(
        &mut self,
        method: &str,
        params: Value,
        timeout: Duration,
    ) -> Result<Value, LspError> {
        let id = self.send_request(method, params)?;
        self.await_response(id, Instant::now() + timeout)
    }

    /// Sends a request; its id.
    pub fn send_request(&mut self, method: &str, params: Value) -> Result<u64, LspError> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))?;
        Ok(id)
    }

    /// `$/cancelRequest` for the request `id`.
    pub fn cancel(&mut self, id: u64) -> Result<(), LspError> {
        self.notify("$/cancelRequest", json!({"id": id}))
    }

    /// Waits for the response to the request `id`.
    pub fn await_response(&mut self, id: u64, deadline: Instant) -> Result<Value, LspError> {
        loop {
            let msg = self.recv(deadline)?;
            let Some(resp) = self.dispatch(msg)? else {
                continue;
            };
            if resp.get("id").and_then(Value::as_u64) != Some(id) {
                continue;
            }
            if let Some(e) = resp.get("error") {
                return Err(LspError::Rpc {
                    code: e.get("code").and_then(Value::as_i64).unwrap_or(0),
                    message: e
                        .get("message")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                });
            }
            return Ok(resp.get("result").cloned().unwrap_or(Value::Null));
        }
    }

    /// Sends several requests at once and waits for all their responses, in order (the server
    /// handles them concurrently).
    pub fn request_all(
        &mut self,
        reqs: &[(&str, Value)],
        timeout: Duration,
    ) -> Vec<Result<Value, LspError>> {
        let first = self.next_id;
        for (method, params) in reqs {
            let id = self.next_id;
            self.next_id += 1;
            if let Err(e) =
                self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))
            {
                return reqs.iter().map(|_| Err(e.clone())).collect();
            }
        }
        let mut out: Vec<Option<Result<Value, LspError>>> = reqs.iter().map(|_| None).collect();
        let deadline = Instant::now() + timeout;
        while out.iter().any(Option::is_none) {
            let msg = match self.recv(deadline) {
                Ok(m) => m,
                Err(e) => {
                    for o in out.iter_mut().filter(|o| o.is_none()) {
                        *o = Some(Err(e.clone()));
                    }
                    break;
                }
            };
            let resp = match self.dispatch(msg) {
                Ok(Some(r)) => r,
                Ok(None) => continue,
                Err(e) => {
                    for o in out.iter_mut().filter(|o| o.is_none()) {
                        *o = Some(Err(e.clone()));
                    }
                    break;
                }
            };
            let Some(id) = resp.get("id").and_then(Value::as_u64) else {
                continue;
            };
            if id < first || id >= first + reqs.len() as u64 {
                continue;
            }
            let r = match resp.get("error") {
                Some(e) => Err(LspError::Rpc {
                    code: e.get("code").and_then(Value::as_i64).unwrap_or(0),
                    message: e
                        .get("message")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                }),
                None => Ok(resp.get("result").cloned().unwrap_or(Value::Null)),
            };
            out[(id - first) as usize] = Some(r);
        }
        out.into_iter()
            .map(|o| o.unwrap_or(Err(LspError::Closed)))
            .collect()
    }

    /// Waits for a notification satisfying `pred` (also among those already received, which
    /// it removes), handling other traffic meanwhile.
    pub fn wait_notification(
        &mut self,
        pred: impl Fn(&Value) -> bool,
        timeout: Duration,
    ) -> Result<Value, LspError> {
        let deadline = Instant::now() + timeout;
        // (those before it have been asked: a server that says a thing for each of a file's proofs says it thousands of times)
        let mut asked = 0;
        loop {
            if let Some(i) = self.notifications[asked..].iter().position(&pred) {
                return Ok(self.notifications.remove(asked + i));
            }
            asked = self.notifications.len();
            let msg = self.recv(deadline)?;
            self.dispatch(msg)?;
        }
    }

    /// The `initialize` handshake.
    pub fn initialize(&mut self, timeout: Duration) -> Result<Value, LspError> {
        let r = self.request(
            "initialize",
            json!({"processId": std::process::id(), "rootUri": null, "capabilities": {}}),
            timeout,
        )?;
        self.notify("initialized", json!({}))?;
        Ok(r)
    }

    /// `shutdown` then `exit`; kills the server if it does not exit within `grace`.
    pub fn shutdown(mut self, grace: Duration) {
        let _ = self.request("shutdown", Value::Null, grace);
        let _ = self.notify("exit", Value::Null);
        let deadline = Instant::now() + grace;
        while Instant::now() < deadline {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Drop for LspClient {
    fn drop(&mut self) {
        if let Ok(None) = self.child.try_wait() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR11: messages are framed with `Content-Length` and read back intact, unicode
    /// included.
    #[test]
    fn snapshot_client_framing_round_trip() {
        let mut buf = Vec::new();
        let a = json!({"jsonrpc": "2.0", "id": 1, "result": {"goals": ["⊢ ∀ x, x = x"]}});
        let b = json!({"jsonrpc": "2.0", "method": "n", "params": null});
        write_message(&mut buf, &a).unwrap();
        write_message(&mut buf, &b).unwrap();
        let mut r = std::io::BufReader::new(&buf[..]);
        assert_eq!(read_message(&mut r).unwrap(), Some(a));
        assert_eq!(read_message(&mut r).unwrap(), Some(b));
        assert_eq!(read_message(&mut r).unwrap(), None);
    }

    /// spec 032 FR11: who waits for a message asks each one once, however many came before, and finds one that came while something else was
    /// waited for. (`cat` says back what it's told.)
    #[cfg(unix)]
    #[test]
    fn each_message_is_asked_once() {
        let (cat, dir) = (Path::new("/bin/cat"), Path::new("/"));
        let mut c = LspClient::spawn(cat, &[], dir, &[], None).unwrap();
        for i in 0..300 {
            c.notify("n", json!(i)).unwrap();
        }
        let asked = std::cell::Cell::new(0);
        let is = |i: i32| {
            let asked = &asked;
            move |m: &Value| {
                asked.set(asked.get() + 1);
                m["params"] == json!(i)
            }
        };
        let long = Duration::from_secs(60);
        assert_eq!(c.wait_notification(is(299), long).unwrap()["params"], 299);
        assert_eq!(asked.get(), 300);
        assert_eq!(c.wait_notification(is(7), long).unwrap()["params"], 7);
        assert_eq!((asked.get(), c.notifications.len()), (308, 298));
        assert!(c.wait_notification(is(7), Duration::ZERO).is_err());
    }
}

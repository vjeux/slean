//! `cargo xtask ra`: a rust-analyzer server kept running per worktree, so porters get a file's
//! diagnostics or an item's exact signature in about a second, without `cargo check` (spec 004
//! FR14). The first request starts the server (`ra serve`, detached, logging to
//! `target/ra/server.log`); later ones reuse it through `target/ra/ra.sock`.
//!
//! - `ra diag <file>…`: rust-analyzer's own diagnostics for each file (type errors, unresolved
//!   names, wrong argument counts…; not borrow-check errors, which only `cargo check` reports).
//! - `ra sig <path::to::item>`: the item's signature and documentation (a generated view, a TApi
//!   method, a lean-calls import, an export entry…), as rust-analyzer's hover shows them.
//! - `ra refs <path::to::item>`: where the item is used.
//! - `ra status`, `ra stop`.

use crate::util::repo_root;

pub const USAGE: &str =
    "  ra diag <file>… | sig <path::to::item> [--in <file>] | refs <path::to::item> [--in <file>] | status | stop
      A rust-analyzer server kept running for this worktree (started by the first request):
      a file's diagnostics, an item's signature and docs, or its uses, without cargo check.
";
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
#[cfg(windows)]
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{ChildStdin, Command, Stdio};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

fn ra_dir() -> PathBuf {
    repo_root().join("target").join("ra")
}

fn socket() -> PathBuf {
    ra_dir().join("ra.sock")
}

pub fn main(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("serve") => serve(),
        Some("diag") if args.len() > 1 => {
            let mut failed = false;
            for f in &args[1..] {
                let p = std::fs::canonicalize(f).map_err(|e| format!("{f}: {e}"))?;
                let r = request(&json!({"cmd": "diag", "file": p}))?;
                print!("{}", r["text"].as_str().unwrap_or_default());
                failed |= r["errors"].as_u64().unwrap_or(0) > 0;
            }
            if failed { Err("errors reported".into()) } else { Ok(()) }
        }
        Some(cmd @ ("sig" | "refs")) if args.len() >= 2 => {
            // `--in <file>`: the file whose scope the path is written in.
            let host = match args.iter().position(|a| a == "--in") {
                Some(i) => args.get(i + 1).ok_or("--in needs a file")?.clone(),
                None => repo_root().join("crates/slean-lake/src/lib.rs").to_string_lossy().to_string(),
            };
            let host = std::fs::canonicalize(&host).map_err(|e| format!("{host}: {e}"))?;
            let r = request(&json!({"cmd": cmd, "path": args[1], "host": host}))?;
            print!("{}", r["text"].as_str().unwrap_or_default());
            match r["error"].as_str() {
                Some(e) => Err(e.to_string()),
                None => Ok(()),
            }
        }
        Some("status") => {
            let r = request_running(&json!({"cmd": "status"}))?;
            println!("{}", r["text"].as_str().unwrap_or_default());
            Ok(())
        }
        Some("stop") => {
            match request_running(&json!({"cmd": "stop"})) {
                Ok(_) => println!("ra: stopped"),
                Err(_) => println!("ra: not running"),
            }
            Ok(())
        }
        _ => Err("usage: cargo xtask ra diag <file>… | sig <path::to::item> [--in <file>] | refs <path::to::item> [--in <file>] | status | stop".into()),
    }
}

#[cfg(unix)]
type Stream = UnixStream;
#[cfg(windows)]
type Stream = TcpStream;

fn connect_server() -> std::io::Result<Stream> {
    #[cfg(unix)]
    {
        UnixStream::connect(socket())
    }
    #[cfg(windows)]
    {
        let addr = std::fs::read_to_string(socket())?;
        TcpStream::connect(addr.trim())
    }
}

/// One request to the running server.
fn request_running(req: &Value) -> Result<Value, String> {
    let s = connect_server().map_err(|e| format!("ra: no server ({e})"))?;
    exchange(s, req)
}

/// One request, starting the server when none runs.
fn request(req: &Value) -> Result<Value, String> {
    let s = match connect_server() {
        Ok(s) => s,
        Err(_) => {
            start_server()?;
            let t = Instant::now();
            loop {
                if let Ok(s) = connect_server() {
                    break s;
                }
                if t.elapsed() > Duration::from_secs(60) {
                    return Err(format!(
                        "ra: the server did not start; see {}",
                        ra_dir().join("server.log").display()
                    ));
                }
                std::thread::sleep(Duration::from_millis(200));
            }
        }
    };
    exchange(s, req)
}

fn exchange(mut s: Stream, req: &Value) -> Result<Value, String> {
    writeln!(s, "{req}").map_err(|e| e.to_string())?;
    let mut line = String::new();
    BufReader::new(s)
        .read_line(&mut line)
        .map_err(|e| e.to_string())?;
    serde_json::from_str(&line).map_err(|e| format!("ra: bad answer ({e}): {line}"))
}

fn start_server() -> Result<(), String> {
    std::fs::create_dir_all(ra_dir()).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(socket());
    let log = std::fs::File::create(ra_dir().join("server.log")).map_err(|e| e.to_string())?;
    eprintln!(
        "ra: starting rust-analyzer for {} (the first index takes a few minutes)",
        repo_root().display()
    );
    let mut cmd = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
    cmd.args(["ra", "serve"])
        .stdin(Stdio::null())
        .stdout(log.try_clone().map_err(|e| e.to_string())?)
        .stderr(log);
    crate::util::own_process_group(&mut cmd)
        .spawn()
        .map_err(|e| format!("ra serve: {e}"))?;
    Ok(())
}

// ----- The server

/// What the reader thread learned from rust-analyzer.
#[derive(Default)]
struct State {
    /// Responses by request id.
    responses: HashMap<u64, Value>,
    /// The last diagnostics of each file, with their document version.
    diagnostics: HashMap<String, (Option<i64>, Vec<Value>)>,
    /// Progress tokens still running (indexing, loading…).
    progress: HashMap<String, String>,
    /// Whether rust-analyzer last said it was quiescent (no analysis running), and when a
    /// diagnostics notification last came.
    quiescent: bool,
    last_publish: Option<Instant>,
    /// Whether the workspace's roots were scanned (it is loaded).
    scanned: bool,
    /// Whether the first indexing is over.
    ready: bool,
    exited: bool,
}

struct Lsp {
    stdin: Mutex<ChildStdin>,
    state: Mutex<State>,
    cv: Condvar,
    next_id: Mutex<u64>,
    /// Open documents and their versions.
    open: Mutex<HashMap<String, i64>>,
}

impl Lsp {
    fn send(&self, msg: &Value) -> Result<(), String> {
        let body = msg.to_string();
        let mut w = self.stdin.lock().unwrap();
        write!(w, "Content-Length: {}\r\n\r\n{body}", body.len()).map_err(|e| e.to_string())?;
        w.flush().map_err(|e| e.to_string())
    }

    fn notify(&self, method: &str, params: Value) -> Result<(), String> {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}))
    }

    fn call(&self, method: &str, params: Value, timeout: Duration) -> Result<Value, String> {
        let id = {
            let mut n = self.next_id.lock().unwrap();
            *n += 1;
            *n
        };
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))?;
        let t = Instant::now();
        let mut st = self.state.lock().unwrap();
        loop {
            if let Some(r) = st.responses.remove(&id) {
                if let Some(e) = r.get("error") {
                    return Err(format!("{method}: {e}"));
                }
                return Ok(r.get("result").cloned().unwrap_or(Value::Null));
            }
            if st.exited {
                return Err("rust-analyzer exited".into());
            }
            let left = timeout.saturating_sub(t.elapsed());
            if left.is_zero() {
                return Err(format!("{method}: no answer in {} s", timeout.as_secs()));
            }
            st = self.cv.wait_timeout(st, left).unwrap().0;
        }
    }

    fn wait_ready(&self, timeout: Duration) -> bool {
        let t = Instant::now();
        let mut st = self.state.lock().unwrap();
        while !st.ready && !st.exited {
            let left = timeout.saturating_sub(t.elapsed());
            if left.is_zero() {
                return false;
            }
            st = self.cv.wait_timeout(st, left).unwrap().0;
        }
        st.ready
    }
}

/// Reads rust-analyzer's messages: responses, diagnostics, progress; answers its requests.
fn reader(lsp: Arc<Lsp>, out: impl Read) {
    let mut r = BufReader::new(out);
    loop {
        let mut len = 0usize;
        loop {
            let mut h = String::new();
            if r.read_line(&mut h).unwrap_or(0) == 0 {
                let mut st = lsp.state.lock().unwrap();
                st.exited = true;
                lsp.cv.notify_all();
                return;
            }
            let h = h.trim_end();
            if h.is_empty() {
                break;
            }
            if let Some(v) = h.strip_prefix("Content-Length: ") {
                len = v.parse().unwrap_or(0);
            }
        }
        let mut buf = vec![0; len];
        if r.read_exact(&mut buf).is_err() {
            continue;
        }
        let Ok(msg) = serde_json::from_slice::<Value>(&buf) else {
            continue;
        };
        let method = msg.get("method").and_then(Value::as_str);
        if std::env::var_os("SLEAN_RA_TRACE").is_some() {
            let s = msg.to_string();
            eprintln!("ra <- {}", &s[..s.len().min(300)]);
        }
        match (msg.get("id"), method) {
            (Some(id), Some(m)) => {
                // A request from the server: configuration gets the initialization options'
                // sections, the rest a null result.
                let result = if m == "workspace/configuration" {
                    let n = msg["params"]["items"].as_array().map_or(0, Vec::len);
                    Value::Array(vec![config(); n])
                } else {
                    Value::Null
                };
                let _ = lsp.send(&json!({"jsonrpc": "2.0", "id": id, "result": result}));
            }
            (Some(id), None) => {
                if let Some(id) = id.as_u64() {
                    let mut st = lsp.state.lock().unwrap();
                    st.responses.insert(id, msg.clone());
                    lsp.cv.notify_all();
                }
            }
            (None, Some("textDocument/publishDiagnostics")) => {
                let p = &msg["params"];
                let uri = p["uri"].as_str().unwrap_or_default().to_string();
                let diags = p["diagnostics"].as_array().cloned().unwrap_or_default();
                let mut st = lsp.state.lock().unwrap();
                st.diagnostics.insert(uri, (p["version"].as_i64(), diags));
                st.last_publish = Some(Instant::now());
                lsp.cv.notify_all();
            }
            (None, Some("$/progress")) => {
                let p = &msg["params"];
                let token = p["token"].to_string();
                let kind = p["value"]["kind"].as_str().unwrap_or_default();
                let title = p["value"]["title"].as_str().unwrap_or_default().to_string();
                let mut st = lsp.state.lock().unwrap();
                match kind {
                    "begin" => {
                        st.progress.insert(token, title);
                    }
                    "end" => {
                        let t = st.progress.remove(&token).unwrap_or_default();
                        st.scanned |= t.contains("Roots Scanned");
                        if t.contains("Indexing") || t.contains("cachePriming") {
                            st.ready = st
                                .progress
                                .values()
                                .all(|v| !v.contains("Loading") && !v.contains("Fetching"));
                        }
                    }
                    _ => {}
                }
                lsp.cv.notify_all();
            }
            (None, Some("experimental/serverStatus")) => {
                // rust-analyzer's own readiness: quiescent once loaded.
                let q = msg["params"]["quiescent"].as_bool() == Some(true);
                let mut st = lsp.state.lock().unwrap();
                st.quiescent = q;
                // Quiescent before the workspace is loaded means nothing: ready once the roots
                // were scanned and no loading or indexing runs.
                st.ready |= q && st.scanned && st.progress.is_empty();
                lsp.cv.notify_all();
            }
            _ => {}
        }
    }
}

/// rust-analyzer's settings: no `cargo check` on save (the point is not to run it), every
/// symbol kind in workspace searches.
fn config() -> Value {
    json!({
        "checkOnSave": false,
        "check": {"command": "check"},
        "cachePriming": {"enable": true},
        "workspace": {"symbol": {"search": {"kind": "all_symbols", "limit": 2000, "scope": "workspace"}}},
        "diagnostics": {"enable": true, "experimental": {"enable": true}},
        "procMacro": {"enable": true},
        "cargo": {"buildScripts": {"enable": true}, "targetDir": true},
    })
}

fn uri(p: &Path) -> String {
    format!("file://{}", p.display())
}

fn serve() -> Result<(), String> {
    let root = repo_root();
    let ra = Command::new("rustup")
        .args(["which", "rust-analyzer"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        .ok_or("rust-analyzer is not installed: `rustup component add rust-analyzer`")?;
    let mut child = Command::new(&ra)
        .current_dir(&root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("{}: {e}", ra.display()))?;
    let lsp = Arc::new(Lsp {
        stdin: Mutex::new(child.stdin.take().unwrap()),
        state: Mutex::new(State::default()),
        cv: Condvar::new(),
        next_id: Mutex::new(0),
        open: Mutex::new(HashMap::new()),
    });
    let out = child.stdout.take().unwrap();
    {
        let lsp = lsp.clone();
        std::thread::spawn(move || reader(lsp, out));
    }
    let started = Instant::now();
    lsp.call(
        "initialize",
        json!({
            "processId": std::process::id(),
            "rootUri": uri(&root),
            "workspaceFolders": [{"uri": uri(&root), "name": "slean"}],
            "initializationOptions": config(),
            "capabilities": {
                "workspace": {"configuration": true, "symbol": {}},
                "window": {"workDoneProgress": true},
                "textDocument": {
                    "publishDiagnostics": {"versionSupport": true},
                    "diagnostic": {"dynamicRegistration": false},
                    "hover": {"contentFormat": ["plaintext", "markdown"]},
                    "references": {},
                    "synchronization": {"didSave": false},
                },
                "experimental": {"serverStatusNotification": true},
            },
        }),
        Duration::from_secs(120),
    )?;
    lsp.notify("initialized", json!({}))?;
    #[cfg(unix)]
    let listener = UnixListener::bind(socket()).map_err(|e| e.to_string())?;
    #[cfg(windows)]
    let listener = {
        let l = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
        let addr = l.local_addr().map_err(|e| e.to_string())?;
        std::fs::write(socket(), addr.to_string()).map_err(|e| e.to_string())?;
        l
    };
    eprintln!("ra: listening on {}", socket().display());
    for conn in listener.incoming() {
        let Ok(mut conn) = conn else { continue };
        let mut line = String::new();
        if BufReader::new(conn.try_clone().map_err(|e| e.to_string())?)
            .read_line(&mut line)
            .is_err()
        {
            continue;
        }
        let req: Value = serde_json::from_str(&line).unwrap_or(Value::Null);
        let answer = match req["cmd"].as_str() {
            Some("stop") => {
                let _ = writeln!(conn, "{}", json!({"text": "stopping"}));
                let _ = lsp.call("shutdown", Value::Null, Duration::from_secs(10));
                let _ = lsp.notify("exit", Value::Null);
                let _ = child.wait();
                let _ = std::fs::remove_file(socket());
                return Ok(());
            }
            Some("status") => {
                let st = lsp.state.lock().unwrap();
                json!({"text": format!(
                    "ra: up {} s, {}; running: {}",
                    started.elapsed().as_secs(),
                    if st.ready { "indexed" } else { "indexing" },
                    st.progress.values().cloned().collect::<Vec<_>>().join(", ")
                )})
            }
            Some("diag") => diag(&lsp, Path::new(req["file"].as_str().unwrap_or_default())),
            Some(cmd @ ("sig" | "refs")) => lookup(
                &lsp,
                cmd,
                req["path"].as_str().unwrap_or_default(),
                Path::new(req["host"].as_str().unwrap_or_default()),
            ),
            _ => json!({"error": "unknown request"}),
        };
        let _ = writeln!(conn, "{answer}");
    }
    Ok(())
}

fn diag(lsp: &Lsp, file: &Path) -> Value {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => return json!({"text": format!("{}: {e}\n", file.display()), "errors": 1}),
    };
    if !lsp.wait_ready(Duration::from_secs(1200)) {
        return json!({"text": "ra: rust-analyzer is still indexing after 20 minutes\n", "errors": 1});
    }
    let u = uri(file);
    let version = {
        let mut open = lsp.open.lock().unwrap();
        let v = open.entry(u.clone()).or_insert(0);
        *v += 1;
        *v
    };
    lsp.state.lock().unwrap().diagnostics.remove(&u);
    // A fresh open per request (a change notification got no new diagnostics published).
    if version > 1 {
        let _ = lsp.notify("textDocument/didClose", json!({"textDocument": {"uri": u}}));
    }
    let sent = lsp.notify(
        "textDocument/didOpen",
        json!({"textDocument": {"uri": u, "languageId": "rust", "version": version, "text": text}}),
    );
    if let Err(e) = sent {
        return json!({"text": format!("ra: {e}\n"), "errors": 1});
    }
    // Pulled (LSP 3.17 `textDocument/diagnostic`): computed for the open version, syntax and
    // semantics both (pushed diagnostics come in phases, and an unchanged set is not resent).
    let diags = match lsp.call(
        "textDocument/diagnostic",
        json!({"textDocument": {"uri": u}}),
        Duration::from_secs(120),
    ) {
        Ok(r) => r["items"].as_array().cloned().unwrap_or_default(),
        Err(e) => return json!({"text": format!("ra: {e}\n"), "errors": 1}),
    };
    let mut out = String::new();
    let mut errors = 0;
    for d in &diags {
        let sev = match d["severity"].as_u64() {
            Some(1) => {
                errors += 1;
                "error"
            }
            Some(2) => "warning",
            Some(3) => "info",
            _ => "hint",
        };
        if sev == "hint" || sev == "info" {
            continue;
        }
        let (l, c) = (
            d["range"]["start"]["line"].as_u64().unwrap_or(0) + 1,
            d["range"]["start"]["character"].as_u64().unwrap_or(0) + 1,
        );
        let code = d["code"]
            .as_str()
            .map(|c| format!(" [{c}]"))
            .unwrap_or_default();
        out.push_str(&format!(
            "{}:{l}:{c}: {sev}: {}{code}\n",
            file.display(),
            d["message"]
                .as_str()
                .unwrap_or_default()
                .replace('\n', "\n    ")
        ));
    }
    if out.is_empty() {
        out = format!("{}: no errors or warnings\n", file.display());
    }
    json!({"text": out, "errors": errors})
}

/// `sig`/`refs`: the item a path names, resolved by rust-analyzer itself: the host file (the
/// crate's whose scope the path is written in; `crates/slean-lake/src/lib.rs` by default, which
/// sees lean-obj, lean-types and lean-calls) is opened with a probe appended (`let _ = <path>;`
/// for a function, method, constant or variant, else `use <path>;` for a type or trait), and
/// the hover (or the references) at the path's last segment is the answer. The disk file is
/// untouched; the probe goes away when the document closes.
fn lookup(lsp: &Lsp, cmd: &str, path: &str, host: &Path) -> Value {
    if !lsp.wait_ready(Duration::from_secs(1200)) {
        return json!({"error": "rust-analyzer is still indexing after 20 minutes"});
    }
    let text = match std::fs::read_to_string(host) {
        Ok(t) => t,
        Err(e) => return json!({"error": format!("{}: {e}", host.display())}),
    };
    let u = uri(host);
    let last = path.rsplit("::").next().unwrap_or(path);
    for probe in [
        format!("\nfn __slean_ra_probe() {{\n    let _ = {path};\n}}\n"),
        format!("\n#[allow(unused_imports)]\nuse {path};\n"),
    ] {
        let doc = format!("{text}{probe}");
        let (line, character) = probe_position(&text, &probe, last);
        let version = {
            let mut open = lsp.open.lock().unwrap();
            let v = open.entry(u.clone()).or_insert(0);
            *v += 1;
            *v
        };
        if version > 1 {
            let _ = lsp.notify("textDocument/didClose", json!({"textDocument": {"uri": u}}));
        }
        let _ = lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": u, "languageId": "rust", "version": version, "text": doc}}),
        );
        let at =
            json!({"textDocument": {"uri": u}, "position": {"line": line, "character": character}});
        let answer = if cmd == "sig" {
            match lsp.call("textDocument/hover", at, Duration::from_secs(120)) {
                Ok(h) => match &h["contents"] {
                    Value::Object(m) => m
                        .get("value")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                        .trim()
                        .to_string(),
                    Value::String(s) => s.trim().to_string(),
                    _ => String::new(),
                },
                Err(e) => return json!({"error": e}),
            }
        } else {
            let mut at = at;
            at["context"] = json!({"includeDeclaration": true});
            match lsp.call("textDocument/references", at, Duration::from_secs(300)) {
                Ok(r) => r
                    .as_array()
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                    .map(|l| {
                        format!(
                            "{}:{}",
                            l["uri"]
                                .as_str()
                                .unwrap_or_default()
                                .trim_start_matches("file://"),
                            l["range"]["start"]["line"].as_u64().unwrap_or(0) + 1
                        )
                    })
                    // The probe itself is not a use.
                    .filter(|s| !s.starts_with(&format!("{}:{}", host.display(), line + 1)))
                    .collect::<Vec<_>>()
                    .join("\n"),
                Err(e) => return json!({"error": e}),
            }
        };
        let _ = lsp.notify("textDocument/didClose", json!({"textDocument": {"uri": u}}));
        lsp.open.lock().unwrap().remove(&u);
        if !answer.is_empty() {
            return json!({"text": format!("{answer}\n")});
        }
    }
    json!({"error": format!("{path}: rust-analyzer resolves nothing there from {}", host.display())})
}

/// Where the path's last segment sits once `probe` is appended to `text`: its line and column
/// (UTF-16 units, as LSP counts; the probe is ASCII after the host's text).
fn probe_position(text: &str, probe: &str, last: &str) -> (usize, usize) {
    let doc = format!("{text}{probe}");
    let start = text.len() + probe.rfind(last).unwrap_or(0);
    let line = doc[..start].matches('\n').count();
    let line_start = doc[..start].rfind('\n').map_or(0, |i| i + 1);
    (line, doc[line_start..start].encode_utf16().count())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR14: `ra sig`/`ra refs` ask rust-analyzer at the probe's last path segment,
    /// after the host file's own text (whatever its non-ASCII content).
    #[test]
    fn the_probe_points_at_the_last_segment() {
        let text = "//! é\nfn main() {}\n";
        let probe = "\nfn __slean_ra_probe() {\n    let _ = lean_calls::io::spawn;\n}\n";
        assert_eq!(probe_position(text, probe, "spawn"), (4, 28));
        let probe = "\n#[allow(unused_imports)]\nuse lean_types::Name;\n";
        assert_eq!(probe_position(text, probe, "Name"), (4, 16));
    }
}

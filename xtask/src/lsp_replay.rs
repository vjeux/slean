//! `cargo xtask lsp-replay`: editing sessions through the language server (spec 030 FR23,
//! INCREMENTAL.md section 12, B4's measure): each version of a file is sent to `lean --server`
//! as a whole-text change, and the time until the file worker reports the file processed (its
//! `$/lean/fileProgress` with nothing left) is the edit's latency in an editor. A version's final
//! diagnostics can be compared with a fresh server's.

use crate::edit_replay::{fmt_ms, kinds_arg, median, session};
use crate::util::{Args, repo_root};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  lsp-replay [--slean BIN] [--root DIR] [--lean-path PATH] [--edits N] [--seed S]
               [--same-proof K] [--kinds K,K...] [--timeout SECS] [--arg ARG]... [--compare]
               [--out FILE] <file>...
      Editing sessions through the language server (spec 030 FR23, B4): each file is copied
      into a scratch tree at its path relative to --root, opened in `BIN --server` (no Lake:
      LEAN_PATH, from --lean-path, finds the imports), then sent the versions of
      `cargo xtask edit-replay`'s session (same --edits, --seed, --same-proof and --kinds) as
      whole-text changes, one after the other. Prints, per kind of edit, the median time until
      the file worker reports the file processed. With --compare, each version's final
      diagnostics must equal those of a fresh server opening it. Each --arg goes to the server.
      BIN defaults to target/slean-toolchain/bin/lean.
";

/// A language server over standard input and output: JSON-RPC messages with `Content-Length`
/// headers, read on a thread.
struct Lsp {
    child: Child,
    stdin: ChildStdin,
    rx: Receiver<Value>,
    next_id: u64,
}

impl Lsp {
    fn start(
        bin: &Path,
        args: &[String],
        dir: &Path,
        env: &[(String, String)],
    ) -> Result<Lsp, String> {
        let mut cmd = Command::new(bin);
        cmd.arg("--server")
            .args(args)
            .current_dir(dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        for (k, v) in env {
            cmd.env(k, v);
        }
        let mut child = cmd.spawn().map_err(|e| format!("{}: {e}", bin.display()))?;
        let stdin = child.stdin.take().ok_or("no stdin")?;
        let stdout = child.stdout.take().ok_or("no stdout")?;
        let (tx, rx) = channel();
        std::thread::spawn(move || {
            let mut r = BufReader::new(stdout);
            loop {
                let mut len = None;
                loop {
                    let mut line = String::new();
                    match r.read_line(&mut line) {
                        Ok(0) | Err(_) => return,
                        Ok(_) => {}
                    }
                    let line = line.trim_end();
                    if line.is_empty() {
                        break;
                    }
                    if let Some(v) = line.strip_prefix("Content-Length:") {
                        len = v.trim().parse::<usize>().ok();
                    }
                }
                let Some(len) = len else { return };
                let mut body = vec![0; len];
                if r.read_exact(&mut body).is_err() {
                    return;
                }
                if let Ok(v) = serde_json::from_slice::<Value>(&body)
                    && tx.send(v).is_err()
                {
                    return;
                }
            }
        });
        Ok(Lsp {
            child,
            stdin,
            rx,
            next_id: 0,
        })
    }

    fn send(&mut self, v: &Value) -> Result<(), String> {
        let body = v.to_string();
        write!(self.stdin, "Content-Length: {}\r\n\r\n{body}", body.len())
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("writing to the server: {e}"))
    }

    fn request(&mut self, method: &str, params: Value) -> Result<u64, String> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}))?;
        Ok(id)
    }

    fn notify(&mut self, method: &str, params: Value) -> Result<(), String> {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}))
    }

    /// The next message before `deadline`, answering the server's own requests on the way.
    fn next(&mut self, deadline: Instant) -> Result<Value, String> {
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.rx.recv_timeout(left) {
                Ok(v) => {
                    if v.get("method").is_some() && v.get("id").is_some() {
                        let id = v["id"].clone();
                        self.send(&json!({"jsonrpc": "2.0", "id": id, "result": null}))?;
                        continue;
                    }
                    return Ok(v);
                }
                Err(RecvTimeoutError::Timeout) => return Err("timed out".into()),
                Err(RecvTimeoutError::Disconnected) => return Err("the server exited".into()),
            }
        }
    }

    fn initialize(&mut self, root: &Path, timeout: Duration) -> Result<(), String> {
        let id = self.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": format!("file://{}", root.display()),
                "capabilities": {},
            }),
        )?;
        let deadline = Instant::now() + timeout;
        loop {
            let v = self.next(deadline)?;
            if v.get("id") == Some(&json!(id)) {
                break;
            }
        }
        self.notify("initialized", json!({}))
    }

    /// Waits until the file worker reports `uri` at `version` processed; the time it took and
    /// the last diagnostics published for that version.
    fn processed(
        &mut self,
        uri: &str,
        version: u64,
        since: Instant,
        timeout: Duration,
    ) -> Result<(Duration, Value), String> {
        let deadline = Instant::now() + timeout;
        let mut diagnostics = json!([]);
        let done = loop {
            let v = self.next(deadline)?;
            let p = &v["params"];
            match v["method"].as_str() {
                Some("textDocument/publishDiagnostics") if p["uri"] == uri => {
                    if p["version"].as_u64().is_none_or(|w| w == version) {
                        diagnostics = p["diagnostics"].clone();
                    }
                }
                Some("$/lean/fileProgress")
                    if p["textDocument"]["uri"] == uri
                        && p["textDocument"]["version"].as_u64() == Some(version)
                        && p["processing"].as_array().is_some_and(|a| a.is_empty()) =>
                {
                    break since.elapsed();
                }
                _ => {}
            }
        };
        // The last diagnostics can follow the progress report closely.
        let grace = Instant::now() + Duration::from_millis(100);
        while let Ok(v) = self.next(grace) {
            let p = &v["params"];
            if v["method"] == "textDocument/publishDiagnostics"
                && p["uri"] == uri
                && p["version"].as_u64().is_none_or(|w| w == version)
            {
                diagnostics = p["diagnostics"].clone();
            }
        }
        Ok((done, diagnostics))
    }

    fn stop(mut self) {
        let _ = self.request("shutdown", Value::Null);
        let _ = self.notify("exit", Value::Null);
        let deadline = Instant::now() + Duration::from_secs(5);
        while Instant::now() < deadline {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Diagnostics in a canonical order (the server publishes them in processing order).
fn sorted(d: &Value) -> Vec<String> {
    let mut v: Vec<String> = d
        .as_array()
        .map(|a| a.iter().map(Value::to_string).collect())
        .unwrap_or_default();
    v.sort();
    v
}

/// One version: the edit that made it, its latency and whether its diagnostics matched.
#[derive(serde::Serialize)]
struct Version {
    file: String,
    version: usize,
    kind: &'static str,
    edit: String,
    ms: f64,
    diagnostics: usize,
    mismatch: Option<String>,
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &[
            "slean",
            "root",
            "lean-path",
            "edits",
            "seed",
            "same-proof",
            "kinds",
            "timeout",
            "arg",
            "out",
        ],
    )?;
    args.check(&[
        "slean",
        "root",
        "lean-path",
        "edits",
        "seed",
        "same-proof",
        "kinds",
        "timeout",
        "arg",
        "out",
        "compare",
    ])?;
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse::<u64>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean"));
    let bin = std::fs::canonicalize(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let root = args.value("root").map_or(cwd.clone(), |r| cwd.join(r));
    let root = std::fs::canonicalize(&root).map_err(|e| format!("{}: {e}", root.display()))?;
    let edits = num("edits", 8)? as usize;
    let seed = num("seed", 1)?;
    let same_proof = num("same-proof", 0)? as usize;
    let timeout = Duration::from_secs(num("timeout", 600)?);
    let kinds = kinds_arg(args.value("kinds"))?;
    let compare = args.has("compare");
    let server_args: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "arg")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let env: Vec<(String, String)> = args
        .value("lean-path")
        .map(|lp| vec![("LEAN_PATH".to_string(), lp.to_string())])
        .unwrap_or_default();
    let scratch = std::env::temp_dir().join(format!("slean-lsp-replay-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut versions: Vec<Version> = Vec::new();
    for p in &args.positional {
        let file = root.join(p);
        let rel = file
            .strip_prefix(&root)
            .map_err(|_| format!("{} is not under --root {}", file.display(), root.display()))?
            .to_path_buf();
        let original =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let texts = session(&original, &rel, seed, edits, same_proof, &kinds);
        let dest = scratch.join(&rel);
        std::fs::create_dir_all(dest.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&dest, &original).map_err(|e| e.to_string())?;
        let uri = format!("file://{}", dest.display());
        eprintln!("lsp-replay: {} ({} versions)", rel.display(), texts.len());
        let mut lsp = Lsp::start(&bin, &server_args, &scratch, &env)?;
        lsp.initialize(&scratch, timeout)?;
        let mut session_versions = Vec::new();
        for (k, (kind, desc, text)) in texts.iter().enumerate() {
            let version = k as u64 + 1;
            let sent = Instant::now();
            if k == 0 {
                lsp.notify(
                    "textDocument/didOpen",
                    json!({
                        "textDocument": {"uri": uri, "languageId": "lean4", "version": version, "text": text},
                        "dependencyBuildMode": "never",
                    }),
                )?;
            } else {
                lsp.notify(
                    "textDocument/didChange",
                    json!({
                        "textDocument": {"uri": uri, "version": version},
                        "contentChanges": [{"text": text}],
                    }),
                )?;
            }
            let (took, diagnostics) = lsp
                .processed(&uri, version, sent, timeout)
                .map_err(|e| format!("{} version {k} ({desc}): {e}", rel.display()))?;
            session_versions.push((k, *kind, desc.clone(), took, diagnostics));
        }
        lsp.stop();
        for (k, kind, desc, took, diagnostics) in session_versions {
            let mismatch = if compare {
                // A fresh server opening the same text.
                let mut fresh = Lsp::start(&bin, &server_args, &scratch, &env)?;
                fresh.initialize(&scratch, timeout)?;
                fresh.notify(
                    "textDocument/didOpen",
                    json!({
                        "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": texts[k].2},
                        "dependencyBuildMode": "never",
                    }),
                )?;
                let (_, cold) = fresh.processed(&uri, 1, Instant::now(), timeout)?;
                fresh.stop();
                (sorted(&cold) != sorted(&diagnostics)).then(|| {
                    format!(
                        "{} diagnostics after the edits, {} fresh",
                        diagnostics.as_array().map_or(0, Vec::len),
                        cold.as_array().map_or(0, Vec::len)
                    )
                })
            } else {
                None
            };
            versions.push(Version {
                file: rel.display().to_string(),
                version: k,
                kind,
                edit: desc,
                ms: took.as_secs_f64() * 1000.0,
                diagnostics: diagnostics.as_array().map_or(0, Vec::len),
                mismatch,
            });
        }
    }
    if let Some(out) = args.value("out") {
        let mut s = String::new();
        for v in &versions {
            s.push_str(&serde_json::to_string(v).map_err(|e| e.to_string())?);
            s.push('\n');
        }
        std::fs::write(out, s).map_err(|e| format!("{out}: {e}"))?;
    }
    let mismatches: Vec<&Version> = versions.iter().filter(|v| v.mismatch.is_some()).collect();
    for v in &mismatches {
        println!(
            "MISMATCH: {} version {} ({}): {}",
            v.file,
            v.version,
            v.edit,
            v.mismatch.as_deref().unwrap_or("")
        );
    }
    let mut by_kind: BTreeMap<&str, Vec<&Version>> = BTreeMap::new();
    for v in &versions {
        by_kind.entry(v.kind).or_default().push(v);
    }
    println!("| edit | versions | processed ms (median) | max ms |");
    println!("|---|---|---|---|");
    for (kind, vs) in &by_kind {
        let ms: Vec<f64> = vs.iter().map(|v| v.ms).collect();
        let max = ms.iter().cloned().fold(0.0f64, f64::max);
        println!(
            "| {kind} | {} | {} | {max:.0} |",
            vs.len(),
            fmt_ms(median(ms))
        );
    }
    println!(
        "lsp-replay: {} files, {} versions, {} mismatches",
        args.positional.len(),
        versions.len(),
        mismatches.len()
    );
    if mismatches.is_empty() {
        Ok(())
    } else {
        Err("lsp-replay: diagnostics after edits differ from a fresh server's".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR23: diagnostics compare in any order.
    #[test]
    fn lsp_replay_diagnostics_compare_in_any_order() {
        let a = json!([{"message": "x"}, {"message": "y"}]);
        let b = json!([{"message": "y"}, {"message": "x"}]);
        assert_eq!(sorted(&a), sorted(&b));
        assert_ne!(sorted(&a), sorted(&json!([{"message": "x"}])));
        assert!(sorted(&Value::Null).is_empty());
    }
}

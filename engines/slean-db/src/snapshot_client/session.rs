//! A snapshot session: one `lean --server` with one open document, and the snapshot methods
//! (spec 032 FR1-FR4) as calls.

use crate::snapshot_client::lsp::{LspClient, LspError};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// How long a single request may take before the client gives up.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(3600);

/// The `file://` URI of an absolute path.
pub fn file_uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

/// Options of a `snapshotBranch` call.
#[derive(Debug, Clone, Default)]
pub struct BranchArgs {
    pub sequential: bool,
    pub max_parallel: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub max_heartbeats: Option<u64>,
    pub no_kernel_check: bool,
    pub no_children: bool,
    /// Run the candidates on this goal alone (0-based; `goalIndex`).
    pub goal_index: Option<u64>,
}

/// A language server with one open document.
pub struct SnapshotSession {
    pub client: LspClient,
    pub uri: String,
    pub path: PathBuf,
    pub text: String,
    /// The document version last sent.
    pub version: u64,
    /// The server's `initialize` result.
    pub init: Value,
}

impl SnapshotSession {
    /// Starts `lean --server` in the file's directory (with `envs` added to its environment),
    /// initializes it and opens `file` (its current text).
    pub fn open(
        lean: &Path,
        file: &Path,
        envs: &[(String, String)],
        stderr_to: Option<&Path>,
    ) -> Result<Self, String> {
        let path = std::fs::canonicalize(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let text =
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let dir = path.parent().unwrap_or(Path::new("/")).to_path_buf();
        let mut client = LspClient::spawn(lean, &["--server"], &dir, envs, stderr_to)
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let init = client
            .initialize(Duration::from_secs(120))
            .map_err(|e| format!("initialize: {e}"))?;
        let uri = file_uri(&path);
        client
            .notify(
                "textDocument/didOpen",
                json!({
                    "textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text},
                    "dependencyBuildMode": "never",
                }),
            )
            .map_err(|e| format!("didOpen: {e}"))?;
        Ok(SnapshotSession {
            client,
            uri,
            path,
            text,
            version: 1,
            init,
        })
    }

    /// Waits until the server reports the document fully elaborated (an empty
    /// `$/lean/fileProgress`).
    pub fn wait_elaborated(&mut self, timeout: Duration) -> Result<Duration, LspError> {
        let started = Instant::now();
        let uri = self.uri.clone();
        self.client.wait_notification(
            |n| {
                n["method"] == "$/lean/fileProgress"
                    && n["params"]["textDocument"]["uri"] == uri.as_str()
                    && n["params"]["processing"]
                        .as_array()
                        .is_some_and(|a| a.is_empty())
            },
            timeout,
        )?;
        Ok(started.elapsed())
    }

    /// Replaces the document's text (`textDocument/didChange`, full sync, version + 1).
    pub fn did_change(&mut self, text: &str) -> Result<(), LspError> {
        self.version += 1;
        self.text = text.to_string();
        self.client.notify(
            "textDocument/didChange",
            json!({
                "textDocument": {"uri": self.uri, "version": self.version},
                "contentChanges": [{"text": text}],
            }),
        )
    }

    /// The diagnostics last published for the document.
    pub fn diagnostics(&self) -> Vec<Value> {
        self.client
            .notifications
            .iter()
            .rev()
            .find(|n| {
                n["method"] == "textDocument/publishDiagnostics"
                    && n["params"]["uri"] == self.uri.as_str()
            })
            .and_then(|n| n["params"]["diagnostics"].as_array().cloned())
            .unwrap_or_default()
    }

    fn call(&mut self, method: &str, mut params: Value) -> Result<Value, LspError> {
        params["textDocument"] = json!({"uri": self.uri});
        self.client.request(method, params, REQUEST_TIMEOUT)
    }

    /// `$/slean/snapshotPing`.
    pub fn ping(&mut self) -> Result<Value, LspError> {
        self.call("$/slean/snapshotPing", json!({}))
    }

    /// `$/slean/snapshotCapture` at an LSP position.
    pub fn capture(
        &mut self,
        line: u64,
        character: u64,
        timeout_ms: Option<u64>,
    ) -> Result<Value, LspError> {
        let mut p = json!({"line": line, "character": character});
        if let Some(t) = timeout_ms {
            p["timeoutMs"] = json!(t);
        }
        self.call("$/slean/snapshotCapture", p)
    }

    /// `$/slean/snapshotBranch`.
    pub fn branch(
        &mut self,
        snapshot_id: &str,
        candidates: &[String],
        a: &BranchArgs,
    ) -> Result<Value, LspError> {
        let p = self.branch_params(snapshot_id, candidates, a);
        self.client
            .request("$/slean/snapshotBranch", p, REQUEST_TIMEOUT)
    }

    /// A `$/slean/snapshotBranch` request cancelled (`$/cancelRequest`) after `after`.
    pub fn branch_cancelled_after(
        &mut self,
        snapshot_id: &str,
        candidates: &[String],
        a: &BranchArgs,
        after: Duration,
    ) -> Result<Value, LspError> {
        let p = self.branch_params(snapshot_id, candidates, a);
        let id = self.client.send_request("$/slean/snapshotBranch", p)?;
        std::thread::sleep(after);
        self.client.cancel(id)?;
        self.client
            .await_response(id, Instant::now() + REQUEST_TIMEOUT)
    }

    /// Several `$/slean/snapshotBranch` requests sent at once, answered concurrently by the
    /// server; the results in order.
    pub fn branch_all(
        &mut self,
        branches: &[(String, Vec<String>)],
        a: &BranchArgs,
    ) -> Vec<Result<Value, LspError>> {
        let reqs: Vec<(&str, Value)> = branches
            .iter()
            .map(|(id, cs)| ("$/slean/snapshotBranch", self.branch_params(id, cs, a)))
            .collect();
        self.client.request_all(&reqs, REQUEST_TIMEOUT)
    }

    fn branch_params(&self, snapshot_id: &str, candidates: &[String], a: &BranchArgs) -> Value {
        let mut p = json!({
            "textDocument": {"uri": self.uri},
            "snapshotId": snapshot_id,
            "candidates": candidates,
            "parallel": !a.sequential,
            "kernelCheck": !a.no_kernel_check,
            "keepChildren": !a.no_children,
        });
        for (k, v) in [
            ("maxParallel", a.max_parallel),
            ("timeoutMs", a.timeout_ms),
            ("maxHeartbeats", a.max_heartbeats),
            ("goalIndex", a.goal_index),
        ] {
            if let Some(v) = v {
                p[k] = json!(v);
            }
        }
        p
    }

    /// `$/slean/snapshotRelease` of some ids, or of every snapshot when `ids` is `None`.
    pub fn release(&mut self, ids: Option<&[String]>) -> Result<Value, LspError> {
        let p = match ids {
            Some(ids) => json!({"snapshotIds": ids}),
            None => json!({"all": true}),
        };
        self.call("$/slean/snapshotRelease", p)
    }

    /// A raw request with the document filled in (the REPL's pass-through).
    pub fn raw(&mut self, method: &str, params: Value) -> Result<Value, LspError> {
        self.call(method, params)
    }

    /// The file worker's process id: the server's child.
    pub fn worker_pid(&self) -> Option<u32> {
        child_pids(self.client.pid()).into_iter().next()
    }

    /// Ends the session.
    pub fn close(self) {
        self.client.shutdown(Duration::from_secs(5));
    }
}

/// The children of a process: the processes whose parent (`/proc/<n>/stat` field 4) it is.
pub fn child_pids(pid: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return out;
    };
    for e in entries.flatten() {
        let Some(n) = e.file_name().to_str().and_then(|s| s.parse::<u32>().ok()) else {
            continue;
        };
        let Ok(stat) = std::fs::read_to_string(e.path().join("stat")) else {
            continue;
        };
        // `pid (comm) state ppid …`: the command may hold spaces and parentheses.
        let ppid = stat
            .rfind(')')
            .and_then(|i| stat[i + 1..].split_whitespace().nth(1))
            .and_then(|p| p.parse::<u32>().ok());
        if ppid == Some(pid) {
            out.push(n);
        }
    }
    out.sort_unstable();
    out
}

/// A process's peak and current resident set sizes in KiB (`VmHWM`, `VmRSS`).
pub fn rss_kib(pid: u32) -> Option<(u64, u64)> {
    Some((status_kib(pid, "VmHWM:")?, status_kib(pid, "VmRSS:")?))
}

/// A process's anonymous resident memory in KiB (`RssAnon`): its heap and stacks, without the
/// mapped files (import images, .olean files) that the kernel can drop and reload.
pub fn anon_kib(pid: u32) -> Option<u64> {
    status_kib(pid, "RssAnon:")
}

fn status_kib(pid: u32, name: &str) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    s.lines()
        .find(|l| l.starts_with(name))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|v| v.parse::<u64>().ok())
}

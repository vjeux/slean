//! A snapshot session: one `lean --server` with one open document, and the snapshot methods
//! (spec 032 FR1-FR4) as calls.

use crate::lsp::{LspClient, LspError};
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
}

/// A language server with one open document.
pub struct SnapshotSession {
    pub client: LspClient,
    pub uri: String,
    pub path: PathBuf,
    pub text: String,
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
        client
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
        let mut p = json!({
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
        ] {
            if let Some(v) = v {
                p[k] = json!(v);
            }
        }
        self.call("$/slean/snapshotBranch", p)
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

/// The children of a process (`/proc/<pid>/task/*/children`).
pub fn child_pids(pid: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) else {
        return out;
    };
    for t in tasks.flatten() {
        if let Ok(s) = std::fs::read_to_string(t.path().join("children")) {
            out.extend(s.split_whitespace().filter_map(|p| p.parse::<u32>().ok()));
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// A process's peak and current resident set sizes in KiB (`VmHWM`, `VmRSS`).
pub fn rss_kib(pid: u32) -> Option<(u64, u64)> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let field = |name: &str| {
        s.lines()
            .find(|l| l.starts_with(name))
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|v| v.parse::<u64>().ok())
    };
    Some((field("VmHWM:")?, field("VmRSS:")?))
}

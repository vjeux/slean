//! spec 035 FR5: a release's language server does what an editor needs of it first, by every way that one starts it. The server is
//! the only program of a release that waits for its input while others work, and each system has its own way to wait: on Windows it ended
//! at its first request in every release up to 1.12.0, and each of these had passed `release verify`, which never started it.

use crate::lsp_replay::{Lsp, file_uri};
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

/// What the editor opens: something to evaluate, and an error.
const TEXT: &str =
    "def Smoke.asked : Nat := 6 * 7\n\n#eval Smoke.asked\n\n#check slean_smoke_nobodys\n";

/// Starts `server` in `dir` as an editor does, opens the file `name` there, whose text is [`TEXT`], waits until it's told of what
/// that text evaluates to and of its error, and ends the server, which has to exit well. Each within `limit`; what the server writes to its
/// standard error goes to `log`.
pub(crate) fn answers(
    server: Command,
    dir: &Path,
    name: &str,
    log: &Path,
    limit: Duration,
) -> Result<(), String> {
    let file = dir.join(name);
    std::fs::write(&file, TEXT).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lsp = Lsp::over(server, Some(log))?;
    let mut heard = Vec::new();
    let mut session = || -> Result<(), String> {
        lsp.initialize(dir, limit)
            .map_err(|e| format!("`initialize`: {e}"))?;
        lsp.send_version(&file_uri(&file), 1, TEXT)?;
        let deadline = Instant::now() + limit;
        loop {
            let message = lsp.next(deadline);
            let message = message.map_err(|e| format!("what it finds in {name}: {e}"))?;
            if says_all(&message) {
                return Ok(());
            }
            heard.push(message);
        }
    };
    let ended = match session() {
        Ok(()) => match lsp.shutdown(limit) {
            Ok(status) if status.success() => return Ok(()),
            Ok(status) => format!("`exit`: {status}"),
            Err(e) => format!("`shutdown`: {e}"),
        },
        Err(e) => {
            lsp.kill();
            e
        }
    };
    let heard: String = heard.iter().map(|m| format!("\n{m}")).collect();
    let wrote = std::fs::read(log).unwrap_or_default();
    Err(format!(
        "{ended}\nit had said:{heard}\nand written:\n{}",
        String::from_utf8_lossy(&wrote)
    ))
}

/// Whether `message` tells the editor of all that [`TEXT`] has to be told of: the number, and the error that names what nobody defined.
fn says_all(message: &Value) -> bool {
    let of_file = message["method"] == "textDocument/publishDiagnostics";
    let all = message["params"]["diagnostics"].as_array();
    let has = |severity: u64, text: &str| {
        let says = |d: &Value| d["message"].as_str().is_some_and(|m| m.contains(text));
        let is = |d: &&Value| d["severity"] == severity && says(d);
        all.into_iter().flatten().any(|d| is(&d))
    };
    of_file && has(3, "42") && has(1, "slean_smoke_nobodys")
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// spec 035 FR5: a server that answers passes, and one that ends at its first request, that stays silent about the file, or that ends
    /// with an error doesn't, each with what it said and wrote.
    #[test]
    #[cfg(unix)]
    fn a_server_that_ends_early_or_says_nothing_is_wrong() {
        let dir = std::env::temp_dir().join(format!("slean-server-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let frame = |v: Value| {
            let text = v.to_string();
            format!(
                "printf 'Content-Length: {}\\r\\n\\r\\n%s' '{text}'\n",
                text.len()
            )
        };
        let answer = |id: u64| frame(json!({"jsonrpc": "2.0", "id": id, "result": {}}));
        let one = |severity: u64, message: &str| json!({"severity": severity, "message": message});
        let says = |all: Vec<Value>| {
            let params = json!({"uri": "file:///x", "diagnostics": all});
            frame(
                json!({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": params}),
            )
        };
        let number = one(3, "42");
        let error = one(1, "Unknown identifier `slean_smoke_nobodys`");
        let both = says(vec![number.clone(), error]);
        let runs = |script: String| {
            let mut server = Command::new("/bin/sh");
            server.arg("-c").arg(script);
            let log = dir.join("log");
            answers(server, &dir, "A.lean", &log, Duration::from_secs(5))
        };
        // (it takes all that's sent meanwhile, and ends as if by `exit`)
        let end = "sleep 1\n";
        assert_eq!(runs(answer(0) + &both + &answer(1) + end), Ok(()));
        let failed = runs("echo 'ReadFile: 6' >&2; exit 1".into()).unwrap_err();
        assert!(
            failed.contains("`initialize`") && failed.contains("ReadFile: 6"),
            "{failed}"
        );
        let silent = runs(answer(0) + &says(vec![number]) + "sleep 0.2; exit 0\n").unwrap_err();
        assert!(
            silent.contains("what it finds in A.lean") && silent.contains("42"),
            "{silent}"
        );
        let wrong = runs(answer(0) + &both + &answer(1) + end + "exit 3\n").unwrap_err();
        assert!(wrong.contains("`exit`") && wrong.contains('3'), "{wrong}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

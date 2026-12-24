//! spec 035 FR5: a release's language server does what an editor needs of it first, by every way that one starts it. The server is
//! the only program of a release that waits for its input while others work, and each system has its own way to wait: on Windows it ended
//! at its first request in every release up to 1.12.0, and each of these had passed `release verify`, which never started it.

use crate::lsp_replay::{Lsp, file_uri};
use serde_json::{Value, json};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

/// What a file that an editor opens asks of the server: to evaluate something, and to say what's wrong.
const ASKS: &str = "#eval asked\n\n#check slean_smoke_nobodys\n";

/// What it evaluates.
const ASKED: &str = "def asked : Nat := 6 * 7\n";

/// An editor's first session by each way to start the server: a file by `lean --server`, and by `lake serve` a module of a package that
/// imports another one, which has to be built first. Each has a directory of its own in `work`, with a blank and a letter past ASCII in
/// its name; `started` gives a tool with its argument as the smoke checks start it there. A line for each that went right.
pub(crate) fn sessions(
    work: &Path,
    started: impl Fn(&str, &str, &Path) -> Command,
) -> Result<Vec<String>, String> {
    let lakefile = "name = \"served\"\n\n[[lean_lib]]\nname = \"Served\"\n";
    let file = format!("{ASKED}\n{ASKS}");
    let module = format!("import Served.Asked\n\n{ASKS}");
    let ways: [(&str, &str, &str, &[(&str, &str)]); 2] = [
        (
            "lean --server (a file with an error, opened)",
            "lean",
            "--server",
            &[("Served.lean", &file)],
        ),
        (
            "lake serve (a module with an error, opened, and what it imports built)",
            "lake",
            "serve",
            &[
                ("Served.lean", &module),
                ("Served/Asked.lean", ASKED),
                ("lakefile.toml", lakefile),
            ],
        ),
    ];
    let mut right = Vec::new();
    for (label, tool, argument, files) in ways {
        let dir = work.join(format!("served by {tool} é"));
        for (name, text) in files {
            let file = dir.join(name);
            std::fs::create_dir_all(file.parent().unwrap_or(&dir))
                .and_then(|()| std::fs::write(&file, with_its_line_ends(text)))
                .map_err(|e| format!("{}: {e}", file.display()))?;
        }
        let since = Instant::now();
        let log = work.join(format!("{tool}-server.log"));
        let limit = Duration::from_secs(300);
        answers(started(tool, argument, &dir), &dir, files[0], &log, limit)
            .map_err(|e| format!("smoke `{label}`: {e}"))?;
        right.push(format!(
            "ok: {label} ({:.1} s)",
            since.elapsed().as_secs_f64()
        ));
    }
    Ok(right)
}

/// `text` as an editor writes it on this system.
fn with_its_line_ends(text: &str) -> String {
    match cfg!(windows) {
        true => text.replace('\n', "\r\n"),
        false => text.to_string(),
    }
}

/// Starts `server` in `dir` as an editor does, opens the file `name` there with the text `text`, waits until it's told of what that
/// evaluates to and of its error, and ends the server, which has to exit well. Each within `limit`; what the server writes to its
/// standard error goes to `log`.
fn answers(
    server: Command,
    dir: &Path,
    (name, text): (&str, &str),
    log: &Path,
    limit: Duration,
) -> Result<(), String> {
    let mut lsp = Lsp::over(server, Some(log))?;
    let mut heard = Vec::new();
    let mut session = || -> Result<(), String> {
        lsp.initialize(dir, limit)
            .map_err(|e| format!("`initialize`: {e}"))?;
        // (`once`: what the file imports is built before, as an editor asks for it by "Restart File")
        lsp.notify(
            "textDocument/didOpen",
            json!({
                "textDocument": {
                    "uri": file_uri(&dir.join(name)),
                    "languageId": "lean4",
                    "version": 1,
                    "text": with_its_line_ends(text),
                },
                "dependencyBuildMode": "once",
            }),
        )?;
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

/// Whether `message` tells the editor of all that [`ASKS`] asks for: the number, and the error that names what nobody defined.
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
            let limit = Duration::from_secs(5);
            answers(server, &dir, ("A.lean", ASKS), &log, limit)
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

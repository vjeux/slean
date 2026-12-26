//! An editor's session on a file, for `cargo xtask parallel-places` (spec 010 FR105): the file opened, then edited ten times at one line,
//! each time as soon as the server has said all of the edit before.

use serde_json::{Value, json};
use slean_snapshot::lsp::LspClient;
use std::path::Path;
use std::time::{Duration, Instant};

const EDITS: usize = 10;

/// How long one edit may take.
const WITHIN: Duration = Duration::from_secs(600);

/// `LEAN FILE 'at LINE' -jN`: the session, whose times are printed: how long until the first word on an edit, and until the last (medians).
pub fn here(args: &[String]) -> Result<(), String> {
    let [lean, file, at, workers] = args else {
        return Err("--edits-here LEAN FILE `at LINE` -jN".into());
    };
    let at: isize = at
        .strip_prefix("at ")
        .and_then(|n| n.parse().ok())
        .ok_or("no line")?;
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let dir = Path::new(file).parent().unwrap_or(Path::new("/"));
    let mut server = LspClient::spawn(Path::new(lean), &["--server", workers], dir, &[], None)
        .map_err(|e| format!("{lean}: {e}"))?;
    let said = |e: slean_snapshot::lsp::LspError| e.to_string();
    server.initialize(WITHIN).map_err(said)?;
    let uri = format!("file://{file}");
    let open =
        json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 0, "text": text}});
    server.notify("textDocument/didOpen", open).map_err(said)?;
    all_said(&mut server, 0)?;
    let line = match usize::try_from(at) {
        Ok(line) => line,
        Err(_) => text.lines().count().saturating_sub(at.unsigned_abs()),
    };
    let (mut first, mut last) = (vec![], vec![]);
    for version in 1..=EDITS {
        // (a blank more or less before the line's `by`, so that its command is another one each time and says the same)
        let text = edited(&text, line, version);
        let began = Instant::now();
        let change = json!({
            "textDocument": {"uri": uri, "version": version},
            "contentChanges": [{"text": text}],
        });
        server
            .notify("textDocument/didChange", change)
            .map_err(said)?;
        let of_it = |m: &Value| {
            m["method"] == "$/lean/fileProgress"
                && m["params"]["textDocument"]["version"] == json!(version)
        };
        server.wait_notification(of_it, WITHIN).map_err(said)?;
        first.push(began.elapsed());
        all_said(&mut server, version)?;
        last.push(began.elapsed());
    }
    server.shutdown(Duration::from_secs(20));
    let ms = |mut all: Vec<Duration>| {
        all.sort();
        all[all.len() / 2].as_secs_f64() * 1e3
    };
    let (first, last) = (ms(first), ms(last));
    super::watch::tell(&format!("first word {first:.1} ms, all said {last:.1} ms"));
    Ok(())
}

/// Waits until the server says that nothing of the text's `version` is worked on any more.
fn all_said(server: &mut LspClient, version: usize) -> Result<(), String> {
    let over = |m: &Value| {
        m["method"] == "$/lean/fileProgress"
            && m["params"]["textDocument"]["version"] == json!(version)
            && m["params"]["processing"]
                .as_array()
                .is_some_and(|p| p.is_empty())
    };
    server
        .wait_notification(over, WITHIN)
        .map(drop)
        .map_err(|e| format!("version {version}: {e}"))
}

/// `text` with `n` blanks more before the last `by` of the line `at`.
fn edited(text: &str, at: usize, n: usize) -> String {
    let line = |(i, l): (usize, &str)| match (i == at, l.rfind(" by ")) {
        (true, Some(by)) => format!("{}{}{}\n", &l[..by], " ".repeat(n), &l[by..]),
        _ => format!("{l}\n"),
    };
    text.lines().enumerate().map(line).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR105: each edit is another text, in the one line alone.
    #[test]
    fn an_edit_changes_one_line() {
        let text = "theorem a : 1 = 1 := by rfl\ntheorem b : 2 = 2 := by rfl\n";
        assert_eq!(
            edited(text, 1, 2),
            "theorem a : 1 = 1 := by rfl\ntheorem b : 2 = 2 :=   by rfl\n"
        );
        assert_ne!(edited(text, 0, 1), edited(text, 0, 2));
        assert_eq!(edited(text, 7, 2), text);
    }
}

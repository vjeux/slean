//! `cargo xtask ide-smoke`: a new user's first hour with the toolchain, end to end, in seconds
//! (spec 004 FR29). Its parts run at once:
//! - an editor's session with the language server (`lean --server`): `initialize`, `didOpen`
//!   and its diagnostics, three proof edits (`didChange`) and theirs, `hover`, `definition`,
//!   `completion`, a cancelled request, `didClose`, `shutdown` and `exit`, every answer checked,
//!   and the file worker's peak resident memory bounded, a second file's too, and what a file with two
//!   long messages adds to one (spec 042 FR10);
//! - a selection in the infoview: a goal asked for as widgets ask for it, and places in it, in a
//!   hypothesis' type and in its value sent back to an RPC method, which reads and returns them;
//! - what the server knows of modules that aren't open: which of two with one name it has, those behind a link,
//!   and what a build and a deletion change while it runs (spec 031 FR118, spec 042 FR5);
//! - a question that the server answers from the references of all open files, asked while those of another file are still to come: the file
//!   that it's about is edited meanwhile, the other file's process is killed, or nothing happens; and one that's asked while a command of
//!   its own file still runs (spec 043 FR12);
//! - what `#print axioms` says of constants that got in without a check, as the text of the file asks for it and doesn't
//!   any more (spec 014 FR103);
//! - the proof-term cache in the language server and the REPL (spec 017 FR48): a file whose proofs
//!   a batch build stored opens with them served from the cache, and its diagnostics, a goal and a
//!   hover inside those proofs are the uncached session's; the REPL serves the same theorems, and
//!   elaborates them for `allTactics` and `infotree`, its answers the uncached REPL's;
//! - Lake's day-1 commands in a new package: `lake new`, `lake build`, `lake exe`, `lake test`,
//!   `lake clean` and `lake env lean --version`;
//! - several import closures in one process (spec 011 FR30): a program importing `Init.Prelude`,
//!   then a module whose initializer registers an extension, then `Init.Prelude` again, which
//!   writes the first environment's module data; `importModules` again in one process getting
//!   the kept environment (spec 011 FR32); and a REPL session's imports kept in its process,
//!   one of them extended from an earlier one (spec 011 FR31, FR32), answered as fresh imports.
//!
//! None needs Mathlib or the network, so it runs in gates and CI.

use crate::lsp_replay::Lsp;
use crate::util::{Args, repo_root};
use serde_json::{Value, json};
use slean_oracle::toolchain::users_command;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  ide-smoke [--slean BIN] [--timeout SECS] [--max-worker-rss-mib N] [--keep]
      spec 004 FR29: a new user's first hour, in seconds. An editor's session with `BIN
      --server` on a small file (initialize, didOpen, waitForDiagnostics, three proof edits,
      hover, definition, completion, a cancelled request, didClose, shutdown, exit: every answer
      checked, the file worker's peak RSS at most N MiB, default 2048), a selection in the
      infoview sent back to an RPC method (spec 002 FR17), what the server knows of modules that
      aren't open, before and after a build (spec 031 FR118), and, at the same time,
      Lake's day-1 commands in a new package with the toolchain's `lake` (new, build, exe, test,
      clean, env lean --version), and the proof-term cache: a file whose proofs a batch build
      stored, opened in the server and checked in the REPL with them served, every answer the
      uncached one (spec 017 FR48), a program importing three closures in one process, the
      first environment made before the second's extension was registered (spec 011 FR30), and
      a REPL session's import extended from an earlier one, as a fresh import makes it (spec 011
      FR31).
      Each step must finish within SECS (default 60). Fails on any
      failed step. BIN defaults to target/slean-toolchain/bin/lean; the scratch directory is
      removed unless --keep or a step failed.
";

/// The file the session edits: no imports beyond `Init`, a definition, a theorem proved by
/// tactics, and a `#check` whose message the diagnostics carry.
const FILE: &str = "def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  omega

#check double
";

/// The theorem's last tactic (line 4), as each edit leaves it, and what its diagnostics must be:
/// `(tactic, errors, sorry warnings)`.
const EDITS: [(&str, usize, usize); 3] =
    [("  sorry", 0, 1), ("  exact rfl", 1, 0), ("  omega", 0, 0)];

/// One step's outcome: its name, how long it took, and what it found (or why it failed).
struct Step {
    name: String,
    took: Duration,
    outcome: Result<String, String>,
}

fn step(steps: &mut Vec<Step>, name: &str, f: impl FnOnce() -> Result<String, String>) -> bool {
    let t = Instant::now();
    let outcome = f();
    let ok = outcome.is_ok();
    steps.push(Step {
        name: name.to_string(),
        took: t.elapsed(),
        outcome,
    });
    ok
}

/// The diagnostics' counts by severity (LSP: 1 error, 2 warning, 3 information), and whether one
/// says a declaration uses `sorry`.
fn severities(diags: &Value) -> (usize, usize, usize, usize) {
    let all = diags.as_array().map(|a| a.as_slice()).unwrap_or(&[]);
    let count = |s: u64| {
        all.iter()
            .filter(|d| d["severity"].as_u64() == Some(s))
            .count()
    };
    let sorry = all
        .iter()
        .filter(|d| {
            d["message"].as_str().is_some_and(|m| {
                m.contains("declaration uses `sorry`") || m.contains("declaration uses 'sorry'")
            })
        })
        .count();
    (count(1), count(2), count(3), sorry)
}

/// The first line a `textDocument/definition` answer points to in `uri` (a `Location`, an array
/// of them, or `LocationLink`s).
fn definition_line(result: &Value, uri: &str) -> Option<u64> {
    let items: Vec<&Value> = match result {
        Value::Array(a) => a.iter().collect(),
        Value::Object(_) => vec![result],
        _ => vec![],
    };
    items.into_iter().find_map(|l| {
        let (u, range) = if l.get("targetUri").is_some() {
            (&l["targetUri"], &l["targetSelectionRange"])
        } else {
            (&l["uri"], &l["range"])
        };
        (u == uri)
            .then(|| range["start"]["line"].as_u64())
            .flatten()
    })
}

/// The labels of a `textDocument/completion` answer (a list or a `CompletionList`).
fn completion_labels(result: &Value) -> Vec<String> {
    let items = result
        .get("items")
        .and_then(|i| i.as_array())
        .or_else(|| result.as_array());
    items
        .map(|a| {
            a.iter()
                .filter_map(|i| i["label"].as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

/// The answer to request `id`, the publishDiagnostics notifications for `uri` seen meanwhile kept
/// (the last ones by version in `diags`).
fn answer(
    lsp: &mut Lsp,
    id: u64,
    uri: &str,
    deadline: Instant,
    diags: &mut Vec<(Option<u64>, Value)>,
) -> Result<Value, String> {
    loop {
        let v = lsp.next(deadline)?;
        if v["method"] == "textDocument/publishDiagnostics" && v["params"]["uri"] == uri {
            let version = v["params"]["version"].as_u64();
            diags.retain(|(w, _)| *w != version);
            diags.push((version, v["params"]["diagnostics"].clone()));
            continue;
        }
        if v.get("method").is_none() && v.get("id") == Some(&json!(id)) {
            return Ok(v);
        }
    }
}

/// Waits for the diagnostics of `uri` at `version` (`textDocument/waitForDiagnostics`) and returns
/// them.
fn wait_version(
    lsp: &mut Lsp,
    uri: &str,
    version: u64,
    timeout: Duration,
    diags: &mut Vec<(Option<u64>, Value)>,
) -> Result<Value, String> {
    let id = lsp.request(
        "textDocument/waitForDiagnostics",
        json!({"uri": uri, "version": version}),
    )?;
    let v = answer(lsp, id, uri, Instant::now() + timeout, diags)?;
    if v.get("error").is_some() {
        return Err(format!("waitForDiagnostics: {}", v["error"]));
    }
    Ok(diags_of(diags, version))
}

/// The last diagnostics published for `version`.
fn diags_of(diags: &[(Option<u64>, Value)], version: u64) -> Value {
    diags
        .iter()
        .rev()
        .find(|(w, _)| *w == Some(version) || w.is_none())
        .map(|(_, d)| d.clone())
        .unwrap_or_else(|| json!([]))
}

fn lsp_session(bin: &Path, dir: &Path, timeout: Duration, max_rss_mib: u64) -> Vec<Step> {
    let mut steps = Vec::new();
    let file = dir.join("Smoke.lean");
    if let Err(e) = std::fs::create_dir_all(dir).and_then(|()| std::fs::write(&file, FILE)) {
        step(&mut steps, "lsp: scratch file", || Err(e.to_string()));
        return steps;
    }
    let uri = format!("file://{}", file.display());
    let log = dir.join("server.log");
    let mut lsp = match Lsp::start(bin, &[], dir, &[], Some(&log)) {
        Ok(l) => l,
        Err(e) => {
            step(&mut steps, "lsp: start", || Err(e));
            return steps;
        }
    };
    let mut diags: Vec<(Option<u64>, Value)> = Vec::new();
    let ok = step(&mut steps, "lsp: initialize", || {
        let id = lsp.request(
            "initialize",
            json!({"processId": null, "rootUri": format!("file://{}", dir.display()), "capabilities": {}}),
        )?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let caps = &v["result"]["capabilities"];
        for c in ["hoverProvider", "definitionProvider", "completionProvider"] {
            if caps
                .get(c)
                .is_none_or(|x| x.is_null() || *x == json!(false))
            {
                return Err(format!("no {c} in the server's capabilities"));
            }
        }
        lsp.notify("initialized", json!({}))?;
        Ok("hover, definition and completion offered".into())
    });
    if !ok {
        let _ = lsp.shutdown(Duration::from_secs(5));
        return steps;
    }
    let ok = step(&mut steps, "lsp: didOpen + waitForDiagnostics", || {
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": FILE}}),
        )?;
        let d = wait_version(&mut lsp, &uri, 1, timeout, &mut diags)?;
        let (errors, warnings, infos, _) = severities(&d);
        let checked = d.as_array().into_iter().flatten().any(|x| {
            x["message"]
                .as_str()
                .is_some_and(|m| m.contains("double (n : Nat) : Nat"))
        });
        if errors != 0 || warnings != 0 || infos != 1 || !checked {
            return Err(format!("unexpected diagnostics: {d}"));
        }
        Ok("the #check's message, nothing else".into())
    });
    if !ok {
        let _ = lsp.shutdown(Duration::from_secs(5));
        return steps;
    }
    for (i, (tactic, errors, sorries)) in EDITS.iter().enumerate() {
        let version = i as u64 + 2;
        step(
            &mut steps,
            &format!("lsp: didChange `{}`", tactic.trim()),
            || {
                let text = FILE.replace("  omega", tactic);
                lsp.notify(
                    "textDocument/didChange",
                    json!({
                        "textDocument": {"uri": uri, "version": version},
                        "contentChanges": [{"text": text}],
                    }),
                )?;
                let d = wait_version(&mut lsp, &uri, version, timeout, &mut diags)?;
                let (e, _, _, s) = severities(&d);
                if e != *errors || s != *sorries {
                    return Err(format!(
                        "expected {errors} errors and {sorries} sorry warnings, got: {d}"
                    ));
                }
                Ok(format!("{e} errors, {s} sorry warnings"))
            },
        );
    }
    // `double` in `#check double` (line 6), the file as it was opened (the last edit restored it).
    let at = json!({"textDocument": {"uri": uri}, "position": {"line": 6, "character": 9}});
    step(&mut steps, "lsp: hover", || {
        let id = lsp.request("textDocument/hover", at.clone())?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let text = v["result"]["contents"]["value"].as_str().unwrap_or("");
        if !(text.contains("double") && text.contains("Nat")) {
            return Err(format!("hover: {v}"));
        }
        Ok("the definition's signature".into())
    });
    step(&mut steps, "lsp: definition", || {
        let id = lsp.request("textDocument/definition", at.clone())?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        match definition_line(&v["result"], &uri) {
            Some(0) => Ok("line 1, `def double`".into()),
            _ => Err(format!("definition: {v}")),
        }
    });
    step(&mut steps, "lsp: completion", || {
        let id = lsp.request(
            "textDocument/completion",
            json!({"textDocument": {"uri": uri}, "position": {"line": 6, "character": 13}}),
        )?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let labels = completion_labels(&v["result"]);
        if !labels.iter().any(|l| l == "double_eq") {
            return Err(format!("no `double_eq` among {} items: {v}", labels.len()));
        }
        Ok(format!("{} items, `double_eq` among them", labels.len()))
    });
    step(&mut steps, "lsp: workspace symbols", || {
        // spec 042 FR9: an identifier whose fuzzy score passes `fuzzyMatchScoreWithThreshold?`'s
        // default threshold, 0.1, is a match: `groundMap`'s 0.164 for `List.map`, which stock Lean
        // lists. The library's references load in the background: asked until they are there.
        let want = "Lean.Compiler.LCNF.DetectState.groundMap";
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            let id = lsp.request("workspace/symbol", json!({"query": "List.map"}))?;
            let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
            let names: Vec<&str> = v["result"]
                .as_array()
                .map(|a| a.iter().filter_map(|s| s["name"].as_str()).collect())
                .unwrap_or_default();
            if names.contains(&want) {
                return Ok(format!("{} symbols, `{want}` among them", names.len()));
            }
            if Instant::now() >= deadline {
                return Err(format!("no `{want}` among {} symbols", names.len()));
            }
            std::thread::sleep(Duration::from_millis(200));
        }
    });
    step(&mut steps, "lsp: interactive goals", || {
        // spec 016 FR12: `deriving RpcEncodable` omits a structure's `x?` field when it is `none`
        // (its packet's field is an `Option Json`): a subexpression the next tactic leaves alone
        // has no `diffStatus` (stock Lean never writes it `null`), one it changes has its tag.
        let id = lsp.request("$/lean/rpc/connect", json!({"uri": uri}))?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let session = v["result"]["sessionId"].clone();
        let at = json!({"textDocument": {"uri": uri}, "position": {"line": 3, "character": 2}});
        let mut call = at.clone();
        call["sessionId"] = session;
        call["method"] = json!("Lean.Widget.getInteractiveGoals");
        call["params"] = at;
        let id = lsp.request("$/lean/rpc/call", call)?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let goals = v["result"]["goals"].as_array().map_or(0, Vec::len);
        let text = v["result"].to_string();
        let (subexprs, tagged) = (
            text.matches("\"subexprPos\"").count(),
            text.matches("\"diffStatus\"").count(),
        );
        if goals == 0 {
            return Err(format!("no goal before `unfold double`: {v}"));
        }
        if text.contains("\"diffStatus\":null") || tagged >= subexprs {
            return Err(format!("`diffStatus` where stock Lean omits it: {text}"));
        }
        Ok(format!(
            "{goals} goal, {tagged} of {subexprs} subexpressions with a diff status"
        ))
    });
    step(&mut steps, "lsp: $/cancelRequest", || {
        // A wait for a version that never comes, cancelled. Lean's server forgets a cancelled
        // request (stock v4.36.0 never answers this one; LSP allows an error -32800 instead), and
        // must keep answering the others.
        let id = lsp.request(
            "textDocument/waitForDiagnostics",
            json!({"uri": uri, "version": 99}),
        )?;
        lsp.notify("$/cancelRequest", json!({"id": id}))?;
        let id2 = lsp.request("textDocument/hover", at.clone())?;
        let v2 = answer(&mut lsp, id2, &uri, Instant::now() + timeout, &mut diags)?;
        if v2["result"].is_null() {
            return Err(format!("no hover after the cancellation: {v2}"));
        }
        // An answer to the cancelled request, if one comes, must say it was cancelled.
        match answer(
            &mut lsp,
            id,
            &uri,
            Instant::now() + Duration::from_millis(200),
            &mut diags,
        ) {
            Ok(v) if v["error"]["code"].as_i64() != Some(-32800) => {
                Err(format!("the cancelled request's answer: {v}"))
            }
            Ok(_) => Ok("answered as cancelled (-32800); the next request answered".into()),
            Err(_) => Ok("forgotten, as Lean's server does; the next request answered".into()),
        }
    });
    step(&mut steps, "lsp: worker memory", || {
        let (_, peak_kib, _) = lsp.worker_memory();
        let mib = peak_kib / 1024;
        if mib == 0 {
            return Err("no file worker found".into());
        }
        if mib > max_rss_mib {
            return Err(format!("peak RSS {mib} MiB over {max_rss_mib} MiB"));
        }
        // spec 042 FR6: it maps no transparent huge page (Linux, where its status tells; stock
        // Lean's worker may).
        if lsp.workers_without_thp() == Some(false) {
            return Err("the file worker may map transparent huge pages".into());
        }
        Ok(format!("peak RSS {mib} MiB (at most {max_rss_mib})"))
    });
    // Each open file has a file worker of its own: what one more takes.
    step(&mut steps, "lsp: a second file's worker", || {
        let uri = format!("file://{}", dir.join("Second.lean").display());
        let (_, before, _) = lsp.worker_memory();
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": "def second := 1\n"}}),
        )?;
        wait_version(&mut lsp, &uri, 1, timeout, &mut Vec::new())?;
        let (_, after, _) = lsp.worker_memory();
        lsp.notify(
            "textDocument/didClose",
            json!({"textDocument": {"uri": uri}}),
        )?;
        let mib = after.saturating_sub(before) / 1024;
        if mib > max_rss_mib {
            return Err(format!("{mib} MiB more over {max_rss_mib} MiB"));
        }
        Ok(format!(
            "{mib} MiB more at the peak (at most {max_rss_mib})"
        ))
    });
    // spec 042 FR10: messages of many thousand pieces, each whole and at the cost of its text (every
    // piece copied the text before it: these two added 4.4 GiB). Their file's worker is compared with
    // the first file's: the file worker's own memory is no message's.
    step(&mut steps, "lsp: long messages", || {
        let numbers = |range: std::ops::Range<u32>| {
            let all: Vec<String> = range.map(|n| n.to_string()).collect();
            all.join(",")
        };
        let text = format!(
            "#eval List.range 20000\nset_option trace.compiler.ir.result true in\n\
             def table : Array Nat := #[{}]\n",
            numbers(1..1001)
        );
        let uri = format!("file://{}", dir.join("Long.lean").display());
        let before = lsp.largest_worker_peak();
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
        )?;
        let d = wait_version(&mut lsp, &uri, 1, timeout, &mut Vec::new())?;
        let after = lsp.largest_worker_peak();
        lsp.notify(
            "textDocument/didClose",
            json!({"textDocument": {"uri": uri}}),
        )?;
        let message = |line: u64| {
            let all = d.as_array().into_iter().flatten();
            let mut on_line = all.filter(|x| x["range"]["start"]["line"] == line);
            let m = on_line.next().and_then(|x| x["message"].as_str());
            m.unwrap_or_default().split_whitespace().collect::<String>()
        };
        if message(0) != format!("[{}]", numbers(0..20000)) {
            return Err(format!("not the list's 20,000 numbers: {}", message(0)));
        }
        let ir = message(2);
        if !ir.starts_with("[Compiler.IR][result]deftable") || ir.len() < 40_000 {
            return Err(format!("not the trace of `table`'s compiled code: {ir}"));
        }
        let more = after.saturating_sub(before) / 1024;
        if more > 256 {
            return Err(format!("the messages took {more} MiB, over 256 MiB"));
        }
        Ok(format!(
            "both whole, {more} MiB more at the peak (at most 256)"
        ))
    });
    // spec 044 FR10: a new import makes the worker exit from a task, its main thread waiting for
    // the next message; the language server starts another for the new header. Red first: "timed
    // out" (the worker went on waiting for its input).
    step(
        &mut steps,
        "lsp: a header change restarts the worker",
        || {
            let version = EDITS.len() as u64 + 2;
            let text = format!("import Init.Data.List.Basic\n{FILE}");
            lsp.notify(
                "textDocument/didChange",
                json!({
                    "textDocument": {"uri": uri, "version": version},
                    "contentChanges": [{"text": text}],
                }),
            )?;
            let d = wait_version(&mut lsp, &uri, version, timeout, &mut diags)?;
            let (errors, warnings, infos, _) = severities(&d);
            if errors != 0 || warnings != 0 || infos != 1 {
                return Err(format!("unexpected diagnostics: {d}"));
            }
            Ok("the new header's diagnostics".into())
        },
    );
    step(&mut steps, "lsp: didClose", || {
        lsp.notify(
            "textDocument/didClose",
            json!({"textDocument": {"uri": uri}}),
        )?;
        let deadline = Instant::now() + timeout;
        while lsp.workers() > 0 {
            if Instant::now() > deadline {
                return Err("the file worker still runs after didClose".into());
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        Ok("the file worker exited".into())
    });
    step(&mut steps, "lsp: shutdown + exit", || {
        let status = lsp.shutdown(timeout)?;
        if !status.success() {
            return Err(format!("the server exited with {status}"));
        }
        Ok("exit code 0".into())
    });
    steps
}

/// spec 031 FR124: a language server session that only shakes hands (`initialize`, `initialized`,
/// `shutdown`, `exit`) initializes none of Lean's frontend (the watchdog deferred it, `SLEAN_LOG`'s
/// `server-init` lines say so), and its answer to `initialize` still offers what the full
/// server offers.
fn handshake_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    step(&mut steps, "lsp: handshake without the frontend", || {
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let log = dir.join("handshake.log");
        let env = [("SLEAN_LOG".to_string(), "server-init".to_string())];
        let mut lsp = Lsp::start(bin, &[], dir, &env, Some(&log))?;
        let id = lsp.request(
            "initialize",
            json!({"processId": null, "rootUri": format!("file://{}", dir.display()), "capabilities": {}}),
        )?;
        let v = answer(&mut lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
        if v["result"]["capabilities"]["hoverProvider"].is_null() {
            return Err("no hoverProvider in the server's capabilities".into());
        }
        lsp.notify("initialized", json!({}))?;
        let status = lsp.shutdown(timeout)?;
        if !status.success() {
            return Err(format!("the server exited with {status}"));
        }
        let text = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let Some(deferred) = text
            .lines()
            .find_map(|l| l.strip_prefix("deferred "))
            .and_then(|n| n.trim().parse::<u64>().ok())
        else {
            return Err(format!("the watchdog deferred nothing:\n{text}"));
        };
        if text.contains("frontend initialized") {
            return Err(format!("the handshake initialized the frontend:\n{text}"));
        }
        Ok(format!("{deferred} modules deferred, none initialized"))
    });
    steps
}

/// A file with a constant that no check would let in, and one that would be right, both added without a check, and what each version of
/// its text has `#print axioms` say (spec 014 FR103): what nobody checked, as the text asks for, and then the wrong one alone.
const UNCHECKED: &str = "import Lean
open Lean Meta

run_meta withOptions (debug.skipKernelTC.set · true) do
  addDecl (.thmDecl { name := `wrong, levelParams := [], type := mkConst ``False, value := mkConst ``trivial })
  addDecl (.thmDecl { name := `right, levelParams := [], type := mkConst ``True, value := mkConst ``trivial })

theorem both : False ∧ True := ⟨wrong, right⟩
#print axioms both
";
const UNCHECKED_SAYS: [(&str, &str); 2] = [
    (
        "\nset_option debug.skipKernelTC true in\nexample : 1 = 1 := rfl\n",
        "'both' depends on axioms: [right, wrong]",
    ),
    ("", "'both' depends on axioms: [wrong]"),
];

fn axioms_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    step(&mut steps, "lsp: axioms that nobody checked", || {
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let mut lsp = Lsp::start(bin, &[], dir, &[], Some(&dir.join("server.log")))?;
        let uri = format!("file://{}", dir.join("Unchecked.lean").display());
        let mut diags = Vec::new();
        let client = json!({"processId": null, "rootUri": null, "capabilities": {}});
        let id = lsp.request("initialize", client)?;
        answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        lsp.notify("initialized", json!({}))?;
        for (version, (asks, says)) in (1..).zip(UNCHECKED_SAYS) {
            let text = format!("{UNCHECKED}{asks}");
            if version == 1 {
                let file =
                    json!({"uri": uri, "languageId": "lean4", "version": version, "text": text});
                lsp.notify("textDocument/didOpen", json!({"textDocument": file}))?;
            } else {
                let file = json!({"uri": uri, "version": version});
                let change = json!({"textDocument": file, "contentChanges": [{"text": text}]});
                lsp.notify("textDocument/didChange", change)?;
            }
            let d = wait_version(&mut lsp, &uri, version, timeout, &mut diags)?;
            let all = d.as_array().into_iter().flatten();
            let all: Vec<_> = all.filter_map(|d| d["message"].as_str()).collect();
            if all != [says] {
                return Err(format!("version {version} says {d}, and not {says}"));
            }
        }
        lsp.shutdown(timeout)?;
        Ok("the wrong one, and each where the text asks for no check".into())
    });
    steps
}

/// A module with a command that says so often that it uses `x` that collecting where names are used takes a while.
const LONG_TO_COLLECT: &str = "import Lean
open Lean Elab Command
elab \"uses_often \" x:ident : command => liftTermElabM do
  let e ← Term.elabTerm x none
  for _ in [0:300000] do Term.addTermInfo' x e
";

/// A file whose references take a while.
const LONG: &str = "import LongToCollect
theorem base : 1 + 1 = 2 := rfl
uses_often base
theorem last : 1 + 1 = 2 := base
";

/// A file whose `zero` stands where `small` is once a line goes in above them.
const SMALL: &str = "def zero : Nat := 0
def small : Nat := 1
example : small + zero = small := rfl
";

/// spec 043 FR12: a rename in [`SMALL`], asked for once an edit of [`LONG`] is reported processed, waits for that file's references. Whatever
/// happens meanwhile, the answer is about the text that the client had when it asked, with all three places, or it says why there's none. And
/// all uses of a name are answered once an edit is reported processed, though the file's last command still runs.
fn waiting_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    let uri = |name: &str| format!("file://{}", dir.join(name).display());
    let open = |lsp: &mut Lsp, name: &str, text: &str| {
        let file = json!({"uri": uri(name), "languageId": "lean4", "version": 1, "text": text});
        lsp.notify("textDocument/didOpen", json!({"textDocument": file}))
    };
    let change = |lsp: &mut Lsp, name: &str, version: u64, text: &str| {
        let file = json!({"uri": uri(name), "version": version});
        let change = json!({"textDocument": file, "contentChanges": [{"text": text}]});
        lsp.notify("textDocument/didChange", change)
    };
    // Asks for the references of the file at `version`: the answer comes once they're there, all of them.
    let all_of = |lsp: &mut Lsp, name: &str, version: u64| {
        let of = json!({"uri": uri(name), "version": version});
        lsp.request("$/lean/waitForILeans", of)
    };
    let until = |lsp: &mut Lsp, id| answer(lsp, id, "", Instant::now() + timeout, &mut Vec::new());
    let at = |name: &str, line: u64, character: u64| {
        let place = json!({"line": line, "character": character});
        json!({"textDocument": {"uri": uri(name)}, "position": place})
    };
    let start = || -> Result<Lsp, String> {
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let module = dir.join("LongToCollect.lean");
        std::fs::write(&module, LONG_TO_COLLECT).map_err(|e| e.to_string())?;
        let mut cmd = users_command(bin);
        cmd.arg(format!("--root={}", dir.display())).arg(&module);
        cmd.arg("-o").arg(module.with_extension("olean"));
        let out = output_within(cmd, timeout)?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stdout).into_owned());
        }
        // (the sources beside the modules, so that the server knows who imports a file that's saved)
        let env = ["LEAN_PATH", "LEAN_SRC_PATH"];
        let env = env.map(|name| (name.to_string(), dir.display().to_string()));
        let args = ["-Dserver.reportDelayMs=0".to_string()];
        let mut lsp = Lsp::start(bin, &args, dir, &env, Some(&dir.join("server.log")))?;
        lsp.initialize(dir, timeout)?;
        Ok(lsp)
    };
    let mut server = None;
    step(&mut steps, "lsp: a rename that waits", || {
        let lsp = server.insert(start()?);
        for (name, text) in [("Small.lean", SMALL), ("Long.lean", LONG)] {
            open(lsp, name, text)?;
            let id = all_of(lsp, name, 1)?;
            until(lsp, id)?;
        }
        let mut said = Vec::new();
        let crash = cfg!(target_os = "linux").then_some("a crash");
        let all = ["nothing", "an edit"].into_iter().chain(crash);
        for (version, meanwhile) in (2..).zip(all) {
            let text = format!("{LONG}-- {version}\n");
            change(lsp, "Long.lean", version, &text)?;
            lsp.until_nothing_is_left(&uri("Long.lean"), version, timeout)?;
            // (`small`'s definition stands a line lower once the edit is made)
            let mut rename = at("Small.lean", if meanwhile == "a crash" { 2 } else { 1 }, 4);
            rename["newName"] = json!("little");
            let id = lsp.request("textDocument/rename", rename)?;
            match meanwhile {
                "an edit" => change(lsp, "Small.lean", 2, &format!("-- a line\n{SMALL}"))?,
                "a crash" => lsp.kill_worker_of("Long.lean")?,
                _ => {}
            }
            let v = until(lsp, id)?;
            let edits = v["result"]["changes"][uri("Small.lean")].as_array();
            let edits = edits.map_or(0, |edits| edits.len());
            let why = v["error"]["message"].as_str().unwrap_or_default();
            let refused = match meanwhile {
                "an edit" => why == "File changed.",
                "a crash" => why.contains("Long.lean crashed"),
                _ => false,
            };
            if edits != 3 && !refused {
                return Err(format!("{meanwhile} meanwhile: {v}"));
            }
            said.push(format!(
                "{meanwhile}: {}",
                if refused { why } else { "3 places" }
            ));
            if meanwhile != "a crash" {
                let id = all_of(lsp, "Long.lean", version)?;
                until(lsp, id)?;
            }
        }
        Ok(said.join("; "))
    });
    step(&mut steps, "lsp: uses while a command runs", || {
        let lsp = server.as_mut().ok_or("no server")?;
        const RUNS: Duration = Duration::from_secs(4);
        // Only the first theorem's proof is edited. The commands below say what they said, so the file is reported processed at once; but the
        // last one runs again, that long. The references are those of the version before, moved, which are still being collected then.
        let text = |n: u64| {
            let first = format!("\ntheorem first (n : Nat) : n + {n} = {n} + n := by omega\n");
            let last = format!("#eval IO.sleep {}\n", RUNS.as_millis());
            LONG.replacen('\n', &first, 1) + "set_option linter.all false in\n" + &last
        };
        let file = uri("Runs.lean");
        open(lsp, "Runs.lean", &text(1))?;
        lsp.until_nothing_is_left(&file, 1, timeout)?;
        for version in 2..6 {
            // (a version is kept for the next one's report right behind the message that it's processed)
            std::thread::sleep(Duration::from_millis(50));
            let sent = Instant::now();
            change(lsp, "Runs.lean", version, &text(version))?;
            lsp.until_nothing_is_left(&file, version, timeout)?;
            let mut uses = at("Runs.lean", 2, 8);
            uses["context"] = json!({"includeDeclaration": true});
            let id = lsp.request("textDocument/references", uses)?;
            let v = until(lsp, id)?;
            let took = sent.elapsed();
            if v["result"].as_array().map_or(0, |all| all.len()) != 3 {
                return Err(format!("not 3 uses: {v}"));
            }
            if took < RUNS {
                return Ok(format!(
                    "3 uses, {:.1} s after the edit",
                    took.as_secs_f64()
                ));
            }
        }
        Err("each time only once the last command had ended".into())
    });
    step(&mut steps, "lsp: a file that's processed", || {
        let lsp = server.as_mut().ok_or("no server")?;
        processed_and_still_running(lsp, dir, timeout)
    });
    if let Some(lsp) = &mut server {
        lsp.kill();
    }
    step(&mut steps, "lsp: a suggestion below an edit", || {
        a_suggestion_below_an_edit(bin, dir, timeout)
    });
    steps
}

/// An open file whose last command takes two seconds, `text` being its versions'. The server says that it's processed long before that where it
/// knows the messages of what's below an edit.
struct Slow<'a> {
    uri: String,
    text: &'a dyn Fn(u64) -> String,
    version: u64,
    timeout: Duration,
}

impl<'a> Slow<'a> {
    fn open(
        lsp: &mut Lsp,
        file: &Path,
        text: &'a dyn Fn(u64) -> String,
        timeout: Duration,
    ) -> Result<Slow<'a>, String> {
        let (uri, version) = (format!("file://{}", file.display()), 1);
        let open =
            json!({"uri": uri, "languageId": "lean4", "version": version, "text": text(version)});
        lsp.notify("textDocument/didOpen", json!({"textDocument": open}))?;
        lsp.until_nothing_is_left(&uri, version, timeout)?;
        Ok(Slow {
            uri,
            text,
            version,
            timeout,
        })
    }

    /// The answer to a request.
    fn ask(&self, lsp: &mut Lsp, method: &str, params: Value) -> Result<Value, String> {
        let id = lsp.request(method, params)?;
        let deadline = Instant::now() + self.timeout;
        answer(lsp, id, "", deadline, &mut Vec::new())
    }

    /// Waits until all commands of this version have ended. (Its references are the last that a version's report sends; the next one's goes by
    /// what this one said.)
    fn has_ended(&self, lsp: &mut Lsp) -> Result<(), String> {
        let version = json!({"uri": self.uri, "version": self.version});
        self.ask(lsp, "$/lean/waitForILeans", version).map(drop)
    }

    fn change(&mut self, lsp: &mut Lsp) -> Result<(), String> {
        self.version += 1;
        let document = json!({"uri": self.uri, "version": self.version});
        let changes = json!([{"text": (self.text)(self.version)}]);
        let change = json!({"textDocument": document, "contentChanges": changes});
        lsp.notify("textDocument/didChange", change)
    }

    /// Edits it, until the server says that it's processed before the last command has ended. (A busy machine may need more than one edit.)
    fn edit(&mut self, lsp: &mut Lsp) -> Result<(), String> {
        for _ in 0..4 {
            self.has_ended(lsp)?;
            let sent = Instant::now();
            self.change(lsp)?;
            lsp.until_nothing_is_left(&self.uri, self.version, self.timeout)?;
            if sent.elapsed() < Duration::from_millis(1900) {
                return Ok(());
            }
        }
        Err(format!(
            "version {}: processed only once the last command had ended",
            self.version
        ))
    }

    fn at(&self, line: usize, character: usize) -> Value {
        json!({"textDocument": {"uri": self.uri}, "position": {"line": line, "character": character}})
    }

    /// What the infoview asks for: the messages with all that they hold.
    fn messages(&self, lsp: &mut Lsp) -> Result<Value, String> {
        let session = self.ask(lsp, "$/lean/rpc/connect", json!({"uri": self.uri}))?;
        let mut messages = self.at(0, 0);
        messages["sessionId"] = session["result"]["sessionId"].clone();
        messages["method"] = json!("Lean.Widget.getInteractiveDiagnostics");
        messages["params"] = json!({});
        Ok(messages)
    }
}

/// spec 043 FR12: what's asked about a version that the server said is processed, while the commands below its edit run once more: with nothing
/// behind it, whole answers; with an edit behind it, which interrupts these commands, "File changed." or whole ones; and about a place above them
/// the answer at once. And a notice that an import was saved, which comes meanwhile, stands beside the messages that the client was told. (All of
/// them wrong once: hover, goal and marks of a name empty, 13 of 62 symbols, "go to definition" nowhere or to `elabDeclaration`, and the notice
/// alone, behind which no edit of the file was reported early any more.)
fn processed_and_still_running(
    lsp: &mut Lsp,
    dir: &Path,
    timeout: Duration,
) -> Result<String, String> {
    const LAST: &str = "#eval do IO.sleep 2000; return small + small";
    let text = |n: u64| {
        let theorem =
            |i| format!("theorem t{i} (a b c : Nat) (h : a < b) (g : b < c) : a < c := by omega\n");
        let between: String = (0..60).map(theorem).collect();
        let first = format!("theorem first (n : Nat) : n + {n} = {n} + n := by omega\n");
        let above = format!("import LongToCollect\ndef small : Nat := 1\n{first}");
        format!("{above}{between}set_option linter.all false in\n{LAST}\n")
    };
    let file = &mut Slow::open(lsp, &dir.join("Early.lean"), &text, timeout)?;
    let last = text(1).lines().position(|l| l == LAST);
    let small = file.at(
        last.expect("it's there"),
        LAST.find("small").expect("it's there"),
    );
    let whole = json!({"textDocument": {"uri": file.uri}});
    // (each with how much a whole answer has)
    let questions = [
        ("textDocument/definition", small.clone(), 1),
        ("textDocument/hover", small.clone(), 1),
        ("$/lean/plainTermGoal", small, 1),
        ("textDocument/documentHighlight", file.at(1, 5), 3),
        ("textDocument/documentSymbol", whole.clone(), 62),
        ("textDocument/semanticTokens/full", whole, 854 * 5),
        ("$/lean/rpc/call", file.messages(lsp)?, 1),
    ];
    let above = ("textDocument/hover", file.at(2, 9), 1);
    let size = |v: &Value| match v {
        Value::Array(all) => all.len(),
        Value::Object(of) => of.get("data").and_then(Value::as_array).map_or(1, Vec::len),
        _ => 0,
    };
    let mut refused = 0;
    for behind in [None, Some(5), Some(50)] {
        file.edit(lsp)?;
        let mut asked = HashMap::new();
        for question in std::iter::once(&above).chain(&questions) {
            let (method, params, _) = question;
            asked.insert(lsp.request(method, params.clone())?, question);
        }
        if let Some(ms) = behind {
            std::thread::sleep(Duration::from_millis(ms));
            file.change(lsp)?;
        }
        let deadline = Instant::now() + timeout;
        while !asked.is_empty() {
            let v = lsp.next(deadline)?;
            let id = v.get("id").filter(|_| v.get("method").is_none());
            let Some(question) = id.and_then(Value::as_u64).and_then(|id| asked.remove(&id)) else {
                continue;
            };
            let may_be_refused = behind.is_some() && !std::ptr::eq(question, &above);
            let is_refused = may_be_refused && v["error"]["message"] == "File changed.";
            let (method, _, expected) = question;
            if size(&v["result"]) != *expected && !is_refused {
                return Err(format!("{method}, an edit {behind:?} ms behind it: {v}"));
            }
            refused += usize::from(is_refused);
        }
    }
    let answered = 3 * questions.len() - refused;

    file.edit(lsp)?;
    let module = format!("file://{}", dir.join("LongToCollect.lean").display());
    lsp.notify(
        "textDocument/didSave",
        json!({"textDocument": {"uri": module}}),
    )?;
    let deadline = Instant::now() + timeout;
    let shown = loop {
        let v = lsp.next(deadline)?;
        let of = &v["params"];
        if v["method"] == "textDocument/publishDiagnostics" && of["uri"] == file.uri.as_str() {
            break of["diagnostics"].to_string();
        }
    };
    if !shown.contains("Imports are out of date") || !shown.contains("\"message\":\"2\"") {
        return Err(format!("an import was saved meanwhile: {shown}"));
    }
    file.edit(lsp)?;
    Ok(format!(
        "{answered} whole answers, {refused} times \"File changed.\""
    ))
}

/// The lines where places in `v` begin.
fn lines_in(v: &Value) -> Vec<Value> {
    let below: Vec<&Value> = match v {
        Value::Array(all) => all.iter().collect(),
        Value::Object(of) => of.values().collect(),
        _ => Vec::new(),
    };
    let own = v["range"]["start"].get("line").cloned();
    own.into_iter()
        .chain(below.into_iter().flat_map(lines_in))
        .collect()
}

/// spec 043 FR12: a suggestion below an edit that adds a line. What a click on it in the infoview would write goes to its own line, or there's nothing
/// to click on yet, as soon as the server says that the file is processed, and once the last command has ended.
fn a_suggestion_below_an_edit(bin: &Path, dir: &Path, timeout: Duration) -> Result<String, String> {
    let args = ["-Dserver.reportDelayMs=0".to_string()];
    let mut lsp = Lsp::start(bin, &args, dir, &[], None)?;
    lsp.initialize_as(dir, timeout, true)?;
    let text = |n: u64| {
        let more = "  skip\n".repeat(n as usize);
        let above = format!("theorem first (n : Nat) : n + 1 = 1 + n := by\n{more}  omega\n");
        let suggests = "example (a : Nat) : a + 0 = a := by simp?\n";
        format!("{above}{suggests}set_option linter.all false in\n#eval IO.sleep 2000\n")
    };
    let file = &mut Slow::open(&mut lsp, &dir.join("Suggests.lean"), &text, timeout)?;
    let messages = file.messages(&mut lsp)?;
    let mut said = Vec::new();
    for has_ended in [true, false, true, false, true] {
        match has_ended {
            true => file.has_ended(&mut lsp)?,
            false => file.edit(&mut lsp)?,
        }
        let v = file.ask(&mut lsp, "$/lean/rpc/call", messages.clone())?;
        // (beside the suggestion there are the silent ones, that a proof is done)
        let all = v["result"].as_array().ok_or(format!("no messages: {v}"))?;
        let below = json!(file.version + 2);
        let of = |message: &&Value| message["range"]["start"]["line"] == below;
        let places: Vec<Value> = all
            .iter()
            .filter(of)
            .flat_map(|m| lines_in(&m["message"]))
            .collect();
        let suggests = all
            .iter()
            .filter(of)
            .any(|m| m["message"].to_string().contains("simp only"));
        if !suggests
            || places.iter().any(|place| *place != below)
            || (has_ended && places.is_empty())
        {
            return Err(format!(
                "version {}, its last command {}: the messages on line {below} lead to {places:?}: {v}",
                file.version,
                if has_ended { "ended" } else { "still running" }
            ));
        }
        said.push(places.len());
    }
    lsp.shutdown(timeout)?;
    Ok(format!("{said:?} places in it"))
}

/// The symbols that the server `bin --server`, run in `dir`, finds for `query` (`workspace/symbol`) with no file open: each
/// one's name and place, in order. In the environment `env`, with no cache but what's there.
pub(crate) fn symbols(
    bin: &Path,
    query: &str,
    dir: &Path,
    env: &[(&str, &str)],
    timeout: Duration,
) -> Result<Vec<String>, String> {
    let unset = ["XDG_CACHE_HOME", "LEAN_PATH", "LEAN_SRC_PATH", "HOME"].map(|name| (name, ""));
    let env = unset.iter().chain(env);
    let env: Vec<_> = env.map(|(k, v)| (k.to_string(), v.to_string())).collect();
    let mut lsp = Lsp::start(bin, &[], dir, &env, None)?;
    let end = Instant::now() + timeout;
    let client = json!({"processId": null, "rootUri": null, "capabilities": {}});
    let id = lsp.request("initialize", client)?;
    answer(&mut lsp, id, "", end, &mut Vec::new())?;
    lsp.notify("initialized", json!({}))?;
    let id = lsp.request("$/lean/waitForILeans", json!({}))?;
    answer(&mut lsp, id, "", end, &mut Vec::new())?;
    let id = lsp.request("workspace/symbol", json!({"query": query}))?;
    let v = answer(&mut lsp, id, "", end, &mut Vec::new())?;
    let found = v["result"].as_array().ok_or(format!("no symbols: {v}"))?;
    let of = |s: &Value| {
        let at = &s["location"];
        // (the source below its toolchain)
        let file = at["uri"].as_str().unwrap_or_default();
        let file = file
            .rsplit_once("/src/lean/")
            .map_or(file, |(_, file)| file);
        format!("{} {file} {}", s["name"], at["range"])
    };
    let mut found: Vec<String> = found.iter().map(of).collect();
    found.sort_unstable();
    lsp.shutdown(timeout)?;
    Ok(found)
}

/// The definitions that a server has of modules that aren't open, by `workspace/symbol`, each module with one. `lean`
/// writes a module into its `.slean` file, as `lake build` has it, or as files (spec 031 FR118, spec 042 FR5). The names
/// are worked out by hand from `startLoadingReferences`; stock Lean, which leaves the `.ilean` beside a `.slean`, has
/// them too.
#[cfg(unix)]
fn references_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    let [src, first, second, third] = ["src", "first", "second", "third"].map(|d| dir.join(d));
    // The module `at`, in its `.slean` file or as files, by the file `src` has for it.
    let build = |at: &Path, ending: &str, text: &str| -> Result<(), String> {
        let file = src.join(at.file_name().unwrap_or_default());
        let file = file.with_extension("lean");
        std::fs::create_dir_all(at.parent().unwrap_or(dir)).map_err(|e| e.to_string())?;
        std::fs::write(&file, text).map_err(|e| e.to_string())?;
        let mut cmd = users_command(bin);
        cmd.arg(format!("--root={}", src.display())).arg(&file);
        cmd.arg("-o").arg(at.with_extension(ending));
        cmd.arg("-i").arg(at.with_extension("ilean"));
        cmd.env("LEAN_PATH", &first);
        let out = output_within(cmd, timeout)?;
        let said = || {
            format!(
                "{}: {}",
                file.display(),
                String::from_utf8_lossy(&out.stdout)
            )
        };
        out.status.success().then_some(()).ok_or_else(said)
    };
    let set_up = || -> Result<Lsp, String> {
        std::fs::create_dir_all(&src).map_err(|e| e.to_string())?;
        build(&first.join("Two"), "slean", "def smoke_two_1 := 1\n")?;
        build(&second.join("Two"), "olean", "def smoke_two_2 := 1\n")?;
        build(&third.join("Again"), "slean", "def smoke_again_3 := 1\n")?;
        build(&second.join("Again"), "slean", "def smoke_again_2 := 1\n")?;
        build(&first.join("Gone"), "olean", "")?;
        build(
            &first.join("Imports"),
            "slean",
            "import Gone\ndef smoke_imports := 1\n",
        )?;
        build(&first.join("Built"), "slean", "def smoke_before := 1\n")?;
        let elsewhere = dir.join("elsewhere");
        build(
            &elsewhere.join("Linked"),
            "slean",
            "def smoke_linked := 1\n",
        )?;
        // (what `Gone`'s source was is a link to nowhere)
        std::fs::remove_file(src.join("Gone.lean"))
            .and_then(|()| std::os::unix::fs::symlink("Nowhere.lean", src.join("Gone.lean")))
            .and_then(|()| std::os::unix::fs::symlink(&elsewhere, first.join("link")))
            .map_err(|e| e.to_string())?;
        // Of modules with one name the last that's loaded counts, and a file is loaded once, where it's first: `Again` is
        // the second directory's. (Before Lean 4.37 a file was loaded each time, and `Again` was the third's.)
        let paths = [&third, &first, &second, &third].map(|p| p.display().to_string());
        let env = [
            ("LEAN_PATH".to_string(), paths.join(":")),
            ("LEAN_SRC_PATH".to_string(), src.display().to_string()),
        ];
        let mut lsp = Lsp::start(bin, &[], dir, &env, None)?;
        let client = json!({"processId": null, "rootUri": null, "capabilities": {}});
        let id = lsp.request("initialize", client)?;
        answer(&mut lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
        lsp.notify("initialized", json!({}))?;
        let id = lsp.request("$/lean/waitForILeans", json!({}))?;
        answer(&mut lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
        Ok(lsp)
    };
    // Whether the server has `Built`'s definition `built`, none where that's empty, and those of the other modules.
    let has = |lsp: &mut Lsp, built: &str| -> Result<String, String> {
        let id = lsp.request("workspace/symbol", json!({"query": "smoke_"}))?;
        let v = answer(lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
        let found = v["result"].as_array().ok_or(format!("no symbols: {v}"))?;
        let found = found.iter().filter_map(|s| s["name"].as_str());
        let mut found: Vec<_> = found.filter(|n| n.starts_with("smoke_")).collect();
        let others = [
            "smoke_again_2",
            "smoke_imports",
            "smoke_linked",
            "smoke_two_2",
        ];
        let mut names: Vec<_> = others.into_iter().chain(Some(built)).collect();
        names.retain(|n| !n.is_empty());
        found.sort_unstable();
        names.sort_unstable();
        match found == names {
            true => Ok(found.join(", ")),
            false => Err(format!("{found:?}, not {names:?}")),
        }
    };
    // Tells the server of a change of `Built`'s files: 2 is a changed one, 3 a deleted one.
    let tell = |lsp: &mut Lsp, kind: u64| -> Result<(), String> {
        let changes = ["slean", "ilean"].map(|ending| {
            let file = first.join("Built").with_extension(ending);
            json!({"uri": format!("file://{}", file.display()), "type": kind})
        });
        let changes = json!({ "changes": changes });
        lsp.notify("workspace/didChangeWatchedFiles", changes)
    };
    let mut server = None;
    step(&mut steps, "lsp: modules that aren't open", || {
        has(server.insert(set_up()?), "smoke_before")
    });
    let Some(mut lsp) = server else {
        return steps;
    };
    step(&mut steps, "lsp: a module built again", || {
        build(&first.join("Built"), "slean", "def smoke_after := 1\n")?;
        tell(&mut lsp, 2)?;
        has(&mut lsp, "smoke_after")
    });
    step(&mut steps, "lsp: a module deleted", || {
        for ending in ["slean", "ilean"] {
            let _ = std::fs::remove_file(first.join("Built").with_extension(ending));
        }
        tell(&mut lsp, 3)?;
        has(&mut lsp, "")
    });
    step(&mut steps, "lsp: exit after these", || {
        let status = lsp.shutdown(timeout)?;
        status
            .success()
            .then(|| status.to_string())
            .ok_or(format!("{status}"))
    });
    steps
}

/// The file whose goal the selection part asks for, at its last line; `selected` answers what it read of
/// the places selected, and the places themselves.
const SELECTION_FILE: &str = "import Lean
open Lean Server

structure Selection where
  pos : Lsp.Position
  selectedLocations : Array SubExpr.GoalsLocation
  read : Array String := #[]
  deriving FromJson, ToJson

@[server_rpc_method]
def selected (s : Selection) : RequestM (RequestTask Selection) :=
  RequestM.asTask do return { s with read := s.selectedLocations.map fun l => match l.loc with
    | .hyp _ => \"hypothesis\"
    | .hypType _ p => s!\"type {p.toArray}\"
    | .hypValue _ p => s!\"value {p.toArray}\"
    | .target p => s!\"goal {p.toArray}\" }

example (a b : Nat) (h : a = b) : let c := a + b; c = b + a := by
  intro c
  exact Nat.add_comm a b
";

/// The last place in `code`, a term as the infoview shows it (`CodeWithInfos`): one of its subterms.
fn last_place(code: &Value) -> Option<String> {
    let mut places: Vec<String> = Vec::new();
    let mut work = vec![code];
    while let Some(v) = work.pop() {
        match v {
            Value::Object(o) => {
                places.extend(
                    o.get("subexprPos")
                        .and_then(|p| Some(p.as_str()?.to_string())),
                );
                work.extend(o.values());
            }
            Value::Array(a) => work.extend(a),
            _ => {}
        }
    }
    places.into_iter().max()
}

/// `$/lean/rpc/call` of `method` at the last line's tactic of [`SELECTION_FILE`]: its answer.
fn rpc(lsp: &mut Lsp, at: &Value, method: &str, params: Value) -> Result<Value, String> {
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut call = at.clone();
    call["method"] = json!(method);
    call["params"] = params;
    let id = lsp.request("$/lean/rpc/call", call)?;
    let uri = at["textDocument"]["uri"].as_str().unwrap_or_default();
    let v = answer(lsp, id, uri, deadline, &mut Vec::new())?;
    match v.get("error") {
        Some(e) => Err(format!("{method}: {e}")),
        None => Ok(v["result"].clone()),
    }
}

/// spec 002 FR17: a selection in the infoview reaches the widget that asked for it.
fn selection_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    step(&mut steps, "lsp: a selection in the infoview", || {
        let file = dir.join("Selection.lean");
        std::fs::create_dir_all(dir)
            .and_then(|()| std::fs::write(&file, SELECTION_FILE))
            .map_err(|e| e.to_string())?;
        let uri = format!("file://{}", file.display());
        let mut lsp = Lsp::start(bin, &[], dir, &[], Some(&dir.join("selection.log")))?;
        let start = json!({"processId": null, "rootUri": null, "capabilities": {}});
        let id = lsp.request("initialize", start)?;
        answer(&mut lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
        lsp.notify("initialized", json!({}))?;
        let open = json!({"uri": uri, "languageId": "lean4", "version": 1, "text": SELECTION_FILE});
        lsp.notify("textDocument/didOpen", json!({"textDocument": open}))?;
        let mut diags = Vec::new();
        let d = wait_version(&mut lsp, &uri, 1, timeout, &mut diags)?;
        if severities(&d).0 > 0 {
            return Err(format!("the file has an error: {d}"));
        }
        let id = lsp.request("$/lean/rpc/connect", json!({"uri": uri}))?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let position = json!({"line": SELECTION_FILE.lines().count() - 1, "character": 2});
        let at = json!({
            "textDocument": {"uri": uri},
            "position": position,
            "sessionId": v["result"]["sessionId"],
        });
        let here = json!({"textDocument": {"uri": uri}, "position": position});
        let goals = rpc(&mut lsp, &at, "Lean.Widget.getInteractiveGoals", here)?;
        let goal = &goals["goals"][0];
        let hyp = |name: &str| {
            let hyps = goal["hyps"].as_array().into_iter().flatten();
            let mut named = hyps.filter(|h| h["names"][0] == name);
            named.next().cloned().unwrap_or_default()
        };
        let (h, c) = (hyp("h"), hyp("c"));
        let place = |code: &Value, what: &str| {
            last_place(code).ok_or_else(|| format!("no place in {what}: {goal}"))
        };
        let (t, v, g) = (
            place(&h["type"], "h's type")?,
            place(&c["val"], "c's value")?,
            place(&goal["type"], "the goal")?,
        );
        let at_goal = |loc: Value| json!({"mvarId": goal["mvarId"], "loc": loc});
        let places = json!([
            at_goal(json!({"hyp": h["fvarIds"][0]})),
            at_goal(json!({"hypType": [h["fvarIds"][0], t]})),
            at_goal(json!({"hypValue": [c["fvarIds"][0], v]})),
            at_goal(json!({"target": g})),
        ]);
        let params = json!({"pos": position, "selectedLocations": places, "read": []});
        let back = rpc(&mut lsp, &at, "selected", params)?;
        let path = |p: &str| p.split('/').skip(1).collect::<Vec<_>>().join(", ");
        let read = json!([
            "hypothesis",
            format!("type #[{}]", path(&t)),
            format!("value #[{}]", path(&v)),
            format!("goal #[{}]", path(&g)),
        ]);
        if back["selectedLocations"] != places || back["read"] != read {
            return Err(format!("selected {places}, read as {back}"));
        }
        lsp.shutdown(timeout)?;
        Ok(format!(
            "places {t} of h's type, {v} of c's value, {g} of the goal"
        ))
    });
    steps
}

/// Inserts `testDriver = "<exe>"` among a `lakefile.toml`'s top-level keys (after its first line,
/// `name = …`), so that `lake test` runs that executable.
/// The file the proof-term cache part opens: a tactic proof (whose goal `$/lean/plainGoal`
/// shows) and a term proof (whose constant `hover` shows), both stored by a batch build first.
const CACHED_FILE: &str = "theorem add_comm' (a b : Nat) : a + b = b + a := by
  omega

theorem add_zero' (n : Nat) : n + 0 = n := Nat.add_zero n
";

/// What one server session answers on [`CACHED_FILE`]: its diagnostics, the goal before `omega`,
/// and the hover of `Nat.add_zero`.
fn cached_answers(
    bin: &Path,
    dir: &Path,
    env: &[(String, String)],
    timeout: Duration,
) -> Result<(Value, Value, Value), String> {
    let file = dir.join("Cached.lean");
    let uri = format!("file://{}", file.display());
    let log = dir.join(format!("server-{}.log", env.len()));
    let mut lsp = Lsp::start(bin, &[], dir, env, Some(&log))?;
    let mut diags: Vec<(Option<u64>, Value)> = Vec::new();
    let r = (|| {
        let id = lsp.request(
            "initialize",
            json!({"processId": null, "rootUri": format!("file://{}", dir.display()), "capabilities": {}}),
        )?;
        answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        lsp.notify("initialized", json!({}))?;
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": CACHED_FILE}}),
        )?;
        let d = wait_version(&mut lsp, &uri, 1, timeout, &mut diags)
            .map_err(|e| format!("waitForDiagnostics: {e}"))?;
        let goal = {
            let id = lsp.request(
                "$/lean/plainGoal",
                json!({"textDocument": {"uri": uri}, "position": {"line": 1, "character": 2}}),
            )?;
            answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)
                .map_err(|e| format!("plainGoal: {e}"))?["result"]
                .clone()
        };
        let col = CACHED_FILE
            .lines()
            .nth(3)
            .and_then(|l| l.find("Nat.add_zero"))
            .ok_or("no Nat.add_zero")?;
        let hover = {
            let id = lsp.request(
                "textDocument/hover",
                json!({"textDocument": {"uri": uri}, "position": {"line": 3, "character": col + 4}}),
            )?;
            answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?["result"].clone()
        };
        Ok((d, goal, hover))
    })();
    let _ = lsp.shutdown(timeout);
    r
}

/// A REPL session on [`CACHED_FILE`]'s theorems: the commands alone (served from the cache), with
/// `allTactics` and with `infotree` (both elaborated, spec 017 FR48).
const CACHED_REPL_SESSION: &str = "{\"cmd\": \"theorem add_comm' (a b : Nat) : a + b = b + a := by\\n  omega\\n\\ntheorem add_zero' (n : Nat) : n + 0 = n := Nat.add_zero n\\n\"}

{\"cmd\": \"theorem add_comm' (a b : Nat) : a + b = b + a := by\\n  omega\\n\", \"allTactics\": true}

{\"cmd\": \"theorem add_zero' (n : Nat) : n + 0 = n := Nat.add_zero n\\n\", \"infotree\": \"original\"}

";

/// The REPL's answers to [`CACHED_REPL_SESSION`] with `env` added to its environment.
fn repl_answers(bin: &Path, dir: &Path, env: &[(String, String)]) -> Result<String, String> {
    repl_session(bin, dir, env, CACHED_REPL_SESSION)
}

/// The REPL's answers to `session`, run in `dir` with the variables `env`.
fn repl_session(
    bin: &Path,
    dir: &Path,
    env: &[(String, String)],
    session: &str,
) -> Result<String, String> {
    use std::io::Write as _;
    let mut cmd = users_command(bin);
    cmd.arg("repl")
        .current_dir(dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    for (k, v) in env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().map_err(|e| e.to_string())?;
    child
        .stdin
        .take()
        .ok_or("no stdin")?
        .write_all(session.as_bytes())
        .map_err(|e| e.to_string())?;
    let o = child.wait_with_output().map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(format!(
            "repl exited {}: {}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

/// spec 007 FR9: `slean gc` (the toolchain's `lean gc`) where slean's caches hold more than they may, and what no version
/// reads lies beside them: each cache within its share, the dead entries gone, the sizes printed. For a home of its own
/// (`XDG_CACHE_HOME`), with 1 MiB for all of them together.
fn gc_session(bin: &Path, dir: &Path) -> Vec<Step> {
    use slean_base::Cache;
    let mut steps = Vec::new();
    let root = dir.join("slean");
    let old = std::time::SystemTime::now() - Duration::from_secs(3600);
    // `name` under the root, `bytes` long, last used an hour ago (FR9 keeps what is younger than
    // ten minutes)
    let file = |name: &str, bytes: usize| -> Result<(), String> {
        let p = root.join(name);
        std::fs::create_dir_all(p.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&p, vec![0u8; bytes]).map_err(|e| format!("{}: {e}", p.display()))?;
        let f = std::fs::File::options()
            .write(true)
            .open(&p)
            .map_err(|e| e.to_string())?;
        let times = std::fs::FileTimes::new()
            .set_accessed(old)
            .set_modified(old);
        f.set_times(times).map_err(|e| e.to_string())?;
        // the directories between the file and its cache's directory (a download's) were
        // last changed when it was written
        let parts: Vec<_> = Path::new(name).components().collect();
        for k in 2..parts.len() {
            let d = parts[..k].iter().fold(root.clone(), |acc, c| acc.join(c));
            std::fs::File::open(&d)
                .and_then(|f| f.set_times(times))
                .map_err(|e| format!("{}: {e}", d.display()))?;
        }
        Ok(())
    };
    let downloads = Cache::Cdn.name();
    // (as slean up to 1.12 left them)
    let dead = [
        "images/0123456789abcdef.img",
        "unpacked-db/a.db",
        "lake-config/0123456789abcdef.olean",
        "lean-version/lean-version-0-2-3-4.5-6.7",
        "lean-version-1-2-3-4.5-6.7",
        "olean-validated-v4.00",
        "olean-validated-v4.00.idx",
        "plugin-shims/libshim.so",
        "module-summaries/0123456789abcdef.v4.log",
    ];
    let ok = step(&mut steps, "gc: caches that hold too much", || {
        file(&format!("{downloads}/a/object"), 1 << 20)?;
        dead.iter().try_for_each(|name| file(name, 10))?;
        Ok(format!("a download of 1 MiB, {} dead entries", dead.len()))
    });
    if !ok {
        return steps;
    }
    step(&mut steps, "gc: each cache within its share", || {
        let out = users_command(bin)
            .arg("gc")
            .env("XDG_CACHE_HOME", dir)
            .env("SLEAN_TUNE", "cache-max-gb=0.001")
            .output()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !out.status.success() {
            return Err(format!("lean gc: {}\n{text}", out.status));
        }
        if !text.contains("before") || !text.contains(downloads) {
            return Err(format!("no size table:\n{text}"));
        }
        // (1.07 MB together, of which the downloads have a seventh)
        let left = std::fs::read_dir(root.join(downloads)).map_or(0, |d| d.count());
        if left > 0 {
            return Err(format!("{downloads}: {left} entries left\n{text}"));
        }
        if let Some(left) = dead.iter().find(|d| root.join(d).exists()) {
            return Err(format!("{left} left\n{text}"));
        }
        Ok(format!(
            "downloads within their share, {} dead entries removed ({} lines)",
            dead.len(),
            text.lines().count()
        ))
    });
    steps
}

/// spec 017 FR48 in the language server: a file whose proofs a batch build stored opens with them
/// served from the cache, and the goal and hover inside them are what the uncached session
/// answers (the bodies elaborated again on demand).
fn cache_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    let file = dir.join("Cached.lean");
    let proofs = dir.join("proofs");
    if let Err(e) =
        std::fs::create_dir_all(&proofs).and_then(|()| std::fs::write(&file, CACHED_FILE))
    {
        step(&mut steps, "cache: scratch file", || Err(e.to_string()));
        return steps;
    }
    let cache = (
        "SLEAN_PROOF_CACHE".to_string(),
        proofs.display().to_string(),
    );
    let tune = ("SLEAN_TUNE".to_string(), "proof-cache-min-ms=0".to_string());
    let ok = step(&mut steps, "cache: batch build stores the proofs", || {
        let log = dir.join("batch.log");
        let o = users_command(bin)
            .arg(&file)
            .current_dir(dir)
            .env(&cache.0, &cache.1)
            .env(&tune.0, &tune.1)
            .env("SLEAN_LOG", format!("proof-cache={}", log.display()))
            .output()
            .map_err(|e| e.to_string())?;
        let text = std::fs::read_to_string(&log).unwrap_or_default();
        let stored = text.lines().filter(|l| l.contains("stored")).count();
        if !o.status.success() || stored < 2 {
            return Err(format!("exit {}, {stored} stored:\n{text}", o.status));
        }
        Ok(format!("{stored} proofs stored"))
    });
    if !ok {
        return steps;
    }
    let off = vec![("SLEAN_PROOF_CACHE".to_string(), "0".to_string())];
    let mut plain = None;
    let ok = step(&mut steps, "cache: uncached session", || {
        let a = cached_answers(bin, dir, &off, timeout)?;
        plain = Some(a);
        Ok("diagnostics, goal and hover".into())
    });
    if !ok {
        return steps;
    }
    let log = dir.join("server-cache.log");
    let on = vec![
        cache.clone(),
        (
            "SLEAN_LOG".to_string(),
            format!("proof-cache={}", log.display()),
        ),
    ];
    step(&mut steps, "cache: served session answers alike", || {
        let served = cached_answers(bin, dir, &on, timeout)?;
        let hits = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .filter(|l| l.contains(" hit "))
            .count();
        if hits < 2 {
            return Err(format!(
                "{hits} hits: the server served no proof from the cache"
            ));
        }
        let plain = plain.as_ref().ok_or("no uncached answers")?;
        for (what, a, b) in [
            ("diagnostics", &plain.0, &served.0),
            ("goal", &plain.1, &served.1),
            ("hover", &plain.2, &served.2),
        ] {
            if a != b {
                return Err(format!("{what} differ: uncached {a}, served {b}"));
            }
            if what != "diagnostics" && a.is_null() {
                return Err(format!("no {what}"));
            }
        }
        Ok(format!("{hits} hits; diagnostics, goal and hover equal"))
    });
    step(&mut steps, "cache: REPL answers alike", || {
        let log = dir.join("repl-cache.log");
        let plain = repl_answers(
            bin,
            dir,
            &[("SLEAN_PROOF_CACHE".to_string(), "0".to_string())],
        )?;
        let served = repl_answers(
            bin,
            dir,
            &[
                (cache.0.clone(), cache.1.clone()),
                (
                    "SLEAN_LOG".to_string(),
                    format!("proof-cache={}", log.display()),
                ),
            ],
        )?;
        let hits = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .filter(|l| l.contains(" hit "))
            .count();
        // The plain command's two theorems only: the commands asking for tactics or info trees
        // elaborate theirs.
        if hits != 2 {
            return Err(format!("{hits} hits, 2 expected"));
        }
        if plain != served {
            return Err(format!("answers differ: uncached {plain}, served {served}"));
        }
        Ok("2 hits; every answer equal".into())
    });
    steps
}

/// A module whose initializer registers a persistent environment extension.
const EXT_MODULE: &str = "import Lean.EnvExtension
open Lean
initialize smokeExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun a n => a.push n
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }
";

/// A program importing three closures in one process: `Init.Prelude`, the extension's module (its
/// initializer registering the extension), `Init.Prelude` again; it writes the first
/// environment's module data, made before the extension was registered, which reads every
/// extension's state.
const EXT_MAIN: &str = "import Lean.Environment
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  enableInitializersExecution
  let env1 ← importModules #[{module := `Init.Prelude}] {} (loadExts := true)
  enableInitializersExecution
  let env2 ← importModules #[{module := `SmokeExt}] {} (loadExts := true)
  let data ← mkModuleData env1
  enableInitializersExecution
  let env3 ← importModules #[{module := `Init.Prelude}] {} (loadExts := true)
  IO.println s!\"{env1.header.moduleNames.size} {data.constNames.size} {env3.header.moduleNames.size} {decide (env2.header.moduleNames.size > 1)}\"
";

/// Another one that does, whose extension prints as its state is made: an editor's streams are its protocol's.
const EXT_PRINTS: &str = "import SmokeExt
open Lean
initialize printing : EnvExtension Nat ← registerEnvExtension (do IO.println \"a state is made\"; return 7)
";

/// spec 011 FR30: a file whose program imports [`EXT_MODULE`], which registers an extension, between its commands. `ask` is a
/// request of its own: the equations and the induction principle of `early`, in the environment at a place in the file.
const IMPORTS_BETWEEN: &str = "import Lean
open Lean Elab Command Meta Server
def early : Nat → Nat | 0 => 0 | n+1 => early n + 1
theorem early_eq (n : Nat) : early n = n := by
  induction n with
  | zero => simp [early]
  | succ n ih => simp [early, ih]
@[server_rpc_method] def ask (p : Lsp.TextDocumentPositionParams) : RequestM (RequestTask String) :=
  RequestM.withWaitFindSnapAtPos p.position fun snap => RequestM.runTermElabM snap do
    let eqs := (← getEqnsFor? ``early).getD #[]
    let ind ← realizeGlobalConstNoOverload (mkIdent `early.induct)
    return s!\"{← eqs.mapM fun e => return (← ppExpr (← getConstInfo e).type).pretty} {(← getConstInfo ind).name}\"
#check early
unsafe def run : IO Nat := do
  enableInitializersExecution
  let env ← importModules #[{ module := `SmokeExt }] {} (leakEnv := true) (loadExts := true)
  return env.header.moduleNames.size - env.header.moduleNames.size
#eval run
def late : Nat → Nat | 0 => early 1 | n+1 => late n + 1
theorem late_eq (n : Nat) : late n = n + 1 := by
  induction n with
  | zero => simp [late, early_eq]
  | succ n ih => simp [late, ih]
#check early.eq_2
#check late.eq_2
";

/// What the editor says of [`IMPORTS_BETWEEN`] in `dir`, with the modules in `out` on its search path: the messages; what's
/// asked before the import's command and after it; the same after an edit of the first proof, and of the first function.
/// `prints`: it imports [`EXT_PRINTS`]. (The edit of the first function is left out then: the header is parsed again there, in
/// an empty environment that has a state of every extension, and stock Lean's server never answers again either.)
fn imports_between(
    bin: &Path,
    dir: &Path,
    out: &Path,
    timeout: Duration,
    prints: bool,
) -> Result<(), String> {
    let (file, log) = (dir.join("Between.lean"), dir.join("between.log"));
    let mut text = IMPORTS_BETWEEN.to_string();
    if prints {
        text = text.replace("`SmokeExt", "`SmokePrints");
    }
    std::fs::write(&file, &text).map_err(|e| e.to_string())?;
    let env = [("LEAN_PATH".to_string(), out.to_string_lossy().into_owned())];
    let mut lsp = Lsp::start(bin, &[], dir, &env, Some(&log))?;
    let start = json!({"processId": null, "rootUri": null, "capabilities": {}});
    let id = lsp.request("initialize", start)?;
    answer(&mut lsp, id, "", Instant::now() + timeout, &mut Vec::new())?;
    lsp.notify("initialized", json!({}))?;
    let uri = format!("file://{}", file.display());
    let open = json!({"uri": uri, "languageId": "lean4", "version": 1, "text": text});
    lsp.notify("textDocument/didOpen", json!({"textDocument": open}))?;
    let mut diags = Vec::new();
    let edits = [
        ("", ""),
        ("  | zero => simp [early]", "  | zero => rfl"),
        ("early n + 1\n", "early n + (0 + 1)\n"),
    ];
    let mut session = Value::Null;
    for (version, (from, to)) in (1..).zip(edits).take(if prints { 2 } else { 3 }) {
        if version > 1 {
            text = text.replacen(from, to, 1);
            let changed = json!({"uri": uri, "version": version});
            let all = json!({"textDocument": changed, "contentChanges": [{"text": text}]});
            lsp.notify("textDocument/didChange", all)?;
        }
        let said = wait_version(&mut lsp, &uri, version, timeout, &mut diags)?;
        let one = if version > 2 { "(0 + 1)" } else { "1" };
        // (the import that's asked for again has its state already)
        let printed = if prints && version == 1 {
            "a state is made\n"
        } else {
            ""
        };
        // (a command's messages, each on a line of its own)
        let message = |line: &str| {
            let at = text.lines().position(|l| l == line).unwrap_or_default();
            let here = |d: &&Value| d["range"]["start"]["line"] == at;
            let said = said.as_array().into_iter().flatten().filter(here);
            let said: Vec<&str> = said.filter_map(|d| d["message"].as_str()).collect();
            said.join("|").replace("\n|", "\n")
        };
        let expected = [
            ("#check early", "early : Nat → Nat".to_string()),
            ("#eval run", format!("{printed}0")),
            (
                "#check early.eq_2",
                format!("early.eq_2 (n : Nat) : early n.succ = early n + {one}"),
            ),
            (
                "#check late.eq_2",
                "late.eq_2 (n : Nat) : late n.succ = late n + 1".to_string(),
            ),
        ];
        for (line, expected) in &expected {
            if message(line) != *expected {
                return Err(format!("version {version}, `{line}`: {said}"));
            }
        }
        if severities(&said).0 > 0 {
            return Err(format!("version {version}: {said}"));
        }
        if session.is_null() {
            let id = lsp.request("$/lean/rpc/connect", json!({"uri": uri}))?;
            let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
            session = v["result"]["sessionId"].clone();
        }
        // in the command before the import's, then in one after it
        for line in ["#check early", "#check late.eq_2"] {
            let at = text.lines().position(|l| l == line).unwrap_or_default();
            let here =
                json!({"textDocument": {"uri": uri}, "position": {"line": at, "character": 2}});
            let mut call = here.clone();
            call["sessionId"] = session.clone();
            let got = rpc(&mut lsp, &call, "ask", here)?;
            let equations = format!("early 0 = 0, ∀ (n : Nat), early n.succ = early n + {one}");
            if got != format!("#[{equations}] early.induct") {
                return Err(format!("version {version}, asked at `{line}`: {got}"));
            }
        }
        // the goal in the first proof
        let line = text
            .lines()
            .position(|l| l.contains("| succ n ih => simp [early"))
            .unwrap_or_default();
        let at = json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": 17}});
        let id = lsp.request("$/lean/plainGoal", at)?;
        let v = answer(&mut lsp, id, &uri, Instant::now() + timeout, &mut diags)?;
        let goal = v["result"]["goals"][0].as_str().unwrap_or_default();
        if !goal.ends_with("ih : early n = n\n⊢ early (n + 1) = n + 1") {
            return Err(format!("version {version}, the goal: {v}"));
        }
    }
    lsp.shutdown(timeout)?;
    let said = std::fs::read_to_string(&log).unwrap_or_default();
    match said.contains("PANIC") {
        true => Err(format!("the server said: {said}")),
        false => Ok(()),
    }
}

/// spec 011 FR30: two modules that register a persistent extension of one name, with entries and states of their own,
/// and one importer of each, which gives it entries: its name and text.
const ONE_NAME: [(&str, &str); 4] = [
    (
        "SmokeOneA",
        "import Lean
open Lean Elab Command
initialize smokeOneA : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension {
    name := `smokeShared
    addEntryFn := fun s n => n :: s
    addImportedFn := fun ess => ess.toList.flatMap (·.toList)
  }
elab \"#keepA \" n:ident : command => modifyEnv (smokeOneA.addEntry · n.getId)
elab \"#seenA\" : command => do logInfo m!\"{smokeOneA.getState (← getEnv)}\"
",
    ),
    (
        "SmokeOneB",
        "import Lean
open Lean Elab Command
initialize smokeOneB : SimplePersistentEnvExtension Name (Nat × Name) ←
  registerSimplePersistentEnvExtension {
    name := `smokeShared
    addEntryFn := fun (k, _) n => (k + 1, n)
    addImportedFn := fun ess => (ess.foldl (· + ·.size) 0, `imported)
  }
elab \"#keepB \" n:ident : command => modifyEnv (smokeOneB.addEntry · n.getId)
elab \"#seenB\" : command => do logInfo m!\"{smokeOneB.getState (← getEnv)}\"
",
    ),
    ("SmokeKeepA", "import SmokeOneA\n#keepA a1\n#keepA a2\n"),
    ("SmokeKeepB", "import SmokeOneB\n#keepB b1\n"),
];

/// spec 011 FR30: a program importing the two importers of [`ONE_NAME`] by turns and together, in one process.
const ONE_NAME_MAIN: &str = "import Lean.Elab.Frontend
open Lean Elab
unsafe def says (modules : List Name) (commands : String) : IO Unit := do
  enableInitializersExecution
  try
    let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true) (leakEnv := true)
    let (_, msgs) ← Lean.Elab.process commands env {}
    IO.println s!\"{modules}: {← msgs.toList.mapM (·.data.toString)}\"
  catch e => IO.println s!\"{modules}: {e}\"
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  let a := says [`SmokeKeepA] \"#seenA #keepA c #seenA\"
  let b := says [`SmokeKeepB] \"#seenB #keepB c #seenB\"
  a; b; a
  says [`SmokeKeepA, `SmokeKeepB] \"#seenA #seenB\"
  b
";

/// What each import of [`ONE_NAME_MAIN`] says in a process of its own, stock Lean's too: an extension has its own
/// module's entries, whatever another import registered under its name, and the two names meet in the one import that
/// has both modules.
const ONE_NAME_SAID: &str = "[SmokeKeepA]: [[a1, a2], [c, a1, a2]]
[SmokeKeepB]: [(1, imported), (2, c)]
[SmokeKeepA]: [[a1, a2], [c, a1, a2]]
[SmokeKeepA, SmokeKeepB]: invalid environment extension, 'smokeShared' has already been used
[SmokeKeepB]: [(1, imported), (2, c)]
";

/// spec 011 FR32: a module whose initializers register an equation getter for `Nat.pred`, an
/// attribute and a simp set (process-wide registries).
const EQNS_MODULE: &str = "import Lean.Meta.Eqns
import Lean.Meta.Tactic.Simp.Attr
open Lean Meta
initialize registerGetEqnsFn fun declName => do
  if declName == ``Nat.pred then return some #[``Nat.le_refl] else return none
initialize registerBuiltinAttribute { name := `smoke_attr, descr := \"smoke\", add := fun _ _ _ => pure () }
initialize smokeSimpExt : SimpExtension ← registerSimpAttr `smoke_simp \"a smoke simp set\"
";

/// spec 011 FR32: a program importing [`EQNS_MODULE`]'s module, then another closure, in one
/// process: each environment's equations of `Nat.pred`, whether it has the attribute and the simp set,
/// what the module registered only seen by its importers.
const EQNS_MAIN: &str = "import Lean.Meta.Eqns
import Lean.Meta.Tactic.Simp.SimpTheorems
open Lean Meta
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  let eqns (env : Environment) : IO String := do
    let (r, _, _) ← (getEqnsFor? ``Nat.pred).toIO {fileName := \"\", fileMap := default} {env}
    return toString (r.getD #[])
  let simpSet (env : Environment) : IO Bool := do
    let (r, _) ← (getSimpExtension? `smoke_simp).toIO {fileName := \"\", fileMap := default} {env}
    return r.isSome
  enableInitializersExecution
  let a ← importModules #[{module := `SmokeEqns}] {} (loadExts := true) (leakEnv := true)
  enableInitializersExecution
  let b ← importModules #[{module := `Lean.Meta.Eqns}] {} (loadExts := true) (leakEnv := true)
  IO.println s!\"{← eqns a}|{← eqns b}|{isAttribute a `smoke_attr}|{isAttribute b `smoke_attr}|{← simpSet a}|{← simpSet b}\"
";

/// spec 011 FR32: a module whose initializer registers an option (a process-wide registry).
const OPTION_MODULE: &str = "import Lean.Data.Options
register_option smoke.opt : Bool := { defValue := false, descr := \"a smoke option\" }
";

/// spec 011 FR32: a program importing [`OPTION_MODULE`]'s module, then another closure, in one
/// process: `set_option` of the module's option, known only to its importers.
const OPTION_MAIN: &str = "import Lean.Elab.Frontend
open Lean Elab
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  let known (env : Environment) : IO Bool := do
    let (_, msgs) ← Lean.Elab.process \"set_option smoke.opt true in #check 1\" env {}
    return !msgs.hasErrors
  enableInitializersExecution
  let a ← importModules #[{module := `SmokeOpt}, {module := `Lean.Elab.Frontend}] {} (loadExts := true) (leakEnv := true)
  enableInitializersExecution
  let b ← importModules #[{module := `Lean.Elab.Frontend}] {} (loadExts := true) (leakEnv := true)
  IO.println s!\"{← known a} {← known b}\"
";

/// spec 011 FR32: a module whose initializer registers a deriving handler for `Repr` (a
/// process-wide registry), which reports that it ran and lets the builtin handler derive.
const DERIVING_MODULE: &str = "import Lean.Elab.Deriving.Basic
open Lean Elab Command
initialize registerDerivingHandler ``Repr fun _ => do
  logInfo \"smoke handler\"
  return false
";

/// spec 011 FR32: a program importing [`DERIVING_MODULE`]'s module, then another closure, in one
/// process: `deriving instance Repr` runs the module's handler only in its importer.
const DERIVING_MAIN: &str = "import Lean.Elab.Frontend
open Lean Elab
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  let ran (env : Environment) : IO Bool := do
    let (_, msgs) ← Lean.Elab.process \"structure S where x : Nat\\nderiving instance Repr for S\" env {}
    let texts ← msgs.toList.mapM (·.data.toString)
    return texts.any fun t => (t.splitOn \"smoke handler\").length > 1
  enableInitializersExecution
  let a ← importModules #[{module := `SmokeDeriving}, {module := `Lean.Elab.Frontend}] {} (loadExts := true) (leakEnv := true)
  enableInitializersExecution
  let b ← importModules #[{module := `Lean.Elab.Frontend}] {} (loadExts := true) (leakEnv := true)
  IO.println s!\"{← ran a} {← ran b}\"
";

/// spec 011 FR32: a module whose initializer registers a persistent extension that exports one
/// entry from every module (its own name), so that a module's data lists it ([`ORDER_MAIN`]).
const ORDER_A_MODULE: &str = "import Lean.Environment
open Lean
initialize orderA : PersistentEnvExtension Name Name Unit ←
  registerPersistentEnvExtension {
    mkInitial := pure ()
    addImportedFn := fun _ => pure ()
    addEntryFn := fun s _ => s
    exportEntriesFn := fun _ => #[`orderA]
  }
";

/// spec 011 FR32: [`ORDER_A_MODULE`]'s twin.
const ORDER_B_MODULE: &str = "import Lean.Environment
open Lean
initialize orderB : PersistentEnvExtension Name Name Unit ←
  registerPersistentEnvExtension {
    mkInitial := pure ()
    addImportedFn := fun _ => pure ()
    addEntryFn := fun s _ => s
    exportEntriesFn := fun _ => #[`orderB]
  }
";

/// spec 011 FR32: an import of `SmokeOrderB` registers `orderB`; then an import of `SmokeOrderA`
/// and `SmokeOrderB` registers `orderA`, after it. That import's module data lists the two
/// extensions' entries as a fresh process importing its modules registers them: `orderA` first
/// (a `lake build` worker that compiled such a first module wrote the next module's `.olean` with
/// its entries in the worker's registration order, spec 031 FR66).
const ORDER_MAIN: &str = "import Lean.Environment
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\") [args.getD 1 \"\"]
  enableInitializersExecution
  let _ ← importModules #[{module := `SmokeOrderB}] {} (loadExts := true) (leakEnv := true)
  enableInitializersExecution
  let env ← importModules #[{module := `SmokeOrderA}, {module := `SmokeOrderB}] {} (loadExts := true) (leakEnv := true)
  let data ← mkModuleData env
  IO.println s!\"{data.entries.filterMap fun (n, _) => if n == `orderA || n == `orderB then some n else none}\"
";
/// A module whose `initialize` makes an `IO.Ref` (what an initializer writes reaches no import that lacks its module,
/// spec 011 FR32).
const REF_BASE: &str = "initialize ref : IO.Ref (Array Nat) ← IO.mkRef #[]\n";

/// A module whose `initialize` pushes to [`REF_BASE`]'s reference.
const REF_DECL: &str = "import RefBase\n\ninitialize ref.modify (·.push 1)\n";

/// A file importing [`REF_DECL`].
const REF_M: &str = "import RefDecl\n\n#eval (1 : Nat)\n";

/// A file importing only [`REF_BASE`]: an error when the reference holds what [`REF_DECL`] pushed.
const REF_USE: &str = "import RefBase\n\n#eval show IO Unit from do\n  let xs ← ref.get\n  unless xs.isEmpty do throw <| IO.userError s!\"leaked: {xs}\"\n";

/// A module with an extension whose entries are arrays of bytes (spec 031 FR90).
const BYTES_MODULE: &str = "import Lean.EnvExtension
open Lean
initialize bytesExt : SimplePersistentEnvExtension ByteArray (Array ByteArray) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
  }
";

/// A file that adds an array marked by `markLinear` to [`BYTES_MODULE`]'s extension.
const BYTES_MARKED: &str = "import SmokeBytes
import Lean.Elab.Command
open Lean Elab Command
run_cmd modifyEnv (bytesExt.addEntry · (ByteArray.mk (Array.replicate 4000000 7)).markLinear)
run_cmd logInfo m!\"{(bytesExt.getState (← getEnv)).map (·.size)}\"
";

/// A module whose `initialize` registers a simp set (`register_simp_attr`), for a REPL session's
/// scope (spec 011 FR32).
const SIMP_ATTR_MODULE: &str = "import Lean\n\nregister_simp_attr smoke_simp\n";

/// A REPL session importing [`SIMP_ATTR_MODULE`], then a header without it asking for its simp set.
const SIMP_ATTR_SESSION: &str = "{\"cmd\": \"import SmokeSimpAttr\"}\n\n{\"cmd\": \"import Lean\\n#eval show Lean.MetaM Bool from do return (← Lean.Meta.getSimpExtension? `smoke_simp).isSome\"}\n\n";

/// A REPL session of one command, the file `code`.
fn repl_command(code: &str) -> String {
    format!("{}\n\n", serde_json::json!({ "cmd": code }))
}

/// Stops the shared REPL servers started under `dir` (`slean repl --serve`, one per header), found
/// by their command lines in /proc.
fn stop_repl_servers(dir: &Path) {
    let needle = dir.join("repl-server.sock").to_string_lossy().into_owned();
    let Ok(procs) = std::fs::read_dir("/proc") else {
        return;
    };
    for p in procs.flatten() {
        let Ok(pid) = p.file_name().to_string_lossy().parse::<i32>() else {
            continue;
        };
        let cmdline = std::fs::read(p.path().join("cmdline")).unwrap_or_default();
        let cmdline = String::from_utf8_lossy(&cmdline);
        if cmdline.contains("--serve") && cmdline.contains(&needle) {
            let _ = Command::new("kill").arg(pid.to_string()).status();
        }
    }
}

/// spec 011 FR32: a program importing `Init.Prelude` twice through `importModules` (persistent,
/// `leakEnv`): the second import is the process's kept environment (its constant map the same
/// object), with the same modules. So is a second import of a module that registers an extension; after that one
/// `Init.Prelude` is imported anew, and kept again.
const KEPT_MAIN: &str = "import Lean.Attributes
open Lean
/-- Whether one import has made both: an import makes a table of its own. -/
unsafe def one (a b : Environment) : Bool :=
  ptrAddrUnsafe (attributeExtension.getState a) == ptrAddrUnsafe (attributeExtension.getState b)
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\")
  let imported (m : Name) := do
    enableInitializersExecution
    importModules #[{module := m}] {} (loadExts := true) (leakEnv := true)
  let a ← imported `Init.Prelude
  let b ← imported `Init.Prelude
  let c ← imported `SmokeExt
  let d ← imported `SmokeExt
  let e ← imported `Init.Prelude
  let f ← imported `Init.Prelude
  IO.println s!\"{a.header.moduleNames.size == b.header.moduleNames.size} {ptrAddrUnsafe a.constants.map₁ == ptrAddrUnsafe b.constants.map₁}\"
  IO.println s!\"{one a b} {one c d} {one b e} {one e f}\"
";

/// An import of [`EXTENDED_IMPORT`]'s first modules, which a REPL session extends.
const BASE_IMPORT: &str = "import Lean.Elab.Command
";

/// An import of [`BASE_IMPORT`]'s modules first, then 43 more, and what its environment holds: its
/// modules, constant maps (a fold's order included), instances, simp lemmas and module indices,
/// then a theorem proved by `simp` and its axioms.
const EXTENDED_IMPORT: &str = "import Lean.Elab.Command
import Lean.Elab.Tactic.Simp
open Lean Meta in
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!\"modules {env.header.moduleNames.size} map1 {env.constants.map₁.size} map2 {env.constants.foldStage2 (fun n _ _ => n + 1) 0} c2m {env.const2ModIdx.size}\"
  IO.println s!\"first {env.header.moduleNames.toList.take 3} last {env.header.moduleNames.toList.reverse.take 2}\"
  IO.println s!\"instances {(Meta.instanceExtension.getState env).instanceNames.toList.length} simp {(← getSimpTheorems).lemmaNames.fold (fun n _ => n + 1) 0} sum {env.constants.fold (fun (h : UInt64) n _ => h + hash n) 0} order {env.constants.map₁.fold (fun (h : UInt64) n _ => mixHash h (hash n)) 7}\"
  IO.println s!\"idx {env.getModuleIdxFor? `Lean.Elab.Command.elabCommand} {env.getModuleIdxFor? `Nat.add_comm}\"
theorem t (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]
#print axioms t
";

/// The diagnostics of the last of `files` (names and texts), opened one after the other in one
/// language server in `dir`, with the modules in `out` on its search path.
fn last_opened(
    bin: &Path,
    dir: &Path,
    out: &Path,
    log: &str,
    files: &[(&str, &str)],
    timeout: Duration,
) -> Result<Value, String> {
    let env = [("LEAN_PATH".to_string(), out.to_string_lossy().into_owned())];
    let mut lsp = Lsp::start(bin, &[], dir, &env, Some(&dir.join(log)))?;
    let mut diags: Vec<(Option<u64>, Value)> = Vec::new();
    let r = (|| -> Result<Value, String> {
        let root = format!("file://{}", dir.display());
        let id = lsp.request(
            "initialize",
            json!({"processId": null, "rootUri": root, "capabilities": {}}),
        )?;
        answer(&mut lsp, id, "", Instant::now() + timeout, &mut diags)?;
        lsp.notify("initialized", json!({}))?;
        let mut last = json!([]);
        for (name, text) in files {
            let uri = format!("file://{}", dir.join(name).display());
            lsp.notify(
                "textDocument/didOpen",
                json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
            )?;
            last = wait_version(&mut lsp, &uri, 1, timeout, &mut diags)?;
        }
        Ok(last)
    })();
    let _ = lsp.shutdown(Duration::from_secs(5));
    r
}

/// spec 011 FR30: several import closures in one process. A module whose initializer registers
/// an extension, compiled, then a program importing `Init.Prelude`, that module and
/// `Init.Prelude` again, which writes the first environment's module data: one made before an
/// extension was registered has nothing of it (stock Lean: `invalid environment extension has
/// been accessed`, then a crash).
fn env_session(bin: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    let out = dir.join("out");
    let sysroot = bin
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_default();
    // `lean ARGS` in `dir`, the scratch modules on the search path: its output
    let lean = |args: &[&str]| -> Result<String, String> {
        let mut cmd = users_command(bin);
        cmd.args(args).current_dir(dir).env("LEAN_PATH", &out);
        let o = output_within(cmd, timeout).map_err(|e| format!("lean {}: {e}", args.join(" ")))?;
        let text = String::from_utf8_lossy(&o.stdout).into_owned();
        let err = String::from_utf8_lossy(&o.stderr);
        if o.status.success() && !err.contains("PANIC") {
            Ok(text)
        } else {
            Err(format!(
                "lean {}: {}\n{text}{err}",
                args.join(" "),
                o.status
            ))
        }
    };
    let ok = step(&mut steps, "env: an extension's module", || {
        std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("SmokeExt.lean"), EXT_MODULE).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Main.lean"), EXT_MAIN).map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokeExt.olean", "SmokeExt.lean"])?;
        std::fs::write(dir.join("SmokePrints.lean"), EXT_PRINTS).map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokePrints.olean", "SmokePrints.lean"])?;
        Ok("compiled".into())
    });
    if !ok {
        return steps;
    }
    step(&mut steps, "env: three closures, one process", || {
        let text = lean(&[
            "--run",
            "Main.lean",
            &sysroot.to_string_lossy(),
            &out.to_string_lossy(),
        ])?;
        if text.trim() != "1 0 1 true" {
            return Err(format!("expected `1 0 1 true`, got:\n{text}"));
        }
        Ok("the module data of an environment made before an extension was registered has nothing of it".into())
    });
    // spec 011 FR30: an editor's file goes on where one of its commands had an extension registered, below that command and
    // where an earlier one is asked about or edited. (Stock Lean's server answers the same, with a hundred panics.)
    step(
        &mut steps,
        "env: a file's program imports, in the editor",
        || {
            imports_between(bin, dir, &out, timeout, false)?;
            imports_between(bin, dir, &out, timeout, true)?;
            Ok("messages, goals and a request before and after the import, three versions; two where it prints".into())
        },
    );
    // spec 011 FR30: one name, two extensions, in imports of one process. Red before: the second import read the first
    // one's state as its own, and the process broke.
    step(
        &mut steps,
        "env: a name another closure's extension has",
        || {
            for (module, text) in ONE_NAME {
                let source = format!("{module}.lean");
                std::fs::write(dir.join(&source), text).map_err(|e| e.to_string())?;
                lean(&["-o", &format!("out/{module}.olean"), &source])?;
            }
            std::fs::write(dir.join("OneName.lean"), ONE_NAME_MAIN).map_err(|e| e.to_string())?;
            let text = lean(&[
                "--run",
                "OneName.lean",
                &sysroot.to_string_lossy(),
                &out.to_string_lossy(),
            ])?;
            if text != ONE_NAME_SAID {
                return Err(format!("expected:\n{ONE_NAME_SAID}got:\n{text}"));
            }
            Ok(
                "each import's extension has its own entries, and both in one import are refused"
                    .into(),
            )
        },
    );
    // spec 011 FR32: a registry an initializer fills (the equation getters) as each environment's
    // imports registered it
    step(&mut steps, "env: a registry of another closure", || {
        std::fs::write(dir.join("SmokeEqns.lean"), EQNS_MODULE).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Eqns.lean"), EQNS_MAIN).map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokeEqns.olean", "SmokeEqns.lean"])?;
        let text = lean(&[
            "--run",
            "Eqns.lean",
            &sysroot.to_string_lossy(),
            &out.to_string_lossy(),
        ])?;
        // the two arrays of equations, then whether each sees the attribute
        let parts: Vec<&str> = text.trim().split('|').collect();
        let ok = parts.len() == 6
            && parts[0] == "#[Nat.le_refl]"
            && !parts[1].contains("Nat.le_refl")
            && parts[2..] == ["true", "false", "true", "false"];
        if !ok {
            return Err(format!(
                "expected the getter's `#[Nat.le_refl]`, another closure's equations, then `true` and `false` for the attribute and for the simp set, got:\n{text}"
            ));
        }
        Ok(
            "the module's equation getter, attribute and simp set, seen by its importer only"
                .into(),
        )
    });
    // spec 011 FR32: a keyed registry an initializer fills (the options) as each environment's
    // imports registered it
    step(&mut steps, "env: an option of another closure", || {
        std::fs::write(dir.join("SmokeOpt.lean"), OPTION_MODULE).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Opt.lean"), OPTION_MAIN).map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokeOpt.olean", "SmokeOpt.lean"])?;
        let text = lean(&[
            "--run",
            "Opt.lean",
            &sysroot.to_string_lossy(),
            &out.to_string_lossy(),
        ])?;
        if text.trim() != "true false" {
            return Err(format!(
                "expected `true false` (the option known to its importer only), got:\n{text}"
            ));
        }
        Ok("the module's option, known to its importer only".into())
    });
    // spec 011 FR32: a registry of lists an initializer fills (a class's deriving handlers) as
    // each environment's imports registered them
    step(
        &mut steps,
        "env: a deriving handler of another closure",
        || {
            std::fs::write(dir.join("SmokeDeriving.lean"), DERIVING_MODULE)
                .map_err(|e| e.to_string())?;
            std::fs::write(dir.join("Deriving.lean"), DERIVING_MAIN).map_err(|e| e.to_string())?;
            lean(&["-o", "out/SmokeDeriving.olean", "SmokeDeriving.lean"])?;
            let text = lean(&[
                "--run",
                "Deriving.lean",
                &sysroot.to_string_lossy(),
                &out.to_string_lossy(),
            ])?;
            if text.trim() != "true false" {
                return Err(format!(
                    "expected `true false` (the handler run for its importer only), got:\n{text}"
                ));
            }
            Ok("the module's deriving handler, run for its importer only".into())
        },
    );
    // spec 011 FR32: a module's data lists the persistent extensions' entries as a fresh process
    // importing its modules registers the extensions, whatever another closure registered first
    step(
        &mut steps,
        "env: a later closure's extensions' order",
        || {
            std::fs::write(dir.join("SmokeOrderA.lean"), ORDER_A_MODULE)
                .map_err(|e| e.to_string())?;
            std::fs::write(dir.join("SmokeOrderB.lean"), ORDER_B_MODULE)
                .map_err(|e| e.to_string())?;
            std::fs::write(dir.join("Order.lean"), ORDER_MAIN).map_err(|e| e.to_string())?;
            lean(&["-o", "out/SmokeOrderA.olean", "SmokeOrderA.lean"])?;
            lean(&["-o", "out/SmokeOrderB.olean", "SmokeOrderB.lean"])?;
            let text = lean(&[
                "--run",
                "Order.lean",
                &sysroot.to_string_lossy(),
                &out.to_string_lossy(),
            ])?;
            if text.trim() != "#[orderA, orderB]" {
                return Err(format!(
                    "expected `#[orderA, orderB]` (the import's own order), got:\n{text}"
                ));
            }
            Ok("the import's module data lists its extensions in its own modules' order".into())
        },
    );
    // spec 044 FR23: each file has a worker process of its own: a file whose imports lack a module
    // whose initializers ran in another worker sees none of what they did. `UseRef` imports only `RefBase`, whose
    // `initialize` makes an `IO.Ref`; after `MRef` (importing `RefDecl`, whose `initialize` pushes to
    // it) was checked, it still finds it empty, as alone. Red first: "leaked: #[1]".
    step(
        &mut steps,
        "env: a smaller closure in the language server",
        || {
            std::fs::write(dir.join("RefBase.lean"), REF_BASE).map_err(|e| e.to_string())?;
            std::fs::write(dir.join("RefDecl.lean"), REF_DECL).map_err(|e| e.to_string())?;
            lean(&["-o", "out/RefBase.olean", "RefBase.lean"])?;
            lean(&["-o", "out/RefDecl.olean", "RefDecl.lean"])?;
            let files = [("MRef.lean", REF_M), ("UseRef.lean", REF_USE)];
            let d = last_opened(bin, dir, &out, "server-closures.log", &files, timeout)?;
            let (errors, _, _, _) = severities(&d);
            if errors != 0 {
                return Err(format!("UseRef.lean after MRef.lean: {d}"));
            }
            Ok("a file importing fewer modules than another worker's saw none of their initializers".into())
        },
    );
    // spec 031 FR90: what a command adds to an extension is told by its content, and an array's is
    // its elements: the mark `ByteArray.markLinear` sets in its header is none of them. Red first: the
    // worker read 129 bytes for each of them, and crashed.
    step(
        &mut steps,
        "env: a marked array in an extension, in the language server",
        || {
            std::fs::write(dir.join("SmokeBytes.lean"), BYTES_MODULE).map_err(|e| e.to_string())?;
            lean(&["-o", "out/SmokeBytes.olean", "SmokeBytes.lean"])?;
            let files = [("Marked.lean", BYTES_MARKED)];
            let d = last_opened(bin, dir, &out, "server-marked.log", &files, timeout)?;
            let said = d.as_array().into_iter().flatten();
            let said: Vec<&str> = said.filter_map(|x| x["message"].as_str()).collect();
            if said != ["[4000000]"] {
                return Err(format!("Marked.lean: expected `[4000000]`, got: {d}"));
            }
            Ok("the array is there, whole".into())
        },
    );
    // spec 011 FR32: a REPL session's scope is the session, as in the reference REPL's one process:
    // a later command's environment (importing `Lean` only) sees the simp set an earlier command's
    // import registered (`register_simp_attr smoke_simp` in `SmokeSimpAttr`). Red first: `false`.
    step(&mut steps, "env: a REPL session's earlier imports", || {
        std::fs::write(dir.join("SmokeSimpAttr.lean"), SIMP_ATTR_MODULE)
            .map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokeSimpAttr.olean", "SmokeSimpAttr.lean"])?;
        let env = [("LEAN_PATH".to_string(), out.to_string_lossy().into_owned())];
        let text = repl_session(bin, dir, &env, SIMP_ATTR_SESSION)?;
        if !text.contains("\"data\": \"true\"") {
            return Err(format!("expected the simp set seen (`true`), got:\n{text}"));
        }
        Ok(
            "a later header's environment sees what the session's earlier imports registered"
                .into(),
        )
    });
    // spec 011 FR32, spec 034 FR6: the sessions of a shared server (`SLEAN_REPL_SERVER`) see nothing
    // of another header's session: after a session importing `RefDecl` (whose `initialize` pushes to
    // `RefBase`'s `IO.Ref`), a session importing only `RefBase` finds it empty, as its own process
    // does (one server per header). Red first: "leaked: #[1]".
    step(
        &mut steps,
        "env: REPL server sessions of other headers",
        || {
            if !out.join("RefDecl.olean").exists() && !out.join("RefDecl.slean").exists() {
                std::fs::write(dir.join("RefBase.lean"), REF_BASE).map_err(|e| e.to_string())?;
                std::fs::write(dir.join("RefDecl.lean"), REF_DECL).map_err(|e| e.to_string())?;
                lean(&["-o", "out/RefBase.olean", "RefBase.lean"])?;
                lean(&["-o", "out/RefDecl.olean", "RefDecl.lean"])?;
            }
            let sock = dir.join("repl-server.sock");
            let env = [
                ("LEAN_PATH".to_string(), out.to_string_lossy().into_owned()),
                (
                    "SLEAN_REPL_SERVER".to_string(),
                    sock.to_string_lossy().into_owned(),
                ),
            ];
            let first = repl_session(bin, dir, &env, &repl_command(REF_M))?;
            let second = repl_session(bin, dir, &env, &repl_command(REF_USE))?;
            // The servers this step started (one per header), by the pid files their sockets' locks
            // hold: stopped, as no later step talks to them.
            stop_repl_servers(dir);
            if second.contains("leaked") {
                return Err(format!(
                    "the second session saw the first's package state:\n{first}\n{second}"
                ));
            }
            Ok("a session of another header served by a server of its own".into())
        },
    );
    // spec 011 FR32: `importModules` goes through the environment loader: an import again is the
    // process's kept environment
    step(&mut steps, "env: importModules kept", || {
        std::fs::write(dir.join("Kept.lean"), KEPT_MAIN).map_err(|e| e.to_string())?;
        let text = lean(&["--run", "Kept.lean", &sysroot.to_string_lossy()])?;
        let kept = "true true\ntrue true false true";
        if text.trim() != kept {
            return Err(format!("expected `{kept}`, got:\n{text}"));
        }
        Ok(
            "the same import again is the kept environment, unless something was registered since"
                .into(),
        )
    });
    // spec 011 FR32 Tier 1: a REPL session's imports kept in its process: the same header again,
    // then one importing 43 more modules (an extension of the first in memory), answer as the
    // session importing only the last header does
    step(&mut steps, "env: imports kept in one process", || {
        let req = |text: &str| format!("{}\n\n", json!({ "cmd": text }).to_string());
        let base = format!("{BASE_IMPORT}#eval 1\n");
        let session = format!("{}{}{}", req(&base), req(&base), req(EXTENDED_IMPORT));
        let env = [(
            "XDG_CACHE_HOME".to_string(),
            dir.join("xdg-repl").display().to_string(),
        )];
        let kept = repl_session(bin, dir, &env, &session)?;
        let alone = repl_session(bin, dir, &env, &req(EXTENDED_IMPORT))?;
        // the last answer of the session (its environment's id aside) is the lone session's
        let last = |out: &str| -> Option<String> {
            let answer = out.trim().rsplit("\n\n").next()?.to_string();
            Some(
                answer
                    .lines()
                    .filter(|l| !l.trim_start().starts_with("\"env\""))
                    .collect::<Vec<_>>()
                    .join("\n"),
            )
        };
        if last(&kept).is_none()
            || last(&kept) != last(&alone)
            || !kept.contains("depends on axioms: [propext]")
        {
            return Err(format!("kept:\n{kept}\nalone:\n{alone}"));
        }
        Ok("a header again and one of 43 more modules, answered as a fresh import".into())
    });
    steps
}

fn with_test_driver(lakefile: &str, exe: &str) -> String {
    match lakefile.split_once('\n') {
        Some((first, rest)) => format!("{first}\ntestDriver = \"{exe}\"\n{rest}"),
        None => format!("{lakefile}\ntestDriver = \"{exe}\"\n"),
    }
}

/// Runs `cmd` with a time limit; `None` when it timed out (and was killed).
pub(crate) fn output_with_timeout(
    mut cmd: Command,
    timeout: Duration,
) -> Result<Option<std::process::Output>, String> {
    use std::process::Stdio;
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    // Read the pipes on threads so that a child filling them cannot block.
    let mut so = child.stdout.take().unwrap();
    let mut se = child.stderr.take().unwrap();
    let t_out = std::thread::spawn(move || {
        let mut v = Vec::new();
        let _ = std::io::Read::read_to_end(&mut so, &mut v);
        v
    });
    let t_err = std::thread::spawn(move || {
        let mut v = Vec::new();
        let _ = std::io::Read::read_to_end(&mut se, &mut v);
        v
    });
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let stdout = t_out.join().unwrap_or_default();
    let stderr = t_err.join().unwrap_or_default();
    Ok(status.map(|status| std::process::Output {
        status,
        stdout,
        stderr,
    }))
}

/// `cmd`'s output once it exits, with no input; an error past `timeout` (the process killed). What it
/// prints is read as it comes: past what a pipe holds it would wait for a reader and never exit.
pub(crate) fn output_within(
    mut cmd: Command,
    timeout: Duration,
) -> Result<std::process::Output, String> {
    let program = cmd.get_program().to_string_lossy().into_owned();
    cmd.stdin(std::process::Stdio::null());
    output_with_timeout(cmd, timeout)
        .map_err(|e| format!("{program}: {e}"))?
        .ok_or_else(|| format!("over {} s", timeout.as_secs()))
}

fn lake_workflow(lake: &Path, dir: &Path, timeout: Duration) -> Vec<Step> {
    let mut steps = Vec::new();
    if let Err(e) = std::fs::create_dir_all(dir) {
        step(&mut steps, "lake: scratch directory", || Err(e.to_string()));
        return steps;
    }
    let bin_dir = lake.parent().map(Path::to_path_buf).unwrap_or_default();
    let path = format!(
        "{}:{}",
        bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    // `lake ARGS` in `cwd`, with the toolchain's tools first on the path: its output.
    let run = |cwd: &Path, args: &[&str]| -> Result<String, String> {
        let mut cmd = users_command(lake);
        cmd.args(args).current_dir(cwd).env("PATH", &path);
        let out =
            output_within(cmd, timeout).map_err(|e| format!("lake {}: {e}", args.join(" ")))?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if out.status.success() {
            Ok(text)
        } else {
            Err(format!("lake {}: {}\n{text}", args.join(" "), out.status))
        }
    };
    let pkg = dir.join("smoke");
    let ok = step(&mut steps, "lake new smoke", || {
        run(dir, &["new", "smoke"])?;
        let lakefile = pkg.join("lakefile.toml");
        let text = std::fs::read_to_string(&lakefile)
            .map_err(|e| format!("{}: {e}", lakefile.display()))?;
        std::fs::write(&lakefile, with_test_driver(&text, "smoke")).map_err(|e| e.to_string())?;
        Ok("a package (its executable made its test driver)".into())
    });
    if !ok {
        return steps;
    }
    let ok = step(&mut steps, "lake build", || {
        let out = run(&pkg, &["build"])?;
        if !out.contains("Build completed successfully") {
            return Err(format!("no success line:\n{out}"));
        }
        Ok("built".into())
    });
    if !ok {
        return steps;
    }
    for (name, args) in [
        ("lake exe smoke", &["exe", "smoke"][..]),
        ("lake test", &["test"][..]),
    ] {
        step(&mut steps, name, || {
            let out = run(&pkg, args)?;
            if !out.contains("Hello, world!") {
                return Err(format!("no greeting:\n{out}"));
            }
            Ok("`Hello, world!`".into())
        });
    }
    step(&mut steps, "lake clean", || {
        run(&pkg, &["clean"])?;
        if pkg.join(".lake").join("build").exists() {
            return Err(".lake/build still exists".into());
        }
        Ok(".lake/build removed".into())
    });
    step(&mut steps, "lake env lean --version", || {
        let out = run(&pkg, &["env", "lean", "--version"])?;
        if !out.starts_with("Lean (version 4.") {
            return Err(format!("unexpected version: {out}"));
        }
        Ok(out.lines().next().unwrap_or("").to_string())
    });
    steps
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = ["slean", "timeout", "max-worker-rss-mib", "keep"];
    let args = Args::parse(args, &["slean", "timeout", "max-worker-rss-mib"])?;
    args.check(&known)?;
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean"));
    let bin = bin.canonicalize().unwrap_or(bin);
    let lake = bin.with_file_name("lake");
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let timeout = Duration::from_secs(num("timeout", 60)?);
    let max_rss = num("max-worker-rss-mib", 2048)?;
    let scratch = std::env::temp_dir().join(format!("slean-ide-smoke-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    let started = Instant::now();
    let (lsp_dir, lake_dir, cache_dir, gc_dir, env_dir) = (
        scratch.join("lsp"),
        scratch.join("lake"),
        scratch.join("cache"),
        scratch.join("gc"),
        scratch.join("env"),
    );
    let lsp_bin = bin.clone();
    let lsp = slean_base::thread::spawn(move || {
        // spec 031 FR124: the watchdog defers its frontend on Linux.
        let mut steps = if cfg!(target_os = "linux") {
            handshake_session(&lsp_bin, &lsp_dir.join("handshake"), timeout)
        } else {
            Vec::new()
        };
        steps.extend(lsp_session(&lsp_bin, &lsp_dir, timeout, max_rss));
        steps.extend(selection_session(
            &lsp_bin,
            &lsp_dir.join("selection"),
            timeout,
        ));
        steps.extend(axioms_session(&lsp_bin, &lsp_dir.join("axioms"), timeout));
        #[cfg(unix)]
        steps.extend(references_session(
            &lsp_bin,
            &lsp_dir.join("references"),
            timeout,
        ));
        steps
    });
    let (waiting_bin, waiting_dir) = (bin.clone(), scratch.join("waiting"));
    let waiting =
        slean_base::thread::spawn(move || waiting_session(&waiting_bin, &waiting_dir, timeout));
    let cache_bin = bin.clone();
    let cache = slean_base::thread::spawn(move || cache_session(&cache_bin, &cache_dir, timeout));
    let gc_bin = bin.clone();
    let gc = slean_base::thread::spawn(move || gc_session(&gc_bin, &gc_dir));
    let env_bin = bin.clone();
    let env = slean_base::thread::spawn(move || env_session(&env_bin, &env_dir, timeout));
    let lake_steps = lake_workflow(&lake, &lake_dir, timeout);
    let mut lsp_steps = lsp
        .join()
        .map_err(|_| "the language server part panicked")?;
    lsp_steps.extend(
        waiting
            .join()
            .map_err(|_| "the part of what waits panicked")?,
    );
    lsp_steps.extend(
        cache
            .join()
            .map_err(|_| "the proof-term cache part panicked")?,
    );
    lsp_steps.extend(gc.join().map_err(|_| "the cache budget part panicked")?);
    lsp_steps.extend(
        env.join()
            .map_err(|_| "the import closures part panicked")?,
    );
    let mut failed = 0;
    for s in lsp_steps.iter().chain(&lake_steps) {
        let (mark, what) = match &s.outcome {
            Ok(w) => ("ok  ", w.clone()),
            Err(e) => {
                failed += 1;
                ("FAIL", e.clone())
            }
        };
        println!(
            "{mark} {:<36} {:>7.2} s  {what}",
            s.name,
            s.took.as_secs_f64()
        );
    }
    println!(
        "ide-smoke: {} steps, {failed} failed, {:.1} s ({})",
        lsp_steps.len() + lake_steps.len(),
        started.elapsed().as_secs_f64(),
        bin.display()
    );
    // a failed run keeps what its steps left (their logs and caches), for the failure's cause
    if args.has("keep") || failed > 0 {
        println!("ide-smoke: kept {}", scratch.display());
    } else {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    if failed > 0 {
        return Err(format!("ide-smoke: {failed} steps failed"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR100: a program that prints more than a pipe holds is read to its end, and one that does
    /// not end is stopped.
    #[test]
    fn output_longer_than_a_pipe_holds_is_read() {
        let command = |program: &str, arg: &str| {
            let mut c = Command::new(program);
            c.arg(arg);
            c
        };
        let out =
            output_within(command("seq", "100000"), Duration::from_secs(60)).expect("it ends");
        assert!(out.status.success());
        assert_eq!(out.stdout.len(), 588_895);
        let e = output_within(command("sleep", "60"), Duration::from_secs(1)).unwrap_err();
        assert_eq!(e, "over 1 s");
    }

    /// spec 004 FR29: the checks read diagnostics, definitions and completions as the LSP shapes
    /// them, and the test driver lands among the lakefile's top-level keys.
    #[test]
    fn ide_smoke_reads_lsp_answers() {
        let d = json!([
            {"severity": 3, "message": "double (n : Nat) : Nat"},
            {"severity": 2, "message": "declaration uses `sorry`"},
            {"severity": 1, "message": "rfl failed"}
        ]);
        assert_eq!(severities(&d), (1, 1, 1, 1));
        let uri = "file:///x/Smoke.lean";
        let loc = json!({"uri": uri, "range": {"start": {"line": 0, "character": 4}}});
        assert_eq!(definition_line(&loc, uri), Some(0));
        assert_eq!(definition_line(&json!([loc]), uri), Some(0));
        let link = json!([{"targetUri": uri, "targetSelectionRange": {"start": {"line": 2}}}]);
        assert_eq!(definition_line(&link, uri), Some(2));
        assert_eq!(definition_line(&json!(null), uri), None);
        let list =
            json!({"isIncomplete": true, "items": [{"label": "double"}, {"label": "double_eq"}]});
        assert_eq!(completion_labels(&list), ["double", "double_eq"]);
        assert_eq!(completion_labels(&json!([{"label": "a"}])), ["a"]);
        assert_eq!(
            with_test_driver("name = \"smoke\"\nversion = \"0.1.0\"\n", "smoke"),
            "name = \"smoke\"\ntestDriver = \"smoke\"\nversion = \"0.1.0\"\n"
        );
    }
}

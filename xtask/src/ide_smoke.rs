//! `cargo xtask ide-smoke`: a new user's first hour with the toolchain, end to end, in seconds
//! (spec 004 FR29). Its parts run at once:
//! - an editor's session with the language server (`lean --server`): `initialize`, `didOpen`
//!   and its diagnostics, three proof edits (`didChange`) and theirs, `hover`, `definition`,
//!   `completion`, a cancelled request, `didClose`, `shutdown` and `exit`, every answer checked,
//!   and the file worker's peak resident memory bounded;
//! - the proof-term cache in the language server and the REPL (spec 017 FR48): a file whose proofs
//!   a batch build stored opens with them served from the cache, and its diagnostics, a goal and a
//!   hover inside those proofs are the uncached session's; the REPL serves the same theorems, and
//!   elaborates them for `allTactics` and `infotree`, its answers the uncached REPL's;
//! - Lake's day-1 commands in a new package: `lake new`, `lake build`, `lake exe`, `lake test`,
//!   `lake clean` and `lake env lean --version`;
//! - several import closures in one process (spec 011 FR30): a program importing `Init.Prelude`,
//!   then a module whose initializer registers an extension, then `Init.Prelude` again, which
//!   writes the first environment's module data; `importModules` again in one process getting
//!   the kept environment (spec 011 FR32); an import whose image is extended from the
//!   image of its first modules (spec 011 FR31), its environment the cold import's, and not from a
//!   base another import saved with other import flags; and a REPL
//!   session's imports kept in its process (spec 011 FR32), answered as fresh imports.
//!
//! None needs Mathlib or the network, so it runs in gates and CI.

use crate::lsp_replay::Lsp;
use crate::util::{Args, repo_root};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  ide-smoke [--slean BIN] [--timeout SECS] [--max-worker-rss-mib N] [--keep]
      spec 004 FR29: a new user's first hour, in seconds. An editor's session with `BIN
      --server` on a small file (initialize, didOpen, waitForDiagnostics, three proof edits,
      hover, definition, completion, a cancelled request, didClose, shutdown, exit: every answer
      checked, the file worker's peak RSS at most N MiB, default 2048), and, at the same time,
      Lake's day-1 commands in a new package with the toolchain's `lake` (new, build, exe, test,
      clean, env lean --version), and the proof-term cache: a file whose proofs a batch build
      stored, opened in the server and checked in the REPL with them served, every answer the
      uncached one (spec 017 FR48), a program importing three closures in one process, the
      first environment made before the second's extension was registered (spec 011 FR30), and
      an import extended from its base image, as a cold import makes it (spec 011 FR31).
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
        let (_, peak_kib) = lsp.worker_memory();
        let mib = peak_kib / 1024;
        if mib == 0 {
            return Err("no file worker found".into());
        }
        if mib > max_rss_mib {
            return Err(format!("peak RSS {mib} MiB over {max_rss_mib} MiB"));
        }
        Ok(format!("peak RSS {mib} MiB (at most {max_rss_mib})"))
    });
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
    let mut cmd = Command::new(bin);
    cmd.arg("repl")
        .current_dir(dir)
        .env_remove("LEAN_SYSROOT")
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

/// spec 007 FR9: `slean gc` (the toolchain's `lean gc`) on a cache root holding more than its
/// budget and entries no version reads: every cache under its budget, the dead entries gone, the
/// sizes printed. A cache root of its own (`XDG_CACHE_HOME`), with a total budget of 1 MiB.
fn gc_session(bin: &Path, dir: &Path) -> Vec<Step> {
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
        // the directories between the file and its cache's directory (a plugin shim's entry) were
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
    let ok = step(&mut steps, "gc: a cache root over its budget", || {
        for i in 0..4 {
            file(&format!("images/{i:032x}.img"), 1 << 20)?;
        }
        file("plugin-shims/a/libshim.so", 1 << 20)?;
        file("unpacked-db/a.db", 1 << 20)?;
        // module summaries: two libraries' logs (and a seal); `lean --version` answers
        file("module-summaries/0123456789abcdef.v4.log", 64 << 10)?;
        file("module-summaries/0123456789abcdef.v4.seal", 40)?;
        file("module-summaries/fedcba9876543210.v4.log", 64 << 10)?;
        for i in 0..3 {
            file(&format!("lean-version/lean-version-{i}-2-3-4.5-6.7"), 100)?;
        }
        // entries no version reads
        file("lean-version-1-2-3-4.5-6.7", 10)?;
        file("olean-validated-v1/x", 10)?;
        file("olean-validated-v1.idx", 10)?;
        Ok("4 images, a plugin shim and a database of 1 MiB, 2 module summary logs of 64 KiB, 3 `lean --version` answers, 3 dead entries".into())
    });
    if !ok {
        return steps;
    }
    step(&mut steps, "gc: every cache under its budget", || {
        let out = Command::new(bin)
            .arg("gc")
            .env("XDG_CACHE_HOME", dir)
            .env("SLEAN_TUNE", "cache-max-gb=0.001")
            .env_remove("SLEAN_INTERNAL_IMAGE_DIR")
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
        if !text.contains("before") || !text.contains("images") {
            return Err(format!("no size table:\n{text}"));
        }
        let size = |d: &str| -> u64 {
            std::fs::read_dir(root.join(d))
                .into_iter()
                .flatten()
                .flatten()
                .map(|e| {
                    let p = e.path();
                    if p.is_dir() {
                        std::fs::read_dir(&p)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .filter_map(|f| f.metadata().ok())
                            .map(|m| m.len())
                            .sum()
                    } else {
                        e.metadata().map_or(0, |m| m.len())
                    }
                })
                .sum()
        };
        // budgets of 1 MiB in total: 8/100 for images, 2/100 for plugin shims, 4/100 for
        // databases, 1/100 for module summaries and `lean --version` answers (a 256th of it)
        let hundredth = (1u64 << 20) / 100;
        for (d, budget) in [
            ("images", hundredth * 8),
            ("plugin-shims", hundredth * 2),
            ("unpacked-db", hundredth * 4),
            ("module-summaries", hundredth - hundredth / 256),
            ("lean-version", hundredth / 256),
        ] {
            if size(d) > budget {
                return Err(format!(
                    "{d}: {} bytes left, budget {budget}\n{text}",
                    size(d)
                ));
            }
        }
        for dead in [
            "lean-version-1-2-3-4.5-6.7",
            "olean-validated-v1",
            "olean-validated-v1.idx",
        ] {
            if root.join(dead).exists() {
                return Err(format!("{dead} left\n{text}"));
            }
        }
        Ok(format!(
            "images, plugin shims, databases, module summaries and `lean --version` answers under budget, 3 dead entries removed ({} lines)",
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
        let o = Command::new(bin)
            .arg(&file)
            .current_dir(dir)
            .env_remove("LEAN_SYSROOT")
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

/// spec 011 FR31: a module whose initializer registers a persistent extension (`EXT` is replaced
/// by its name).
const REG_MODULE: &str = "import Lean.Elab.Command
open Lean
initialize EXT : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension { addEntryFn := fun s n => s.insert n, addImportedFn := fun _ => {} }
";

/// spec 011 FR31: an import of [`REG_MODULE`]'s two modules in the other order than
/// [`REG_USER`]'s, whose image becomes a base [`REG_USER`]'s import declines.
const REG_BASE: &str = "import SmokeRegB
import SmokeRegA
";

/// spec 011 FR31: a module adding entries to both extensions: its `.olean` writes them in the
/// order its imports registered the extensions.
const REG_USER: &str = "import SmokeRegA
import SmokeRegB
open Lean
run_cmd Elab.Command.liftCoreM <| modifyEnv fun env => regA.addEntry env `a
run_cmd Elab.Command.liftCoreM <| modifyEnv fun env => regB.addEntry env `b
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
/// A module whose `initialize` makes an `IO.Ref` (the covering rule's steps, spec 011 FR32).
const REF_BASE: &str = "initialize ref : IO.Ref (Array Nat) ← IO.mkRef #[]\n";

/// A module whose `initialize` pushes to [`REF_BASE`]'s reference.
const REF_DECL: &str = "import RefBase\n\ninitialize ref.modify (·.push 1)\n";

/// A file importing [`REF_DECL`].
const REF_M: &str = "import RefDecl\n\n#eval (1 : Nat)\n";

/// A file importing only [`REF_BASE`]: an error when the reference holds what [`REF_DECL`] pushed.
const REF_USE: &str = "import RefBase\n\n#eval show IO Unit from do\n  let xs ← ref.get\n  unless xs.isEmpty do throw <| IO.userError s!\"leaked: {xs}\"\n";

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

/// spec 011 FR31: a `module` importing Lean privately, whose image becomes a base of
/// [`FLAGGED_IMPORT`]'s modules.
const PRIVATE_IMPORT: &str = "module

import Lean
";

/// spec 011 FR31: the same modules as [`PRIVATE_IMPORT`]'s first, one of them imported publicly:
/// its public declaration names a constant of that module, which only a public import makes
/// visible (an import extended from the private import's image reports it imported privately).
const FLAGGED_IMPORT: &str = "module

import Lean
public import Lean.Elab.Term.TermElabM

public abbrev Elab := Lean.Elab.Term.TermElab
";

/// spec 011 FR32: a program importing `Init.Prelude` twice through `importModules` (persistent,
/// `leakEnv`): the second import is the process's kept environment (its constant map the same
/// object), with the same modules.
const KEPT_MAIN: &str = "import Lean.Environment
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (args.headD \"\")
  enableInitializersExecution
  let a ← importModules #[{module := `Init.Prelude}] {} (loadExts := true) (leakEnv := true)
  enableInitializersExecution
  let b ← importModules #[{module := `Init.Prelude}] {} (loadExts := true) (leakEnv := true)
  IO.println s!\"{a.header.moduleNames.size == b.header.moduleNames.size} {ptrAddrUnsafe a.constants.map₁ == ptrAddrUnsafe b.constants.map₁}\"
";

/// An import whose image becomes the base of [`EXTENDED_IMPORT`]'s.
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

/// spec 011 FR30: several import closures in one process. A module whose initializer registers
/// an extension, compiled, then a program importing `Init.Prelude`, that module and
/// `Init.Prelude` again, which writes the first environment's module data: an environment made
/// before an extension was registered reads its initial state (stock Lean: `invalid environment
/// extension has been accessed`, then a crash).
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
        let mut cmd = Command::new(bin);
        cmd.args(args)
            .current_dir(dir)
            .env("LEAN_PATH", &out)
            .env_remove("LEAN_SYSROOT");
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
    // `lean FILE` in `dir` with the variables `env`: its output
    let lean_with = |file: &str, env: &[(&str, String)]| -> Result<String, String> {
        let mut cmd = Command::new(bin);
        cmd.arg(file).current_dir(dir).env_remove("LEAN_SYSROOT");
        for (k, v) in env {
            cmd.env(k, v);
        }
        let o = output_within(cmd, timeout).map_err(|e| format!("lean {file}: {e}"))?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        if o.status.success() {
            Ok(text)
        } else {
            Err(format!("lean {file}: {}\n{text}", o.status))
        }
    };
    let ok = step(&mut steps, "env: an extension's module", || {
        std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("SmokeExt.lean"), EXT_MODULE).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Main.lean"), EXT_MAIN).map_err(|e| e.to_string())?;
        lean(&["-o", "out/SmokeExt.olean", "SmokeExt.lean"])?;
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
        Ok("an environment made before an extension was registered reads its initial state".into())
    });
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
    // spec 011 FR32's covering rule, spec 042 FR2: the language server's worker for a file whose
    // imports lack a module whose initializers ran in the zygote (for an earlier file's import, which
    // the zygote made too) runs fresh. `UseRef` imports only `RefBase`, whose `initialize` makes an
    // `IO.Ref`; after `MRef` (importing `RefDecl`, whose `initialize` pushes to it) was checked, it
    // still finds it empty, as alone. Red first: "leaked: #[1]".
    step(
        &mut steps,
        "env: a smaller closure in the language server",
        || {
            std::fs::write(dir.join("RefBase.lean"), REF_BASE).map_err(|e| e.to_string())?;
            std::fs::write(dir.join("RefDecl.lean"), REF_DECL).map_err(|e| e.to_string())?;
            lean(&["-o", "out/RefBase.olean", "RefBase.lean"])?;
            lean(&["-o", "out/RefDecl.olean", "RefDecl.lean"])?;
            let env = [("LEAN_PATH".to_string(), out.to_string_lossy().into_owned())];
            let log = dir.join("server-closures.log");
            let mut lsp = Lsp::start(bin, &[], dir, &env, Some(&log))?;
            let mut diags: Vec<(Option<u64>, Value)> = Vec::new();
            let r = (|| -> Result<Value, String> {
                let root = format!("file://{}", dir.display());
                let id = lsp.request(
                    "initialize",
                    json!({"processId": null, "rootUri": root, "capabilities": {}}),
                )?;
                answer(&mut lsp, id, "", Instant::now() + timeout, &mut diags)?;
                lsp.notify("initialized", json!({}))?;
                let mut check = |name: &str, text: &str| -> Result<Value, String> {
                    let uri = format!("file://{}", dir.join(name).display());
                    lsp.notify(
                        "textDocument/didOpen",
                        json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
                    )?;
                    wait_version(&mut lsp, &uri, 1, timeout, &mut diags)
                };
                check("MRef.lean", REF_M)?;
                // The zygote makes `MRef`'s import after its worker did.
                std::thread::sleep(Duration::from_secs(3));
                check("UseRef.lean", REF_USE)
            })();
            let _ = lsp.shutdown(Duration::from_secs(5));
            let d = r?;
            let (errors, _, _, _) = severities(&d);
            if errors != 0 {
                return Err(format!("UseRef.lean after MRef.lean: {d}"));
            }
            Ok("a file importing fewer modules than the zygote's checked fresh".into())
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
        if text.trim() != "true true" {
            return Err(format!("expected `true true`, got:\n{text}"));
        }
        Ok("the same import again is the kept environment".into())
    });
    // spec 011 FR31: an import's image extended from its best base, as a cold import makes it
    step(&mut steps, "env: an image extended", || {
        std::fs::write(dir.join("Base.lean"), BASE_IMPORT).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Extended.lean"), EXTENDED_IMPORT).map_err(|e| e.to_string())?;
        let log = dir.join("image.log");
        let xdg = dir.join("xdg").display().to_string();
        // the cold import first (images off), in the same cache home: its record of validated files
        // serves the runs after it
        let cold = lean_with(
            "Extended.lean",
            &[
                ("XDG_CACHE_HOME", xdg.clone()),
                ("SLEAN_IMAGES", "0".to_string()),
            ],
        )?;
        let images = [
            ("XDG_CACHE_HOME", xdg),
            ("SLEAN_LOG", format!("image={}", log.display())),
            ("SLEAN_DEBUG", "image-sync".to_string()),
        ];
        // the base's image: a marker, then the image
        for _ in 0..2 {
            lean_with("Base.lean", &images)?;
        }
        let extended = lean_with("Extended.lean", &images)?;
        let lines = std::fs::read_to_string(&log).unwrap_or_default();
        if !lines.lines().any(|l| l.starts_with("base-hit ")) {
            return Err(format!("no base image loaded:\n{lines}"));
        }
        if extended != cold || !extended.contains("depends on axioms: [propext]") {
            return Err(format!("extended:\n{extended}\ncold:\n{cold}"));
        }
        // again without the walk, as the extended import's manifest says (images only read, so
        // that the key's recurrence does not save its own image instead). The manifest's regions
        // map at fixed addresses: a run in which one of their ranges is already mapped (the
        // process's address-space layout differs run to run) walks instead, as spec 011 FR31 has
        // it, so such a run is retried (twice at most); any other reason fails the step
        let mut again = images.to_vec();
        again.push(("SLEAN_IMAGES", "load".to_string()));
        let mut attempts = 0;
        let fast = loop {
            attempts += 1;
            let before = std::fs::read_to_string(&log).map_or(0, |s| s.len());
            let fast = lean_with("Extended.lean", &again)?;
            let lines = std::fs::read_to_string(&log).unwrap_or_default();
            let run = lines.get(before..).unwrap_or_default();
            if run.lines().any(|l| l.starts_with("fast-extend ")) {
                break fast;
            }
            let collided = run.lines().any(|l| {
                l.starts_with("fast-extend-reject ") && l.ends_with(" a region's range is mapped")
            });
            if !collided || attempts == 3 {
                return Err(format!("no extension without the walk:\n{lines}"));
            }
        };
        if fast != cold {
            return Err(format!("extended without the walk:\n{fast}\ncold:\n{cold}"));
        }
        // spec 011 FR29: its key's recurrence saves no image of its own (43 modules beyond the
        // base, within `SAVE_MIN_DELTA`): it extends the base again
        let again = lean_with("Extended.lean", &images)?;
        let lines = std::fs::read_to_string(&log).unwrap_or_default();
        let saves = lines.lines().filter(|l| l.starts_with("save ")).count();
        if !lines.lines().any(|l| l.starts_with("small-delta ")) || saves != 1 || again != cold {
            return Err(format!("saved within 200 modules of its base:\n{lines}"));
        }
        Ok("the base image extended by 43 modules, with and without the walk, the environment a cold import makes, and no image of its own saved".into())
    });
    // spec 011 FR31: a base image another import saved with the same modules but other import
    // flags is not extended: the import imports what its flags make visible
    step(&mut steps, "env: a base of other flags", || {
        std::fs::write(dir.join("Private.lean"), PRIVATE_IMPORT).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("Flagged.lean"), FLAGGED_IMPORT).map_err(|e| e.to_string())?;
        let images = [
            (
                "XDG_CACHE_HOME",
                dir.join("xdg-flags").display().to_string(),
            ),
            ("SLEAN_DEBUG", "image-sync".to_string()),
        ];
        // the private import's image: a marker, then the image
        for _ in 0..2 {
            lean_with("Private.lean", &images)?;
        }
        let out = lean_with("Flagged.lean", &images)?;
        if out.contains("error") {
            return Err(out);
        }
        Ok("a public import of a module of a saved private import's modules".into())
    });
    // spec 011 FR31: a base declined (its modules in another order) runs none of its initializers:
    // the `.olean` a module compiles writes its extensions in its own imports' order, as a cold
    // import does
    step(&mut steps, "env: a declined base", || {
        for (m, ext) in [("SmokeRegA", "regA"), ("SmokeRegB", "regB")] {
            std::fs::write(
                dir.join(format!("{m}.lean")),
                REG_MODULE.replace("EXT", ext),
            )
            .map_err(|e| e.to_string())?;
            lean(&["-o", &format!("out/{m}.olean"), &format!("{m}.lean")])?;
        }
        std::fs::write(dir.join("RegBase.lean"), REG_BASE).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("RegUser.lean"), REG_USER).map_err(|e| e.to_string())?;
        let lean_out =
            |file: &str, olean: &str, env: &[(&str, String)]| -> Result<Vec<u8>, String> {
                let mut cmd = Command::new(bin);
                cmd.args(["-o", olean, file])
                    .current_dir(dir)
                    .env("LEAN_PATH", &out)
                    .env_remove("LEAN_SYSROOT");
                for (k, v) in env {
                    cmd.env(k, v);
                }
                let o = output_within(cmd, timeout).map_err(|e| format!("lean {file}: {e}"))?;
                if !o.status.success() {
                    return Err(format!(
                        "lean {file}: {}\n{}",
                        o.status,
                        String::from_utf8_lossy(&o.stderr)
                    ));
                }
                std::fs::read(dir.join(olean)).map_err(|e| e.to_string())
            };
        let xdg = dir.join("xdg-reg").display().to_string();
        let images = [
            ("XDG_CACHE_HOME", xdg.clone()),
            ("SLEAN_DEBUG", "image-sync".to_string()),
        ];
        // the base's image: a marker, then the image
        for _ in 0..2 {
            lean_out("RegBase.lean", "out/RegBase.olean", &images)?;
        }
        let with_base = lean_out("RegUser.lean", "out/RegUser.olean", &images)?;
        let cold = lean_out(
            "RegUser.lean",
            "out/RegUserCold.olean",
            &[("XDG_CACHE_HOME", xdg), ("SLEAN_IMAGES", "0".to_string())],
        )?;
        if with_base != cold {
            return Err(
                "the module's .olean after a declined base differs from the cold import's".into(),
            );
        }
        Ok("the .olean a cold import writes, after a base of the modules in another order".into())
    });
    // spec 011 FR32 Tier 1: a REPL session's imports kept in its process: the same header again,
    // then one importing 43 more modules (an extension of the first in memory), answer as the
    // session importing only the last header does
    step(&mut steps, "env: imports kept in one process", || {
        let req = |text: &str| format!("{}\n\n", json!({ "cmd": text }).to_string());
        let base = format!("{BASE_IMPORT}#eval 1\n");
        let session = format!("{}{}{}", req(&base), req(&base), req(EXTENDED_IMPORT));
        let images = [
            (
                "XDG_CACHE_HOME".to_string(),
                dir.join("xdg-repl").display().to_string(),
            ),
            ("SLEAN_IMAGES".to_string(), "0".to_string()),
        ];
        let kept = repl_session(bin, dir, &images, &session)?;
        let alone = repl_session(bin, dir, &images, &req(EXTENDED_IMPORT))?;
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

/// `cmd`'s output once it exits, with no input; an error past `timeout` (the process killed).
fn output_within(mut cmd: Command, timeout: Duration) -> Result<std::process::Output, String> {
    let mut child = cmd
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", cmd.get_program().to_string_lossy()))?;
    let deadline = Instant::now() + timeout;
    loop {
        if child.try_wait().map_err(|e| e.to_string())?.is_some() {
            return child.wait_with_output().map_err(|e| e.to_string());
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            return Err(format!("over {} s", timeout.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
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
        let mut cmd = Command::new(lake);
        cmd.args(args)
            .current_dir(cwd)
            .env("PATH", &path)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN_PATH")
            .env_remove("ELAN_TOOLCHAIN");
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
    let lsp = std::thread::spawn(move || lsp_session(&lsp_bin, &lsp_dir, timeout, max_rss));
    let cache_bin = bin.clone();
    let cache = std::thread::spawn(move || cache_session(&cache_bin, &cache_dir, timeout));
    let gc_bin = bin.clone();
    let gc = std::thread::spawn(move || gc_session(&gc_bin, &gc_dir));
    let env_bin = bin.clone();
    let env = std::thread::spawn(move || env_session(&env_bin, &env_dir, timeout));
    let lake_steps = lake_workflow(&lake, &lake_dir, timeout);
    let mut lsp_steps = lsp
        .join()
        .map_err(|_| "the language server part panicked")?;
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

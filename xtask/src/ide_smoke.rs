//! `cargo xtask ide-smoke`: a new user's first hour with the toolchain, end to end, in seconds
//! (spec 004 FR29). Two parts run at once:
//! - an editor's session with the language server (`lean --server`): `initialize`, `didOpen`
//!   and its diagnostics, three proof edits (`didChange`) and theirs, `hover`, `definition`,
//!   `completion`, a cancelled request, `didClose`, `shutdown` and `exit`, every answer checked,
//!   and the file worker's peak resident memory bounded;
//! - Lake's day-1 commands in a new package: `lake new`, `lake build`, `lake exe`, `lake test`,
//!   `lake clean` and `lake env lean --version`.
//!
//! Neither needs Mathlib or the network, so it runs in gates and CI.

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
      clean, env lean --version). Each step must finish within SECS (default 60). Fails on any
      failed step. BIN defaults to target/slean-toolchain/bin/lean; the scratch directory is
      removed unless --keep.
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
fn with_test_driver(lakefile: &str, exe: &str) -> String {
    match lakefile.split_once('\n') {
        Some((first, rest)) => format!("{first}\ntestDriver = \"{exe}\"\n{rest}"),
        None => format!("{lakefile}\ntestDriver = \"{exe}\"\n"),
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
        let mut child = Command::new(lake)
            .args(args)
            .current_dir(cwd)
            .env("PATH", &path)
            .env_remove("LEAN_SYSROOT")
            .env_remove("LEAN_PATH")
            .env_remove("ELAN_TOOLCHAIN")
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                let out = child.wait_with_output().map_err(|e| e.to_string())?;
                let text = format!(
                    "{}{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
                return if status.success() {
                    Ok(text)
                } else {
                    Err(format!("lake {}: {status}\n{text}", args.join(" ")))
                };
            }
            if Instant::now() > deadline {
                let _ = child.kill();
                return Err(format!(
                    "lake {}: over {} s",
                    args.join(" "),
                    timeout.as_secs()
                ));
            }
            std::thread::sleep(Duration::from_millis(20));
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
    let (lsp_dir, lake_dir) = (scratch.join("lsp"), scratch.join("lake"));
    let lsp_bin = bin.clone();
    let lsp = std::thread::spawn(move || lsp_session(&lsp_bin, &lsp_dir, timeout, max_rss));
    let lake_steps = lake_workflow(&lake, &lake_dir, timeout);
    let lsp_steps = lsp
        .join()
        .map_err(|_| "the language server part panicked")?;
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
    if args.has("keep") {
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

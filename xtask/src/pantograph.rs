//! `cargo xtask pantograph` (spec 034 FR14): Pantograph (github.com/leanprover/Pantograph), the machine-to-machine
//! interface AI provers drive Lean through (PyPantograph, LeanDojo-style gyms), as a benchmark of the
//! toolchain under it. Its `repl`, built by a toolchain's Lake, is driven over its stdin protocol
//! (`command {json}` a line, one JSON line back) by N sessions at once, each importing the
//! problems' modules once: `process` checks each proof with `frontend.process` (a prover's
//! verification step); `tactics` opens each theorem's goal with `frontend.distil` (the statement
//! with its proof replaced by `sorry`) and tries a fixed list of tactics on it with `goal.tactic`
//! (a best-first search's first expansion). Outcomes per problem, the wall time and the requests a
//! second are reported; with `--compare`, every outcome must equal another run's.

use crate::util::Args;
use serde_json::{Value, json};
use std::collections::{BTreeMap, VecDeque};
use std::io::{BufRead, BufReader, Write};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  pantograph bench --repl PATH --bin-dir DIR --lean-path PATH --problems FILE
               [--modules M,M...] [--mode process|tactics] [--sessions N] [--timeout-ms T]
               [--tactics T;T;...] [--n N] [--out FILE] [--compare FILE]
      Pantograph's `repl` at PATH (built by the toolchain whose `lean` is in DIR, which it runs to
      find its sysroot) on the proofs of FILE (JSON lines {id, code}, as `kimina files` writes),
      N sessions at once (default 8), each importing the modules (default Mathlib,Aesop) once.
      `process` (default): `frontend.process` of each file without its imports; outcome valid,
      sorry or lean_error (an error message), with the messages. `tactics`: the theorem's goal
      from `frontend.distil` (its proof replaced by `sorry`), then each tactic of the list
      (default: norm_num, simp, linarith, nlinarith, omega, positivity, decide, aesop, ring_nf,
      field_simp) by `goal.tactic` on that goal: per tactic, proved, open (goals left) or failed.
      Each request is limited to T ms (default 60000; Pantograph's own `timeout` option, and the
      session is restarted when no answer comes T + 30 s later). Prints the outcomes, the wall
      time and requests a second; --out writes one line per problem {id, outcome, time};
      --compare fails unless every problem's outcome equals FILE's.";

const DEFAULT_TACTICS: &[&str] = &[
    "norm_num",
    "simp",
    "linarith",
    "nlinarith",
    "omega",
    "positivity",
    "decide",
    "aesop",
    "ring_nf",
    "field_simp",
];

/// A running `repl` session.
struct Session {
    child: std::process::Child,
    stdin: std::process::ChildStdin,
    lines: mpsc::Receiver<String>,
}

impl Session {
    fn start(cfg: &Cfg) -> Result<Session, String> {
        let mut cmd = std::process::Command::new(&cfg.repl);
        cmd.args(&cfg.modules)
            .env(
                "PATH",
                format!(
                    "{}:{}",
                    cfg.bin_dir,
                    std::env::var("PATH").unwrap_or_default()
                ),
            )
            .env("LEAN_PATH", &cfg.lean_path)
            .env("SLEAN_PROOF_CACHE", "0")
            .env_remove("LEAN_SYSROOT")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::null());
        let mut child = cmd.spawn().map_err(|e| format!("{}: {e}", cfg.repl))?;
        let stdin = child.stdin.take().ok_or("no stdin")?;
        let stdout = child.stdout.take().ok_or("no stdout")?;
        let (tx, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        let mut s = Session {
            child,
            stdin,
            lines,
        };
        // the import
        match s.lines.recv_timeout(Duration::from_secs(600)) {
            Ok(l) if l.trim() == "ready." => {}
            Ok(l) => return Err(format!("repl did not start: {l}")),
            Err(_) => return Err("repl did not start within 600 s".into()),
        }
        s.request(
            "options.set",
            &json!({"timeout": cfg.timeout_ms}),
            Duration::from_secs(60),
        )?;
        Ok(s)
    }

    /// Sends `cmd payload` and reads the answer line, within `limit`.
    fn request(&mut self, cmd: &str, payload: &Value, limit: Duration) -> Result<Value, String> {
        writeln!(self.stdin, "{cmd} {payload}").map_err(|e| format!("write: {e}"))?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        let line = self
            .lines
            .recv_timeout(limit)
            .map_err(|_| format!("no answer to {cmd} within {} s", limit.as_secs()))?;
        serde_json::from_str(&line).map_err(|e| format!("{cmd}: {e}: {line}"))
    }

    fn stop(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Cfg {
    repl: String,
    bin_dir: String,
    lean_path: String,
    modules: Vec<String>,
    timeout_ms: u64,
    tactics: Vec<String>,
    mode: String,
}

/// A file's commands without its `import` lines (the session imported the modules).
fn without_imports(code: &str) -> String {
    code.lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The file with its first theorem's proof replaced by `sorry` (`… := by sorry`), and what follows
/// it dropped; `None` when no `theorem … := by` is found.
fn statement_with_sorry(code: &str) -> Option<String> {
    let code = without_imports(code);
    let t = code.find("theorem ")?;
    let by = code[t..].find(":= by")? + t;
    Some(format!("{} := by sorry\n", code[..by].trim_end()))
}

/// `frontend.process`'s outcome: lean_error when a message is an error, sorry when one says a
/// declaration uses `sorry`, else valid; and the messages, for comparison.
fn process_outcome(answer: &Value) -> (String, Vec<String>) {
    if answer.get("error").is_some() {
        return (
            "repl_error".into(),
            vec![answer["desc"].as_str().unwrap_or("").to_string()],
        );
    }
    let mut msgs = Vec::new();
    let (mut error, mut sorry) = (false, false);
    for u in answer["units"].as_array().into_iter().flatten() {
        for m in u["messages"].as_array().into_iter().flatten() {
            let sev = m["severity"].as_str().unwrap_or("");
            let text = m["data"].as_str().unwrap_or("");
            error |= sev == "error";
            sorry |= text.contains("declaration uses `sorry`");
            msgs.push(format!("{sev}: {}", text.lines().next().unwrap_or("")));
        }
    }
    let outcome = if error {
        "lean_error"
    } else if sorry {
        "sorry"
    } else {
        "valid"
    };
    (outcome.into(), msgs)
}

/// `goal.tactic`'s outcome: proved (no goals left), open (goals left) or failed.
fn tactic_outcome(answer: &Value) -> &'static str {
    match answer["goals"].as_array() {
        Some(g) if g.is_empty() => "proved",
        Some(_) => "open",
        None => "failed",
    }
}

/// One problem's outcome (a string compared across runs) and requests sent.
fn run_problem(s: &mut Session, cfg: &Cfg, code: &str) -> Result<(String, usize), String> {
    let limit = Duration::from_millis(cfg.timeout_ms) + Duration::from_secs(30);
    if cfg.mode == "process" {
        let a = s.request(
            "frontend.process",
            &json!({"file": without_imports(code), "readHeader": false, "inheritEnv": false,
                    "newConstants": false}),
            limit,
        )?;
        let (outcome, _) = process_outcome(&a);
        return Ok((outcome, 1));
    }
    let Some(stmt) = statement_with_sorry(code) else {
        return Ok(("no_statement".into(), 0));
    };
    let a = s.request(
        "frontend.distil",
        &json!({"file": stmt, "ignoreValues": true}),
        limit,
    )?;
    let Some(state) = a["targets"]
        .as_array()
        .and_then(|t| t.first())
        .and_then(|t| t["stateId"].as_u64())
    else {
        return Ok((
            format!("no_goal: {}", a["desc"].as_str().unwrap_or(&a.to_string())),
            1,
        ));
    };
    let mut outs = Vec::new();
    for t in &cfg.tactics {
        let a = s.request(
            "goal.tactic",
            &json!({"stateId": state, "tactic": t}),
            limit,
        )?;
        outs.push(format!("{t}={}", tactic_outcome(&a)));
    }
    let _ = s.request("reset", &json!({}), limit);
    Ok((outs.join(" "), 1 + cfg.tactics.len()))
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut args = args.peekable();
    if args.next().as_deref() != Some("bench") {
        return Err(format!("usage:\n{USAGE}"));
    }
    let keys = [
        "repl",
        "bin-dir",
        "lean-path",
        "problems",
        "modules",
        "mode",
        "sessions",
        "timeout-ms",
        "tactics",
        "n",
        "out",
        "compare",
    ];
    let args = Args::parse(args, &keys)?;
    args.check(&keys)?;
    let need = |k: &str| {
        args.value(k)
            .map(str::to_string)
            .ok_or(format!("--{k} is required\n{USAGE}"))
    };
    let mode = args.value("mode").unwrap_or("process").to_string();
    if mode != "process" && mode != "tactics" {
        return Err(format!("--mode {mode}: process or tactics"));
    }
    let cfg = Arc::new(Cfg {
        repl: need("repl")?,
        bin_dir: need("bin-dir")?,
        lean_path: need("lean-path")?,
        modules: args
            .value("modules")
            .unwrap_or("Mathlib,Aesop")
            .split(',')
            .map(str::to_string)
            .collect(),
        timeout_ms: args
            .value("timeout-ms")
            .map_or(Ok(60_000), |v| v.parse().map_err(|_| "--timeout-ms"))?,
        tactics: args.value("tactics").map_or_else(
            || DEFAULT_TACTICS.iter().map(|t| t.to_string()).collect(),
            |v| v.split(';').map(str::to_string).collect(),
        ),
        mode,
    });
    let problems = need("problems")?;
    let text = std::fs::read_to_string(&problems).map_err(|e| format!("{problems}: {e}"))?;
    let mut items: Vec<(String, String)> = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let v: Value = serde_json::from_str(l).map_err(|e| format!("{problems}: {e}"))?;
            Ok((
                v["id"]
                    .as_str()
                    .map(str::to_string)
                    .unwrap_or_else(|| v["id"].to_string()),
                v["code"].as_str().unwrap_or("").to_string(),
            ))
        })
        .collect::<Result<_, String>>()?;
    if let Some(n) = args.value("n") {
        items.truncate(n.parse().map_err(|_| "--n")?);
    }
    let sessions: usize = args
        .value("sessions")
        .map_or(Ok(8), |v| v.parse().map_err(|_| "--sessions"))?;
    let queue = Arc::new(Mutex::new(items.into_iter().collect::<VecDeque<_>>()));
    let results = Arc::new(Mutex::new(Vec::<(String, String, f64)>::new()));
    let requests = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let started = Instant::now();
    let workers: Vec<_> = (0..sessions)
        .map(|_| {
            let (cfg, queue, results, requests) = (
                cfg.clone(),
                queue.clone(),
                results.clone(),
                requests.clone(),
            );
            std::thread::spawn(move || {
                let mut session: Option<Session> = None;
                loop {
                    let Some((id, code)) = queue.lock().unwrap().pop_front() else {
                        break;
                    };
                    if session.is_none() {
                        match Session::start(&cfg) {
                            Ok(s) => session = Some(s),
                            Err(e) => {
                                results
                                    .lock()
                                    .unwrap()
                                    .push((id, format!("start: {e}"), 0.0));
                                continue;
                            }
                        }
                    }
                    let t = Instant::now();
                    let s = session.as_mut().unwrap();
                    let (outcome, n) = match run_problem(s, &cfg, &code) {
                        Ok(r) => r,
                        Err(e) => {
                            // a session that stopped answering is replaced
                            if let Some(s) = session.take() {
                                s.stop();
                            }
                            (format!("timeout: {e}"), 1)
                        }
                    };
                    requests.fetch_add(n, std::sync::atomic::Ordering::Relaxed);
                    results
                        .lock()
                        .unwrap()
                        .push((id, outcome, t.elapsed().as_secs_f64()));
                }
                if let Some(s) = session {
                    s.stop();
                }
            })
        })
        .collect();
    for w in workers {
        let _ = w.join();
    }
    let wall = started.elapsed().as_secs_f64();
    let mut results = Arc::try_unwrap(results)
        .map_err(|_| "results still shared")?
        .into_inner()
        .unwrap();
    results.sort_by(|a, b| a.0.cmp(&b.0));
    let requests = requests.load(std::sync::atomic::Ordering::Relaxed);
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for (_, o, _) in &results {
        if cfg.mode == "process" {
            *counts
                .entry(o.split(':').next().unwrap_or("").to_string())
                .or_default() += 1;
        } else if o.contains('=') && !o.contains(':') {
            for part in o.split(' ') {
                if let Some((t, r)) = part.split_once('=') {
                    *counts.entry(format!("{t} {r}")).or_default() += 1;
                }
            }
        } else {
            *counts
                .entry(o.split(':').next().unwrap_or("").to_string())
                .or_default() += 1;
        }
    }
    println!(
        "pantograph bench ({}): {} problems, {requests} requests in {wall:.1} s ({:.2} requests/s, {} sessions)",
        cfg.mode,
        results.len(),
        requests as f64 / wall,
        sessions
    );
    for (k, v) in &counts {
        println!("  {k}: {v}");
    }
    if let Some(out) = args.value("out") {
        let mut s = String::new();
        for (id, o, t) in &results {
            s.push_str(&json!({"id": id, "outcome": o, "time": t}).to_string());
            s.push('\n');
        }
        std::fs::write(out, s).map_err(|e| format!("{out}: {e}"))?;
    }
    if let Some(other) = args.value("compare") {
        let text = std::fs::read_to_string(other).map_err(|e| format!("{other}: {e}"))?;
        let theirs: BTreeMap<String, String> = text
            .lines()
            .filter_map(|l| serde_json::from_str::<Value>(l).ok())
            .map(|v| {
                (
                    v["id"].as_str().unwrap_or("").to_string(),
                    v["outcome"].as_str().unwrap_or("").to_string(),
                )
            })
            .collect();
        let differ: Vec<_> = results
            .iter()
            .filter(|(id, o, _)| theirs.get(id) != Some(o))
            .collect();
        for (id, o, _) in differ.iter().take(20) {
            println!(
                "DIFFERENT OUTCOME: {id}: {o}\n  {other}: {:?}",
                theirs.get(id)
            );
        }
        println!(
            "pantograph bench: {} of {} outcomes differ from {other}",
            differ.len(),
            results.len()
        );
        if !differ.is_empty() {
            return Err("pantograph bench: different outcomes".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR14: the statement of a prover's proof file, its proof replaced by `sorry`, without
    /// imports, and the outcomes read from Pantograph's answers.
    #[test]
    fn pantograph_statements_and_outcomes() {
        let code = "import Mathlib\nimport Aesop\nopen Real\n\ntheorem t (x : ℝ) (h : 2 * x = 4) :\n    x = 2 := by\n  linarith\n";
        assert_eq!(
            statement_with_sorry(code).as_deref(),
            Some("open Real\n\ntheorem t (x : ℝ) (h : 2 * x = 4) :\n    x = 2 := by sorry\n")
        );
        assert_eq!(statement_with_sorry("def x := 1"), None);
        let a = json!({"units": [{"messages": [
            {"severity": "warning", "data": "declaration uses `sorry`"}]}]});
        assert_eq!(process_outcome(&a).0, "sorry");
        let a = json!({"units": [{"messages": [{"severity": "error", "data": "unsolved goals"}]}]});
        assert_eq!(process_outcome(&a).0, "lean_error");
        assert_eq!(process_outcome(&json!({"units": []})).0, "valid");
        assert_eq!(tactic_outcome(&json!({"goals": []})), "proved");
        assert_eq!(tactic_outcome(&json!({"goals": [{}]})), "open");
        assert_eq!(tactic_outcome(&json!({"messages": []})), "failed");
    }
}

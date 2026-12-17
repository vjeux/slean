//! `slean snapshot`: proof-state snapshots from the command line (spec 032 FR11).
//!
//! ```text
//! slean snapshot holes FILE
//! slean snapshot search FILE [--hole N | --line L --character C] --candidate TAC...
//!     [--candidates-file F] [--sequential] [--max-parallel N] [--timeout-ms N]
//!     [--max-heartbeats N] [--goal-index K] [--no-kernel-check] [--lean BIN]
//! slean snapshot repl FILE [--lean BIN]
//! ```
//!
//! `holes` lists the `sorry` tokens of a file. `search` opens the file in a language server,
//! captures the proof state at a hole (or position) and evaluates every candidate tactic on it
//! in parallel, printing the JSON results. `repl` keeps the server and its snapshots alive: each
//! input line is a JSON request `{"method": "snapshotCapture", "params": {...}}` (the method with
//! or without its `$/slean/` prefix; the document is filled in) and each output line its result
//! or `{"error": ...}`, for tree searches driven by another program.

use crate::snapshot_client::holes::find_sorries;
use crate::snapshot_client::session::{BranchArgs, SnapshotSession};
use serde_json::{Value, json};
use std::io::{BufRead, Write};
use std::path::PathBuf;

const USAGE: &str = "usage:
  slean snapshot holes FILE
  slean snapshot search FILE [--hole N | --line L --character C] --candidate TAC...
      [--candidates-file F] [--sequential] [--max-parallel N] [--timeout-ms N]
      [--max-heartbeats N] [--goal-index K] [--no-kernel-check] [--lean BIN]
  slean snapshot repl FILE [--lean BIN]
";

struct Args {
    positional: Vec<String>,
    flags: Vec<(String, Option<String>)>,
}

const VALUE_FLAGS: [&str; 10] = [
    "hole",
    "line",
    "character",
    "candidate",
    "candidates-file",
    "max-parallel",
    "timeout-ms",
    "max-heartbeats",
    "goal-index",
    "lean",
];

fn parse_args(args: &[String]) -> Result<Args, String> {
    let mut a = Args {
        positional: vec![],
        flags: vec![],
    };
    let mut it = args.iter();
    while let Some(x) = it.next() {
        if let Some(name) = x.strip_prefix("--") {
            if VALUE_FLAGS.contains(&name) {
                let v = it.next().ok_or_else(|| format!("--{name} needs a value"))?;
                a.flags.push((name.to_string(), Some(v.clone())));
            } else {
                a.flags.push((name.to_string(), None));
            }
        } else {
            a.positional.push(x.clone());
        }
    }
    Ok(a)
}

impl Args {
    fn get(&self, name: &str) -> Option<&str> {
        self.flags
            .iter()
            .rev()
            .find(|(k, _)| k == name)
            .and_then(|(_, v)| v.as_deref())
    }
    fn all(&self, name: &str) -> Vec<String> {
        self.flags
            .iter()
            .filter(|(k, _)| k == name)
            .filter_map(|(_, v)| v.clone())
            .collect()
    }
    fn has(&self, name: &str) -> bool {
        self.flags.iter().any(|(k, _)| k == name)
    }
    fn num(&self, name: &str) -> Result<Option<u64>, String> {
        self.get(name)
            .map(|v| {
                v.parse::<u64>()
                    .map_err(|_| format!("--{name}: not a number: {v}"))
            })
            .transpose()
    }
}

fn lean_bin(a: &Args) -> Result<PathBuf, String> {
    match a.get("lean") {
        Some(p) => Ok(PathBuf::from(p)),
        None => std::env::current_exe().map_err(|e| format!("current executable: {e}")),
    }
}

fn print(v: &Value) {
    println!("{}", serde_json::to_string_pretty(v).unwrap_or_default());
}

/// Runs `slean snapshot ARGS`; the process exit code.
pub fn main(args: &[String]) -> i32 {
    match run(args) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("slean snapshot: {e}");
            if e.starts_with("usage") || e.contains("unknown subcommand") {
                eprint!("{USAGE}");
            }
            1
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let a = parse_args(args)?;
    let sub = a.positional.first().map(String::as_str);
    let file = a.positional.get(1).map(PathBuf::from);
    match (sub, file) {
        (Some("holes"), Some(f)) => {
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let hs: Vec<Value> = find_sorries(&text)
                .iter()
                .map(|h| json!({"line": h.line, "character": h.character}))
                .collect();
            print(&Value::Array(hs));
            Ok(())
        }
        (Some("search"), Some(f)) => search(&a, f),
        (Some("repl"), Some(f)) => repl(&a, f),
        (Some(s), _) if !matches!(s, "holes" | "search" | "repl") => {
            Err(format!("unknown subcommand `{s}`"))
        }
        _ => Err("usage: a subcommand and a file are required".into()),
    }
}

fn search(a: &Args, file: PathBuf) -> Result<(), String> {
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let (line, character) = match (a.num("line")?, a.num("character")?, a.num("hole")?) {
        (Some(l), Some(c), _) => (l, c),
        (_, _, hole) => {
            let hs = find_sorries(&text);
            let n = hole.unwrap_or(0) as usize;
            let h = hs
                .get(n)
                .ok_or_else(|| format!("{}: no hole #{n} ({} holes)", file.display(), hs.len()))?;
            (h.line, h.character)
        }
    };
    let mut candidates = a.all("candidate");
    if let Some(f) = a.get("candidates-file") {
        let s = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        candidates.extend(
            s.lines()
                .filter(|l| !l.trim().is_empty())
                .map(str::to_string),
        );
    }
    if candidates.is_empty() {
        return Err("usage: at least one --candidate (or --candidates-file) is required".into());
    }
    let branch_args = BranchArgs {
        sequential: a.has("sequential"),
        max_parallel: a.num("max-parallel")?,
        timeout_ms: a.num("timeout-ms")?,
        max_heartbeats: a.num("max-heartbeats")?,
        no_kernel_check: a.has("no-kernel-check"),
        no_children: false,
        goal_index: a.num("goal-index")?,
    };
    let mut s = SnapshotSession::open(&lean_bin(a)?, &file, &[], None)?;
    let cap = s
        .capture(line, character, None)
        .map_err(|e| format!("capture at {line}:{character}: {e}"))?;
    let id = cap["snapshotId"].as_str().unwrap_or_default().to_string();
    let br = s
        .branch(&id, &candidates, &branch_args)
        .map_err(|e| format!("branch: {e}"))?;
    print(&json!({"capture": cap, "branch": br}));
    s.close();
    Ok(())
}

fn repl(a: &Args, file: PathBuf) -> Result<(), String> {
    let mut s = SnapshotSession::open(&lean_bin(a)?, &file, &[], None)?;
    let stdin = std::io::stdin();
    let mut out = std::io::stdout();
    for line in stdin.lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        let r = match serde_json::from_str::<Value>(&line) {
            Err(e) => json!({"error": format!("not JSON: {e}")}),
            Ok(req) => {
                let m = req["method"].as_str().unwrap_or_default();
                let method = if m.starts_with("$/") {
                    m.to_string()
                } else {
                    format!("$/slean/{m}")
                };
                let params = match req.get("params") {
                    Some(p) if p.is_object() => p.clone(),
                    _ => json!({}),
                };
                match s.raw(&method, params) {
                    Ok(v) => v,
                    Err(e) => json!({"error": e.to_string()}),
                }
            }
        };
        writeln!(out, "{r}").map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
    }
    s.close();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR11: the command's flags, repeated `--candidate`s kept in order.
    #[test]
    fn snapshot_cli_args() {
        let a = parse_args(
            &[
                "search",
                "F.lean",
                "--candidate",
                "simp",
                "--candidate",
                "omega",
                "--sequential",
                "--hole",
                "2",
            ]
            .map(String::from),
        )
        .unwrap();
        assert_eq!(a.positional, vec!["search", "F.lean"]);
        assert_eq!(a.all("candidate"), vec!["simp", "omega"]);
        assert!(a.has("sequential"));
        assert_eq!(a.num("hole").unwrap(), Some(2));
        assert!(parse_args(&["search".to_string(), "--hole".to_string()]).is_err());
        assert_eq!(main(&["bogus".to_string(), "f".to_string()]), 1);
    }
}

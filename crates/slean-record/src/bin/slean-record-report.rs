//! Compares two `SLEAN_RECORD_LOG` files of the same file's elaboration by slean (before and
//! after an edit; lean-patches/0070 and `slean_record`), command by command: which commands
//! the second run could have reused from the first (the same syntax, and every read seeing what
//! it saw then), and why the others could not.
//!
//! Usage: `slean-record-report <before.jsonl> <after.jsonl>` (`cargo run -p slean-record --bin
//! slean-record-report -- <before.jsonl> <after.jsonl>`).

use serde_json::Value;
use std::collections::HashMap;

struct Command {
    pos: u64,
    syntax: String,
    reads: Vec<(String, String)>,
    /// The names of read keys, when the log has them (`SLEAN_RECORD_NAMES=1`).
    names: HashMap<String, String>,
}

fn load(path: &str) -> Result<Vec<Command>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let v: Value = serde_json::from_str(line).map_err(|e| format!("{path}:{}: {e}", i + 1))?;
        let empty = Vec::new();
        let arr = v["reads"].as_array().unwrap_or(&empty);
        let reads = arr
            .iter()
            .filter_map(|r| Some((r[0].as_str()?.to_string(), r[1].as_str()?.to_string())))
            .collect();
        let names = arr
            .iter()
            .filter_map(|r| Some((r[0].as_str()?.to_string(), r[2].as_str()?.to_string())))
            .collect();
        out.push(Command {
            pos: v["pos"].as_u64().unwrap_or(0),
            syntax: v["syntax"].as_str().unwrap_or("").to_string(),
            reads,
            names,
        });
    }
    Ok(out)
}

/// Commands keyed by syntax and occurrence index (the n-th command with that syntax).
fn keyed(cmds: &[Command]) -> HashMap<(String, usize), &Command> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut out = HashMap::new();
    for c in cmds {
        let n = seen.entry(c.syntax.clone()).or_default();
        out.insert((c.syntax.clone(), *n), c);
        *n += 1;
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [before, after] = args.as_slice() else {
        eprintln!("usage: slean-record-report <before.jsonl> <after.jsonl>");
        std::process::exit(2);
    };
    let (a, b) = match (load(before), load(after)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    };
    let old = keyed(&a);
    let mut seen: HashMap<String, usize> = HashMap::new();
    let (mut reused, mut new, mut invalidated) = (0, 0, 0);
    let mut why: HashMap<String, usize> = HashMap::new();
    for c in &b {
        let n = seen.entry(c.syntax.clone()).or_default();
        let key = (c.syntax.clone(), *n);
        *n += 1;
        let Some(o) = old.get(&key) else {
            new += 1;
            continue;
        };
        // Reusable when the first run's reads, in order, saw what this run's reads see.
        let now: HashMap<&str, &str> = c
            .reads
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        let first_diff = o
            .reads
            .iter()
            .find(|(k, v)| now.get(k.as_str()) != Some(&v.as_str()));
        match first_diff {
            None => reused += 1,
            Some((k, _)) => {
                invalidated += 1;
                let kind = k.split(' ').next().unwrap_or(k).to_string();
                let kind = match o.names.get(k) {
                    Some(n) => format!("{kind} {n}"),
                    None => kind,
                };
                let detail = if now.contains_key(k.as_str()) {
                    "changed"
                } else {
                    "no longer read"
                };
                *why.entry(format!("{kind} {detail}")).or_default() += 1;
                if std::env::var_os("SLEAN_RECORD_REPORT_VERBOSE").is_some() {
                    println!("  command at {}: {k} {detail}", c.pos);
                }
            }
        }
    }
    println!(
        "{} commands after the edit: {new} new or edited, {reused} reused, {invalidated} invalidated",
        b.len()
    );
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|w| std::cmp::Reverse(w.1));
    for (w, n) in why {
        println!("  {n:6}  {w}");
    }
}

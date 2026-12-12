//! `slean-hooks-report LOG`: statistics of a `SLEAN_HOOKS_LOG` file (one JSON line per command,
//! written by the recorders of `slean-hooks` under the patched reference `lean`).
//!
//! `slean-hooks-report --compare BEFORE AFTER`: given the logs of one file before and after an
//! edit, which commands of the second run kept every recorded read (B2 would reuse them), which
//! are new or edited, and which an earlier change invalidated, with the first read that differs.
//! Lean's language server, by comparison, re-elaborates every command from the first edited one.

use serde_json::Value;
use std::collections::{BTreeMap, HashMap};

struct Command {
    syntax: String,
    input: String,
    /// A fingerprint of the constants the command added and of its messages.
    output: String,
    /// `[hook, key, part, kind, fingerprint]`
    reads: Vec<Vec<String>>,
    /// The extensions the command wrote.
    writes: Vec<String>,
}

fn load(path: &str) -> Vec<Command> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("{path}: {e}");
        std::process::exit(1)
    });
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let v: Value = serde_json::from_str(line).unwrap_or_else(|e| {
            eprintln!("{path}:{}: {e}", i + 1);
            std::process::exit(1)
        });
        let reads = v["reads"]
            .as_array()
            .map(|rs| {
                rs.iter()
                    .map(|r| {
                        r.as_array()
                            .map(|f| {
                                f.iter()
                                    .map(|x| x.as_str().unwrap_or("").to_string())
                                    .collect()
                            })
                            .unwrap_or_default()
                    })
                    .collect()
            })
            .unwrap_or_default();
        out.push(Command {
            syntax: v["syntax"].as_str().unwrap_or("").to_string(),
            input: v["input"].as_str().unwrap_or("").to_string(),
            output: v["output"].as_str().unwrap_or("").to_string(),
            reads,
            writes: v["writes"]
                .as_array()
                .map(|ws| {
                    ws.iter()
                        .map(|w| w.as_str().unwrap_or("").to_string())
                        .collect()
                })
                .unwrap_or_default(),
        });
    }
    out
}

fn percentile(sorted: &[usize], p: f64) -> usize {
    if sorted.is_empty() {
        return 0;
    }
    sorted[((sorted.len() - 1) as f64 * p).round() as usize]
}

fn stats(path: &str) {
    let cmds = load(path);
    let mut per_command: Vec<usize> = cmds.iter().map(|c| c.reads.len()).collect();
    let mut by_hook: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_part_kind: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut ext_commands: HashMap<String, usize> = HashMap::new();
    let mut thm_info_commands = 0;
    for c in &cmds {
        let mut reads_thm_info = false;
        for r in &c.reads {
            let (hook, key, part, kind) = (&r[0], &r[1], &r[2], &r[3]);
            *by_hook.entry(hook.clone()).or_default() += 1;
            if hook == "ext" {
                *ext_commands.entry(key.clone()).or_default() += 1;
            } else {
                if hook == "info" && kind == "thm" {
                    reads_thm_info = true;
                }
                *by_part_kind
                    .entry((part.clone(), kind.clone()))
                    .or_default() += 1;
            }
        }
        if reads_thm_info {
            thm_info_commands += 1;
        }
    }
    per_command.sort_unstable();
    let total: usize = per_command.iter().sum();
    println!("{} commands, {total} distinct reads in total", cmds.len());
    println!(
        "reads per command: median {}, p90 {}, max {}",
        percentile(&per_command, 0.5),
        percentile(&per_command, 0.9),
        per_command.last().copied().unwrap_or(0)
    );
    println!("by hook:");
    for (h, n) in &by_hook {
        println!("  {h:8} {n}");
    }
    println!("constant reads by part and kind:");
    for ((p, k), n) in &by_part_kind {
        println!("  {p:9} {:6} {n}", if k.is_empty() { "-" } else { k });
    }
    println!(
        "commands that look up a theorem with find? (its proof read as interface): {thm_info_commands}"
    );
    let mut exts: Vec<(String, usize)> = ext_commands.into_iter().collect();
    exts.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    println!(
        "{} extensions read; the most read (commands reading them):",
        exts.len()
    );
    for (e, n) in exts.iter().take(15) {
        println!("  {n:5}  {e}");
    }
    let mut writers: HashMap<&str, usize> = HashMap::new();
    for c in &cmds {
        for w in &c.writes {
            *writers.entry(w).or_default() += 1;
        }
    }
    let mut ws: Vec<(&str, usize)> = writers.into_iter().collect();
    ws.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    println!(
        "{} extensions written; the most written (commands writing them):",
        ws.len()
    );
    for (e, n) in ws.iter().take(15) {
        println!("  {n:5}  {e}");
    }
}

fn compare(before: &str, after: &str) {
    let a = load(before);
    let b = load(after);
    // Commands are matched by syntax and occurrence: the k-th command with a given syntax.
    let mut index: HashMap<(String, usize), usize> = HashMap::new();
    let mut seen: HashMap<String, usize> = HashMap::new();
    for (i, c) in a.iter().enumerate() {
        let k = seen.entry(c.syntax.clone()).or_default();
        index.insert((c.syntax.clone(), *k), i);
        *k += 1;
    }
    let first_edit = a
        .iter()
        .zip(&b)
        .position(|(x, y)| x.syntax != y.syntax)
        .unwrap_or(a.len().min(b.len()));
    let mut seen: HashMap<String, usize> = HashMap::new();
    let (mut new, mut reused, mut invalidated) = (0, 0, 0);
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    // Reused commands whose outputs differ between the runs: a read the hooks missed.
    let mut unsound: Vec<String> = Vec::new();
    // Invalidated commands whose outputs came out the same: what a more precise read would save.
    let mut needless = 0;
    let check = |old: &Command, c: &Command, unsound: &mut Vec<String>| {
        if !old.output.is_empty() && old.output != c.output {
            unsound.push(c.syntax.clone());
        }
    };
    for c in &b {
        let k = seen.entry(c.syntax.clone()).or_default();
        let m = index.get(&(c.syntax.clone(), *k)).map(|&i| &a[i]);
        *k += 1;
        match m {
            None => new += 1,
            Some(old) if old.input == c.input => {
                reused += 1;
                check(old, c, &mut unsound);
            }
            Some(old) => {
                // The old recording is valid if every read it made sees the same fingerprint
                // now, whatever the order (a cache warmed differently can reorder reads).
                let now: HashMap<(&str, &str, &str), &str> = c
                    .reads
                    .iter()
                    .rev()
                    .map(|r| ((r[0].as_str(), r[1].as_str(), r[2].as_str()), r[4].as_str()))
                    .collect();
                let stale = old.reads.iter().find(|r| {
                    now.get(&(r[0].as_str(), r[1].as_str(), r[2].as_str())) != Some(&r[4].as_str())
                });
                match stale {
                    None => {
                        reused += 1;
                        check(old, c, &mut unsound);
                    }
                    Some(r) => {
                        invalidated += 1;
                        if !old.output.is_empty() && old.output == c.output {
                            needless += 1;
                        }
                        let why =
                            if now.contains_key(&(r[0].as_str(), r[1].as_str(), r[2].as_str())) {
                                format!("{} {} {} changed", r[0], r[1], r[2])
                            } else {
                                format!("{} {} {} no longer read", r[0], r[1], r[2])
                            };
                        *reasons.entry(why).or_default() += 1;
                    }
                }
            }
        }
    }
    println!(
        "{} commands after the edit: {new} new or edited, {reused} reused, {invalidated} invalidated",
        b.len()
    );
    println!(
        "Lean's server re-elaborates {} commands (from the first edited one, #{first_edit})",
        b.len() - first_edit.min(b.len())
    );
    println!(
        "reused commands whose outputs (added constants, messages) differ between the runs: {}",
        unsound.len()
    );
    println!("invalidated commands whose outputs came out the same: {needless}");
    for s in unsound.iter().take(10) {
        println!("  command with syntax {s}");
    }
    let mut rs: Vec<(String, usize)> = reasons.into_iter().collect();
    rs.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(&y.0)));
    if !rs.is_empty() {
        println!("first differing read of invalidated commands:");
        for (r, n) in rs.iter().take(20) {
            println!("  {n:5}  {r}");
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [flag, before, after] if flag == "--compare" => compare(before, after),
        [log] => stats(log),
        _ => {
            eprintln!("usage: slean-hooks-report LOG | slean-hooks-report --compare BEFORE AFTER");
            std::process::exit(2);
        }
    }
}

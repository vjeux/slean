//! `cargo xtask record-report`: compares two `SLEAN_LOG=record` files of the same file's
//! elaboration by slean (before and after an edit; lean-patches/0070 and `slean_record`, spec 031
//! FR1, FR9), command by command: which commands the second run could have reused from the first
//! (the same syntax, and every read seeing what it saw then), and why the others could not.
//! (Formerly slean-record's `slean-record-report` binary.)

use crate::util::Args;
use serde_json::Value;
use std::collections::HashMap;

pub const USAGE: &str = "  record-report [--verbose] <before.jsonl> <after.jsonl>
      spec 031 FR87, FR95: two SLEAN_LOG=record files of one file's elaboration (before and after
      an edit), command by command: the commands of the second run that are new or edited, those
      it could have reused (the same syntax, every read of the first run seeing the same value),
      and why the others could not (the first read that changed or is no longer read, counted by
      kind). --verbose prints each invalidated command's position and read.
";

struct Command {
    pos: u64,
    syntax: String,
    reads: Vec<(String, String)>,
    /// The names of read keys, when the log has them (`SLEAN_DEBUG=record-names`).
    names: HashMap<String, String>,
}

fn parse(path: &str, text: &str) -> Result<Vec<Command>, String> {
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

/// The report of `after` against `before`: its lines, and the counts (new, reused, invalidated).
fn report(before: &[Command], after: &[Command], verbose: bool) -> (Vec<String>, [usize; 3]) {
    let old = keyed(before);
    let mut lines = Vec::new();
    let mut seen: HashMap<String, usize> = HashMap::new();
    let (mut reused, mut new, mut invalidated) = (0, 0, 0);
    let mut why: HashMap<String, usize> = HashMap::new();
    for c in after {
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
                if verbose {
                    lines.push(format!("  command at {}: {k} {detail}", c.pos));
                }
            }
        }
    }
    lines.push(format!(
        "{} commands after the edit: {new} new or edited, {reused} reused, {invalidated} invalidated",
        after.len()
    ));
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    for (w, n) in why {
        lines.push(format!("  {n:6}  {w}"));
    }
    (lines, [new, reused, invalidated])
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &[])?;
    args.check(&["verbose"])?;
    let [before, after] = args.positional.as_slice() else {
        return Err(format!("usage:\n{USAGE}"));
    };
    let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
    let a = parse(before, &read(before)?)?;
    let b = parse(after, &read(after)?)?;
    for line in report(&a, &b, args.has("verbose")).0 {
        println!("{line}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR95: a command whose reads all see what they saw is reused, one whose read changed
    /// is invalidated by that read, and a command with new syntax is new.
    #[test]
    fn record_report_sorts_commands() {
        let before = r#"{"pos": 0, "syntax": "a", "reads": [["const Nat", "1"]]}
{"pos": 10, "syntax": "b", "reads": [["const f", "2"], ["ext simp", "3"]]}"#;
        let after = r#"{"pos": 0, "syntax": "a", "reads": [["const Nat", "1"]]}
{"pos": 10, "syntax": "b", "reads": [["const f", "9"]]}
{"pos": 20, "syntax": "c", "reads": []}"#;
        let (lines, counts) = report(
            &parse("before", before).unwrap(),
            &parse("after", after).unwrap(),
            true,
        );
        assert_eq!(counts, [1, 1, 1]);
        assert!(
            lines
                .iter()
                .any(|l| l.contains("command at 10: const f changed"))
        );
        assert!(lines.iter().any(|l| l.ends_with("const changed")));
    }
}

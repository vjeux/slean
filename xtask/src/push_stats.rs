//! `cargo xtask push-stats [--since MINUTES]`: where the landing time went (spec 004 FR13; the
//! coordinator, Dec 10: "only 709 lines landed last hour"). From the push-log (`origin/push-log`)
//! and main's history: each landing's lock wait and hold, the files it changed, and whether the
//! retry of a push landing right after it was slow (a global file or a generator's sources on
//! both sides, the retries that reserve the lock), and why.

use std::path::Path;

pub const USAGE: &str = "  push-stats [--since MINUTES]
      Each landing of the last MINUTES (default 60) from origin/push-log: holder, lock wait and
      hold, files changed, and whether the next landing's retry over it was slow (a global file
      or a generator's sources on both sides: those reserve the lock) and why; totals per holder.
";

/// One push-log line: (unix time, holder, waited s, held s, landed commit).
pub fn parse_log_line(time: u64, subject: &str) -> Option<(u64, String, u64, u64, String)> {
    let rest = subject.strip_prefix("push-log: ")?;
    let (holder, rest) = rest.split_once(" waited ")?;
    let (waited, rest) = rest.split_once(" s held ")?;
    let (held, commit) = rest.split_once(" s ")?;
    Some((
        time,
        holder.trim().to_string(),
        waited.trim().parse().ok()?,
        held.trim().parse().ok()?,
        commit.trim().to_string(),
    ))
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    crate::push::git_out(dir, args)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let since: u64 = args
        .iter()
        .position(|a| a == "--since")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(60);
    let dir = crate::util::repo_root();
    git(
        &dir,
        &[
            "fetch",
            "-q",
            "origin",
            "refs/heads/push-log:refs/remotes/origin/push-log",
        ],
    )?;
    git(&dir, &["fetch", "-q", "origin", "main"])?;
    let log = git(
        &dir,
        &[
            "log",
            &format!("--since={since} minutes ago"),
            "--reverse",
            "--format=%ct %s",
            "origin/push-log",
        ],
    )?;
    // Reservations (`push-reserve: <holder> held a lock reservation N s (…)`).
    let reservations: Vec<(String, u64, String)> = log
        .lines()
        .filter_map(|l| {
            let rest = l.split_once("push-reserve: ")?.1;
            let (holder, rest) = rest.split_once(" held a lock reservation ")?;
            let (secs, how) = rest.split_once(" s ")?;
            Some((
                holder.to_string(),
                secs.parse().ok()?,
                how.trim_matches(['(', ')']).to_string(),
            ))
        })
        .collect();
    let rows: Vec<(u64, String, u64, u64, String)> = log
        .lines()
        .filter_map(|l| {
            let (t, s) = l.split_once(' ')?;
            parse_log_line(t.parse().ok()?, s)
        })
        .collect();
    let gens = crate::gen_check::generators(&dir);
    let graph = crate::prepush::crate_graph()?;
    // The files each landing changed: its commit against the previous landing's (or its parent).
    let mut prev_files: Vec<String> = vec![];
    let mut prev_commit: Option<String> = None;
    let (mut total_wait, mut total_held, mut slow) = (0u64, 0u64, 0usize);
    let mut reasons: std::collections::BTreeMap<String, usize> = Default::default();
    let mut per: std::collections::BTreeMap<String, (usize, u64)> = Default::default();
    println!(
        "| time | holder | waited s | held s | files | slow retry over the previous landing |"
    );
    println!("|---|---|--:|--:|--:|---|");
    for (t, holder, waited, held, commit) in &rows {
        let base = prev_commit.clone().unwrap_or_else(|| format!("{commit}~1"));
        let files: Vec<String> = git(&dir, &["diff", "--name-only", &format!("{base}..{commit}")])
            .unwrap_or_default()
            .lines()
            .map(String::from)
            .collect();
        let why = if prev_commit.is_some() {
            let inc: Vec<&str> = prev_files.iter().map(|s| s.as_str()).collect();
            let ours: Vec<&str> = files.iter().map(|s| s.as_str()).collect();
            crate::prepush::retry_build_reason(&inc, &ours, &graph, &gens)
                .filter(|w| crate::push::reserves(w, &files))
        } else {
            None
        };
        if let Some(w) = &why {
            slow += 1;
            // The reason without crate names, for the tally.
            let key = if w.ends_with(" changed") {
                w.clone()
            } else {
                w.split(" generator's").next().unwrap_or(w).to_string()
            };
            *reasons.entry(key).or_default() += 1;
        }
        total_wait += waited;
        total_held += held;
        let e = per
            .entry(holder.split(" [").next().unwrap_or(holder).to_string())
            .or_default();
        e.0 += 1;
        e.1 += waited;
        let hhmm = git(
            &dir,
            &[
                "log",
                "-1",
                "--format=%cd",
                "--date=format:%H:%M",
                &format!("{commit}"),
            ],
        )
        .unwrap_or_else(|_| t.to_string());
        println!(
            "| {hhmm} | {holder} | {waited} | {held} | {} | {} |",
            files.len(),
            why.as_deref().unwrap_or("")
        );
        prev_files = files;
        prev_commit = Some(commit.clone());
    }
    println!(
        "\n{} landing(s) in {since} min: lock waits {total_wait} s in all, holds {total_held} s; {slow} landing(s) whose retry over the previous one was slow (reserving):",
        rows.len()
    );
    for (r, n) in &reasons {
        println!("- {n}× {r}");
    }
    println!(
        "\n{} lock reservation(s), {} s reserved in all:",
        reservations.len(),
        reservations.iter().map(|r| r.1).sum::<u64>()
    );
    for (h, s, how) in &reservations {
        println!("- {h}: {s} s ({how})");
    }
    println!("\n| holder | landings | waited s |\n|---|--:|--:|");
    for (h, (n, w)) in &per {
        println!("| {h} | {n} | {w} |");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: push-log lines parse into holder, wait, hold and commit.
    #[test]
    fn push_log_lines_parse() {
        assert_eq!(
            parse_log_line(
                5,
                "push-log: tactic-do [ffd5ce32] waited 2115 s held 3 s ba46bb4888b9"
            ),
            Some((
                5,
                "tactic-do [ffd5ce32]".to_string(),
                2115,
                3,
                "ba46bb4888b9".to_string()
            ))
        );
        assert_eq!(parse_log_line(5, "something else"), None);
    }
}

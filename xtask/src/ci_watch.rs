//! `cargo xtask ci-watch`: CI failures on main reach the committer (spec 004 FR1). Lists the CI
//! runs of main (`gh run list`), finds where main went from green to red, and for each such
//! transition prints the failing jobs, steps and tests (`gh run view --log-failed`) with the
//! commits pushed since the last green run, whose owners fix forward or revert. batch-check
//! runs it after every landed batch; the oracle relays what it prints.

use std::process::Command;

pub const USAGE: &str = "  ci-watch [--limit N] [--all]
      spec 004 FR1: the CI runs of main (gh run list, the last N, default 100): every place main
      went from green to red, with the failing jobs, steps and tests and the commits since the
      last green run (their owners fix forward or revert), and whether main is red now. --all
      prints transitions already reported (state in <oracle work>/ci-watch.json). Needs `gh`
      with network access.
";

/// One CI run of main.
#[derive(Clone, Debug, PartialEq)]
pub struct Run {
    pub id: u64,
    pub sha: String,
    pub title: String,
    pub created: String,
    /// "success", "failure", "" (still running), …
    pub conclusion: String,
    pub url: String,
}

/// The runs in `gh run list --json databaseId,headSha,conclusion,displayTitle,createdAt,url`
/// output, oldest first.
pub fn parse_runs(json: &str) -> Vec<Run> {
    let v: serde_json::Value = serde_json::from_str(json).unwrap_or_default();
    let mut runs: Vec<Run> = v
        .as_array()
        .into_iter()
        .flatten()
        .map(|r| Run {
            id: r["databaseId"].as_u64().unwrap_or(0),
            sha: r["headSha"].as_str().unwrap_or("").to_string(),
            title: r["displayTitle"].as_str().unwrap_or("").to_string(),
            created: r["createdAt"].as_str().unwrap_or("").to_string(),
            conclusion: r["conclusion"].as_str().unwrap_or("").to_string(),
            url: r["url"].as_str().unwrap_or("").to_string(),
        })
        .collect();
    runs.sort_by(|a, b| a.created.cmp(&b.created));
    runs
}

/// Where main went red: each failed run whose previous finished run succeeded, with that green
/// run (None when the window starts red). Runs still in progress or cancelled are skipped.
pub fn red_transitions(runs: &[Run]) -> Vec<(Option<&Run>, &Run)> {
    let finished: Vec<&Run> = runs
        .iter()
        .filter(|r| r.conclusion == "success" || r.conclusion == "failure")
        .collect();
    let mut out = vec![];
    for (i, r) in finished.iter().enumerate() {
        if r.conclusion != "failure" {
            continue;
        }
        match i.checked_sub(1).map(|j| finished[j]) {
            Some(prev) if prev.conclusion == "success" => out.push((Some(prev), *r)),
            None => out.push((None, *r)),
            _ => {}
        }
    }
    out
}

/// Adds every finished run of `runs` to `seen` (keeping the last 1,000): when the window slides,
/// an old failure whose green predecessor dropped out of it must not come back as a new
/// transition.
pub fn mark_seen(runs: &[Run], seen: &mut Vec<u64>) {
    for r in runs
        .iter()
        .filter(|r| r.conclusion == "success" || r.conclusion == "failure")
    {
        if !seen.contains(&r.id) {
            seen.push(r.id);
        }
    }
    let excess = seen.len().saturating_sub(1000);
    seen.drain(..excess);
}

/// The lines of a failed log worth showing: failing tests, panics, compile errors, a rustfmt
/// diff's file names.
pub fn failure_lines(log: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for l in log.lines() {
        // `gh run view --log-failed` prefixes each line with the job, the step and a timestamp.
        let text = l.rsplit('\t').next().unwrap_or(l);
        let text = match text.split_once("Z ") {
            Some((ts, rest)) if ts.len() >= 20 && ts.as_bytes()[4] == b'-' => rest,
            _ => text,
        };
        let keep = (text.starts_with("test ") && text.ends_with("FAILED"))
            || text.contains("panicked at")
            || text.starts_with("error[")
            || text.starts_with("error: ")
            || text.starts_with("Diff in ");
        if keep && !out.iter().any(|o| o == text) {
            out.push(text.chars().take(240).collect());
        }
    }
    out
}

fn gh(args: &[&str]) -> Result<String, String> {
    let o = Command::new("gh")
        .args(args)
        .output()
        .map_err(|e| format!("gh {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "gh {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).to_string())
}

const REPO: &str = slean_pack::cdn::SLEAN_REPO;

/// What ci-watch found: the report lines, and whether main's latest finished run failed.
pub struct Watch {
    pub lines: Vec<String>,
    pub red_now: bool,
    pub new_transitions: usize,
}

/// Lists main's CI runs and reports the red transitions whose failed run is not in `reported`
/// (the finished runs seen before), and adds every finished run it sees to it.
pub fn watch(limit: usize, reported: &mut Vec<u64>, all: bool) -> Result<Watch, String> {
    let json = gh(&[
        "run",
        "list",
        "--repo",
        REPO,
        "--branch",
        "main",
        "--workflow",
        "ci.yml",
        "--limit",
        &limit.to_string(),
        "--json",
        "databaseId,headSha,conclusion,displayTitle,createdAt,url",
    ])?;
    let runs = parse_runs(&json);
    let mut lines = vec![];
    let mut new_transitions = 0;
    for (green, red) in red_transitions(&runs) {
        if reported.contains(&red.id) && !all {
            continue;
        }
        new_transitions += 1;
        lines.push(format!(
            "CI went red at {} ({}, {}): {}",
            &red.sha[..red.sha.len().min(12)],
            red.created,
            red.url,
            red.title
        ));
        let log = gh(&[
            "run",
            "view",
            &red.id.to_string(),
            "--repo",
            REPO,
            "--log-failed",
        ])
        .unwrap_or_default();
        for f in failure_lines(&log).into_iter().take(12) {
            lines.push(format!("  failure: {f}"));
        }
        // The commits since the last green run: one of them broke main.
        if let Some(g) = green {
            let range = format!("{}..{}", g.sha, red.sha);
            let o = Command::new("git")
                .args(["log", "--format=%h %s", &range])
                .current_dir(crate::util::repo_root())
                .output()
                .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
                .unwrap_or_default();
            for c in o.lines().take(15) {
                lines.push(format!(
                    "  commit since green {}: {}",
                    &g.sha[..12.min(g.sha.len())],
                    c.chars().take(160).collect::<String>()
                ));
            }
        }
        if !reported.contains(&red.id) {
            reported.push(red.id);
        }
    }
    mark_seen(&runs, reported);
    let red_now = runs
        .iter()
        .rev()
        .find(|r| r.conclusion == "success" || r.conclusion == "failure")
        .is_some_and(|r| r.conclusion == "failure");
    Ok(Watch {
        lines,
        red_now,
        new_transitions,
    })
}

fn state_file() -> std::path::PathBuf {
    crate::oracle::work_dir(None).join("ci-watch.json")
}

/// The red transitions already reported (run ids).
pub fn load_reported() -> Vec<u64> {
    std::fs::read_to_string(state_file())
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .and_then(|v| {
            v["reported"]
                .as_array()
                .map(|a| a.iter().filter_map(|x| x.as_u64()).collect())
        })
        .unwrap_or_default()
}

pub fn save_reported(reported: &[u64]) -> Result<(), String> {
    let f = state_file();
    if let Some(d) = f.parent() {
        std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }
    std::fs::write(&f, serde_json::json!({ "reported": reported }).to_string())
        .map_err(|e| format!("{}: {e}", f.display()))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let limit = args
        .iter()
        .position(|a| a == "--limit")
        .and_then(|i| args.get(i + 1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(100);
    let mut reported = load_reported();
    let w = watch(limit, &mut reported, args.iter().any(|a| a == "--all"))?;
    for l in &w.lines {
        println!("{l}");
    }
    println!(
        "ci-watch: {} new red transition(s); main is {} now",
        w.new_transitions,
        if w.red_now { "RED" } else { "green" }
    );
    save_reported(&reported)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR1: main's CI runs, oldest first; a failure after a success is where main went
    /// red (reported with the green run before it), failures after a failure are not new, and
    /// runs in progress don't count.
    #[test]
    fn ci_reports_where_main_went_red() {
        let json = r#"[
            {"databaseId":4,"headSha":"dddd","conclusion":"","displayTitle":"d","createdAt":"2026-12-09T04:00:00Z","url":"u4"},
            {"databaseId":3,"headSha":"cccc","conclusion":"failure","displayTitle":"c","createdAt":"2026-12-09T03:00:00Z","url":"u3"},
            {"databaseId":2,"headSha":"bbbb","conclusion":"failure","displayTitle":"b","createdAt":"2026-12-09T02:00:00Z","url":"u2"},
            {"databaseId":1,"headSha":"aaaa","conclusion":"success","displayTitle":"a","createdAt":"2026-12-09T01:00:00Z","url":"u1"},
            {"databaseId":5,"headSha":"eeee","conclusion":"success","displayTitle":"e","createdAt":"2026-12-09T05:00:00Z","url":"u5"},
            {"databaseId":6,"headSha":"ffff","conclusion":"failure","displayTitle":"f","createdAt":"2026-12-09T06:00:00Z","url":"u6"}
        ]"#;
        let runs = parse_runs(json);
        assert_eq!(runs.first().unwrap().id, 1);
        let t = red_transitions(&runs);
        let ids: Vec<(Option<u64>, u64)> = t.iter().map(|(g, r)| (g.map(|g| g.id), r.id)).collect();
        assert_eq!(ids, vec![(Some(1), 2), (Some(5), 6)]);
        // Once seen, a failure does not come back when the window drops its green predecessor.
        let mut seen = vec![];
        mark_seen(&runs, &mut seen);
        let later = parse_runs(&json.replace(r#"{"databaseId":1,"headSha":"aaaa","conclusion":"success","displayTitle":"a","createdAt":"2026-12-09T01:00:00Z","url":"u1"},"#, ""));
        assert_eq!(later.len(), runs.len() - 1);
        // Without the seen list, run 2 would now open the window red: a transition.
        assert_eq!(red_transitions(&later)[0].1.id, 2);
        let fresh: Vec<u64> = red_transitions(&later)
            .iter()
            .filter(|(_, r)| !seen.contains(&r.id))
            .map(|(_, r)| r.id)
            .collect();
        assert!(fresh.is_empty(), "{fresh:?}");
        assert!(
            !seen.contains(&4),
            "a run still in progress is not seen yet"
        );
        let log = "check\tRun cargo test --workspace\t2026-12-09T06:15:32.9239162Z test transformers_and_abbreviations_get_handles ... FAILED\ncheck\tRun cargo test --workspace\t2026-12-09T06:16:44.7219353Z thread '<unnamed>' (7542) panicked at engines/slean-term/src/chunked.rs:162:9:\ncheck\tx\t2026-12-09T06:16:44.8615617Z test result: FAILED. 1 passed; 1 failed\n";
        assert_eq!(
            failure_lines(log),
            vec![
                "test transformers_and_abbreviations_get_handles ... FAILED".to_string(),
                "thread '<unnamed>' (7542) panicked at engines/slean-term/src/chunked.rs:162:9:"
                    .to_string()
            ]
        );
    }
}

//! `cargo xtask post-merge`: one cycle of the exhaustive suites on `main` after landing (spec
//! 004 FR6 / DEC-6: the merge gate stays within 5 minutes, so every lean-tests item, Mathlib and
//! the rest run continuously on main instead; a failure is bisected to its commit, whose owner
//! fixes forward or reverts).

use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  post-merge [--mathlib-hours H] [--no-bisect]
      One post-merge cycle on origin/main (spec 004 FR6, DEC-6), in this tree: fetches, checks out
      main, builds the toolchain (incremental), runs every lean-tests item (`oracle lean-tests
      --landing-gate --full-corpus`: the standing declines only, the selftests, startup). Failures
      the last green commit passed are bisected over the commits between them (each candidate
      rebuilt, only the failing tests rerun) and the first failing commit is printed. Every H
      hours (default 4) it also runs mathlib-modules --strict. Exits 1 on new failures. State in
      ~/.cache/slean/post-merge.json; a cycle on an unchanged main does nothing.
";

#[derive(Default, serde::Serialize, serde::Deserialize)]
struct State {
    last_run: Option<String>,
    last_green: Option<String>,
    failing: Vec<String>,
    last_mathlib_unix: u64,
}

fn state_path() -> std::path::PathBuf {
    std::path::PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
        .join(".cache/slean/post-merge.json")
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn xtask(root: &Path, args: &[&str]) -> Result<bool, String> {
    let st = Command::new("cargo")
        .arg("xtask")
        .args(args)
        .current_dir(root)
        .status()
        .map_err(|e| format!("cargo xtask {}: {e}", args.join(" ")))?;
    Ok(st.success())
}

/// Checks out `rev` (detached; generated and build outputs stay) and builds its toolchain.
fn build(root: &Path, rev: &str) -> Result<bool, String> {
    git(root, &["checkout", "-q", "-f", "--detach", rev])?;
    git(root, &["clean", "-fdq", "--", "crates", "xtask", "specs"])?;
    Ok(xtask(root, &["stdlib"])? && xtask(root, &["slean"])?)
}

/// The failing items of the latest plain landing-gate report (fail, timeout or error).
fn failing_items(work: &Path, report: &str) -> Vec<String> {
    let text = std::fs::read_to_string(work.join("reports").join(report)).unwrap_or_default();
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    failing_in(&v)
}

/// The failing items of a report's JSON.
pub fn failing_in(v: &serde_json::Value) -> Vec<String> {
    v["results"]
        .as_array()
        .map(|xs| {
            xs.iter()
                .filter(|x| matches!(x["status"].as_str(), Some("fail" | "timeout" | "error")))
                .filter_map(|x| x["id"].as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default()
}

/// The failures not failing at the last run (new since then).
pub fn new_failures(now: &[String], before: &[String]) -> Vec<String> {
    now.iter()
        .filter(|x| !before.contains(x))
        .cloned()
        .collect()
}

/// The first bad commit of `commits` (oldest first, all after a good commit, the last bad):
/// `bad(i)` tests the i-th; at most log2(n) tests.
pub fn first_bad(
    n: usize,
    mut bad: impl FnMut(usize) -> Result<bool, String>,
) -> Result<usize, String> {
    let (mut lo, mut hi) = (0usize, n - 1);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if bad(mid)? {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(hi)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = crate::util::repo_root();
    let work = crate::oracle::work_dir(None);
    let hours: u64 = args
        .iter()
        .position(|a| a == "--mathlib-hours")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(4);
    let mut state: State = std::fs::read_to_string(state_path())
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default();
    git(&root, &["fetch", "-q", "origin"])?;
    let head = git(&root, &["rev-parse", "--short=9", "origin/main"])?;
    if state.last_run.as_deref() == Some(head.as_str()) {
        println!("post-merge: main is still {head}; nothing to run");
        return Ok(());
    }
    let t0 = std::time::Instant::now();
    let save = |s: &State| {
        if let Some(d) = state_path().parent() {
            let _ = std::fs::create_dir_all(d);
        }
        let _ = std::fs::write(
            state_path(),
            serde_json::to_string_pretty(s).unwrap_or_default(),
        );
    };
    if !build(&root, &head)? {
        state.last_run = Some(head.clone());
        save(&state);
        return Err(format!("post-merge: main {head} does not build"));
    }
    let ok = xtask(
        &root,
        &["oracle", "lean-tests", "--landing-gate", "--full-corpus"],
    )?;
    let failing = failing_items(&work, "lean-tests-gate-plain.json");
    let fresh = new_failures(&failing, &state.failing);
    println!(
        "post-merge: {head}: lean-tests {} ({} failing, {} new) in {} s",
        if ok { "PASS" } else { "FAIL" },
        failing.len(),
        fresh.len(),
        t0.elapsed().as_secs()
    );
    let mut culprit = None;
    if !fresh.is_empty()
        && !args.iter().any(|a| a == "--no-bisect")
        && let Some(green) = state.last_green.clone()
    {
        let list = git(
            &root,
            &[
                "rev-list",
                "--reverse",
                "--first-parent",
                &format!("{green}..{head}"),
            ],
        )?;
        let commits: Vec<String> = list.lines().map(String::from).collect();
        if commits.len() > 1 {
            let mut filters: Vec<String> = vec!["oracle".into(), "lean-tests".into()];
            for id in &fresh {
                filters.push("--filter".into());
                filters.push(id.clone());
            }
            let i = first_bad(commits.len(), |i| {
                let c = &commits[i];
                if !build(&root, c)? {
                    return Ok(true);
                }
                let f: Vec<&str> = filters.iter().map(String::as_str).collect();
                let pass = xtask(&root, &f)?;
                println!(
                    "post-merge: bisect {c}: {}",
                    if pass { "good" } else { "bad" }
                );
                Ok(!pass)
            })?;
            culprit = Some(commits[i].clone());
            // Back to main's head for the next cycle and anyone using the toolchain.
            let _ = build(&root, &head);
        } else if let Some(c) = commits.first() {
            culprit = Some(c.clone());
        }
    }
    if let Some(c) = &culprit {
        let subject = git(&root, &["log", "-1", "--format=%h %an: %s", c]).unwrap_or_default();
        println!("post-merge: CULPRIT {subject}");
        for id in fresh.iter().take(20) {
            println!("post-merge: new failure {id}");
        }
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    if now.saturating_sub(state.last_mathlib_unix) >= hours * 3600 {
        let t = std::time::Instant::now();
        let mm = xtask(
            &root,
            &["oracle", "mathlib-modules", "-j", "128", "--strict"],
        )?;
        println!(
            "post-merge: {head}: mathlib-modules {} in {} s",
            if mm { "PASS" } else { "FAIL" },
            t.elapsed().as_secs()
        );
        state.last_mathlib_unix = now;
    }
    state.last_run = Some(head.clone());
    if ok {
        state.last_green = Some(head.clone());
    }
    state.failing = failing;
    save(&state);
    if fresh.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "post-merge: {} new failure(s) at {head}",
            fresh.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: the bisection finds the first failing commit in log2 steps, for any
    /// position (positive control: the last commit, which is known bad).
    #[test]
    fn bisection_finds_the_first_failing_commit() {
        for n in 1..20 {
            for culprit in 0..n {
                let mut tests = 0;
                let i = first_bad(n, |i| {
                    tests += 1;
                    Ok(i >= culprit)
                })
                .unwrap();
                assert_eq!(i, culprit);
                assert!(tests <= 5, "{tests} tests for {n} commits");
            }
        }
    }

    /// spec 004 FR6: only failures the last run did not have are new; a report's failing items
    /// are its fail, timeout and error items.
    #[test]
    fn only_new_failures_are_bisected() {
        let v: serde_json::Value = serde_json::from_str(
            r#"{"results":[{"id":"a","status":"pass"},{"id":"b","status":"fail"},{"id":"c","status":"timeout"},{"id":"d","status":"declined"}]}"#,
        )
        .unwrap();
        let now = failing_in(&v);
        assert_eq!(now, vec!["b".to_string(), "c".to_string()]);
        assert_eq!(
            new_failures(&now, &["b".to_string()]),
            vec!["c".to_string()]
        );
    }
}

//! `cargo xtask pre-push`: the checks every push must pass, run on exactly what would be
//! pushed. The rule (Dec 8): before every push, rebase on the latest `main` and build the whole
//! workspace on the rebased tree; a push that breaks the build is fixed by its author within
//! minutes. CI runs the same build after the push; this catches it before.

use crate::util::{Args, repo_root};
use std::process::Command;

pub const USAGE: &str = "  pre-push [--tests] [--no-fetch]
      The checks before every push to main, on the committed tree: fetches origin, requires
      HEAD to contain origin/main (rebased) and no uncommitted changes to tracked files, then
      `cargo fmt --all --check`, `cargo build --workspace --all-targets` and `cargo xtask
      spec-check --base origin/main` and `cargo xtask unsafe-report --check` (what CI runs).
      --tests also runs the tests of every crate the unpushed commits touch.
";

fn git(args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(repo_root())
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn cargo(args: &[&str]) -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    eprintln!("pre-push: cargo {}", args.join(" "));
    let t = std::time::Instant::now();
    let status = Command::new(&cargo)
        .args(args)
        .current_dir(repo_root())
        .status()
        .map_err(|e| format!("cargo {}: {e}", args.join(" ")))?;
    if !status.success() {
        return Err(format!(
            "`cargo {}` failed: fix it before pushing",
            args.join(" ")
        ));
    }
    eprintln!("pre-push: ok in {:.0} s", t.elapsed().as_secs_f64());
    Ok(())
}

/// The workspace packages whose directory holds one of `files` (paths relative to the root).
fn touched_packages(files: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for f in files {
        let mut parts = f.split('/');
        let pkg = match (parts.next(), parts.next()) {
            (Some("crates"), Some(name)) => name.to_string(),
            (Some("xtask"), _) => "xtask".to_string(),
            _ => continue,
        };
        if repo_root()
            .join(if pkg == "xtask" {
                "xtask".to_string()
            } else {
                format!("crates/{pkg}")
            })
            .join("Cargo.toml")
            .is_file()
            && !out.contains(&pkg)
        {
            out.push(pkg);
        }
    }
    out
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &[])?;
    if !args.has("no-fetch") {
        git(&["fetch", "-q", "origin", "main"])?;
    }
    let head = git(&["rev-parse", "--short=12", "HEAD"])?;
    let main = git(&["rev-parse", "--short=12", "origin/main"])?;
    if git(&["merge-base", "--is-ancestor", "origin/main", "HEAD"]).is_err() {
        return Err(format!(
            "HEAD ({head}) does not contain origin/main ({main}): rebase first (`git pull --rebase origin main`), then rerun"
        ));
    }
    clean_index(&git(&["status", "--porcelain", "--untracked-files=no"])?)?;
    let untracked = git(&["status", "--porcelain", "--untracked-files=all"])?;
    let stray: Vec<&str> = untracked
        .lines()
        .filter_map(|l| l.strip_prefix("?? "))
        .filter(|p| p.ends_with(".rs") || p.ends_with("Cargo.toml"))
        .collect();
    if !stray.is_empty() {
        eprintln!(
            "pre-push: warning: untracked Rust files are built if a module names them, but are not pushed: {}",
            stray.join(", ")
        );
    }
    let ahead = git(&["rev-list", "--count", "origin/main..HEAD"])?;
    eprintln!("pre-push: HEAD {head}, {ahead} commit(s) on origin/main {main}");
    cargo(&["fmt", "--all", "--check"])?;
    cargo(&["build", "--workspace", "--all-targets"])?;
    // specs/README.md "The check", against what main has now (a requirement or decision that
    // disappears, a citation that doesn't resolve): CI runs it too.
    eprintln!("pre-push: spec-check against origin/main");
    crate::specs::run(["--base".to_string(), "origin/main".to_string()].into_iter())?;
    // spec 003 FR1–FR3 (tier-3 forbid, unsafe budgets, the glue lint): CI runs it too.
    eprintln!("pre-push: unsafe-report --check");
    crate::unsafe_report::run(&["--check".to_string()])?;
    if args.has("tests") {
        let changed = git(&["diff", "--name-only", "origin/main..HEAD"])?;
        let files: Vec<&str> = changed.lines().collect();
        let pkgs = touched_packages(&files);
        if pkgs.is_empty() {
            eprintln!("pre-push: no crate touched, no tests to run");
        } else {
            let mut a = vec!["test".to_string()];
            for p in &pkgs {
                a.push("-p".into());
                a.push(p.clone());
            }
            cargo(&a.iter().map(|s| s.as_str()).collect::<Vec<_>>())?;
        }
    }
    println!("pre-push: OK, {ahead} commit(s) ({head}) ready to push onto origin/main {main}");
    Ok(())
}

/// Refuses uncommitted changes to tracked files, staged or not (`git status --porcelain` output):
/// the build must be of what is pushed (spec 004 FR12: on Dec 8 a bare `git commit` took a
/// pre-staged `git mv` along with an unrelated fix and broke main).
fn clean_index(porcelain: &str) -> Result<(), String> {
    if porcelain.trim().is_empty() {
        return Ok(());
    }
    Err(format!(
        "uncommitted changes to tracked files (the build must be of what you push; commit or stash them):\n{porcelain}"
    ))
}

#[cfg(test)]
mod tests {
    use super::clean_index;

    /// spec 004 FR12: staged-only and unstaged changes to tracked files are both refused.
    #[test]
    fn pre_push_refuses_a_staged_index() {
        assert!(clean_index("").is_ok());
        assert!(clean_index("R  crates/a/src/x.rs -> crates/b/src/x.rs\n").is_err());
        assert!(clean_index(" M Cargo.lock\n").is_err());
    }
}

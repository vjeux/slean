//! `cargo xtask pre-push`: the checks every push must pass, run on exactly what would be
//! pushed. The rule (Dec 8): before every push, rebase on the latest `main` and build the whole
//! workspace on the rebased tree; a push that breaks the build is fixed by its author within
//! minutes. CI runs the same build after the push; this catches it before.

use crate::util::{Args, repo_root};
use std::process::Command;

pub const USAGE: &str = "  pre-push [--tests] [--no-fetch] [--retry-incoming OLD..NEW]
      The checks before every push to main, on the committed tree: fetches origin, requires
      HEAD to contain origin/main (rebased), no uncommitted changes to tracked files and no
      untracked Rust files, then `cargo fmt --all --check`, `cargo xtask gen-check` (the generated
      sources the pushed commits touch, regenerated and compared), `cargo build --workspace
      --all-targets`, `cargo xtask spec-check` and `cargo xtask unsafe-report --check` (what CI
      runs).
      --tests also runs the tests of every crate the unpushed commits touch. --retry-incoming
      (`cargo xtask push`'s retry after a clean rebase): gen-check only reruns the generators both
      the pushed and the incoming commits touch, and no tests.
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
    let args = Args::parse(args, &["retry-incoming"])?;
    // `cargo xtask push`'s retry after a clean rebase: the full checks passed on the previous
    // base; rerun only what the incoming commits (RANGE) can affect.
    let incoming = args.value("retry-incoming").map(String::from);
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
    // spec 004 FR12: an untracked Rust file is built when a module names it, but not pushed: a
    // clean checkout of the push would not build.
    let stray = untracked_sources(&untracked);
    if !stray.is_empty() {
        return Err(format!(
            "untracked Rust files are built when a module names them but would not be pushed: {} (commit, delete or ignore them)",
            stray.join(", ")
        ));
    }
    let ahead = git(&["rev-list", "--count", "origin/main..HEAD"])?;
    eprintln!("pre-push: HEAD {head}, {ahead} commit(s) on origin/main {main}");
    cargo(&["fmt", "--all", "--check"])?;
    // spec 004 FR1: the generated sources the pushed commits touch (inputs or outputs) match
    // their generators.
    match &incoming {
        None => crate::gen_check::check("origin/main", false)?,
        Some(range) => crate::gen_check::check_retry("origin/main", range)?,
    }
    cargo(&["build", "--workspace", "--all-targets"])?;
    // specs/README.md "The check" (a citation that doesn't resolve, an Active spec with an
    // open requirement): CI runs it too.
    eprintln!("pre-push: spec-check");
    crate::specs::run(std::iter::empty())?;
    // spec 003 FR1–FR3 (tier-3 forbid, unsafe budgets, the glue lint): CI runs it too.
    eprintln!("pre-push: unsafe-report --check");
    crate::unsafe_report::run(&["--check".to_string()])?;
    if args.has("tests") && incoming.is_none() {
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

/// The untracked Rust sources and manifests in `git status --porcelain --untracked-files=all`
/// output: built when a module or the workspace names them, but not part of the push.
fn untracked_sources(porcelain: &str) -> Vec<&str> {
    porcelain
        .lines()
        .filter_map(|l| l.strip_prefix("?? "))
        .filter(|p| p.ends_with(".rs") || p.ends_with("Cargo.toml"))
        .collect()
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
    use super::{clean_index, untracked_sources};

    /// spec 004 FR12: untracked Rust sources (built when a module names them, never pushed) are
    /// refused; other untracked files are not.
    #[test]
    fn pre_push_refuses_untracked_rust_sources() {
        assert_eq!(
            untracked_sources(
                "?? crates/lean-calls/src/lean/data/name_map.rs\n?? notes.txt\n M x.rs\n"
            ),
            vec!["crates/lean-calls/src/lean/data/name_map.rs"]
        );
        assert!(untracked_sources("?? perf/out.json\n").is_empty());
    }

    /// spec 004 FR12: staged-only and unstaged changes to tracked files are both refused.
    #[test]
    fn pre_push_refuses_a_staged_index() {
        assert!(clean_index("").is_ok());
        assert!(clean_index("R  crates/a/src/x.rs -> crates/b/src/x.rs\n").is_err());
        assert!(clean_index(" M Cargo.lock\n").is_err());
    }
}

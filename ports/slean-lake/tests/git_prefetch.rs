//! spec 031 FR63: a load's git queries, started for every Git dependency at once. The module is
//! std only and included here on its own, so this test needs no Lean runtime.

#[path = "../src/util/git_prefetch.rs"]
mod git_prefetch;

use git_prefetch::{Answer, HEAD, NO_DIFF, REMOTE_URL};
use std::path::{Path, PathBuf};

fn git(dir: &Path, args: &[&str]) -> Option<String> {
    let o = std::process::Command::new("git")
        .args([
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .current_dir(dir)
        .stdin(std::process::Stdio::null())
        .output()
        .ok()?;
    o.status
        .success()
        .then(|| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// A repository git made, with one commit; `None` without git.
fn repo(name: &str) -> Option<PathBuf> {
    let r = std::env::temp_dir().join(format!("slean-git-prefetch-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&r);
    std::fs::create_dir_all(&r).unwrap();
    git(&r, &["init", "-q"])?;
    std::fs::write(r.join("a.txt"), "a\n").unwrap();
    git(&r, &["add", "a.txt"])?;
    git(&r, &["commit", "-q", "-m", "a"])?;
    Some(r)
}

/// spec 031 FR63 (positive control): the started queries answer as git does: the origin's URL
/// (nothing without an origin), `HEAD`'s revision and whether the tree has local changes (both ways);
/// each answer is taken once, and none after git ran for anything else in the repository, or cloned anywhere.
#[test]
fn started_queries_answer_as_git_unless_git_ran_since() {
    let r = repo("answers").expect("a repository git made");
    git(
        &r,
        &["remote", "add", "origin", "https://example.com/x.git"],
    )
    .unwrap();
    git_prefetch::start([r.clone()]);
    assert_eq!(
        git_prefetch::take(&r, REMOTE_URL),
        Some(Answer::Captured(git(&r, REMOTE_URL)))
    );
    assert_eq!(
        git_prefetch::take(&r, REMOTE_URL),
        None,
        "an answer is taken once"
    );
    assert_eq!(
        git_prefetch::take(&r, HEAD),
        Some(Answer::Captured(git(&r, HEAD)))
    );
    assert_eq!(git_prefetch::take(&r, NO_DIFF), Some(Answer::Tested(true)));
    std::fs::write(r.join("a.txt"), "changed\n").unwrap();
    git(&r, &["remote", "remove", "origin"]).unwrap();
    git_prefetch::start([r.clone()]);
    assert_eq!(
        git_prefetch::take(&r, REMOTE_URL),
        Some(Answer::Captured(None)),
        "no origin"
    );
    assert_eq!(
        git_prefetch::take(&r, NO_DIFF),
        Some(Answer::Tested(false)),
        "local changes"
    );
    // spec 031 FR63: git running in the repository for anything else, or a clone anywhere, after
    // a query started leaves its answer unused; nothing answers what was not started, nor a
    // directory without `.git`. (One test: the started queries are the process's.)
    git(&r, &["checkout", "-q", "--", "a.txt"]).unwrap();
    git_prefetch::start([r.clone()]);
    git_prefetch::runs_in(&r, HEAD);
    assert!(
        git_prefetch::take(&r, HEAD).is_some(),
        "a query changes nothing"
    );
    git_prefetch::runs_in(&r, &["fetch"]);
    assert_eq!(git_prefetch::take(&r, REMOTE_URL), None);
    assert_eq!(git_prefetch::take(&r, NO_DIFF), None);
    git_prefetch::start([r.clone()]);
    git_prefetch::ran_anywhere();
    assert_eq!(git_prefetch::take(&r, NO_DIFF), None);
    git_prefetch::start([r.clone()]);
    assert_eq!(git_prefetch::take(&r, &["status"]), None);
    assert_eq!(git_prefetch::take(&r, NO_DIFF), Some(Answer::Tested(true)));
    let plain = r.join("plain");
    std::fs::create_dir_all(&plain).unwrap();
    git_prefetch::start([plain.clone()]);
    assert_eq!(git_prefetch::take(&plain, NO_DIFF), None);
    let _ = std::fs::remove_dir_all(&r);
}

//! spec 031 FR62: a repository's `HEAD` revision read from its `.git` directory. The module is std
//! only and included here on its own, so this test needs no Lean runtime.

#[path = "../src/util/git_native.rs"]
mod git_native;

use std::path::{Path, PathBuf};

fn scratch(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-git-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(d.join(".git/refs/heads")).unwrap();
    d
}

fn write(p: &Path, s: &str) {
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(p, s).unwrap();
}

const A: &str = "0123456789abcdef0123456789abcdef01234567";
const B: &str = "89abcdef0123456789abcdef0123456789abcdef";

/// spec 031 FR62: `HEAD` through a loose reference, a packed one (the loose one first), a chain
/// of symbolic references and a detached object name (SHA-1 or SHA-256); git answers (`None`)
/// for an unborn branch, a reference that is not an object name, a symbolic loop, a reference
/// outside `refs/`, a `.git` file, a linked worktree's directory and a directory without `.git`.
#[test]
#[cfg(target_os = "linux")]
fn head_is_read_from_plain_git_directories_only() {
    if git_native::moved_by_environment(
        std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned()),
    ) {
        return;
    }
    let r = scratch("refs");
    let g = r.join(".git");
    write(&g.join("HEAD"), "ref: refs/heads/main\n");
    assert_eq!(git_native::head(&r), None, "an unborn branch");
    write(
        &g.join("packed-refs"),
        &format!("# pack-refs with: peeled fully-peeled sorted \n{B} refs/heads/main\n^{A}\n"),
    );
    assert_eq!(
        git_native::head(&r).as_deref(),
        Some(B),
        "a packed reference"
    );
    write(&g.join("refs/heads/main"), &format!("{A}\n"));
    assert_eq!(
        git_native::head(&r).as_deref(),
        Some(A),
        "the loose reference first"
    );
    write(&g.join("HEAD"), "ref: refs/heads/alias\n");
    write(&g.join("refs/heads/alias"), "ref: refs/heads/main\n");
    assert_eq!(
        git_native::head(&r).as_deref(),
        Some(A),
        "a chain of symbolic references"
    );
    write(&g.join("refs/heads/alias"), "ref: refs/heads/alias\n");
    assert_eq!(git_native::head(&r), None, "a loop");
    write(&g.join("HEAD"), "ref: HEAD\n");
    assert_eq!(git_native::head(&r), None, "a reference outside refs/");
    write(&g.join("HEAD"), "ref: refs/../HEAD\n");
    assert_eq!(git_native::head(&r), None, "a reference escaping refs/");
    write(&g.join("HEAD"), &format!("{B}\n"));
    assert_eq!(git_native::head(&r).as_deref(), Some(B), "a detached HEAD");
    let sha256 = "ab".repeat(32);
    write(&g.join("HEAD"), &format!("{sha256}\n"));
    assert_eq!(
        git_native::head(&r).as_deref(),
        Some(sha256.as_str()),
        "SHA-256"
    );
    write(&g.join("HEAD"), "ABCDEF\n");
    assert_eq!(git_native::head(&r), None, "not an object name");
    write(&g.join("HEAD"), &format!("{A}\n"));
    write(&g.join("commondir"), "../..\n");
    assert_eq!(git_native::head(&r), None, "a linked worktree's directory");
    let _ = std::fs::remove_dir_all(&r);
    let f = scratch("file");
    std::fs::remove_dir_all(f.join(".git")).unwrap();
    write(&f.join(".git"), "gitdir: /elsewhere\n");
    assert_eq!(git_native::head(&f), None, "a .git file");
    std::fs::remove_file(f.join(".git")).unwrap();
    assert_eq!(git_native::head(&f), None, "no .git: git would look above");
    let _ = std::fs::remove_dir_all(&f);
}

/// spec 031 FR62: the variables that move the repository, its references or git's configuration
/// send `HEAD` to git; the others do not.
#[test]
fn variables_moving_the_repository_send_head_to_git() {
    let moved = |n: &str| git_native::moved_by_environment([n.to_string()]);
    for n in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_COMMON_DIR",
        "GIT_NAMESPACE",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_GLOBAL",
        "GIT_CONFIG_COUNT",
        "GIT_TEST_ASSUME_DIFFERENT_OWNER",
    ] {
        assert!(moved(n), "{n}");
    }
    for n in [
        "GIT_PAGER",
        "GIT_TERMINAL_PROMPT",
        "GIT_CEILING_DIRECTORIES",
        "GIT_TRACE",
        "GIT_SSH_COMMAND",
        "HOME",
    ] {
        assert!(!moved(n), "{n}");
    }
}

/// spec 031 FR62 (positive control): in a repository git made, with a branch commit, a packed
/// branch and a detached `HEAD`, the revision read is what `git rev-parse --verify
/// --end-of-options HEAD` prints. Skipped without git.
#[test]
#[cfg(target_os = "linux")]
fn head_is_what_git_prints() {
    if git_native::moved_by_environment(
        std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned()),
    ) {
        return;
    }
    let git = |dir: &Path, args: &[&str]| -> Option<String> {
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
            .output()
            .ok()?;
        o.status
            .success()
            .then(|| String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let r = std::env::temp_dir().join(format!("slean-git-native-real-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&r);
    std::fs::create_dir_all(&r).unwrap();
    if git(&r, &["init", "-q"]).is_none() {
        return;
    }
    let rev = |r: &Path| git(r, &["rev-parse", "--verify", "--end-of-options", "HEAD"]);
    write(&r.join("a.txt"), "a\n");
    git(&r, &["add", "a.txt"]).unwrap();
    git(&r, &["commit", "-q", "-m", "a"]).unwrap();
    assert_eq!(git_native::head(&r), rev(&r), "a branch's commit");
    git(&r, &["pack-refs", "--all"]).unwrap();
    assert_eq!(git_native::head(&r), rev(&r), "a packed branch");
    write(&r.join("b.txt"), "b\n");
    git(&r, &["add", "b.txt"]).unwrap();
    git(&r, &["commit", "-q", "-m", "b"]).unwrap();
    git(&r, &["checkout", "-q", "--detach", "HEAD~1"]).unwrap();
    assert_eq!(git_native::head(&r), rev(&r), "a detached HEAD");
    assert!(git_native::head(&r).is_some());
    let _ = std::fs::remove_dir_all(&r);
}

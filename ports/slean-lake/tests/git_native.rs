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

/// `git ARGS` in `dir` (an identity and no signing for commits): its trimmed output when it
/// succeeds.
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

/// What `git remote get-url origin` answers in `repo` with `system` and `global` as its
/// configuration files: `Some(Some(url))` when it prints one, `Some(None)` when it finds no remote
/// `origin` (exit code 2); `None` without git.
fn git_remote_url(repo: &Path, system: &Path, global: &Path) -> Option<Option<String>> {
    let o = std::process::Command::new("git")
        .args(["remote", "get-url", "origin"])
        .current_dir(repo)
        .env("GIT_CONFIG_SYSTEM", system)
        .env("GIT_CONFIG_GLOBAL", global)
        .stdin(std::process::Stdio::null())
        .output()
        .ok()?;
    match o.status.code() {
        Some(0) => Some(Some(
            String::from_utf8_lossy(&o.stdout)
                .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
                .to_string(),
        )),
        Some(2) => Some(None),
        _ => None,
    }
}

/// spec 031 FR65 (positive control): in repositories git makes, with system, user and repository
/// configuration files written as below, the URL read is what `git remote get-url origin` prints
/// (or git finds no remote): a plain URL; `insteadOf` rewrites, the longest prefix winning, from
/// the system's file; an include, relative to the including file, of a file with a rewrite; an
/// include of a missing file; quotes, comments, escapes, a continued line and CRLF line ends; an
/// escaped quote in a subsection; a key on its header's line; URLs from two files (the system's
/// first); no remote `origin`. Skipped without git.
#[test]
#[cfg(target_os = "linux")]
fn remote_url_is_what_git_prints() {
    if git_native::moved_by_environment(
        std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned()),
    ) {
        return;
    }
    let root = std::env::temp_dir().join(format!("slean-git-url-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let repo = root.join("repo");
    std::fs::create_dir_all(&repo).unwrap();
    if git(&repo, &["init", "-q"]).is_none() {
        return;
    }
    let base_config = std::fs::read_to_string(repo.join(".git/config")).unwrap();
    let (system, global) = (root.join("system.cfg"), root.join("conf/global.cfg"));
    let files = git_native::ConfigFiles {
        system: Some(system.clone()),
        global: vec![global.clone()],
    };
    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "a plain URL",
            "",
            "",
            "[remote \"origin\"]\n\turl = https://example.com/a.git\n",
        ),
        (
            "the longest insteadOf prefix",
            "[url \"https://mirror/\"]\n\tinsteadOf = ssh://host/\n[url \"https://deep/\"]\n\tinsteadOf = ssh://host/deep/\n",
            "",
            "[remote \"origin\"]\n\turl = ssh://host/deep/x.git\n",
        ),
        (
            "an include relative to the including file",
            "",
            "[include]\n\tpath = more.cfg\n",
            "[remote \"origin\"]\n\turl = gh:owner/repo\n",
        ),
        (
            "an include of a missing file",
            "",
            "[include]\n\tpath = /nonexistent/slean.cfg\n",
            "[remote \"origin\"]\n\turl = https://example.com/b.git\n",
        ),
        (
            "quotes, comments, escapes, a continued line, CRLF",
            "",
            "",
            "[remote \"origin\"]\r\n\turl = \"https://ex ample.com/\" c\\\n   d # comment\r\n",
        ),
        (
            "an escaped quote in a subsection",
            "[url \"https://q\\\"uote/\"]\n\tinsteadOf = q:\n",
            "",
            "[remote \"origin\"]\n\turl = q:x\n",
        ),
        (
            "a key on its header's line",
            "",
            "",
            "[remote \"origin\"] url = one-line\n",
        ),
        (
            "URLs from two files, the system's first",
            "[remote \"origin\"]\n\turl = from-system\n",
            "",
            "[remote \"origin\"]\n\turl = from-repo\n",
        ),
        (
            "no remote origin",
            "",
            "",
            "[remote \"upstream\"]\n\turl = u\n",
        ),
    ];
    for (what, sys, glob, local) in cases {
        std::fs::write(&system, sys).unwrap();
        write(&global, glob);
        write(
            &root.join("conf/more.cfg"),
            "[url \"https://github.com/\"]\n\tinsteadOf = gh:\n",
        );
        std::fs::write(repo.join(".git/config"), format!("{base_config}{local}")).unwrap();
        let expected = git_remote_url(&repo, &system, &global).expect("git answers");
        assert_eq!(
            git_native::remote_url(&repo, &files),
            Some(expected),
            "{what}"
        );
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR65: git answers (`None`) for a conditional include, a remote `origin` without a URL
/// (git prints its name), a URL key without `=`, an old-style `[remote.origin]` header, a bad
/// escape, an open quote, a remote in `.git/remotes`, and a worktree's configuration.
#[test]
#[cfg(target_os = "linux")]
fn remote_url_leaves_what_it_does_not_read_exactly_to_git() {
    if git_native::moved_by_environment(
        std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned()),
    ) {
        return;
    }
    let r = scratch("url-fallback");
    let files = git_native::ConfigFiles {
        system: None,
        global: vec![],
    };
    let config = r.join(".git/config");
    for (what, local) in [
        (
            "includeIf",
            "[includeIf \"gitdir:/x/\"]\n\tpath = y\n[remote \"origin\"]\n\turl = u\n",
        ),
        (
            "no URL",
            "[remote \"origin\"]\n\tfetch = +refs/heads/*:refs/remotes/origin/*\n",
        ),
        ("a URL key without =", "[remote \"origin\"]\n\turl\n"),
        ("an old-style header", "[remote.origin]\n\turl = u\n"),
        ("a bad escape", "[remote \"origin\"]\n\turl = a\\qb\n"),
        ("an open quote", "[remote \"origin\"]\n\turl = \"a\n"),
        (
            "worktreeConfig",
            "[extensions]\n\tworktreeConfig = true\n[remote \"origin\"]\n\turl = u\n",
        ),
    ] {
        write(&config, local);
        assert_eq!(git_native::remote_url(&r, &files), None, "{what}");
    }
    write(&config, "[remote \"origin\"]\n\turl = u\n");
    assert_eq!(git_native::remote_url(&r, &files), Some(Some("u".into())));
    write(&r.join(".git/remotes/origin"), "URL: v\n");
    assert_eq!(git_native::remote_url(&r, &files), None, ".git/remotes");
    let _ = std::fs::remove_dir_all(&r);
}

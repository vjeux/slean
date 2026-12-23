//! spec 004 FR72, spec 006 FR7: internal names stay out of the public repository, on every way commits
//! reach GitHub: `submit`, `push` (an agent's, and the lander's unions), the lander on each branch
//! before it composes them, and `push-branch`, which a version branch is pushed with. What is refused
//! is a private file of the machine's ([`crate::lander::deny_terms_path`], FR32), not the repository's
//! to tell, and a match is named by its place. (vjeux, Dec 21, on the names in old commit messages:
//! "Yeah leave there but fix them going forward".)

use std::path::Path;

pub const USAGE: &str = "  push-branch <lean version branch>
      Pushes HEAD to origin's branch, such as lean-<version>: a fast-forward only, refused when a commit
      it adds holds a refused name, or when this machine has no list of them (spec 004 FR72; SLEAN_DENY_TERMS
      names the file). Every push of a version branch goes through it.
";

/// Refuses the commits `base..tip` when they add a refused name, by its places, and when this machine
/// has no list of them. `who` starts the message.
pub(crate) fn refuse(dir: &Path, base: &str, tip: &str, who: &str) -> Result<(), String> {
    let terms = crate::lander::refused_terms().map_err(|e| format!("{who}: {e}"))?;
    if let Some(why) = outputs(dir, base, tip)? {
        return Err(format!("{who}: refused, nothing pushed: {why}"));
    }
    let at = crate::lander::range_deny_hits(dir, base, tip, &[], &terms)?;
    if at.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{who}: refused, nothing pushed: the commits hold names the public repository must not (spec 004 FR72; edit the line, or the message, a cherry-picked one's too), at:\n  {}",
        at.join("\n  ")
    ))
}

/// spec 004 FR83: what is wrong with the files the commits `base..tip` add, when a build or a test's run
/// left them: a module's outputs, a compiler's, or what a test wrote beside itself (`<test>_dir/`).
/// A `.c` file is one when its module lies beside it. The ones the readers of such files are tested with
/// are the exception (a crate's `tests/`).
pub(crate) fn outputs(dir: &Path, base: &str, tip: &str) -> Result<Option<String>, String> {
    let range = format!("{base}..{tip}");
    // Each commit's: a file that a later one takes out is pushed too.
    let git = |args: &[&str]| crate::push::git_out(dir, args);
    let commits = "--no-merges";
    let added = git(&[
        "log",
        commits,
        "--name-only",
        "--diff-filter=A",
        "--format=",
        &range,
    ])?;
    let tree = git(&["ls-tree", "-r", "--name-only", "-z", tip])?;
    let tree: std::collections::HashSet<&str> = tree.split('\0').collect();
    let compiled = |f: &str| {
        f.strip_suffix(".c")
            .is_some_and(|stem| tree.contains(format!("{stem}.lean").as_str()))
    };
    let left: Vec<&str> = added
        .lines()
        .filter(|f| is_output(f) || compiled(f))
        .collect();
    Ok(match left[..] {
        [] => None,
        [first, ..] => Some(format!(
            "{} added file(s) are what a build or a test's run left, {first} the first (spec 004 FR83): take them out of the commit",
            left.len()
        )),
    })
}

fn is_output(file: &str) -> bool {
    const ENDS: [&str; 17] = [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ilean",
        ".ir",
        ".ir.sig",
        ".slean",
        ".o",
        ".so",
        ".a",
        ".export",
        ".trace",
        ".hash",
        ".setup.json",
        ".seal",
        ".packs",
        ".snapshot",
    ];
    let mut parts = file.split('/');
    let of_a_crate = matches!(parts.next(), Some("engines" | "ports" | "crates"))
        && parts.nth(1) == Some("tests");
    let beside_a_test =
        file.starts_with("tests/lean/") && file.rsplit('/').skip(1).any(|d| d.ends_with("_dir"));
    !of_a_crate && (beside_a_test || ENDS.iter().any(|e| file.ends_with(e)))
}

/// `cargo xtask push-branch <branch>`: pushes HEAD to `origin`'s `branch`, a fast-forward, after
/// [`refuse`]: how a Lean version branch, which the lander does not land, is pushed.
pub fn push_branch(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let usage = "usage: cargo xtask push-branch <lean version branch>, lean-<version>";
    let branch = args.next().ok_or(usage)?;
    if args.next().is_some() || !branch.starts_with("lean-") {
        return Err(usage.into());
    }
    let new = push_branch_of(&crate::util::repo_root(), &branch)?;
    println!("push-branch: {branch} is at {new}");
    Ok(())
}

pub(crate) fn push_branch_of(dir: &Path, branch: &str) -> Result<String, String> {
    let git = |args: &[&str]| crate::push::git_out(dir, args);
    let remote = format!("refs/remotes/origin/{branch}");
    git(&[
        "fetch",
        "-q",
        "origin",
        &format!("+refs/heads/{branch}:{remote}"),
        "+refs/heads/main:refs/remotes/origin/main",
    ])?;
    let at = |rev: &str| git(&["rev-parse", rev]).map(|s| s.trim().to_string());
    let (old, new) = (at(&remote)?, at("HEAD")?);
    if git(&["merge-base", &old, &new])?.trim() != old {
        return Err(format!(
            "push-branch: refused, nothing pushed: HEAD does not have origin's {branch} ({}): rebase on it",
            &old[..9]
        ));
    }
    refuse(dir, &old, &new, "push-branch")?;
    // What a merge of main took from the branch.
    crate::undone::check(dir, &old, &new, "origin/main")
        .map_err(|e| format!("push-branch: refused, nothing pushed: {e}"))?;
    let mut args = crate::push::auth_options();
    args.extend(["push", "origin", &format!("{new}:refs/heads/{branch}")].map(String::from));
    git(&args.iter().map(|s| s.as_str()).collect::<Vec<_>>())?;
    Ok(new)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::{push_branch_of, refuse};
    use crate::lander::TEST_TERM;
    use std::path::{Path, PathBuf};

    pub(crate) fn git(dir: &Path, args: &[&str]) -> String {
        crate::push::git_out(dir, args).unwrap().trim().to_string()
    }

    /// A clone, with one commit on main and lean-4.0.0, of a bare origin of its own.
    pub(crate) struct Repo(PathBuf);

    impl Repo {
        pub(crate) fn new(name: &str) -> Repo {
            let d = std::env::temp_dir().join(format!("slean-names-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            git(&d, &["init", "-q", "--bare", "-b", "main", "origin.git"]);
            git(&d, &["init", "-q", "-b", "main", "w"]);
            let r = Repo(d);
            let w = r.dir();
            for (k, v) in [("user.name", "t"), ("user.email", "t@example.com")] {
                git(&w, &["config", k, v]);
            }
            let origin = r.0.join("origin.git");
            git(&w, &["remote", "add", "origin", origin.to_str().unwrap()]);
            r.commit("a.txt", "a clean line\n", "a clean message");
            git(&w, &["push", "-q", "origin", "main", "main:lean-4.0.0"]);
            git(&w, &["fetch", "-q", "origin"]);
            r
        }

        pub(crate) fn dir(&self) -> PathBuf {
            self.0.join("w")
        }

        pub(crate) fn commit(&self, file: &str, text: &str, message: &str) {
            let at = self.dir().join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
            git(&self.dir(), &["add", "."]);
            git(&self.dir(), &["commit", "-q", "-m", message]);
        }

        fn at(&self, branch: &str) -> String {
            git(&self.0.join("origin.git"), &["rev-parse", branch])
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR72: a commit whose message names a machine is refused by submit, by push, by the
    /// lander for its branch and by push-branch, and nothing reaches origin; the same commit with a
    /// clean message passes each (positive control).
    #[test]
    fn a_message_naming_a_machine_is_refused_on_every_path() {
        let r = Repo::new("paths");
        let w = r.dir();
        let (main, version) = (r.at("main"), r.at("lean-4.0.0"));
        let branch = |tip: String| crate::lander::Branch {
            holder: "x".into(),
            tip,
            time: 0,
        };
        let push = || crate::push::push_until_landed(&w, "origin", 1, &[], &|_| Ok(()));

        r.commit(
            "b.txt",
            "b\n",
            &format!("faster\n\nTimed on {}7.", TEST_TERM.to_uppercase()),
        );
        let tip = git(&w, &["rev-parse", "HEAD"]);
        let named = |e: String| {
            assert!(
                e.contains("a commit message") && !e.to_lowercase().contains(TEST_TERM),
                "{e}"
            )
        };
        named(crate::lander::pre_submit_checks(&w, false, "x").unwrap_err());
        named(push().unwrap_err());
        let terms = [TEST_TERM.to_string()];
        named(crate::lander::refused(&w, &branch(tip.clone()), &terms).unwrap());
        named(push_branch_of(&w, "lean-4.0.0").unwrap_err());
        assert_eq!((r.at("main"), r.at("lean-4.0.0")), (main, version));

        git(
            &w,
            &[
                "commit",
                "-q",
                "--amend",
                "-m",
                "faster\n\nTimed on a quiet machine.",
            ],
        );
        let tip = git(&w, &["rev-parse", "HEAD"]);
        crate::lander::pre_submit_checks(&w, false, "x").unwrap();
        assert_eq!(
            crate::lander::refused(&w, &branch(tip.clone()), &terms),
            None
        );
        assert_eq!(push_branch_of(&w, "lean-4.0.0").unwrap(), tip);
        assert!(tip.starts_with(&push().unwrap()));
        assert_eq!((r.at("main"), r.at("lean-4.0.0")), (tip.clone(), tip));
    }

    /// spec 004 FR72: what git cannot read is refused, not taken for clean, and a binary file is looked
    /// into: one that holds a name is refused by its place, another is not (positive control).
    #[test]
    fn an_unreadable_range_and_a_name_in_a_binary_file_are_refused() {
        let r = Repo::new("bytes");
        let w = r.dir();
        r.commit("c.txt", "c\n", "a commit");
        assert!(refuse(&w, "HEAD~1", "HEAD", "x").is_ok());
        let gone = "0123456789012345678901234567890123456789";
        for (base, tip) in [(gone, "HEAD"), ("HEAD~1", gone)] {
            let e = refuse(&w, base, tip, "x").unwrap_err();
            assert!(e.starts_with("x: git ") || e.starts_with("git "), "{e}");
            assert!(e.contains("nvalid revision range"), "{e}");
        }
        std::fs::write(w.join("a.bin"), b"bytes\0\xff/srv/quiet/A.lean").unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "a build's file"]);
        assert!(refuse(&w, "HEAD~1", "HEAD", "x").is_ok());
        let mut bytes = b"bytes\0\xff/srv/".to_vec();
        bytes.extend(TEST_TERM.to_uppercase().bytes());
        std::fs::write(w.join("b.bin"), bytes).unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "another"]);
        let e = refuse(&w, "HEAD~1", "HEAD", "x").unwrap_err();
        assert!(e.contains("changed file #1, a binary one"), "{e}");
    }

    /// spec 004 FR83: a commit that adds what a build or a test's run left is refused, naming the first
    /// file; a test, its expected output and a reader's own input are not (positive controls).
    #[test]
    fn a_builds_files_are_refused() {
        let r = Repo::new("outputs");
        let w = r.dir();
        let adds = |file: &str| {
            let at = w.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, "x\n").unwrap();
            git(&w, &["add", "-f", file]);
            git(&w, &["commit", "-q", "-m", "one more file"]);
            let pushed = refuse(&w, "HEAD~1", "HEAD", "x");
            let branch = crate::lander::Branch {
                holder: "x".into(),
                tip: git(&w, &["rev-parse", "HEAD"]),
                time: 0,
            };
            let queued = crate::lander::refused(&w, &branch, &[]);
            let submitted = crate::lander::pre_submit_checks(&w, false, "x");
            assert_eq!(
                (pushed.is_err(), queued.is_some()),
                (submitted.is_err(), submitted.is_err()),
                "{file}"
            );
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            pushed.map_err(|e| assert!(e.contains(file), "{e}"))
        };
        for left in [
            "tests/lean/elab/A.olean",
            "tests/lean/elab/A.olean.private",
            "tests/lean/elab/A.ir.sig",
            "tests/lean/meta/simp_steps_dir/Steps.lean",
            "tests/lean/elab/A.snapshot",
            "tests/lean/elab/ℕ.olean",
            "engines/slean-olean/src/A.olean",
        ] {
            assert!(adds(left).is_err(), "{left}");
        }
        for kept in [
            "tests/lean/elab/a.lean",
            "tests/lean/elab/a.lean.expected",
            "engines/slean-olean/tests/data/b.olean",
            "tests/soundness/packages/p/native.c",
        ] {
            assert!(adds(kept).is_ok(), "{kept}");
        }
        // A module's C, beside it.
        std::fs::create_dir_all(w.join("tests/lsp-edits")).unwrap();
        r.commit("tests/lsp-edits/a.lean", "x\n", "a module");
        assert!(adds("tests/lsp-edits/a.c").is_err());
    }

    /// spec 004 FR72, FR83: every commit of a range is looked at, not its two ends: what one adds and a
    /// later one takes out would be in the history all the same (positive control: with neither).
    #[test]
    fn what_a_later_commit_takes_out_is_refused_too() {
        let r = Repo::new("history");
        let w = r.dir();
        r.commit("c.txt", "c\n", "one");
        r.commit("d.txt", "d\n", "two");
        assert!(refuse(&w, "HEAD~2", "HEAD", "x").is_ok());
        r.commit("c.txt", &format!("on {TEST_TERM}\n"), "three");
        r.commit("c.txt", "c\n", "four");
        let e = refuse(&w, "HEAD~4", "HEAD", "x").unwrap_err();
        assert!(e.contains("c.txt:1 in "), "{e}");
        assert!(refuse(&w, "HEAD~4", "HEAD~2", "x").is_ok());
        git(&w, &["reset", "-q", "--hard", "HEAD~2"]);
        r.commit("A.olean", "x\n", "three");
        git(&w, &["rm", "-q", "A.olean"]);
        git(&w, &["commit", "-q", "-m", "four"]);
        let e = refuse(&w, "HEAD~4", "HEAD", "x").unwrap_err();
        assert!(e.contains("A.olean"), "{e}");
    }

    /// spec 004 FR72: push-branch only moves a branch forward: a HEAD without the branch's commits is
    /// refused.
    #[test]
    fn push_branch_never_drops_a_commit() {
        let r = Repo::new("forward");
        let w = r.dir();
        r.commit("c.txt", "c\n", "on the branch");
        push_branch_of(&w, "lean-4.0.0").unwrap();
        let there = r.at("lean-4.0.0");
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        r.commit("d.txt", "d\n", "beside it");
        let e = push_branch_of(&w, "lean-4.0.0").unwrap_err();
        assert!(e.contains("rebase on it"), "{e}");
        assert_eq!(r.at("lean-4.0.0"), there);
        assert!(refuse(&w, "HEAD~1", "HEAD", "x").is_ok());
    }
}

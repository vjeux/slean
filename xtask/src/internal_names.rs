//! spec 004 FR72, spec 006 FR7: internal names stay out of the public repository, on every way commits
//! reach GitHub: `submit`, `push` (an agent's, and the lander's unions), the lander on each branch
//! before it composes them, and `push-branch`, which a version branch is pushed with. What is refused
//! is a private file of the machine's ([`crate::lander::deny_terms_path`], FR32), not the repository's
//! to tell, and a match is named by its place. (vjeux, Dec 21, on the names in old commit messages:
//! "Yeah leave there but fix them going forward".)

use std::path::Path;

pub const USAGE: &str = "  push-branch <lean version branch>
      Pushes HEAD to origin's branch, such as lean-4.36.0: a fast-forward only, refused when a commit
      it adds holds a refused name, or when this machine has no list of them (spec 004 FR72; SLEAN_DENY_TERMS
      names the file). Every push of a version branch goes through it.
";

/// Refuses the commits `base..tip` when they add a refused name, by its places, and when this machine
/// has no list of them. `who` starts the message.
pub(crate) fn refuse(dir: &Path, base: &str, tip: &str, who: &str) -> Result<(), String> {
    let terms = crate::lander::refused_terms().map_err(|e| format!("{who}: {e}"))?;
    let at = crate::lander::range_deny_hits(dir, base, tip, &[], &terms)?;
    if at.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{who}: refused, nothing pushed: the commits hold names the public repository must not (spec 004 FR72; edit the line, or the message, a cherry-picked one's too), at:\n  {}",
        at.join("\n  ")
    ))
}

/// `cargo xtask push-branch <branch>`: pushes HEAD to `origin`'s `branch`, a fast-forward, after
/// [`refuse`]: how a Lean version branch, which the lander does not land, is pushed.
pub fn push_branch(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let usage = "usage: cargo xtask push-branch <lean version branch>, such as lean-4.36.0";
    let branch = args.next().ok_or(usage)?;
    if args.next().is_some() || !branch.starts_with("lean-") {
        return Err(usage.into());
    }
    let new = push_branch_of(&crate::util::repo_root(), &branch)?;
    println!("push-branch: {branch} is at {new}");
    Ok(())
}

fn push_branch_of(dir: &Path, branch: &str) -> Result<String, String> {
    let git = |args: &[&str]| crate::push::git_out(dir, args);
    let remote = format!("refs/remotes/origin/{branch}");
    git(&[
        "fetch",
        "-q",
        "origin",
        &format!("+refs/heads/{branch}:{remote}"),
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
    let mut args = crate::push::auth_options();
    args.extend(["push", "origin", &format!("{new}:refs/heads/{branch}")].map(String::from));
    git(&args.iter().map(|s| s.as_str()).collect::<Vec<_>>())?;
    Ok(new)
}

#[cfg(test)]
mod tests {
    use super::{push_branch_of, refuse};
    use crate::lander::TEST_TERM;
    use std::path::{Path, PathBuf};

    fn git(dir: &Path, args: &[&str]) -> String {
        crate::push::git_out(dir, args).unwrap().trim().to_string()
    }

    /// A clone, with one commit on main and lean-4.0.0, of a bare origin of its own.
    struct Repo(PathBuf);

    impl Repo {
        fn new(name: &str) -> Repo {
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

        fn dir(&self) -> PathBuf {
            self.0.join("w")
        }

        fn commit(&self, file: &str, text: &str, message: &str) {
            std::fs::write(self.dir().join(file), text).unwrap();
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
            assert!(e.starts_with("git diff "), "{e}");
        }
        std::fs::write(w.join("a.olean"), b"olean\0\xff/srv/quiet/A.lean").unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "a build's file"]);
        assert!(refuse(&w, "HEAD~1", "HEAD", "x").is_ok());
        let mut bytes = b"olean\0\xff/srv/".to_vec();
        bytes.extend(TEST_TERM.to_uppercase().bytes());
        std::fs::write(w.join("b.olean"), bytes).unwrap();
        git(&w, &["add", "-A"]);
        git(&w, &["commit", "-q", "-m", "another"]);
        let e = refuse(&w, "HEAD~1", "HEAD", "x").unwrap_err();
        assert!(e.contains("changed file #1, a binary one"), "{e}");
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

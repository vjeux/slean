//! spec 004 FR79: how a commit gets on `main`, or on a Lean version's branch: `cargo xtask land`, after the checks that
//! a landing of its files waits for ([`crate::checks`]) were right on it, and in no other way.

use std::path::Path;

use crate::git::out as git;

pub const USAGE: &str = "  land --words FILE [--branch lean-<version>] [--checked COMMIT]
      Puts the commit checked out on origin's main, or on a Lean version's branch (spec 004 FR79): a fast-forward and
      nothing else, of a commit on which `full-check --landing --on BRANCH` was right, on this machine or on others whose records lie
      beside its own, and reads the branch back. Refused when
      a commit that it adds holds a name that the public repository must not have, or when this machine has no list of
      them (FR72; SLEAN_DENY_TERMS names the file), when one adds a difference that nobody approved (FR80) or a file
      that a build left (FR83), or names no reader, when it's for another Lean than the branch, and on a version's
      branch when a merge took what is the branch's own (`undone`). --checked: that was right on COMMIT,
      from which this one differs in documentation alone.
      --words: what readers and approvers have themselves told whoever lands, a line each: the commit that they mean, who, and when and
      where, with tabs between. A commit whose message says `Read by X` or `Difference-Approved: X` lands with a line of X's for it, or for
      one with the very same change; on a version's branch also for one on main that adds and takes out the same lines among others.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["branch", "checked", "words"])?;
    let dir = crate::util::repo_root();
    let branch = args.value("branch").unwrap_or("main");
    fetch(&dir, branch)?;
    let checked = args.value("checked").unwrap_or("HEAD");
    let right = |commit: &str| crate::checks::right(&dir, &there(branch), commit);
    checked_as(&dir, checked, right)?;
    let words = args.value("words").ok_or(
        "land: --words FILE: what readers and approvers have said themselves (spec 004 FR79)",
    )?;
    let words = std::fs::read_to_string(words).map_err(|e| format!("{words}: {e}"))?;
    let main = there("main");
    let main = (branch != "main").then_some(&main[..]);
    let (unsaid, by_mains) = crate::commits::unsaid(&dir, &there(branch), "HEAD", &words, main)?;
    for said in by_mains {
        println!("land: {said}");
    }
    if !unsaid.is_empty() {
        return Err(format!("land: nothing pushed: {}", unsaid.join("\n  ")));
    }
    // The specs are documentation, for which no check is asked, and `spec-check` reads them.
    let beside = git(&dir, &["status", "--porcelain"])?;
    if !beside.is_empty() {
        return Err("land: nothing pushed: there are changes beside the commit".into());
    }
    crate::specs::run(std::iter::empty()).map_err(|e| format!("land: nothing pushed: {e}"))?;
    let new = land(&dir, branch)?;
    println!("land: {branch} is at {new}");
    Ok(())
}

/// Where this clone has origin's `branch`.
fn there(branch: &str) -> String {
    format!("refs/remotes/origin/{branch}")
}

/// Fetches origin's `branch`, and `main` beside a version's.
fn fetch(dir: &Path, branch: &str) -> Result<(), String> {
    let of = |branch: &str| format!("+refs/heads/{branch}:{}", there(branch));
    let mut args = vec![
        "fetch".to_string(),
        "-q".into(),
        "origin".into(),
        of(branch),
    ];
    if branch != "main" {
        args.push(of("main"));
    }
    git(dir, &args.iter().map(String::as_str).collect::<Vec<_>>()).map(drop)
}

/// Refuses HEAD unless `right` says that `checked` may land, and HEAD is that commit, or differs from
/// it in documentation alone.
fn checked_as(
    dir: &Path,
    checked: &str,
    right: impl Fn(&str) -> Result<(), String>,
) -> Result<(), String> {
    let checked = git(dir, &["rev-parse", &format!("{checked}^{{commit}}")])?;
    right(&checked).map_err(|e| format!("land: nothing pushed: {e}"))?;
    let differs = git(dir, &["diff", "--name-only", &checked, "HEAD"])?;
    let other: Vec<&str> = differs
        .lines()
        .filter(|f| !crate::commits::is_doc_path(f))
        .collect();
    match other[..] {
        [] => Ok(()),
        [first, ..] => Err(format!(
            "land: nothing pushed: {} file(s) are not those that the checks were right on, {first} the first: run them on this commit",
            other.len()
        )),
    }
}

/// The Lean version that the commit `rev` is for (spec 036 FR1).
pub(crate) fn lean_of(dir: &Path, rev: &str) -> Option<String> {
    let file = format!("{rev}:engines/slean-base/src/lean_release.rs");
    let text = git(dir, &["show", &file]).ok()?;
    let line = text.lines().find(|l| l.contains("const VERSION: &str"))?;
    line.split('"').nth(1).map(str::to_string)
}

/// Pushes HEAD to `origin`'s `branch`, a fast-forward of commits that the public repository may have, and reads it back.
pub(crate) fn land(dir: &Path, branch: &str) -> Result<String, String> {
    let refused = |why: String| format!("land: nothing pushed: {why}");
    if branch != "main" && !branch.starts_with("lean-") {
        return Err(refused(format!(
            "{branch} is neither main nor a Lean version's branch, lean-<version>"
        )));
    }
    let remote = there(branch);
    fetch(dir, branch)?;
    let at = |rev: &str| git(dir, &["rev-parse", rev]);
    let (old, new) = (at(&remote)?, at("HEAD")?);
    if git(dir, &["merge-base", &old, &new])? != old {
        return Err(refused(format!(
            "HEAD does not have origin's {branch} ({}): rebase on it",
            &old[..9]
        )));
    }
    // (A version's branch has main in it: its commits would be a fast-forward of main's, too.)
    let (theirs, ours) = (lean_of(dir, &old), lean_of(dir, &new));
    if theirs != ours {
        return Err(refused(format!(
            "{branch} is for Lean {}, and HEAD for {}",
            theirs.unwrap_or_default(),
            ours.unwrap_or_default()
        )));
    }
    crate::commits::refuse(dir, &old, &new).map_err(refused)?;
    if let Some(why) = crate::commits::unread(dir, &old, &new)? {
        return Err(refused(why));
    }
    if branch != "main" {
        // What a merge of main took from the branch.
        crate::undone::check(dir, &old, &new, "origin/main").map_err(refused)?;
    }
    let mut args = crate::git::auth_options();
    args.extend(["push", "origin", &format!("{new}:refs/heads/{branch}")].map(String::from));
    git(dir, &args.iter().map(String::as_str).collect::<Vec<_>>())?;
    fetch(dir, branch)?;
    let now = at(&remote)?;
    if now != new {
        return Err(format!(
            "land: {branch} was pushed to {new}, and is at {now}"
        ));
    }
    Ok(new)
}

#[cfg(test)]
mod tests {
    use super::{checked_as, land};
    use crate::commits::tests::{Repo, git};

    /// spec 004 FR72, FR79: `land` only moves a branch forward: a HEAD without the branch's commits is refused, and so is a
    /// branch of another kind.
    #[test]
    fn land_never_drops_a_commit() {
        let r = Repo::new("forward");
        let w = r.dir();
        for branch in ["lean-4.0.0", "main"] {
            r.commit("c.txt", "c\n", "on the branch");
            land(&w, branch).unwrap();
            let there = r.at(branch);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            r.commit("d.txt", "d\n", "beside it");
            let e = land(&w, branch).unwrap_err();
            assert!(e.contains("rebase on it"), "{e}");
            assert_eq!(r.at(branch), there);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        assert!(land(&w, "wip").is_err());
    }

    /// spec 004 FR79: a commit lands whose message says who read it; documentation needs no reader.
    #[test]
    fn what_nobody_read_does_not_land() {
        let r = Repo::new("unread");
        let w = r.dir();
        let main = r.at("main");
        for message in [
            "a change",
            "a change\n\nRead by .",
            "a change\n\nNot read by t yet",
        ] {
            r.commit_as("c.txt", message, message);
            let e = land(&w, "main").unwrap_err();
            assert!(e.contains("says of no reader"), "{e}");
            assert_eq!(r.at("main"), main);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        r.commit_as("notes.md", "a word\n", "a word");
        r.commit("c.txt", "c\n", "a change");
        assert_eq!(land(&w, "main"), Ok(git(&w, &["rev-parse", "HEAD"])));
    }

    /// spec 004 FR79, FR80: a reader or an approver whom a message names has to have said so: of that commit, or of one with the same change, and
    /// nobody else's word does.
    #[test]
    fn a_word_that_nobody_gave_does_not_land() {
        let r = Repo::new("words");
        let w = r.dir();
        let base = git(&w, &["rev-parse", "HEAD"]);
        let unsaid = |words: &str| {
            let (unsaid, _) = crate::commits::unsaid(&w, &base, "HEAD", words, None).unwrap();
            unsaid
        };
        let said = "a change that the oracle found\n\nRead by runtime (the proof;\nnot the numbers), by olean/db and tactics, who held it against 1,024.5 others: none of \\
                    the runtime's differ; and by elaborator core. Not read by frontend: `by hand`.\nBy oracle: all of it.\n\nWhat IR says of it.";
        r.commit_as("c.txt", "c\n", said);
        let head = git(&w, &["rev-parse", "HEAD"]);
        let of = |c: &str, who: &str| format!("{}\t{who}\tDec 27, a message\n", &c[..10]);
        let missing: Vec<String> = unsaid("# who has said what\n");
        let names: Vec<&str> = missing.iter().filter_map(|m| m.split('`').nth(1)).collect();
        let all = [
            "elaborator core",
            "olean/db",
            "oracle",
            "runtime",
            "tactics",
        ];
        assert_eq!(names, all, "{missing:?}");
        let all: String = all.iter().map(|who| of(&head, who)).collect();
        assert_eq!(unsaid(&all), Vec::<String>::new());
        assert_eq!(unsaid(&all.replace("olean/db", "olean")).len(), 1);
        // the same change with another message, on another commit: the same words; another change, were it in white space alone: none of them
        git(&w, &["reset", "-q", "--hard", &base]);
        r.commit_as("notes.md", "a word\n", "a word");
        r.commit_as("c.txt", "c\n", &format!("{said} More."));
        assert_eq!(unsaid(&all), Vec::<String>::new());
        r.commit_as("d.txt", "d e\n", "another\n\nRead by oracle.");
        let other = git(&w, &["rev-parse", "HEAD"]);
        let more = [&all, &of(&other, "oracle")[..]].concat();
        assert_eq!((unsaid(&all).len(), unsaid(&more).len()), (1, 0));
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        for other in ["d  e\n", "d e\r\n"] {
            r.commit_as("d.txt", other, "another\n\nRead by oracle.");
            assert_eq!(unsaid(&more).len(), 1, "{other:?}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        // an approver, too; a list that says nothing of when; and readers whom nobody knows
        r.commit_as(
            "DIFFERENCES.md",
            "a\n",
            "one more\n\nDifference-Approved: coordinator, Dec 27: a word\nRead by oracle.",
        );
        let head = git(&w, &["rev-parse", "HEAD"]);
        let missing = unsaid(&[&all, &of(&head, "oracle")[..]].concat());
        assert!(
            missing.len() == 1 && missing[0].contains("`coordinator` approved"),
            "{missing:?}"
        );
        assert!(crate::commits::unsaid(&w, &base, "HEAD", "12345678 oracle\n", None).is_err());
        for (who, says) in [
            ("somebody", "begins with nobody"),
            ("oracle and by perf-all", "`by perf-all`: nobody"),
        ] {
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            r.commit_as("e.txt", "e\n", &format!("a change\n\nRead by {who}."));
            let e = crate::commits::unsaid(&w, &base, "HEAD", &all, None).unwrap_err();
            assert!(e.contains(says), "{e}");
        }
    }

    /// spec 004 FR79: on a version's branch a word for `main`'s commit counts for the one that adds and takes out the same lines among others, and is
    /// told; not for one with another line, not on `main`, and not a word for a commit that isn't there.
    #[test]
    fn a_word_for_mains_commit_counts_on_a_version() {
        let r = Repo::new("versions-words");
        let w = r.dir();
        let of = |around: &str, line: &str| format!("{around}\na\nb\n{line}\nc\n{around}\n");
        let base = git(&w, &["rev-parse", "HEAD"]);
        r.commit("f.txt", &of("main's", "old"), "the file");
        r.commit_as("f.txt", &of("main's", "new"), "new\n\nRead by oracle.");
        let mains = git(&w, &["rev-parse", "HEAD"]);
        let word = format!("{mains}\toracle\tDec 27, a message\n");
        git(&w, &["checkout", "-q", "--detach", &base]);
        // (the version's file has another line right beside the change)
        let here = |line: &str| of("main's", line).replace("b\n", "another\n");
        r.commit("f.txt", &here("old"), "the version's file");
        let base = git(&w, &["rev-parse", "HEAD"]);
        let unsaid = |words: &str, main| crate::commits::unsaid(&w, &base, "HEAD", words, main);
        r.commit_as("f.txt", &here("new"), "new\n\nRead by oracle.");
        let (left, by_mains) = unsaid(&word, Some(&mains)).unwrap();
        assert!(left.is_empty() && by_mains.len() == 1, "{left:?}");
        assert!(by_mains[0].contains(&mains), "{by_mains:?}");
        assert_eq!(unsaid(&word, None).unwrap().0.len(), 1);
        assert_eq!(unsaid(&word, Some(&base)).unwrap().0.len(), 1);
        let others = word.replace("oracle", "runtime");
        assert_eq!(unsaid(&others, Some(&mains)).unwrap().0.len(), 1);
        git(&w, &["reset", "-q", "--hard", &base]);
        r.commit_as("f.txt", &here("newer"), "new\n\nRead by oracle.");
        assert_eq!(unsaid(&word, Some(&mains)).unwrap().0.len(), 1);
    }

    /// spec 004 FR79: a version's branch holds `main`, so its head would be a fast-forward of `main`'s; it's another Lean's.
    #[test]
    fn another_leans_commit_does_not_land() {
        let r = Repo::new("lean");
        let w = r.dir();
        let file = "engines/slean-base/src/lean_release.rs";
        let of = |v: &str| format!("pub const VERSION: &str = \"{v}\";\n");
        r.commit(file, &of("4.1.0"), "for 4.1.0");
        git(
            &w,
            &["push", "-q", "origin", "HEAD:main", "HEAD:lean-4.0.0"],
        );
        r.commit("c.txt", "c\n", "a change");
        land(&w, "main").unwrap();
        r.commit(file, &of("4.0.0"), "for 4.0.0");
        let main = r.at("main");
        let e = land(&w, "main").unwrap_err();
        assert!(
            e.contains("main is for Lean 4.1.0, and HEAD for 4.0.0"),
            "{e}"
        );
        assert_eq!(r.at("main"), main);
    }

    /// spec 004 FR79: a commit lands that its checks were right on, or one that has other documentation than that; one with another
    /// file doesn't, nor one that a check was wrong on or never ran on.
    #[test]
    fn only_a_checked_commit_lands() {
        let r = Repo::new("checked");
        let w = r.dir();
        let right = git(&w, &["rev-parse", "HEAD"]);
        let on = |c: &str| {
            (c == right)
                .then_some(())
                .ok_or_else(|| "no check was right on it".to_string())
        };
        assert_eq!(checked_as(&w, "HEAD", on), Ok(()));
        r.commit("notes.md", "a word\n", "a word");
        assert!(checked_as(&w, "HEAD", on).is_err(), "it's another commit");
        assert_eq!(checked_as(&w, "HEAD~1", on), Ok(()));
        for read in [
            "tests/a.md",
            "SAFETY.md",
            "DIFFERENCES.md",
            "stdlib/src/a.md",
        ] {
            r.commit(read, "read by a test\n", "a test's file");
            let e = checked_as(&w, "HEAD~2", on).unwrap_err();
            assert!(e.contains("1 file(s)") && e.contains(read), "{e}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
    }
}

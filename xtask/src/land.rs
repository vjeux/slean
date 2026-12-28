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
      one with the very same change; on a version's branch also for one on main that adds and takes out the same lines among others. There, one
      whose message names no reader lands with a reader's line for it, or for one with the very same change, too.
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
    let words = crate::commits::words(&dir, &there(branch), "HEAD", &words, main)?;
    for said in &words.notes {
        println!("land: {said}");
    }
    if !words.lacking.is_empty() {
        let lacking = words.lacking.join("\n  ");
        return Err(format!("land: nothing pushed: {lacking}"));
    }
    // The specs are documentation, for which no check is asked, and `spec-check` reads them.
    let beside = git(&dir, &["status", "--porcelain"])?;
    if !beside.is_empty() {
        return Err("land: nothing pushed: there are changes beside the commit".into());
    }
    crate::specs::run(std::iter::empty()).map_err(|e| format!("land: nothing pushed: {e}"))?;
    let new = land(&dir, branch, &words.told)?;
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
/// `told`: those of them that a reader has told of, though their message doesn't ([`crate::commits::unread`]).
pub(crate) fn land(dir: &Path, branch: &str, told: &[String]) -> Result<String, String> {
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
    if let Some(why) = crate::commits::unread(dir, &old, &new, told)? {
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
            land(&w, branch, &[]).unwrap();
            let there = r.at(branch);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            r.commit("d.txt", "d\n", "beside it");
            let e = land(&w, branch, &[]).unwrap_err();
            assert!(e.contains("rebase on it"), "{e}");
            assert_eq!(r.at(branch), there);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        assert!(land(&w, "wip", &[]).is_err());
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
            let e = land(&w, "main", &[]).unwrap_err();
            let nobody = e.contains("says of no reader") || e.contains("begins with nobody");
            assert!(nobody, "{e}");
            assert_eq!(r.at("main"), main);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        r.commit_as("notes.md", "a word\n", "a word");
        r.commit("c.txt", "c\n", "a change");
        assert_eq!(land(&w, "main", &[]), Ok(git(&w, &["rev-parse", "HEAD"])));
    }

    /// spec 004 FR79: on a Lean version's branch a commit whose message names nobody lands where a reader told whoever lands of it: of that commit, or
    /// of one with the same change. Nobody else's word does, nor that of who approved its difference, nor one of another commit, of an older form of
    /// it, or of `main`'s with other lines around; where the message names a reader, that one's word is asked for; and on `main` the name is.
    #[test]
    fn a_readers_own_word_is_enough_on_a_version() {
        let r = Repo::new("own-word");
        let w = r.dir();
        let version = "lean-4.0.0";
        git(&w, &["push", "-q", "origin", "HEAD:refs/heads/lean-4.0.0"]);
        let base = git(&w, &["rev-parse", "HEAD"]);
        let mains = |s: &str| format!("main's\na\nb\n{s}\nc\nmain's\n");
        r.commit("f.txt", &mains("old"), "the file");
        r.commit("f.txt", &mains("new"), "new");
        let on_main = git(&w, &["rev-parse", "HEAD"]);
        git(&w, &["checkout", "-q", "--detach", &base]);
        r.commit(
            "f.txt",
            &mains("old").replace("b\n", "another\n"),
            "the file",
        );
        land(&w, version, &[]).unwrap();
        let there = r.at(version);
        let words = |of: &str, main| crate::commits::words(&w, &there, "HEAD", of, main).unwrap();
        let of = |commit: &str, who: &str| format!("{commit}\t{who}\tDec 27, a message\n");
        let write = |line: &str, message: &str| {
            git(&w, &["reset", "-q", "--hard", &there]);
            let text = mains(line).replace("b\n", "another\n");
            r.commit_as("f.txt", &text, message);
            git(&w, &["rev-parse", "HEAD"])
        };
        let older = write("newer", "a change");
        let approved = write(
            "new",
            "a change\n\nDifference-Approved: coordinator, Dec 27",
        );
        for (message, whose) in [
            ("a change", String::new()),
            ("a change", of(&there, "oracle")),
            ("a change", of(&older, "oracle")),
            ("a change", of(&on_main, "oracle")),
            ("a change", of(&approved, "somebody")),
            ("a change\n\nNot read by runtime.", String::new()),
        ] {
            write("new", message);
            let all = words(&whose, Some(&on_main));
            assert!(all.told.is_empty() && all.lacking.is_empty(), "{whose}");
            let e = land(&w, version, &all.told).unwrap_err();
            assert!(e.contains("says of no reader"), "{message}: {e}");
            assert_eq!(r.at(version), there);
        }
        let tip = write("new", "a change");
        let all = words(&of(&tip[..12], "oracle"), Some(&on_main));
        assert_eq!(all.told, [&tip[..]]);
        assert!(
            all.notes[0].contains("`oracle` told of it: Dec 27"),
            "{:?}",
            all.notes
        );
        assert!(words(&of(&tip, "oracle"), None).told.is_empty(), "on main");
        // (the same change under another message: written again, it's still the one that was read)
        let again = write("new", "a change, said better");
        assert_eq!(
            words(&of(&tip, "oracle"), Some(&on_main)).told,
            [&again[..]]
        );
        write(
            "new",
            "a change\n\nDifference-Approved: coordinator, Dec 27",
        );
        assert!(
            words(&of(&approved, "coordinator"), Some(&on_main))
                .told
                .is_empty()
        );
        assert_eq!(
            words(&of(&approved, "oracle"), Some(&on_main)).told.len(),
            1
        );
        // whom a message names, in whatever words, has to have said so, whoever else has
        for (says, whose) in [
            ("Read by runtime.", 1),
            ("(Read by runtime.)", 1),
            ("`Read by runtime`", 1),
            ("Looked through, and read  by: runtime.", 1),
            ("READ BY the runtime", 1),
            ("Reader: runtime", 1),
            (
                "Read on `main` by olean/db, elaborator core\nand runtime.",
                3,
            ),
        ] {
            write("new", &format!("a change\n\n{says}"));
            let all = words(&of(&tip, "oracle"), Some(&on_main));
            assert_eq!((all.told.len(), all.lacking.len()), (0, whose), "{says}");
            let theirs = ["olean/db", "elaborator core", "runtime"].map(|r| of(&tip, r));
            let all = words(&theirs.concat(), Some(&on_main));
            assert!(all.told.is_empty() && all.lacking.is_empty(), "{says}");
        }
        let said_not = write("new", "a change\n\nNot read by runtime. By hand.");
        assert_eq!(
            words(&of(&tip, "oracle"), Some(&on_main)).told,
            [&said_not[..]]
        );
        // a word names a commit, not a branch, whatever the branch is called; and it's for the place that was read
        for branch in ["wip-of-mine", "deadbeef12", &tip[..12].to_uppercase()] {
            git(&w, &["branch", "-f", branch, "HEAD"]);
            let all =
                crate::commits::words(&w, &there, "HEAD", &of(branch, "oracle"), Some(&on_main));
            assert!(all.map_or(true, |all| all.told.is_empty()), "{branch}");
        }
        let two = |f: &str, g: &str| {
            let body = |s: &str| {
                format!(
                    "{{\n    a();\n    b();\n    c();\n    {s}\n    d();\n    e();\n    f();\n}}\n"
                )
            };
            format!("fn one() {}fn two() {}", body(f), body(g))
        };
        git(&w, &["reset", "-q", "--hard", &there]);
        r.commit("two.rs", &two("asks();", "asks();"), "two alike");
        let alike = git(&w, &["rev-parse", "HEAD"]);
        r.commit_as("two.rs", &two("asks();", "skips();"), "a change");
        let read = git(&w, &["rev-parse", "HEAD"]);
        git(&w, &["reset", "-q", "--hard", &alike]);
        r.commit_as("two.rs", &two("skips();", "asks();"), "a change");
        let of_it = |main| crate::commits::words(&w, &alike, "HEAD", &of(&read, "oracle"), main);
        assert!(
            of_it(Some(&on_main)).unwrap().told.is_empty(),
            "the other function"
        );
        let tip = write("new", "a change");
        let told = words(&of(&tip, "oracle"), Some(&on_main)).told;
        assert_eq!(land(&w, version, &told), Ok(tip));
    }

    /// spec 004 FR79, FR80: a reader or an approver whom a message names has to have said so: of that commit, or of one with the same change, and
    /// nobody else's word does.
    #[test]
    fn a_word_that_nobody_gave_does_not_land() {
        let r = Repo::new("words");
        let w = r.dir();
        let base = git(&w, &["rev-parse", "HEAD"]);
        let unsaid = |words: &str| {
            crate::commits::words(&w, &base, "HEAD", words, None)
                .unwrap()
                .lacking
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
        assert!(crate::commits::words(&w, &base, "HEAD", "12345678 oracle\n", None).is_err());
        for (who, says) in [
            ("somebody", "begins with nobody"),
            ("oracle and by perf-all", "`by perf-all`: nobody"),
        ] {
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            r.commit_as("e.txt", "e\n", &format!("a change\n\nRead by {who}."));
            let e = crate::commits::words(&w, &base, "HEAD", &all, None)
                .err()
                .unwrap();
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
        let words =
            |words: &str, main| crate::commits::words(&w, &base, "HEAD", words, main).unwrap();
        r.commit_as("f.txt", &here("new"), "new\n\nRead by oracle.");
        let all = words(&word, Some(&mains));
        let (left, by_mains) = (all.lacking, all.notes);
        assert!(left.is_empty() && by_mains.len() == 1, "{left:?}");
        assert!(by_mains[0].contains(&mains), "{by_mains:?}");
        assert_eq!(words(&word, None).lacking.len(), 1);
        assert_eq!(words(&word, Some(&base)).lacking.len(), 1);
        let others = word.replace("oracle", "runtime");
        assert_eq!(words(&others, Some(&mains)).lacking.len(), 1);
        git(&w, &["reset", "-q", "--hard", &base]);
        r.commit_as("f.txt", &here("newer"), "new\n\nRead by oracle.");
        assert_eq!(words(&word, Some(&mains)).lacking.len(), 1);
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
        land(&w, "main", &[]).unwrap();
        r.commit(file, &of("4.0.0"), "for 4.0.0");
        let main = r.at("main");
        let e = land(&w, "main", &[]).unwrap_err();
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
        r.commit("site/index.html", "<p>a page</p>\n", "the website");
        assert_eq!(checked_as(&w, "HEAD~2", on), Ok(()));
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        for read in [
            "tests/a.md",
            "SAFETY.md",
            "DIFFERENCES.md",
            "stdlib/src/a.md",
            "website/index.html",
        ] {
            r.commit(read, "read by a test\n", "a test's file");
            let e = checked_as(&w, "HEAD~2", on).unwrap_err();
            assert!(e.contains("1 file(s)") && e.contains(read), "{e}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
    }
}

//! spec 004 FR79: how a commit gets on `main`, or on a Lean version's branch: `cargo xtask land`, after the checks that
//! a landing of its files waits for ([`crate::checks`]) were right on it, and in no other way.

use std::path::Path;

use crate::git::out as git;

pub const USAGE: &str = "  land --words FILE [--branch lean-<version>] [--checked COMMIT] [--ask]
      Puts the commit checked out on origin's main, or on a Lean version's branch (spec 004 FR79): a fast-forward and
      nothing else, of a commit on which `full-check --landing --on BRANCH` was right, on this machine or on others whose records lie
      beside its own, and reads the branch back. Refused when
      a commit that it adds holds a name that the public repository must not have, or when this machine has no list of
      them (FR72; SLEAN_DENY_TERMS names the file), when one adds a difference that nobody approved (FR80) or a file
      that a build left (FR83), or names no reader, when it's for another Lean than the branch, and on a version's
      branch when a merge took what is the branch's own (`undone`). --checked: that was right on COMMIT,
      from which this one differs in documentation alone, or in what's written down of a version by itself (`merged-away.tsv`,
      `answered-by-hand.txt`).
      --words: what readers and approvers have themselves told whoever lands, a line each: the commit that they mean, who, and when and
      where, with tabs between. A commit whose message says `Read by X` or `Difference-Approved: X` lands with a line of X's for it, or for
      one with the very same change; on a version's branch also for one on main that adds and takes out the same lines among others. There, one
      whose message names no reader lands with a reader's line for it, or for one with the very same change, too, and a difference, a merge's
      own as well, with the coordinator's or vjeux' line for that very commit, whose third part begins with `approved`.
      --ask: says all that would keep the commit from landing, at once, and pushes nothing: hours before a cut, not one after the other at the
      landing. The checks need not have run for it.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["branch", "checked", "words"])?;
    args.check(&["ask", "branch", "checked", "words"])?;
    let dir = crate::util::repo_root();
    let branch = args.value("branch").unwrap_or("main");
    fetch(&dir, branch)?;
    let checked = args.value("checked").unwrap_or("HEAD");
    let right = |commit: &str| crate::checks::right(&dir, &there(branch), commit);
    let checked = checked_as(&dir, checked, right);
    let words = args.value("words").ok_or(
        "land: --words FILE: what readers and approvers have said themselves (spec 004 FR79)",
    )?;
    let words = std::fs::read_to_string(words).map_err(|e| format!("{words}: {e}"))?;
    // The specs are documentation, for which no check is asked, and `spec-check` reads them.
    let beside = git(&dir, &["status", "--porcelain"])?;
    let specs = match beside.is_empty() {
        true => crate::specs::run(std::iter::empty()),
        false => Err("there are changes beside the commit".into()),
    };
    let list = crate::checks::reds::has_the_list_of(&dir, "HEAD");
    let ready = asked(&dir, branch, &words);
    for said in &ready.notes {
        println!("land: {said}");
    }
    let before = [checked, specs, list].into_iter();
    let before = before.filter_map(Result::err);
    let wrong: Vec<String> = before.chain(ready.wrong).collect();
    let is_asked = args.has("ask");
    match wrong.len() {
        0 if is_asked => {
            println!(
                "land: nothing keeps this commit from landing on {branch}; nothing was pushed"
            );
            Ok(())
        }
        0 => {
            let new = land(&dir, branch, &ready.told, &ready.approved)?;
            println!("land: {branch} is at {new}");
            Ok(())
        }
        n => Err(format!(
            "land: nothing pushed, for {n} reason(s):\n- {}",
            wrong.join("\n- ")
        )),
    }
}

/// What keeps HEAD from landing on `branch` beside the checks, all of it.
#[derive(Default)]
struct Ready {
    wrong: Vec<String>,
    /// What whoever lands is told of ([`crate::commits::Words`]).
    notes: Vec<String>,
    told: Vec<String>,
    approved: Vec<String>,
}

/// spec 004 FR79: all that [`land`] would refuse HEAD for, by `words`, what readers and approvers told whoever lands. (On Dec 27, 2026 it said one reason
/// at a time, at the last step of a release: a name that nobody had spoken for, then 411 places without a reason, then two more names, an hour in all.)
fn asked(dir: &Path, branch: &str, words: &str) -> Ready {
    let mut ready = Ready::default();
    let main = main_beside(branch);
    match crate::commits::words(dir, &there(branch), "HEAD", words, main.as_deref()) {
        Ok(said) => {
            ready.wrong.extend(said.lacking);
            (ready.notes, ready.told, ready.approved) = (said.notes, said.told, said.approved);
        }
        Err(e) => ready.wrong.push(e),
    }
    let refused = refused(dir, branch, &ready.told, &ready.approved);
    ready.wrong.extend(refused);
    ready
}

/// Where this clone has origin's `main`, for a Lean version's `branch`.
fn main_beside(branch: &str) -> Option<String> {
    (branch != "main").then(|| there("main"))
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
/// it in documentation alone, or in the lists that no check reads and this landing does (`refused`, `right`).
fn checked_as(
    dir: &Path,
    checked: &str,
    right: impl Fn(&str) -> Result<(), String>,
) -> Result<(), String> {
    let checked = git(dir, &["rev-parse", &format!("{checked}^{{commit}}")])?;
    right(&checked)?;
    let differs = git(dir, &["diff", "--name-only", &checked, "HEAD"])?;
    let other: Vec<&str> = differs
        .lines()
        .filter(|f| !crate::commits::is_doc_path(f))
        .filter(|f| !crate::same_but_release::SAID_OF_EACH.contains(f))
        .collect();
    match other[..] {
        [] => Ok(()),
        [first, ..] => Err(format!(
            "{} file(s) are not those that the checks were right on, {first} the first: run them on this commit",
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

/// Why HEAD can't go to `origin`'s `branch`, as this clone has that: it's no fast-forward of commits that the public repository may have and that
/// somebody has read, or a merge took what is the branch's own. All of it, and none if it can.
/// `told`: those of them that a reader has told of, though their message doesn't ([`crate::commits::unread`]); `approved`: those whose difference its
/// approver has ([`crate::commits::unapproved`]).
fn refused(dir: &Path, branch: &str, told: &[String], approved: &[String]) -> Vec<String> {
    if branch != "main" && !branch.starts_with("lean-") {
        return vec![format!(
            "{branch} is neither main nor a Lean version's branch, lean-<version>"
        )];
    }
    let at = |rev: &str| git(dir, &["rev-parse", rev]);
    let is_ahead = || {
        let (old, new) = (at(&there(branch))?, at("HEAD")?);
        if git(dir, &["merge-base", &old, &new])? != old {
            return Err(format!(
                "HEAD does not have origin's {branch} ({}): rebase on it",
                &old[..9]
            ));
        }
        Ok((old, new))
    };
    // (nothing else can be said of commits that aren't there)
    let (old, new) = match is_ahead() {
        Ok(both) => both,
        Err(e) => return vec![e],
    };
    let mut wrong = vec![];
    // (A version's branch has main in it: its commits would be a fast-forward of main's, too.)
    let (theirs, ours) = (lean_of(dir, &old), lean_of(dir, &new));
    if theirs != ours {
        wrong.push(format!(
            "{branch} is for Lean {}, and HEAD for {}",
            theirs.unwrap_or_default(),
            ours.unwrap_or_default()
        ));
    }
    wrong.extend(crate::commits::refuse(dir, &old, &new, approved).err());
    let main = main_beside(branch);
    match crate::commits::unread(dir, &old, &new, told, main.as_deref()) {
        Ok(unread) => wrong.extend(unread),
        Err(e) => wrong.push(e),
    }
    if branch != "main" {
        // What a merge of main took from the branch.
        wrong.extend(crate::undone::check(dir, &old, &new, "origin/main").err());
    }
    wrong
}

/// Pushes HEAD to `origin`'s `branch` unless it's [`refused`], and reads it back.
pub(crate) fn land(
    dir: &Path,
    branch: &str,
    told: &[String],
    approved: &[String],
) -> Result<String, String> {
    fetch(dir, branch)?;
    let wrong = refused(dir, branch, told, approved);
    if !wrong.is_empty() {
        return Err(format!("land: nothing pushed: {}", wrong.join("\n")));
    }
    let remote = there(branch);
    let at = |rev: &str| git(dir, &["rev-parse", rev]);
    let new = at("HEAD")?;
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
            land(&w, branch, &[], &[]).unwrap();
            let there = r.at(branch);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
            r.commit("d.txt", "d\n", "beside it");
            let e = land(&w, branch, &[], &[]).unwrap_err();
            assert!(e.contains("rebase on it"), "{e}");
            assert_eq!(r.at(branch), there);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        assert!(land(&w, "wip", &[], &[]).is_err());
    }

    /// spec 004 FR79: what keeps a commit from landing is said at once, and landing says the same: a name in a message that has no word of its own, a
    /// commit that nobody read, a file that a build left. Nothing is pushed by asking.
    #[test]
    fn all_that_is_missing_is_said_at_once() {
        let r = Repo::new("asked");
        let w = r.dir();
        let version = "lean-4.0.0";
        let there = r.at(version);
        r.commit_as("a.rs", "a\n", "one\n\nRead by runtime.");
        r.commit_as("b.rs", "b\n", "two");
        r.commit("M.olean", "left\n", "three");
        let commits: Vec<String> = git(&w, &["rev-list", "--reverse", &format!("{there}..HEAD")])
            .lines()
            .map(str::to_string)
            .collect();
        let of = |commit: &str, who: &str| format!("{commit}\t{who}\tDec 28, a message\n");
        let ready = |words: &str| super::asked(&w, version, words);
        let none = ready("").wrong;
        let has = |wrong: &[String], what: &str| wrong.iter().any(|w| w.contains(what));
        for what in [
            "says that `runtime` read it",
            "says that `oracle` read it",
            "says of no reader",
            "a build or a test's run left",
        ] {
            assert!(has(&none, what), "{what}: {none:?}");
        }
        assert_eq!(none.len(), 4, "{none:?}");
        let words = [
            of(&commits[0], "runtime"),
            of(&commits[1], "tactics"),
            of(&commits[2], "oracle"),
        ]
        .concat();
        let left = ready(&words);
        assert!(
            left.wrong.len() == 1 && has(&left.wrong, "test's run left"),
            "{:?}",
            left.wrong
        );
        let e = land(&w, version, &left.told, &[]).unwrap_err();
        assert!(e.contains(&left.wrong[0]), "{e}");
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        let left = ready(&words);
        assert_eq!((left.wrong, left.notes.len()), (vec![], 1));
        assert_eq!(r.at(version), there, "asking pushes nothing");
        assert_eq!(
            land(&w, version, &left.told, &[]).as_deref(),
            Ok(&commits[1][..])
        );
        // (one that isn't ahead of its branch: nothing else can be said of it)
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        assert!(matches!(&ready(&words).wrong[..], [one] if one.contains("rebase on it")));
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
            let e = land(&w, "main", &[], &[]).unwrap_err();
            let nobody = e.contains("says of no reader") || e.contains("begins with nobody");
            assert!(nobody, "{e}");
            assert_eq!(r.at("main"), main);
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        r.commit_as("notes.md", "a word\n", "a word");
        r.commit("c.txt", "c\n", "a change");
        assert_eq!(
            land(&w, "main", &[], &[]),
            Ok(git(&w, &["rev-parse", "HEAD"]))
        );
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
        land(&w, version, &[], &[]).unwrap();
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
            let e = land(&w, version, &all.told, &[]).unwrap_err();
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
        assert_eq!(all.notes.len(), 1);
        assert!(words(&of(&tip, "oracle"), None).told.is_empty(), "on main");
        // (what the message says of a reader in other words is shown, on one line, and nothing else of it)
        let says = "a change\n\nIt's as it was. Perf-db has seen\nit on Dec 27, and Runtime\nhasn't read it.\nNothing ran.";
        let tip = write("new", says);
        let all = words(&of(&tip, "oracle"), Some(&on_main));
        assert_eq!(all.told, [&tip[..]]);
        let one = format!(
            "{} says: Perf-db has seen it on Dec 27, and Runtime hasn't read it",
            &tip[..12]
        );
        assert_eq!(all.notes[1..], [one]);
        let tip = write("new", "a change");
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
        // two places of one function, the same with all that a patch shows of them: a word for one of them isn't one for the other
        let twice = |first: &str, second: &str| {
            let part = |s: &str| {
                format!(
                    "    {{\n        a();\n        b();\n        c();\n        {s}\n        d();\n        e();\n        f();\n    }}\n"
                )
            };
            format!("fn one() {{\n{}{}}}\n", part(first), part(second))
        };
        // (whatever the file is called, and however git is set to write its name)
        git(&w, &["config", "diff.noprefix", "true"]);
        let two = "two alike \u{f6}.rs";
        git(&w, &["reset", "-q", "--hard", &there]);
        r.commit(two, &twice("asks();", "asks();"), "two in one");
        let alike = git(&w, &["rev-parse", "HEAD"]);
        r.commit_as(two, &twice("asks();", "skips();"), "a change");
        let read = git(&w, &["rev-parse", "HEAD"]);
        let told = || {
            let words = of(&read, "oracle");
            crate::commits::words(&w, &alike, "HEAD", &words, Some(&on_main))
                .unwrap()
                .told
        };
        assert_eq!(told(), [&read[..]]);
        for (first, second, is_it) in [
            ("skips();", "asks();", false),
            ("asks();", "skips();", true),
        ] {
            git(&w, &["reset", "-q", "--hard", &alike]);
            r.commit_as(two, &twice(first, second), "a change, said better");
            assert_eq!(told().len(), usize::from(is_it), "{first} {second}");
        }
        git(&w, &["config", "--unset", "diff.noprefix"]);
        let tip = write("new", "a change");
        let told = words(&of(&tip, "oracle"), Some(&on_main)).told;
        assert_eq!(land(&w, version, &told, &[]), Ok(tip));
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

    /// spec 004 FR79: what `main` has comes to a version's branch with a merge, and nobody is asked of it again, though its message names a reader whose
    /// word isn't there, or says what a rule of today doesn't read; of the version's own commits each is asked.
    #[test]
    fn what_landed_on_main_is_not_asked_again_on_a_version() {
        let r = Repo::new("mains-own");
        let w = r.dir();
        let version = "lean-4.0.0";
        let of_recursion =
            "a change\n\nRead by runtime.\nTest: a function by well-founded recursion.";
        r.commit_as("c.txt", "c\n", of_recursion);
        git(&w, &["push", "-q", "origin", "HEAD:main"]);
        git(&w, &["fetch", "-q", "origin"]);
        r.commit("d.txt", "d\n", "the version's own");
        let own = git(&w, &["rev-parse", "HEAD"]);
        let words = format!("{own}\toracle\tDec 28, a message\n");
        let ready = |words: &str| super::asked(&w, version, words).wrong;
        assert_eq!(ready(&words), Vec::<String>::new());
        assert_eq!(ready("").len(), 1, "the version's own is asked");
        assert_eq!(land(&w, version, &[], &[]), Ok(own));
        r.commit_as("e.txt", "e\n", of_recursion);
        let wrong = ready(&words);
        let by_nobody = |w: &String| w.contains("`by well-founded`: nobody of `READERS`");
        assert!(
            !wrong.is_empty() && wrong.iter().all(by_nobody),
            "{wrong:?}"
        );
    }

    /// spec 004 FR80: on a Lean version's branch an approver's own word, by the commit's hash, is enough for a difference: of a merge that put two
    /// versions of a line together, and of a commit whose message says it in other words. Nobody else's is, nor one that says that they've read it, nor
    /// one for another commit; and on `main` the message says it.
    #[test]
    fn an_approvers_own_word_is_enough_on_a_version() {
        let r = Repo::new("approver");
        let w = r.dir();
        let version = "lean-4.0.0";
        let differences = |text: &str, message: &str| {
            r.commit_as("DIFFERENCES.md", text, message);
            git(&w, &["rev-parse", "HEAD"])
        };
        differences(
            "one\ntwo\n",
            "the list\n\nDifference-Approved: vjeux, today\nRead by oracle.",
        );
        git(
            &w,
            &["push", "-q", "origin", "HEAD:main", "HEAD:lean-4.0.0"],
        );
        git(&w, &["fetch", "-q", "origin"]);
        let base = r.at("main");
        differences(
            "one\ntwo, theirs\n",
            "theirs\n\nDifference-Approved: vjeux, today\nRead by oracle.",
        );
        git(&w, &["push", "-q", "origin", "HEAD:main"]);
        git(&w, &["checkout", "-q", "--detach", &base]);
        let said =
            "ours\n\nDifference-Approved: a difference goes (coordinator, today)\nRead by oracle.";
        let own = differences("one\ntwo, ours\n", said);
        assert!(crate::git::out(&w, &["merge", "-q", "origin/main"]).is_err());
        std::fs::write(w.join("DIFFERENCES.md"), "one\ntwo, theirs and ours\n").unwrap();
        git(&w, &["add", "."]);
        git(&w, &["commit", "-q", "-m", "a merge"]);
        let merge = git(&w, &["rev-parse", "HEAD"]);
        let of = |c: &str, who: &str, when: &str| format!("{c}\t{who}\t{when}\n");
        let read = of(&own, "oracle", "Dec 28, a message");
        let ready = |words: &str| super::asked(&w, version, &[&read, words].concat());
        // the merge's own line, and the other one's name, which is nobody's
        let has = |wrong: &[String], what: &str| wrong.iter().any(|w| w.contains(what));
        let none = ready("").wrong;
        assert!(
            none.len() == 2
                && has(&none, "adds to DIFFERENCES.md without")
                && has(&none, "`a difference goes (coordinator` approved"),
            "{none:?}"
        );
        for (who, when) in [
            ("oracle", "approved, Dec 28"),
            ("coordinator", "Dec 28, a message: read, yes"),
            ("coordinator", "approvedly read"),
        ] {
            let both = [of(&own, who, when), of(&merge, who, when)].concat();
            assert_eq!(ready(&both).wrong, none, "{who}: {when}");
        }
        let one = ready(&of(&own, "vjeux", "approved, Dec 28"));
        assert!(
            one.wrong.len() == 1 && has(&one.wrong, "adds to DIFFERENCES.md"),
            "{:?}",
            one.wrong
        );
        let both = [
            of(&own[..12], "coordinator", "approved, Dec 28, 07:57"),
            of(&merge[..12], "coordinator", "approved, Dec 28, 09:18"),
        ]
        .concat();
        let all = ready(&both);
        assert_eq!(all.wrong, Vec::<String>::new());
        assert!(
            all.notes.len() == 2
                && all
                    .notes
                    .iter()
                    .all(|n| n.contains("told of its difference: approved")),
            "{:?}",
            all.notes
        );
        // (the coordinator reads commits, too: an approval alone is no reader's word)
        git(&w, &["checkout", "-q", "--detach", &base]);
        r.commit_as("c.txt", "c\n", "a change");
        let unread = git(&w, &["rev-parse", "HEAD"]);
        let words = of(&unread, "coordinator", "approved, Dec 28");
        assert!(has(
            &super::asked(&w, version, &words).wrong,
            "says of no reader"
        ));
        let words = of(&unread, "coordinator", "Dec 28, a message: read, yes");
        assert_eq!(
            super::asked(&w, version, &words).wrong,
            Vec::<String>::new()
        );
        // on `main` the message says it
        let on_main = differences("one\ntwo\nthree\n", "a change\n\nRead by oracle.");
        let words = [
            of(&on_main, "coordinator", "approved, Dec 28"),
            of(&on_main, "oracle", "Dec 28, a message"),
        ]
        .concat();
        let to_main = crate::commits::words(&w, &base, "HEAD", &words, None).unwrap();
        assert!(to_main.approved.is_empty());
        assert!(land(&w, "main", &[], &to_main.approved).is_err());
        git(&w, &["checkout", "-q", "--detach", &merge]);
        assert_eq!(land(&w, version, &all.told, &all.approved), Ok(merge));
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
        land(&w, "main", &[], &[]).unwrap();
        r.commit(file, &of("4.0.0"), "for 4.0.0");
        let main = r.at("main");
        let e = land(&w, "main", &[], &[]).unwrap_err();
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
        // (a reason for a place that a merge took, and a random program that somebody compared by hand: both come once the checks have run)
        for list in crate::same_but_release::SAID_OF_EACH {
            r.commit(list, "a line with its reason\n", "a reason");
            assert_eq!(checked_as(&w, "HEAD~3", on), Ok(()), "{list}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
        git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        for read in [
            "tests/a.md",
            "SAFETY.md",
            "DIFFERENCES.md",
            "stdlib/src/a.md",
            "website/index.html",
            "specs/036-multi-version-compat/another.tsv",
        ] {
            r.commit(read, "read by a test\n", "a test's file");
            let e = checked_as(&w, "HEAD~2", on).unwrap_err();
            assert!(e.contains("1 file(s)") && e.contains(read), "{e}");
            git(&w, &["reset", "-q", "--hard", "HEAD~1"]);
        }
    }
}

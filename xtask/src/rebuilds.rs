//! spec 017 FR73: the lines that give what slean's builds write its number (`rebuilds.txt` of slean-base).
//! A number must never come back, so main's lines stay; a commit that says it fixes a wrong answer, and that
//! the last release hasn't got, has a line below that release, or says why modules built before stay right; and
//! a release is the last line when it is cut, so that the next fix adds one. The newest release that the README tells to install has its line.

use crate::land::lean_of;
use crate::release::Tag;
use slean_base::made::{changes, lines};
use std::path::Path;

const FILE: &str = "engines/slean-base/rebuilds.txt";

/// The line of a commit's message that says why modules built before it stay right.
const STAY_RIGHT: &str = "Old-Modules-Stay-Right:";

/// Words by which such a line says that some of these modules aren't right: what it goes on to name would stay as it is.
const AN_EXCEPTION: &[&str] = &["only where", "but where", "but for", "unless", "except"];

/// The lines of `base` that `head` lacks, in their order.
fn lost<'a>(base: &'a str, head: &str) -> Vec<&'a str> {
    let mut left = lines(head);
    lines(base).filter(|l| !left.any(|h| h == *l)).collect()
}

/// Whether `text` has a change since its last release.
fn changed_since_release(text: &str) -> bool {
    let after = last_line(text)
        .and_then(|r| text.rsplit_once(r))
        .map_or(text, |(_, after)| after);
    changes(after).next().is_some()
}

/// What a commit's message says on a line `key`, if it's something but `none`.
pub(crate) fn says<'a>(message: &'a str, key: &str) -> Option<&'a str> {
    let said = message
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix(key));
    said.map(str::trim).find(|v| !v.is_empty() && *v != "none")
}

/// The reason that a commit's message gives on its [`STAY_RIGHT`] line and those that go on with it: up to an empty line or the next `Key:`.
fn reason(message: &str) -> String {
    let is_a_key = |l: &str| {
        let key = l.split_once(':').map_or("", |(key, _)| key);
        key.starts_with(char::is_uppercase) && !key.contains(' ')
    };
    let mut lines = message.lines().map(str::trim);
    let first = lines.find_map(|l| l.strip_prefix(STAY_RIGHT));
    let rest = lines.take_while(|l| !l.is_empty() && !is_a_key(l));
    first.into_iter().chain(rest).collect::<Vec<_>>().join(" ")
}

/// Whether a commit's message says why what was built before it stays right, all of it.
fn stays_right(message: &str) -> bool {
    let word = |c: char| !c.is_alphanumeric();
    let has = |why: &str, but: &str| format!(" {why} ").contains(&format!(" {but} "));
    says(message, STAY_RIGHT).is_some() && {
        let why = reason(message)
            .split(word)
            .filter(|w| !w.is_empty())
            .collect::<Vec<_>>()
            .join(" ");
        !AN_EXCEPTION.iter().any(|but| has(&why, but))
    }
}

/// The commits (each one's short hash and message) that fix a wrong answer and leave open whether what was
/// built before stays right, `text` being the file after them.
fn open<'a>(commits: &'a [(String, String)], text: &str) -> Vec<&'a str> {
    if changed_since_release(text) {
        return Vec::new();
    }
    let fixes = |m: &str| {
        let keys = ["Soundness-Fix:", "Correctness-Fix:"];
        keys.iter().any(|k| says(m, k).is_some()) && !stays_right(m)
    };
    let of = commits.iter().filter(|(_, m)| fixes(m));
    of.map(|(hash, _)| hash.as_str()).collect()
}

/// The dates of `text` above the last release's `line`, which it may lack. (Not the older releases' lines: they change no number, so one that's
/// noted there later doesn't say that anything is built again.)
fn dates_above<'a>(text: &'a str, line: &str) -> Option<Vec<&'a str>> {
    let all: Vec<&str> = lines(text).collect();
    let at = all.iter().rposition(|l| *l == line)?;
    let is_date = |l: &&str| !l.starts_with("release ");
    Some(all[..at].iter().copied().filter(is_date).collect())
}

/// The line of the last release in `text`.
fn last_line(text: &str) -> Option<&str> {
    lines(text).filter(|l| l.starts_with("release ")).last()
}

/// The commit by which the branch at `from` got what `has` asks of a commit's file, with its parents: the last one that has it, going back
/// from each merge to what the branch had before.
fn got(root: &Path, from: &str, has: &dyn Fn(&str) -> bool) -> Result<Vec<String>, String> {
    let log = ["log", "--first-parent", "--format=%H %P", from, "--", FILE];
    let log = crate::release::git(root, &log)?;
    let commits = log
        .lines()
        .map(|l| l.split(' ').map(str::to_string).collect::<Vec<_>>());
    let of = |text: &str| crate::release::git(root, &["show", &format!("{text}:{FILE}")]);
    // (a commit from before the file has none)
    let by = commits.take_while(|c| of(&c[0]).is_ok_and(|text| has(&text)));
    by.last()
        .ok_or_else(|| format!("{FILE}: {from} hasn't got what it's asked for"))
}

/// The commit from which on what `HEAD` of `root` has isn't in the last release: the one by which the branch got that release's line and the dates
/// above it, by itself or by a merge. (A version's release has repairs above the merge of `main`'s, their date above the release's line.)
/// Where a merge brought them from a side for the same Lean, the release was made there, so it goes on from that side: what this branch had
/// beside it isn't in the release. A side for another Lean (`main`, on a version's branch) only brings the lines: this Lean's release is made
/// of the merge, with all that the branch had. (Until Dec 25, 2026 the commit that wrote the release's line counted, `main`'s on every
/// branch, and 36 to 50 repairs released long ago were newer on each version's.)
fn last_release(root: &Path) -> Result<Option<String>, String> {
    let at = |commit: &str| crate::release::git(root, &["show", &format!("{commit}:{FILE}")]);
    let now = at("HEAD")?;
    let Some(line) = last_line(&now) else {
        return Ok(None);
    };
    let dates = dates_above(&now, line);
    let has_them = |text: &str| dates_above(text, line) == dates;
    let mut from = "HEAD".to_string();
    loop {
        let mut commit = got(root, &from, &has_them)?.into_iter();
        let (by, before) = (commit.next(), commit.next());
        let same_lean = |side: &str| {
            before
                .as_ref()
                .is_some_and(|b| lean_of(root, side) == lean_of(root, b))
        };
        let made = |side: &String| at(side).is_ok_and(|text| has_them(&text)) && same_lean(side);
        match commit.find(made) {
            Some(side) => from = side,
            None => return Ok(by),
        }
    }
}

/// Refuses a file `now` that lacks a line of `of`, whose lines are `before`.
fn has_all(before: &str, now: &str, of: &str) -> Result<(), String> {
    match lost(before, now)[..] {
        [] => Ok(()),
        ref lost => Err(format!(
            "pre-push: {FILE} lacks lines of {of}: {} (spec 017 FR73: a number would come back)",
            lost.join(", ")
        )),
    }
}

/// Checks the file at `HEAD` against that of `base`, and the commits that the last release hasn't got. (Not only those from
/// `base`: a release that's made on a branch of its own comes to `main` by a merge, and `main`'s repairs aren't in it.)
pub fn pre_push(base: &str) -> Result<(), String> {
    check(&crate::util::repo_root(), base)
}

fn check(root: &Path, base: &str) -> Result<(), String> {
    let git = |args: &[&str]| crate::release::git(root, args);
    let now = std::fs::read_to_string(root.join(FILE)).map_err(|e| format!("{FILE}: {e}"))?;
    // (the commit that adds the file has none before it)
    if let Ok(before) = git(&["show", &format!("{base}:{FILE}")]) {
        has_all(&before, &now, "main's")?;
    }
    let since = last_release(root)?.unwrap_or_else(|| base.to_string());
    // A merge that brought the release's line without a date above it: the repairs that came with it would have the older release's number.
    let committed = git(&["show", &format!("HEAD:{FILE}")])?;
    if let Some(line) = last_line(&committed) {
        let by = got(root, "HEAD", &|text| lines(text).any(|l| l == line))?;
        for side in by.iter().skip(2) {
            let theirs = git(&["show", &format!("{side}:{FILE}")])?;
            has_all(&theirs, &now, &format!("{side}, which this branch merged"))?;
        }
    }
    let log = git(&["log", "--format=%h%x1f%B%x1e", &format!("{since}..HEAD")])?;
    let commits: Vec<(String, String)> = log
        .split('\x1e')
        .filter_map(|c| c.trim_start().split_once('\x1f'))
        .map(|(hash, message)| (hash.to_string(), message.to_string()))
        .collect();
    let open = open(&commits, &now);
    if open.is_empty() {
        return Ok(());
    }
    Err(format!(
        "pre-push: {} commit(s) that the last release hasn't got fix a wrong answer, {} the newest: what was built before is \
         built again when {FILE} has a date below that release's line (spec 017 FR73); if it stays right all the same, say \
         why on a `{STAY_RIGHT}` line of the message, with no exception in it ({}): what's wrong there would stay",
        open.len(),
        open[0],
        AN_EXCEPTION.join(", ")
    ))
}

/// Asks that the newest release that `readme` tells to install, if any, has its line in `text`: without it a repair that comes after the release finds a
/// date below the release before, adds none, and what the release's slean built wrong would be taken for right.
pub fn has_the_release(readme: &str, text: &str) -> Result<(), String> {
    let tags = readme.split(|c: char| c.is_whitespace() || "`()[]\"'<>".contains(c));
    let tags = tags.map(|w| w.rsplit([':', '/']).next().unwrap_or(w));
    let Some([a, b, c]) = tags
        .filter_map(|w| Tag::parse(w).ok())
        .map(|tag| tag.version)
        .max()
    else {
        return Ok(());
    };
    let its = format!("release {a}.{b}.{c}");
    if lines(text).any(|l| l == its) {
        return Ok(());
    }
    Err(format!(
        "{FILE} has no line `{its}`, which README.md tells to install: add it at the end, before any repair of a wrong answer that comes after that \
         release has its date there (spec 017 FR73)"
    ))
}

/// [`has_the_release`] of the files at `root`.
pub fn newest_release(root: &Path) -> Result<(), String> {
    let read = |f: &str| std::fs::read_to_string(root.join(f)).map_err(|e| format!("{f}: {e}"));
    has_the_release(&read("README.md")?, &read(FILE)?)
}

/// Refuses the release `version` at `commit` unless it is the last line there.
pub fn cut(root: &Path, commit: &str, version: [u32; 3]) -> Result<(), String> {
    let text = crate::release::git(root, &["show", &format!("{commit}:{FILE}")])?;
    let want = format!("release {}.{}.{}", version[0], version[1], version[2]);
    if lines(&text).last() == Some(want.as_str()) {
        return Ok(());
    }
    Err(format!(
        "the last line of {FILE} at {commit} isn't `{want}`: add it, so that the next fix gets a number of its own (spec 017 FR73)"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR73: a line of main's that is gone, or in another place, is found; a new one is none.
    #[test]
    fn main_s_lines_stay() {
        let base = "# words\nrelease 1.9.0\n2026-12-22\n2026-12-24\n";
        assert!(lost(base, "release 1.9.0\n2026-12-22\n2026-12-24\n2026-12-25\n").is_empty());
        assert!(lost(base, "release 1.9.0\n2026-12-22\n2026-12-23\n2026-12-24\n").is_empty());
        assert_eq!(lost(base, "release 1.9.0\n2026-12-22\n"), ["2026-12-24"]);
        assert_eq!(
            lost(base, "release 1.9.0\n2026-12-24\n2026-12-22\n"),
            ["2026-12-24"]
        );
        assert!(lost(slean_base::made::REBUILDS, slean_base::made::REBUILDS).is_empty());
    }

    /// spec 017 FR73: the newest release that the README names, of whatever Lean, has its line; one that only has the older ones, or a line that begins alike,
    /// is refused. (1.25.0 had none, on no branch: it was cut without `release cut`, which asks.)
    #[test]
    fn the_release_to_install_has_its_line() {
        let readme = "elan toolchain install vjeux/slean:v4.36.0-slean.1.25.0\n[the v4.35.0-slean.1.9.0 release](https://github.com/x/releases/tag/v4.35.0-slean.1.9.0)";
        let before = "release 1.9.0\n2026-12-26\nrelease 1.24.0\n2026-12-27\n";
        let wrong = has_the_release(readme, before).unwrap_err();
        assert!(wrong.contains("`release 1.25.0`"), "{wrong}");
        assert!(has_the_release(readme, &format!("{before}release 1.25.01\n")).is_err());
        assert!(has_the_release(readme, &format!("{before}release 1.25.0\n")).is_ok());
        assert!(has_the_release(readme, &format!("{before}release 1.25.0\n2026-12-28\n")).is_ok());
        assert!(has_the_release("no release yet", before).is_ok());
        newest_release(&crate::util::repo_root()).unwrap();
    }

    /// spec 017 FR73: a commit that fixes a wrong answer needs a line since the last release, unless it
    /// says why what was built before stays right.
    #[test]
    fn a_fix_says_whether_what_was_built_before_stays_right() {
        let commit = |m: &str| ("abc".to_string(), m.to_string());
        let released = "release 1.9.0\n2026-12-22\nrelease 1.10.0\n";
        let since = format!("{released}2027-01-03\n");
        for fix in ["Soundness-Fix: #40", "Correctness-Fix: a-key"] {
            let one = [commit(&format!("fix it\n\n{fix}\n"))];
            assert_eq!(open(&one, released), ["abc"]);
            assert!(open(&one, &since).is_empty());
            let why = [commit(&format!(
                "fix it\n\n{fix}\n{STAY_RIGHT} only a message\n"
            ))];
            assert!(open(&why, released).is_empty());
            let nothing = [commit(&format!("fix it\n\n{fix}\n{STAY_RIGHT}\n"))];
            assert_eq!(open(&nothing, released), ["abc"]);
            let an_exception = [commit(&format!(
                "fix it\n\n{fix}\n{STAY_RIGHT} a module has the wrong value only where it computed one\n"
            ))];
            assert_eq!(open(&an_exception, released), ["abc"]);
            assert!(open(&an_exception, &since).is_empty());
            let on_the_next_line = [commit(&format!(
                "fix it\n\n{fix}\n{STAY_RIGHT} the same terms, but\nwhere it computed one\nRead by t.\n"
            ))];
            assert_eq!(open(&on_the_next_line, released), ["abc"]);
            // (another line's words aren't the reason's, and a thrown exception is none)
            let others = [commit(&format!(
                "fix it\n\n{fix}\n{STAY_RIGHT} an exception ended it,\nand nothing was written\nSweep: every one but for two\n"
            ))];
            assert!(open(&others, released).is_empty());
        }
        let others = [commit("a word"), commit("fix it\n\nSoundness-Fix: none\n")];
        assert!(open(&others, released).is_empty());
        assert!(changed_since_release("2026-12-22\n") && !changed_since_release("release 1.9.0\n"));
    }

    /// spec 017 FR73: when a release that was made on a branch of its own comes to `main`, `main`'s repairs, which it hasn't
    /// got, need a line below it: with the release as the last line both have one number, and what the release's slean built
    /// wrong would be taken for right.
    #[test]
    fn a_release_from_a_branch_leaves_mains_repairs_their_number() {
        let root = std::env::temp_dir().join(format!("slean-rebuilds-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join(FILE).parent().unwrap()).unwrap();
        let git = |args: &[&str]| crate::release::git(&root, args).unwrap();
        let commit = |text: &str, message: &str| {
            std::fs::write(root.join(FILE), text).unwrap();
            git(&["add", "-A"]);
            git(&["commit", "-q", "--allow-empty", "-m", message]);
        };
        git(&["init", "-q", "-b", "main"]);
        git(&["config", "user.name", "t"]);
        git(&["config", "user.email", "t@t"]);
        let (old, day) = ("release 1.0.0\n", "release 1.0.0\n2026-12-23\n");
        commit(old, "a release");
        git(&["branch", "released"]);
        let fix = "fix it\n\nCorrectness-Fix: a-key\n";
        commit(old, fix);
        let missing = check(&root, "HEAD~1").unwrap_err();
        assert!(
            missing.contains("1 commit(s) that the last release hasn't got"),
            "{missing}"
        );
        commit(day, "a line");
        check(&root, "HEAD~2").unwrap();
        // the release has other repairs, and a line for them
        git(&["checkout", "-q", "released"]);
        let next = format!("{day}release 1.0.1\n");
        commit(&next, fix);
        check(&root, "main~2").unwrap();
        git(&["checkout", "-q", "main"]);
        // (both sides add lines at the end)
        git(&[
            "merge", "-q", "--no-ff", "-X", "theirs", "-m", "merge", "released",
        ]);
        assert_eq!(std::fs::read_to_string(root.join(FILE)).unwrap(), next);
        let missing = check(&root, "HEAD~1").unwrap_err();
        assert!(
            missing.contains("1 commit(s) that the last release hasn't got"),
            "{missing}"
        );
        commit(&format!("{next}2026-12-23\n"), "main's own");
        check(&root, "HEAD~2").unwrap();
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 017 FR73: on a branch for another Lean the last release is the merge that brought its line: a repair from before it needs none, one
    /// from after it does, whoever wrote the line and when.
    #[test]
    fn a_version_s_branch_counts_from_the_merge_of_a_release() {
        let root = std::env::temp_dir().join(format!("slean-rebuilds-of-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let git = |args: &[&str]| crate::release::git(&root, args).unwrap();
        let commit = |file: &str, text: &str, message: &str| {
            std::fs::create_dir_all(root.join(file).parent().unwrap()).unwrap();
            std::fs::write(root.join(file), text).unwrap();
            git(&["add", "-A"]);
            git(&["commit", "-q", "--allow-empty", "-m", message]);
        };
        let lean = |v: &str| {
            let says = format!("pub const VERSION: &str = \"{v}\";\n");
            commit("engines/slean-base/src/lean_release.rs", &says, "a Lean");
        };
        std::fs::create_dir_all(&root).unwrap();
        git(&["init", "-q", "-b", "main"]);
        git(&["config", "user.name", "t"]);
        git(&["config", "user.email", "t@t"]);
        lean("4.2.0");
        let (old, new) = ("release 1.0.0\n", "release 1.0.0\nrelease 1.1.0\n");
        commit(FILE, old, "a release");
        git(&["checkout", "-q", "-b", "older"]);
        lean("4.1.0");
        let fix = |n: &str| commit(n, "a line\n", "fix it\n\nCorrectness-Fix: a-key\n");
        let open = |root: &Path| match check(root, "HEAD~1") {
            Ok(()) => 0,
            Err(e) => e.split(' ').nth(1).unwrap().parse::<usize>().unwrap(),
        };
        fix("a");
        assert_eq!(open(&root), 1, "not in 1.0.0, which began this branch");
        git(&["checkout", "-q", "main"]);
        fix("b");
        commit(FILE, new, "the next release");
        // (`main`'s own repair is in it, by the commit that wrote the line)
        assert_eq!(open(&root), 0);
        git(&["checkout", "-q", "older"]);
        git(&["merge", "-q", "--no-ff", "-m", "merge", "main"]);
        assert_eq!(open(&root), 0, "both are in this Lean's 1.1.0");
        // (one that goes into this Lean's 1.1.0 after the merge, its date above the release's line)
        std::fs::write(root.join("e"), "a line\n").unwrap();
        let dated = "release 1.0.0\n2026-12-24\nrelease 1.1.0\n";
        commit(FILE, dated, "fix it\n\nCorrectness-Fix: a-key\n");
        assert_eq!(open(&root), 0);
        fix("c");
        assert_eq!(open(&root), 1);
        commit(FILE, &format!("{dated}2026-12-25\n"), "a line");
        assert_eq!(open(&root), 0);

        // A release that's made on a branch of its own, while the version's branch goes on: what that got meanwhile isn't in it.
        git(&["checkout", "-q", "main"]);
        commit(
            FILE,
            &format!("{new}2026-12-25\nrelease 1.2.0\n"),
            "one more release",
        );
        let next = format!("{dated}2026-12-25\nrelease 1.2.0\n");
        git(&["checkout", "-q", "-b", "release", "older"]);
        // (both sides have the date's line now)
        git(&[
            "merge",
            "-q",
            "--no-ff",
            "-X",
            "theirs",
            "-m",
            "1.2.0 for 4.1.0",
            "main",
        ]);
        assert_eq!(std::fs::read_to_string(root.join(FILE)).unwrap(), next);
        assert_eq!(open(&root), 0);
        git(&["checkout", "-q", "older"]);
        fix("d");
        git(&[
            "merge",
            "-q",
            "--no-ff",
            "-m",
            "the release comes back",
            "release",
        ]);
        assert_eq!(std::fs::read_to_string(root.join(FILE)).unwrap(), next);
        assert_eq!(open(&root), 1);

        // A merge in which `main`'s date gets lost: the repair behind it is new here, and the number would be 1.2.0's.
        git(&["checkout", "-q", "main"]);
        fix("f");
        let mains = format!("{new}2026-12-25\nrelease 1.2.0\n2026-12-26\nrelease 1.3.0\n");
        commit(FILE, &mains, "1.3.0");
        git(&["checkout", "-q", "older"]);
        git(&[
            "merge", "-q", "--no-ff", "-X", "ours", "-m", "merge", "main",
        ]);
        let whole = format!("{next}2026-12-26\nrelease 1.3.0\n");
        commit(FILE, &whole.replace("2026-12-26\n", ""), "by hand");
        git(&["reset", "-q", "--soft", "HEAD~1"]);
        git(&["commit", "-q", "--amend", "--no-edit"]);
        let missing = check(&root, "HEAD~1").unwrap_err();
        assert!(
            missing.contains("lacks lines of") && missing.contains("2026-12-26"),
            "{missing}"
        );
        // (nor with a date of the branch's own above that line)
        let own = whole.replace("2026-12-26", "2026-12-27");
        commit(FILE, &own, "its own");
        assert!(check(&root, "HEAD~1").unwrap_err().contains("2026-12-26"));
        let whole = own.replace("2026-12-27", "2026-12-26\n2026-12-27");
        commit(FILE, &whole, "the date");
        check(&root, "HEAD~1").unwrap();

        // (an older release's line, noted later, isn't a date)
        fix("g");
        commit(
            FILE,
            &whole.replace("release 1.3.0", "release 1.2.1\nrelease 1.3.0"),
            "a note",
        );
        assert_eq!(open(&root), 1);
        let _ = std::fs::remove_dir_all(&root);
    }
}

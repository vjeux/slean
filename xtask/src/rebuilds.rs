//! spec 017 FR73: the lines that give what slean's builds write its number (`rebuilds.txt` of slean-base).
//! A number must never come back, so main's lines stay; a commit that says it fixes a wrong answer, and that
//! the last release hasn't got, has a line below that release, or says why modules built before stay right; and
//! a release is the last line when it is cut, so that the next fix adds one.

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
    let last = lines(text).filter(|l| l.starts_with("release ")).last();
    let after = last
        .and_then(|r| text.rsplit_once(r))
        .map_or(text, |(_, after)| after);
    changes(after).next().is_some()
}

/// What a commit's message says on a line `key`, if it's something but `none`.
fn says<'a>(message: &'a str, key: &str) -> Option<&'a str> {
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

/// The commit that added the last release's line to the file at `HEAD` of `root`.
fn last_release(root: &Path) -> Result<Option<String>, String> {
    let blamed = crate::release::git(root, &["blame", "-l", "-s", "HEAD", "--", FILE])?;
    let of = |l: &str| {
        let (_, line) = l.split_once(") ")?;
        let commit = l.split(' ').next()?.trim_start_matches('^');
        line.starts_with("release ").then(|| commit.to_string())
    };
    Ok(blamed.lines().filter_map(of).last())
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
        let lost = lost(&before, &now);
        if !lost.is_empty() {
            return Err(format!(
                "pre-push: {FILE} lacks lines of main's: {} (spec 017 FR73: a number would come back)",
                lost.join(", ")
            ));
        }
    }
    let since = last_release(root)?.unwrap_or_else(|| base.to_string());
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

/// Refuses to cut the release `version` at `commit` unless it is the last line there.
pub fn cut(root: &Path, commit: &str, version: [u32; 3]) -> Result<(), String> {
    let text = crate::release::git(root, &["show", &format!("{commit}:{FILE}")])?;
    let want = format!("release {}.{}.{}", version[0], version[1], version[2]);
    if lines(&text).last() == Some(want.as_str()) {
        return Ok(());
    }
    Err(format!(
        "release cut: the last line of {FILE} at {commit} isn't `{want}`: add it, so that the next fix gets a \
         number of its own (spec 017 FR73)"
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
}

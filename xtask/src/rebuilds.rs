//! spec 017 FR73: the lines that give what slean's builds write its number (`rebuilds.txt` of slean-base).
//! A number must never come back, so main's lines stay; a commit that says it fixes a wrong answer has a
//! line since the last release, or says why modules built before stay right; and a release is the last line
//! when it is cut, so that the next fix adds one.

use slean_base::made::{changes, lines};
use std::path::Path;

const FILE: &str = "engines/slean-base/rebuilds.txt";

/// The line of a commit's message that says why modules built before it stay right.
const STAY_RIGHT: &str = "Old-Modules-Stay-Right:";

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

/// Whether a commit's message has a line `key` that says something but `none`.
fn says(message: &str, key: &str) -> bool {
    let said = message
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix(key));
    said.map(str::trim).any(|v| !v.is_empty() && v != "none")
}

/// The commits (each one's short hash and message) that fix a wrong answer and leave open whether what was
/// built before stays right, `text` being the file after them.
fn open<'a>(commits: &'a [(String, String)], text: &str) -> Vec<&'a str> {
    if changed_since_release(text) {
        return Vec::new();
    }
    let fixes = |m: &str| {
        let keys = ["Soundness-Fix:", "Correctness-Fix:"];
        keys.iter().any(|k| says(m, k)) && !says(m, STAY_RIGHT)
    };
    let of = commits.iter().filter(|(_, m)| fixes(m));
    of.map(|(hash, _)| hash.as_str()).collect()
}

/// Checks the commits from `base` to `HEAD`.
pub fn pre_push(base: &str) -> Result<(), String> {
    let root = crate::util::repo_root();
    let git = |args: &[&str]| crate::release::git(&root, args);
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
    let log = git(&["log", "--format=%h%x1f%B%x1e", &format!("{base}..HEAD")])?;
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
        "pre-push: {} fix a wrong answer: what was built before is built again when {FILE} has today's date \
         as a line, once since the last release (spec 017 FR73); if it stays right all the same, say why on a \
         `{STAY_RIGHT}` line of the message",
        open.join(", ")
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
        }
        let others = [commit("a word"), commit("fix it\n\nSoundness-Fix: none\n")];
        assert!(open(&others, released).is_empty());
        assert!(changed_since_release("2026-12-22\n") && !changed_since_release("release 1.9.0\n"));
    }
}

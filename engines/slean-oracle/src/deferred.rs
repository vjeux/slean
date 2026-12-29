//! Tests deferred until heartbeat parity (spec 040 FR8; spec 001 FR5 and DEC-6): heartbeat
//! parity waits until after the port, so an item listed in `data/deferred-heartbeat.txt` whose
//! difference from the reference involves heartbeats or a timeout is reported as declined,
//! "deferred: heartbeat", instead of failing. A listed item failing for another reason still
//! fails; one that passes is reported for removal from the list.

use crate::corpus::{ItemResult, Status};
use std::collections::BTreeMap;

/// The tracked list.
pub const LIST: &str = include_str!("../data/deferred-heartbeat.txt");

/// The decline reason of a deferred item (`deferred: heartbeat`, then why in parentheses when the
/// list says): `--strict` lets it pass (spec 040 FR20).
pub const REASON: &str = "deferred: heartbeat";

/// `(corpus, item id) → why`, from the list's text.
pub fn parse(text: &str) -> BTreeMap<(String, String), String> {
    let mut out = BTreeMap::new();
    for l in text.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let (entry, why) = match l.split_once('#') {
            Some((e, w)) => (e.trim(), w.trim().to_string()),
            None => (l, String::new()),
        };
        let mut parts = entry.split_whitespace();
        if let (Some(corpus), Some(id)) = (parts.next(), parts.next()) {
            out.insert((corpus.to_string(), id.to_string()), why);
        }
    }
    out
}

/// Whether an item's difference involves heartbeats or a timeout (the elaborator's
/// `(deterministic) timeout` or the kernel's `(kernel) deterministic timeout`).
pub fn involves_heartbeats(detail: &str) -> bool {
    let d = detail.to_lowercase();
    d.contains("heartbeat")
        || d.contains("deterministic) timeout")
        || d.contains("(kernel) deterministic timeout")
        || d.contains("maxheartbeats")
}

/// Whether `line` is of the error that Lean gives where it comes to a limit of heartbeats, the elaborator's (`throwMaxHeartbeat`) or the
/// kernel's. (An option's name, or a text of a test's own about heartbeats, is none.)
pub fn is_a_limit_reached(line: &str) -> bool {
    let of_the_elaborator = line.contains("(deterministic) timeout")
        && line.contains("maximum number of heartbeats (")
        && line.contains(") has been reached");
    of_the_elaborator || line.contains("(kernel) deterministic timeout")
}

/// The list's corpus for a corpus's name: a subset of Lean's tests (lean-tests-smoke) and another
/// Lean version's tests (lean-tests-4.37, lean-tests-smoke-4.37; spec 036 FR5) share lean-tests'
/// list (frontend, Dec 12: try_heartbeats failed in the smoke while the full run declined it;
/// Dec 14: 3554 failed in lean-tests-4.37 while lean-tests declined it).
pub fn list_corpus(corpus: &str) -> &str {
    // (Lean's tests without their scripts, by the same names: `corpora::derived::LeanFiles`)
    if corpus == "lean-files" {
        return "lean-tests";
    }
    let is_version = |v: &str| {
        let mut parts = v.split('.');
        let all_digits = |p: &str| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit());
        matches!((parts.next(), parts.next(), parts.next()), (Some(a), Some(b), None) if all_digits(a) && all_digits(b))
    };
    let corpus = match corpus.rsplit_once('-') {
        Some((base, v)) if is_version(v) => base,
        _ => corpus,
    };
    corpus.strip_suffix("-smoke").unwrap_or(corpus)
}

/// Applies the list to a corpus's results; notes name listed items that pass.
pub fn apply(
    list: &BTreeMap<(String, String), String>,
    corpus: &str,
    results: &mut [ItemResult],
    notes: &mut Vec<String>,
) {
    let corpus = list_corpus(corpus);
    for r in results.iter_mut() {
        let Some(why) = list.get(&(corpus.to_string(), r.id.clone())) else {
            continue;
        };
        match r.status {
            Status::Fail if involves_heartbeats(&r.detail) => {
                r.status = Status::Declined;
                r.decline_reason = Some(if why.is_empty() {
                    REASON.to_string()
                } else {
                    format!("{REASON} ({why})")
                });
            }
            Status::Fail => {
                r.detail.push_str(
                    "\n(listed in data/deferred-heartbeat.txt, but this difference involves neither heartbeats nor a timeout, so it fails)",
                );
            }
            Status::Pass => notes.push(format!(
                "{} is listed in data/deferred-heartbeat.txt but passes: remove it from the list",
                r.id
            )),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Mode;

    fn result(id: &str, status: Status, detail: &str) -> ItemResult {
        ItemResult {
            status,
            detail: detail.into(),
            reference_ok: Some(true),
            ..ItemResult::new(id, Mode::Elab)
        }
    }

    /// spec 040 FR8: a listed test whose only difference is a heartbeat count is deferred,
    /// not failed; a listed test failing otherwise still fails; a listed test that passes is
    /// reported for removal; unlisted tests are untouched.
    #[test]
    fn deferred_heartbeat_items_do_not_block() {
        let list = parse(
            "# header\nlean-tests tests/elab/a.lean  # times out at another count\nlean-tests tests/elab/b.lean\nlean-tests tests/elab/c.lean\n",
        );
        assert_eq!(list.len(), 3);
        assert!(parse(LIST).is_empty() || parse(LIST).keys().all(|(c, _)| !c.is_empty()));
        let mut rs = vec![
            result(
                "tests/elab/a.lean",
                Status::Fail,
                "- error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)",
            ),
            result("tests/elab/b.lean", Status::Fail, "- expected 3\n+ got 4"),
            result("tests/elab/c.lean", Status::Pass, ""),
            result("tests/elab/d.lean", Status::Fail, "heartbeats differ"),
        ];
        // The kernel's timeout, asserted by a test's #guard_msgs, involves heartbeats too.
        assert!(involves_heartbeats(
            "+error: Docstring on `#guard_msgs` does not match generated message:\n+- error: (kernel) deterministic timeout"
        ));
        // One that says so itself, and none that only names the option.
        assert!(is_a_limit_reached(
            "f.lean:1:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"
        ));
        assert!(is_a_limit_reached("error: (kernel) deterministic timeout"));
        for other in [
            "error: Unknown option `maxHeartbeats._boxed`",
            "Use `set_option maxHeartbeats <num>` to set the limit.",
            "Used 12 heartbeats",
        ] {
            assert!(!is_a_limit_reached(other), "{other}");
        }
        let mut notes = vec![];
        apply(&list, "lean-tests", &mut rs, &mut notes);
        assert_eq!(rs[0].status, Status::Declined);
        assert_eq!(
            rs[0].decline_reason.as_deref(),
            Some("deferred: heartbeat (times out at another count)")
        );
        assert_eq!(rs[1].status, Status::Fail);
        assert!(
            rs[1]
                .detail
                .contains("involves neither heartbeats nor a timeout")
        );
        assert_eq!(rs[2].status, Status::Pass);
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("tests/elab/c.lean"));
        assert_eq!(rs[3].status, Status::Fail);
        // Another corpus's items are not matched.
        let mut other = vec![result("tests/elab/a.lean", Status::Fail, "heartbeats")];
        apply(&list, "slean-tests", &mut other, &mut notes);
        assert_eq!(other[0].status, Status::Fail);
        // A subset of Lean's tests (lean-tests-smoke) shares lean-tests' list.
        let mut smoke = vec![result("tests/elab/a.lean", Status::Fail, "heartbeats")];
        apply(&list, "lean-tests-smoke", &mut smoke, &mut notes);
        assert_eq!(smoke[0].status, Status::Declined);
    }

    /// spec 040 FR8 with spec 036 FR5: another Lean version's test suite (lean-tests-4.37) and
    /// its smoke subset share lean-tests' list, so a deferred heartbeat difference (3554 on
    /// v4.37.0-rc2) is declined there as it is on v4.36; other corpora keep their own names.
    #[test]
    fn deferred_heartbeat_items_cover_other_lean_versions() {
        assert_eq!(list_corpus("lean-tests-4.37"), "lean-tests");
        assert_eq!(list_corpus("lean-tests-smoke-4.37"), "lean-tests");
        assert_eq!(list_corpus("lean-tests-smoke"), "lean-tests");
        assert_eq!(list_corpus("lean-tests"), "lean-tests");
        assert_eq!(list_corpus("slean-tests"), "slean-tests");
        assert_eq!(list_corpus("mathlib-modules"), "mathlib-modules");
        let list = parse("lean-tests tests/elab/3554.lean  # maxRecDepth before the timeout\n");
        let detail = "+3554.lean:16:34-16:37: error: maximum recursion depth has been reached\n- error: (deterministic) timeout, maximum number of heartbeats (100) has been reached";
        for corpus in ["lean-tests-4.37", "lean-tests-smoke-4.37"] {
            let mut rs = vec![result("tests/elab/3554.lean", Status::Fail, detail)];
            let mut notes = vec![];
            apply(&list, corpus, &mut rs, &mut notes);
            assert_eq!(rs[0].status, Status::Declined, "{corpus}");
        }
    }
}

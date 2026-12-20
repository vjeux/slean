//! The landing gate (spec 004 FR2; DEC-3, throughput first): a port lands after Lean's tests pass
//! with slean as users run it (plain mode). Check mode went with the compiled originals (Phase 1B
//! step 4). Everything slower (lean-bench, Mathlib, the memory-error runs) runs after landing.

use crate::corpus::Status;

/// The items of Lean's tests a landing gate with a complete toolchain declines (spec 004 FR2):
/// tests/elab/3554.lean (a deferred heartbeat difference), rc_sticky, and the two Lake tests that
/// build the negative natural number literal exploit, which slean's kernel refuses as
/// `slean: unsupported:` (DIFFERENCES.md, "Terms slean's kernel cannot hold"; perf-kernel,
/// Dec 16, 29b85399). Any other decline means part of the corpus did not run (Dec 10: a gate on a
/// slean binary without its `lake` declined 31 Lake tests as "slean was not run" and still passed).
pub const STANDING_DECLINES: &[&str] = &[
    "tests/elab/3554.lean",
    "tests/misc_dir/rc_sticky",
    "tests/lake/tests/challenge-olean-issue",
    "tests/lake/tests/check-audit-reject",
];

/// The declined items of a landing gate's plain run outside [`STANDING_DECLINES`] and Lean's
/// tests on the deferred heartbeat list (spec 001 FR5: a listed test whose difference involves
/// heartbeats is declined by design, so its decline is standing too) or the documented
/// differences list (spec 040 FR88).
pub fn unexpected_declines<'a>(declined: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let deferred = crate::deferred::parse(crate::deferred::LIST);
    let differences = crate::deferred::parse(crate::differences::LIST);
    declined
        .into_iter()
        .filter(|id| {
            let key = ("lean-tests".to_string(), id.to_string());
            !STANDING_DECLINES.contains(id)
                && !deferred.contains_key(&key)
                && !differences.contains_key(&key)
        })
        .map(String::from)
        .collect()
}

/// The gate's verdict from each run's item statuses: every item passes (or is declined) in
/// every run, and a plain run is among them.
pub fn landing_gate_verdict(runs: &[(String, Vec<Status>)]) -> Result<(), String> {
    let mut problems = vec![];
    for (label, statuses) in runs {
        let bad = statuses
            .iter()
            .filter(|s| matches!(s, Status::Fail | Status::Timeout | Status::Error))
            .count();
        if bad > 0 {
            problems.push(format!(
                "{label} mode: {bad} item(s) fail, time out or error"
            ));
        }
        if statuses.is_empty() {
            problems.push(format!("{label} mode: no item ran"));
        }
    }
    if !runs.iter().any(|(l, _)| l == "plain") {
        problems.push("the gate needs a plain run".to_string());
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("; "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2: the landing gate runs all of Lean's tests: a decline beyond the standing
    /// ones (3554.lean, rc_sticky, the two negative-literal Lake tests) is named and fails the gate.
    #[test]
    fn declines_beyond_the_standing_ones_fail_the_gate() {
        assert!(
            unexpected_declines(["tests/elab/3554.lean", "tests/misc_dir/rc_sticky"]).is_empty()
        );
        assert!(
            unexpected_declines([
                "tests/lake/tests/challenge-olean-issue",
                "tests/lake/tests/check-audit-reject"
            ])
            .is_empty()
        );
        // a test on the deferred heartbeat list is a standing decline as well
        assert!(unexpected_declines(["tests/elab/try_heartbeats.lean"]).is_empty());
        assert_eq!(
            unexpected_declines(["tests/elab/3554.lean", "tests/lake/tests/env"]),
            vec!["tests/lake/tests/env".to_string()]
        );
    }

    /// spec 004 FR2: the landing gate is its plain run: an item failing, timing out or erroring
    /// fails it, passes and declines don't (positive control), and a run with no item fails.
    #[test]
    fn the_landing_gate_is_its_plain_run() {
        let plain = |s: Vec<Status>| vec![("plain".to_string(), s)];
        assert!(landing_gate_verdict(&plain(vec![Status::Pass, Status::Declined])).is_ok());
        for bad in [Status::Fail, Status::Timeout, Status::Error] {
            let e = landing_gate_verdict(&plain(vec![Status::Pass, bad])).unwrap_err();
            assert!(e.contains("plain mode: 1 item"), "{e}");
        }
        assert!(landing_gate_verdict(&plain(vec![])).is_err());
        assert!(landing_gate_verdict(&[("other".to_string(), vec![Status::Pass])]).is_err());
    }
}

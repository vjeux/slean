//! The landing gate (spec 004 FR2): a port lands only after the corpus passes both with the
//! ports switched on (plain mode: what users run) and in check mode (every call of a ported
//! function runs the original too and compares the results). Check mode keeps the original's
//! results, so it alone can hide a crash of the port; plain mode alone can't name the function
//! that differs.

use crate::corpus::Status;
use crate::slean::{RUST_CHECK_ENV, RUST_CHECK_LOG_ENV};
use std::path::Path;

/// The gate's two runs: their labels and what each adds to slean's environment.
pub fn landing_gate_passes(check_log: &Path) -> Vec<(String, Vec<(String, String)>)> {
    vec![
        ("plain".to_string(), vec![]),
        (
            "check".to_string(),
            vec![
                (RUST_CHECK_ENV.to_string(), "all".to_string()),
                (
                    RUST_CHECK_LOG_ENV.to_string(),
                    check_log.to_string_lossy().to_string(),
                ),
            ],
        ),
    ]
}

/// The gate's verdict from each run's item statuses and check mode's mismatch count: every item
/// passes (or is declined) in both runs, and check mode found no mismatch.
pub fn landing_gate_verdict(
    runs: &[(String, Vec<Status>)],
    mismatches: usize,
) -> Result<(), String> {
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
    if !runs.iter().any(|(l, _)| l == "plain") || !runs.iter().any(|(l, _)| l == "check") {
        problems.push("the gate needs both a plain and a check run".to_string());
    }
    if mismatches > 0 {
        problems.push(format!(
            "check mode: {mismatches} call(s) where a port's result differs from the original's"
        ));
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

    /// spec 004 FR2: the landing gate runs the corpus in plain mode and in check mode, reports
    /// both, and fails when either mode fails an item or check mode finds a mismatch.
    #[test]
    fn landing_gate_runs_plain_and_check_mode() {
        let passes = landing_gate_passes(Path::new("/tmp/check.jsonl"));
        assert_eq!(passes.len(), 2);
        assert_eq!((passes[0].0.as_str(), passes[0].1.len()), ("plain", 0));
        assert_eq!(passes[1].0, "check");
        assert!(
            passes[1]
                .1
                .contains(&(RUST_CHECK_ENV.to_string(), "all".to_string()))
        );
        assert!(
            passes[1]
                .1
                .iter()
                .any(|(k, v)| k == RUST_CHECK_LOG_ENV && v == "/tmp/check.jsonl")
        );
        let ok = vec![Status::Pass, Status::Declined];
        let run = |plain: Vec<Status>, check: Vec<Status>| {
            vec![("plain".to_string(), plain), ("check".to_string(), check)]
        };
        assert!(landing_gate_verdict(&run(ok.clone(), ok.clone()), 0).is_ok());
        // A crash only plain mode sees (check mode keeps the original's result).
        let e = landing_gate_verdict(&run(vec![Status::Pass, Status::Fail], ok.clone()), 0)
            .unwrap_err();
        assert!(e.contains("plain mode: 1 item"), "{e}");
        let e = landing_gate_verdict(&run(ok.clone(), vec![Status::Timeout, Status::Pass]), 0)
            .unwrap_err();
        assert!(e.contains("check mode: 1 item"), "{e}");
        let e = landing_gate_verdict(&run(ok.clone(), ok.clone()), 3).unwrap_err();
        assert!(e.contains("3 call(s)"), "{e}");
        assert!(landing_gate_verdict(&run(ok.clone(), ok)[..1], 0).is_err());
    }
}

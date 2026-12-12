//! The landing gate (spec 004 FR2; DEC-3, throughput first): a port lands after Lean's tests pass
//! with the ports switched on (plain mode: what users run). Check mode (every call of a ported
//! function runs the original too and compares the results) is a debugging tool, not part of the
//! gate: `--gate-check MODULES` adds a check pass on the tests coverage selects for those modules.
//! Everything slower (lean-bench, Mathlib, the memory-error runs) runs after landing.
//! Heartbeats are not compared per call (`SLEAN_CHECK_HEARTBEATS` stays off): heartbeat parity is
//! deferred until after the port (spec 001 FR5, DEC-6), and logging every call's difference made
//! check-mode logs grow to gigabytes per test. A log that has them anyway is still read: overcharges
//! are reported, never failing.

use crate::corpus::Status;
use crate::slean::{RUST_CHECK_ENV, RUST_CHECK_LOG_ENV};
use std::path::{Path, PathBuf};

/// The environment variable that makes check mode compare heartbeats per call.
pub const CHECK_HEARTBEATS_ENV: &str = "SLEAN_CHECK_HEARTBEATS";

/// One of the gate's runs: its label, what it adds to slean's environment, and the per-item
/// log variable and directory (check mode logs each item's calls separately).
pub type GatePass = (String, Vec<(String, String)>, Option<(String, PathBuf)>);

/// The gate's runs: plain mode, and a check pass only when `checked` names what check mode checks
/// (a comma-separated list of ported modules: `--gate-check`, an opt-in debugging tool).
pub fn landing_gate_passes(check_logs: &Path, checked: Option<&str>) -> Vec<GatePass> {
    let Some(checked) = checked else {
        return vec![("plain".to_string(), vec![], None)];
    };
    vec![
        ("plain".to_string(), vec![], None),
        (
            "check".to_string(),
            vec![(RUST_CHECK_ENV.to_string(), checked.to_string())],
            Some((RUST_CHECK_LOG_ENV.to_string(), check_logs.to_path_buf())),
        ),
    ]
}

/// The modules the landing gate checks: `--gate-check`'s list, else the `--affected` /
/// `--affected-by` patterns (the batch's changed modules); never empty, and never `all` (spec
/// 004 FR2: check mode runs only on what the batch changed).
pub fn gate_modules(gate_check: Option<&str>, affected: &[String]) -> Result<Vec<String>, String> {
    let from_flag: Vec<String> = gate_check
        .unwrap_or("")
        .split(',')
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    let modules = if from_flag.is_empty() {
        affected.to_vec()
    } else {
        from_flag
    };
    if modules.is_empty() {
        return Err(
            "the landing gate checks the modules a batch changes: pass --gate-check MODULES, or --affected-by REV to take them from the Rust files changed since REV"
                .into(),
        );
    }
    if modules.iter().any(|m| m == "all") {
        return Err(
            "the landing gate's check mode runs on the changed modules only (spec 004 FR2), not `all`"
                .into(),
        );
    }
    Ok(modules)
}

/// What one item's check-mode log shows.
#[derive(Debug, Default, PartialEq)]
pub struct ItemCheck {
    /// Checked processes (each logs a first line).
    pub processes: usize,
    /// Calls where the port charged more heartbeats than the original: function, call index,
    /// the original's heartbeats, the port's.
    pub over: Vec<(String, String, i64, i64)>,
    /// Calls where the port charged fewer (allowed), and the summed difference.
    pub under: usize,
    pub under_total: i64,
    /// Other mismatches (results, states): function, call, expected, actual.
    pub other: Vec<(String, String, String, String)>,
}

/// Reads an item's check-mode log (JSON lines; a missing log reads as empty).
pub fn read_item_check(text: &str) -> ItemCheck {
    let mut c = ItemCheck::default();
    for l in text.lines().filter(|l| !l.trim().is_empty()) {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(l) else {
            c.other
                .push(("?".into(), "?".into(), "a JSON line".into(), l.to_string()));
            continue;
        };
        if v.get("check").is_some() || v.get("crosscheck").is_some() {
            c.processes += 1;
            continue;
        }
        let s = |k: &str| match &v[k] {
            serde_json::Value::String(s) => s.clone(),
            serde_json::Value::Null => String::new(),
            other => other.to_string(),
        };
        let function = if s("module").is_empty() {
            s("function")
        } else {
            format!("{}.{}", s("module"), s("function"))
        };
        let hb = |k: &str| {
            s(k).strip_suffix(" heartbeats")
                .and_then(|n| n.trim().parse::<i64>().ok())
        };
        match (hb("expected"), hb("actual")) {
            (Some(e), Some(a)) if a > e => c.over.push((function, s("call"), e, a)),
            (Some(e), Some(a)) => {
                c.under += 1;
                c.under_total += e - a;
            }
            _ => c
                .other
                .push((function, s("call"), s("expected"), s("actual"))),
        }
    }
    c
}

/// The heartbeat overcharges of an item's calls, for the report (`None`: none). Reported, not
/// failing: heartbeat parity is deferred until after the port (spec 001 FR5 and DEC-6, spec
/// 004 FR11).
pub fn item_heartbeat_report(c: &ItemCheck) -> Option<String> {
    if c.over.is_empty() {
        return None;
    }
    Some(format!(
        "{} call(s) charge more heartbeats than Lean (reported; heartbeat parity is deferred): {}",
        c.over.len(),
        c.over
            .iter()
            .take(5)
            .map(|(f, call, e, a)| format!("{f} call {call}: Lean {e}, port {a} (+{})", a - e))
            .collect::<Vec<_>>()
            .join("; ")
    ))
}

/// Why an item fails in check mode, from its log (`None`: it doesn't): a call whose result or
/// state differs from the original's.
pub fn item_check_failure(c: &ItemCheck) -> Option<String> {
    let mut why = vec![];
    if !c.other.is_empty() {
        why.push(format!(
            "{} call(s) whose results differ from the original's: {}",
            c.other.len(),
            c.other
                .iter()
                .take(3)
                .map(|(f, call, e, a)| format!(
                    "{f} call {call}: expected {}, actual {}",
                    crate::slean::truncate(e, 120),
                    crate::slean::truncate(a, 120)
                ))
                .collect::<Vec<_>>()
                .join("; ")
        ));
    }
    if why.is_empty() {
        None
    } else {
        Some(why.join("\n"))
    }
}

/// The items of Lean's tests a landing gate with a complete toolchain declines (spec 004 FR2):
/// tests/elab/3554.lean (a deferred heartbeat difference) and rc_sticky. Any other decline means
/// part of the corpus did not run (Dec 10: a gate on a slean binary without its `lake` declined
/// 31 Lake tests as "slean was not run" and still passed).
pub const STANDING_DECLINES: &[&str] = &["tests/elab/3554.lean", "tests/misc_dir/rc_sticky"];

/// The declined items of a landing gate's plain run outside [`STANDING_DECLINES`] and Lean's
/// tests on the deferred heartbeat list (spec 001 FR5: a listed test whose difference involves
/// heartbeats is declined by design, so its decline is standing too).
pub fn unexpected_declines<'a>(declined: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let deferred = crate::deferred::parse(crate::deferred::LIST);
    declined
        .into_iter()
        .filter(|id| {
            !STANDING_DECLINES.contains(id)
                && !deferred.contains_key(&("lean-tests".to_string(), id.to_string()))
        })
        .map(String::from)
        .collect()
}

/// The gate's verdict from each run's item statuses (check mode's already failed by
/// [`item_check_failure`]): every item passes (or is declined) in both runs.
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

    /// spec 004 FR2: the landing gate is plain mode; check mode is an opt-in debugging pass on the
    /// spec 004 FR2: the landing gate runs all of Lean's tests: a decline beyond the standing
    /// ones (3554.lean, rc_sticky) is named and fails the gate.
    #[test]
    fn declines_beyond_the_standing_ones_fail_the_gate() {
        assert!(
            unexpected_declines(["tests/elab/3554.lean", "tests/misc_dir/rc_sticky"]).is_empty()
        );
        // a test on the deferred heartbeat list is a standing decline as well
        assert!(unexpected_declines(["tests/elab/try_heartbeats.lean"]).is_empty());
        assert_eq!(
            unexpected_declines(["tests/elab/3554.lean", "tests/lake/tests/env"]),
            vec!["tests/lake/tests/env".to_string()]
        );
    }

    /// named modules (logged per item; never `all`). Either mode failing an item fails the run.
    #[test]
    fn landing_gate_is_plain_mode_with_check_mode_opt_in() {
        let plain_only = landing_gate_passes(Path::new("/tmp/checks"), None);
        assert_eq!(plain_only.len(), 1);
        assert_eq!(
            (plain_only[0].0.as_str(), plain_only[0].1.len()),
            ("plain", 0)
        );
        let passes = landing_gate_passes(Path::new("/tmp/checks"), Some("Lean.Meta.Tactic.Lets"));
        assert_eq!(passes.len(), 2);
        assert_eq!((passes[0].0.as_str(), passes[0].1.len()), ("plain", 0));
        assert!(passes[0].2.is_none());
        assert_eq!(passes[1].0, "check");
        assert!(passes[1].1.contains(&(
            RUST_CHECK_ENV.to_string(),
            "Lean.Meta.Tactic.Lets".to_string()
        )));
        assert!(!passes[1].1.iter().any(|(k, _)| k == CHECK_HEARTBEATS_ENV));
        assert_eq!(
            passes[1].2,
            Some((RUST_CHECK_LOG_ENV.to_string(), PathBuf::from("/tmp/checks")))
        );
        let ok = vec![Status::Pass, Status::Declined];
        let run = |plain: Vec<Status>, check: Vec<Status>| {
            vec![("plain".to_string(), plain), ("check".to_string(), check)]
        };
        assert!(landing_gate_verdict(&run(ok.clone(), ok.clone())).is_ok());
        // A crash only plain mode sees (check mode keeps the original's result).
        let e =
            landing_gate_verdict(&run(vec![Status::Pass, Status::Fail], ok.clone())).unwrap_err();
        assert!(e.contains("plain mode: 1 item"), "{e}");
        let e = landing_gate_verdict(&run(ok.clone(), vec![Status::Timeout, Status::Pass]))
            .unwrap_err();
        assert!(e.contains("check mode: 1 item"), "{e}");
        // Plain mode alone is the gate; a check run alone is not.
        assert!(landing_gate_verdict(&run(ok.clone(), ok.clone())[..1]).is_ok());
        assert!(landing_gate_verdict(&run(ok.clone(), ok)[1..]).is_err());
        // The checked modules: --gate-check, else the batch's changed modules; never empty or
        // `all`.
        assert_eq!(
            gate_modules(Some("A.B, C"), &[]).unwrap(),
            vec!["A.B".to_string(), "C".to_string()]
        );
        assert_eq!(
            gate_modules(None, &["Lean.Meta.X".to_string()]).unwrap(),
            vec!["Lean.Meta.X".to_string()]
        );
        assert!(gate_modules(None, &[]).is_err());
        assert!(gate_modules(Some("all"), &[]).is_err());
    }

    /// spec 004 FR11: in check mode, a ported call charging more heartbeats
    /// than the original is reported, naming the function, the call and both counts, but does
    /// not fail the item while heartbeat parity is deferred; fewer are counted; a differing
    /// result fails.
    #[test]
    fn check_mode_reports_heartbeat_overcharges_and_fails_on_results() {
        let log = r#"{"check": "all", "pid": 1}
{"module": "Lean.Meta.Lets", "function": "f", "call": 7, "expected": "10 heartbeats", "actual": "11 heartbeats"}
{"module": "Lean.Meta.Lets", "function": "g", "call": 2, "expected": "10 heartbeats", "actual": "4 heartbeats"}
"#;
        let c = read_item_check(log);
        assert_eq!(c.processes, 1);
        assert_eq!(
            c.over,
            vec![("Lean.Meta.Lets.f".to_string(), "7".to_string(), 10, 11)]
        );
        assert_eq!((c.under, c.under_total), (1, 6));
        assert_eq!(item_check_failure(&c), None);
        let report = item_heartbeat_report(&c).unwrap();
        assert!(
            report.contains("Lean.Meta.Lets.f call 7: Lean 10, port 11 (+1)"),
            "{report}"
        );
        // Fewer only: passes.
        let c = read_item_check(
            r#"{"module": "M", "function": "g", "call": 1, "expected": "10 heartbeats", "actual": "9 heartbeats"}"#,
        );
        assert_eq!(item_check_failure(&c), None);
        assert_eq!(c.under, 1);
        // A result mismatch fails.
        let c = read_item_check(
            r#"{"module": "M", "function": "h", "call": 3, "expected": "result: 4 words", "actual": "result: 5 words (differs)"}"#,
        );
        assert!(item_check_failure(&c).unwrap().contains("M.h call 3"));
        assert_eq!(read_item_check(""), ItemCheck::default());
    }
}

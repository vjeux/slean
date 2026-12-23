//! Reports: what was checked, per mode and status, why items did not pass, and the
//! regressions against an earlier report.

use crate::corpus::{ItemResult, Mode, Status};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Report {
    pub corpus: String,
    /// Seconds since the Unix epoch when the run started.
    pub started: u64,
    pub wall_s: f64,
    pub reference: String,
    /// The slean binary and what its results' cache key is made of, unless only the reference
    /// ran.
    pub slean: Option<String>,
    /// Per side (`slean`, `reference`): results found in the cache, results computed.
    #[serde(default)]
    pub cache: Vec<(String, usize, usize)>,
    /// The shard this run checked (`I/N`, spec 040 FR91), if one.
    #[serde(default)]
    pub shard: Option<String>,
    pub notes: Vec<String>,
    pub results: Vec<ItemResult>,
}

const STATUSES: [Status; 6] = [
    Status::Pass,
    Status::Fail,
    Status::Declined,
    Status::Timeout,
    Status::Error,
    Status::NotRun,
];

impl Report {
    pub fn read(path: &Path) -> Result<Report, String> {
        let text = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn write(&self, path: &Path) -> Result<(), String> {
        let bytes = serde_json::to_vec_pretty(self).map_err(|e| e.to_string())?;
        crate::cache::write_atomic(path, &bytes)
    }

    pub fn count(&self, mode: Mode, status: Status) -> usize {
        self.results
            .iter()
            .filter(|r| r.mode == mode && r.status == status)
            .count()
    }

    /// The table of counts, the decline reasons, the reference's own failures and the
    /// failures, with at most `details` explanations of each kind.
    pub fn summary(&self, details: usize) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "{}: {} items in {:.0} s; reference {}; slean {}",
            self.corpus,
            self.results.len(),
            self.wall_s,
            self.reference,
            self.slean.as_deref().unwrap_or("not run")
        );
        if !self.cache.is_empty() {
            let parts: Vec<String> = self
                .cache
                .iter()
                .map(|(side, found, computed)| format!("{side} {found} cached / {computed} run"))
                .collect();
            let _ = writeln!(s, "results: {}", parts.join("; "));
        }
        for n in &self.notes {
            let _ = writeln!(s, "note: {n}");
        }
        // What each side's runs cost (cached results count with the usage they had when run).
        let cost = |u: &mut dyn Iterator<Item = &crate::process::Usage>| {
            let (mut n, mut wall, mut cpu) = (0usize, 0.0f64, 0.0f64);
            for x in u {
                n += 1;
                wall += x.wall_s;
                cpu += x.user_s + x.sys_s;
            }
            (n, wall, cpu)
        };
        let (rn, rw, rc) = cost(
            &mut self
                .results
                .iter()
                .filter_map(|r| r.reference_usage.as_ref()),
        );
        let (sn, sw, sc) = cost(&mut self.results.iter().filter_map(|r| r.slean_usage.as_ref()));
        if rn + sn > 0 {
            let _ = writeln!(
                s,
                "cost: reference {rn} runs, {rw:.0} s wall summed, {rc:.0} s CPU; slean {sn} runs, {sw:.0} s wall summed, {sc:.0} s CPU"
            );
        }
        let modes: Vec<Mode> = {
            let mut m: Vec<Mode> = self.results.iter().map(|r| r.mode).collect();
            m.sort();
            m.dedup();
            m
        };
        let _ = writeln!(
            s,
            "\n| mode | items | pass | fail | declined | timeout | error | not run | reference ok |"
        );
        let _ = writeln!(s, "|---|--:|--:|--:|--:|--:|--:|--:|--:|");
        for &m in &modes {
            let total = self.results.iter().filter(|r| r.mode == m).count();
            let ran_ref = self
                .results
                .iter()
                .filter(|r| r.mode == m && r.reference_ok.is_some())
                .count();
            let ref_ok = self
                .results
                .iter()
                .filter(|r| r.mode == m && r.reference_ok == Some(true))
                .count();
            let _ = write!(s, "| {} | {total} |", m.name());
            for st in STATUSES {
                let _ = write!(s, " {} |", self.count(m, st));
            }
            if ran_ref == 0 {
                let _ = writeln!(s, " not run |");
            } else {
                let _ = writeln!(s, " {ref_ok}/{ran_ref} |");
            }
        }
        // Decline reasons, most frequent first.
        let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
        for r in &self.results {
            if let Some(why) = &r.decline_reason {
                *reasons.entry(why.as_str()).or_insert(0) += 1;
            }
        }
        if !reasons.is_empty() {
            let mut v: Vec<(&str, usize)> = reasons.into_iter().collect();
            v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
            let _ = writeln!(s, "\nDeclined, by reason:");
            for (why, n) in v.iter().take(20) {
                let _ = writeln!(s, "  {n:>6}  {why}");
            }
            if v.len() > 20 {
                let _ = writeln!(s, "  … and {} more reasons", v.len() - 20);
            }
        }
        let ref_bad: Vec<&ItemResult> = self
            .results
            .iter()
            .filter(|r| r.reference_ok == Some(false))
            .collect();
        if !ref_bad.is_empty() {
            let _ = writeln!(
                s,
                "\nThe reference does not meet the expectation of {} item(s):",
                ref_bad.len()
            );
            for r in ref_bad.iter().take(details) {
                let _ = writeln!(s, "- {}: {}", r.id, indent(&r.reference_detail));
            }
            if ref_bad.len() > details {
                let _ = writeln!(s, "  … and {} more", ref_bad.len() - details);
            }
        }
        let ref_none: Vec<&ItemResult> = self
            .results
            .iter()
            .filter(|r| r.reference_ok.is_none() && !r.reference_detail.is_empty())
            .collect();
        if !ref_none.is_empty() {
            let _ = writeln!(
                s,
                "\nThe reference kernel gives no verdict on {} item(s) whose expected outcome is either:",
                ref_none.len()
            );
            for r in ref_none.iter().take(details) {
                let _ = writeln!(s, "- {}: {}", r.id, indent(&r.reference_detail));
            }
        }
        // spec 028 DEC-9: the passing items whose differences DIFFERENCES.md explains, named.
        let explained: Vec<&ItemResult> = self
            .results
            .iter()
            .filter(|r| r.status == Status::Pass && r.explained.is_some())
            .collect();
        if !explained.is_empty() {
            let _ = writeln!(
                s,
                "\n{} item(s) pass with explained differences:",
                explained.len()
            );
            for r in explained.iter().take(details) {
                let why = r.explained.as_deref().unwrap_or_default();
                let _ = writeln!(s, "- {}: pass (explained: {})", r.id, indent(why));
            }
            if explained.len() > details {
                let _ = writeln!(s, "  … and {} more", explained.len() - details);
            }
        }
        for st in [Status::Fail, Status::Error, Status::Timeout] {
            let bad: Vec<&ItemResult> = self.results.iter().filter(|r| r.status == st).collect();
            if bad.is_empty() {
                continue;
            }
            let _ = writeln!(s, "\n{} item(s) with status {}:", bad.len(), st.name());
            for r in bad.iter().take(details) {
                if r.detail.is_empty() {
                    let _ = writeln!(s, "- {}", r.id);
                } else {
                    let _ = writeln!(s, "- {}: {}", r.id, indent(&r.detail));
                }
            }
            if bad.len() > details {
                let _ = writeln!(s, "  … and {} more", bad.len() - details);
            }
        }
        s
    }

    /// Items that passed in `baseline` and do not pass now, and those that go wrong now and were not in it.
    pub fn regressions(&self, baseline: &Report) -> Vec<String> {
        let before: BTreeMap<(&str, Mode), Status> = baseline
            .results
            .iter()
            .map(|r| ((r.id.as_str(), r.mode), r.status))
            .collect();
        self.results
            .iter()
            .filter(|r| match before.get(&(r.id.as_str(), r.mode)) {
                Some(was) => *was == Status::Pass && r.status != Status::Pass,
                None => WRONG.contains(&r.status),
            })
            .map(|r| format!("{} ({}): now {}", r.id, r.mode.name(), r.status.name()))
            .collect()
    }

    /// The items that did not pass (failed, declined, timed out or errored): what `--strict`
    /// refuses (spec 040 FR20), as `id (mode): status`. A standing decline (spec 004 FR2,
    /// [`crate::gate::STANDING_DECLINES`]: declined by design) is not among them (Dec 16: the
    /// proof-cache check's strict run of the Lake tests failed on the two by-design declines), nor
    /// is spec 001 FR5's heartbeat deferral (an item on the tracked list whose difference involves
    /// heartbeats or a timeout, [`crate::deferred`]: Dec 17, a promotion of native engines that
    /// charge other heartbeats turned try_heartbeats' deferral into a strict failure).
    pub fn not_passing(&self) -> Vec<String> {
        self.results
            .iter()
            .filter(|r| !matches!(r.status, Status::Pass | Status::NotRun))
            .filter(|r| {
                !(r.status == Status::Declined
                    && (crate::gate::STANDING_DECLINES.contains(&r.id.as_str())
                        || r.decline_reason.as_deref().is_some_and(|w| {
                            w.starts_with(crate::deferred::REASON)
                                || w.starts_with(crate::differences::REASON)
                        })))
            })
            .map(|r| format!("{} ({}): {}", r.id, r.mode.name(), r.status.name()))
            .collect()
    }

    /// `--strict`'s verdict (spec 040 FR20): there are items, and every one passes; else how many did
    /// not and the first few of them.
    pub fn strict_verdict(&self) -> Result<(), String> {
        self.none_of(&self.not_passing(), "did not pass")
    }

    /// The verdict without `--strict` (spec 040 FR20): there are items, and none is [`WRONG`]. One that was declined is
    /// counted in the summary alone.
    pub fn verdict(&self) -> Result<(), String> {
        let failing = self.results.iter().filter(|r| WRONG.contains(&r.status));
        let failing: Vec<String> = failing
            .map(|r| format!("{} ({}): {}", r.id, r.mode.name(), r.status.name()))
            .collect();
        self.none_of(&failing, "failed")
    }

    /// An error where there are any of the items `bad`, which `did` so, how many and the first few of them, and where
    /// nothing was checked.
    fn none_of(&self, bad: &[String], did: &str) -> Result<(), String> {
        if self.results.is_empty() {
            return Err(format!("{}: no item was checked", self.corpus));
        }
        if bad.is_empty() {
            return Ok(());
        }
        let shown: Vec<&str> = bad.iter().take(5).map(String::as_str).collect();
        let more = if bad.len() > shown.len() {
            format!(", … and {} more", bad.len() - shown.len())
        } else {
            String::new()
        };
        Err(format!(
            "{} of {} item(s) {did}: {}{more}",
            bad.len(),
            self.results.len(),
            shown.join(", ")
        ))
    }
}

/// How an item ends that fails every run, whatever was asked for.
const WRONG: [Status; 3] = [Status::Fail, Status::Timeout, Status::Error];

/// How many instructions more than before make an item slower ([`slower`]): about two seconds.
const SLOWER_BY: u64 = 6_000_000_000;

/// spec 040 FR101: whether `n` instructions are too many where there were `was`.
pub fn is_slower(was: u64, n: u64) -> bool {
    n >= was + SLOWER_BY && n >= was + was / 4
}

/// The fewest user-space instructions slean's side of each item retired in a cycle so far, by mode and id.
pub type Lowest = BTreeMap<String, u64>;

/// spec 040 FR101: the items of `now` whose slean side retired too many user-space instructions
/// ([`too_many`]).
pub fn slower(lowest: &mut Lowest, now: &Report) -> Vec<String> {
    let count = |u: Option<crate::process::Usage>| u.and_then(|u| u.instructions);
    let items = now.results.iter().map(|r| {
        let key = format!("{} {}", r.mode.name(), r.id);
        (
            key,
            r.id.clone(),
            count(r.slean_usage),
            count(r.reference_usage),
        )
    });
    too_many(lowest, items)
}

/// spec 040 FR101: of `items`, each with its key, its name, and what slean and the reference took, those
/// that took a quarter more user-space instructions than `lowest` has, and [`SLOWER_BY`] more, the worst first:
/// what each took, and what the reference takes. `lowest` has these counts then: each lower one, a new
/// item's, and that of an item named here, which is named once. An item left out or not counted keeps
/// its count.
pub fn too_many(
    lowest: &mut Lowest,
    items: impl IntoIterator<Item = (String, String, Option<u64>, Option<u64>)>,
) -> Vec<String> {
    let mut worse: Vec<(f64, String)> = Vec::new();
    for (key, name, slean, reference) in items {
        let Some(n) = slean else {
            continue;
        };
        let kept = lowest.entry(key).or_insert(n);
        let was = *kept;
        if is_slower(was, n) {
            let g = |n: u64| n as f64 / 1e9;
            let reference =
                reference.map_or(String::new(), |r| format!(", the reference {:.1}", g(r)));
            worse.push((
                n as f64 / was as f64,
                format!(
                    "{name}: {:.1} to {:.1} G instructions{reference}",
                    g(was),
                    g(n)
                ),
            ));
            *kept = n;
        } else {
            *kept = was.min(n);
        }
    }
    worse.sort_by(|a, b| b.0.total_cmp(&a.0));
    worse.into_iter().map(|(_, line)| line).collect()
}

fn indent(s: &str) -> String {
    s.trim_end().replace('\n', "\n    ")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn item(id: &str, status: Status) -> ItemResult {
        serde_json::from_value(serde_json::json!({
            "id": id,
            "mode": "elab",
            "status": serde_json::to_value(status).unwrap(),
            "reference_ok": true,
        }))
        .unwrap()
    }

    /// spec 040 FR101: an item is slower when it took a quarter more instructions and two seconds' worth.
    #[test]
    fn an_item_is_slower_by_a_quarter_and_two_seconds() {
        let report = |took: &[(&str, Option<u64>)]| Report {
            corpus: "lean-tests".into(),
            started: 0,
            wall_s: 0.0,
            reference: String::new(),
            slean: None,
            cache: vec![],
            shard: None,
            notes: vec![],
            results: took
                .iter()
                .map(|(id, n)| {
                    let mut r = item(id, Status::Pass);
                    let usage = |instructions| crate::process::Usage {
                        instructions,
                        ..crate::process::Usage::wall(std::time::Duration::from_secs(1))
                    };
                    r.slean_usage = Some(usage(n.map(|g| g * 1_000_000_000)));
                    r.reference_usage = Some(usage(Some(34_000_000_000)));
                    r
                })
                .collect(),
        };
        let first = report(&[
            ("cbv", Some(23)),
            ("small", Some(4)),
            ("large", Some(100)),
            ("other", Some(20)),
            ("uncounted", None),
        ]);
        let mut lowest = super::Lowest::new();
        assert!(super::slower(&mut lowest, &first).is_empty());
        let now = report(&[
            ("small", Some(9)),
            ("large", Some(124)),
            ("other", Some(26)),
            ("cbv", Some(56)),
            ("uncounted", Some(99)),
            ("new", Some(99)),
        ]);
        let cbv = "cbv: 23.0 to 56.0 G instructions, the reference 34.0";
        let other = "other: 20.0 to 26.0 G instructions, the reference 34.0";
        assert_eq!(super::slower(&mut lowest, &now), [cbv, other]);
        assert!(super::slower(&mut lowest, &now).is_empty(), "named once");
        // A cycle that leaves an item out, or does not count it, forgets nothing: a fifth more each time
        // is told against the lowest.
        assert!(super::slower(&mut lowest, &report(&[("other", None)])).is_empty());
        let later = report(&[("large", Some(148)), ("cbv", Some(50))]);
        let large = "large: 100.0 to 148.0 G instructions, the reference 34.0";
        assert_eq!(super::slower(&mut lowest, &later), [large]);
        let kept: Vec<_> = lowest
            .iter()
            .map(|(k, n)| (&**k, n / 1_000_000_000))
            .collect();
        let want = [
            ("elab cbv", 50),
            ("elab large", 148),
            ("elab new", 99),
            ("elab other", 26),
            ("elab small", 4),
            ("elab uncounted", 99),
        ];
        assert_eq!(kept, want);
    }

    /// spec 028 DEC-9: a passing item's explained differences are named as such ("pass
    /// (explained: …)"), and a strict run stays green on it.
    #[test]
    fn explained_passes_are_named() {
        let mut explained = item("tests/verif", Status::Pass);
        explained.explained = Some("Verif/runtime/RC: bv_decide certificates …".into());
        let r = Report {
            corpus: "lean-tests".into(),
            shard: None,
            started: 0,
            wall_s: 0.0,
            reference: String::new(),
            slean: None,
            cache: vec![],
            notes: vec![],
            results: vec![item("A", Status::Pass), explained],
        };
        let s = r.summary(10);
        assert!(
            s.contains("1 item(s) pass with explained differences:"),
            "{s}"
        );
        assert!(
            s.contains("- tests/verif: pass (explained: Verif/runtime/RC: bv_decide certificates"),
            "{s}"
        );
        assert!(r.strict_verdict().is_ok());
    }

    /// spec 040 FR20: against a baseline, an item counts that passed there and doesn't now, and one that isn't in it
    /// and goes wrong: a new test that fails is no old failure.
    #[test]
    fn a_new_item_that_fails_is_a_regression() {
        let of = |results: Vec<ItemResult>| Report {
            corpus: "slean-tests".into(),
            started: 0,
            wall_s: 0.0,
            reference: String::new(),
            slean: None,
            cache: vec![],
            shard: None,
            notes: vec![],
            results,
        };
        let base = of(vec![item("A", Status::Pass), item("B", Status::Fail)]);
        let now = |a, b, new| {
            let new = item("new", new);
            of(vec![item("A", a), item("B", b), new]).regressions(&base)
        };
        assert!(now(Status::Pass, Status::Fail, Status::Pass).is_empty());
        assert!(now(Status::Pass, Status::Pass, Status::Declined).is_empty());
        let declined = now(Status::Declined, Status::Error, Status::Pass);
        assert_eq!(declined, ["A (elab): now declined"]);
        for wrong in WRONG {
            let new = now(Status::Pass, Status::Fail, wrong);
            assert_eq!(new, [format!("new (elab): now {}", wrong.name())]);
        }
    }

    /// spec 040 FR20: under `--strict`, a single item that does not pass turns the run red (a
    /// Mathlib run with 22 failing modules was reported "ok" by batch-check).
    #[test]
    fn strict_mode_fails_on_any_item_that_does_not_pass() {
        let mut r = Report {
            corpus: "mathlib-modules".into(),
            started: 0,
            wall_s: 0.0,
            reference: String::new(),
            slean: None,
            cache: vec![],
            shard: None,
            notes: vec![],
            results: vec![item("A", Status::Pass), item("B", Status::Pass)],
        };
        assert!(r.strict_verdict().is_ok());
        for bad in [
            Status::Fail,
            Status::Declined,
            Status::Timeout,
            Status::Error,
        ] {
            r.results[1] = item("B", bad);
            let e = r.strict_verdict().unwrap_err();
            assert!(
                e.starts_with("1 of 2 item(s) did not pass: B (elab)"),
                "{e}"
            );
        }
        // (without `--strict` it may be declined)
        for (status, passes) in [
            (Status::Fail, false),
            (Status::Timeout, false),
            (Status::Error, false),
            (Status::Declined, true),
            (Status::NotRun, true),
            (Status::Pass, true),
        ] {
            r.results[1] = item("B", status);
            assert_eq!(r.verdict().is_ok(), passes, "{status:?}");
        }
        r.results[1] = item("B", Status::Error);
        let e = r.verdict().unwrap_err();
        assert_eq!(e, "1 of 2 item(s) failed: B (elab): error");
        let none = std::mem::take(&mut r.results);
        for e in [r.strict_verdict(), r.verdict()] {
            assert_eq!(e.unwrap_err(), "mathlib-modules: no item was checked");
        }
        r.results = none;
        r.results[1] = item("B", Status::NotRun);
        assert!(
            r.strict_verdict().is_ok(),
            "a reference-only item is not slean's failure"
        );
        // spec 004 FR2: a standing decline (by design) is no failure; any other decline is.
        r.results[1] = item("tests/lake/tests/check-audit-reject", Status::Declined);
        assert!(r.strict_verdict().is_ok(), "a standing decline");
        r.results[1] = item("tests/lake/tests/check-audit-reject", Status::Fail);
        assert!(
            r.strict_verdict().is_err(),
            "a standing decline's item failing"
        );
        // spec 001 FR5: a tracked heartbeat deferral is no failure either; a decline for another
        // reason is, and so is the listed item failing outright (positive controls).
        let declined = |why: &str| {
            let mut d = item("tests/elab/try_heartbeats.lean", Status::Declined);
            d.decline_reason = Some(why.to_string());
            d
        };
        r.results[1] = declined("deferred: heartbeat (native engines charge fewer)");
        assert!(r.strict_verdict().is_ok(), "a heartbeat deferral");
        r.results[1] = declined("deferred: kernel heartbeat (spec 040 FR45)");
        assert!(r.strict_verdict().is_err(), "another deferral");
        r.results[1] = item("tests/elab/try_heartbeats.lean", Status::Fail);
        assert!(r.strict_verdict().is_err(), "the listed item failing");
    }
}

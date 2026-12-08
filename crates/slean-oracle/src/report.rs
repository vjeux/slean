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

    /// Items that passed in `baseline` and do not pass now.
    pub fn regressions(&self, baseline: &Report) -> Vec<String> {
        let before: BTreeMap<(&str, Mode), Status> = baseline
            .results
            .iter()
            .map(|r| ((r.id.as_str(), r.mode), r.status))
            .collect();
        self.results
            .iter()
            .filter(|r| {
                r.status != Status::Pass
                    && before.get(&(r.id.as_str(), r.mode)) == Some(&Status::Pass)
            })
            .map(|r| format!("{} ({}): now {}", r.id, r.mode.name(), r.status.name()))
            .collect()
    }
}

fn indent(s: &str) -> String {
    s.trim_end().replace('\n', "\n    ")
}

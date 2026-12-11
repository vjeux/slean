//! Port progress: the share of Lean's Lean-written implementation that slean replaced with
//! Rust. The implementation is every module of the lean4 sources at v4.36.0 outside `Init` and
//! `Std` (which stay Lean, running on slean-ir): `Lean`, `Lake` (`src/lake`), `LeanChecker`,
//! `LeanExport`, `LeanIR`, `Leanc`, `LakeMain`. Each module weighs its code lines: lines with
//! something besides comments and blanks.
//!
//! slean says which modules it replaced: `slean --slean-ported` prints one JSON object per
//! line, `{"module": "Lean.Parser.Basic", "ported": true}` (see `crate::slean`); a slean that
//! does not know the option has ported nothing.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The top-level directories and files of the implementation, relative to the lean4
/// checkout's `src`, and the module prefix of each.
const ROOTS: &[(&str, &str)] = &[
    ("Lean", "Lean"),
    ("Lean.lean", "Lean"),
    ("lake/Lake", "Lake"),
    ("lake/Lake.lean", "Lake"),
    ("lake/LakeMain.lean", "LakeMain"),
    ("LeanChecker.lean", "LeanChecker"),
    ("LeanExport", "LeanExport"),
    ("LeanExport.lean", "LeanExport"),
    ("LeanIR.lean", "LeanIR"),
    ("Leanc.lean", "Leanc"),
];

/// The code lines of a Lean source: lines with text outside comments (`--` to the end of the
/// line, nested `/- … -/`, doc comments included) and string literals count as code too.
pub fn code_lines(text: &str) -> u64 {
    let b = text.as_bytes();
    let (mut i, mut depth, mut in_string) = (0, 0usize, false);
    let mut line_has_code = false;
    let mut count = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'\n' {
            if line_has_code {
                count += 1;
            }
            line_has_code = false;
            i += 1;
            continue;
        }
        if depth > 0 {
            if c == b'/' && b.get(i + 1) == Some(&b'-') {
                depth += 1;
                i += 2;
            } else if c == b'-' && b.get(i + 1) == Some(&b'/') {
                depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_string {
            line_has_code = true;
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        match c {
            b'-' if b.get(i + 1) == Some(&b'-') => {
                // A line comment: skip to the end of the line.
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'-') => {
                depth = 1;
                i += 2;
            }
            b'"' => {
                in_string = true;
                line_has_code = true;
                i += 1;
            }
            // A character literal holding a quote or a dash must not start a string or a
            // comment: `'"'`, `'-'`.
            b'\'' if b.get(i + 2) == Some(&b'\'') => {
                line_has_code = true;
                i += 3;
            }
            c if c.is_ascii_whitespace() => i += 1,
            _ => {
                line_has_code = true;
                i += 1;
            }
        }
    }
    if line_has_code {
        count += 1;
    }
    count
}

/// The implementation's modules and their code lines, from the lean4 checkout's `src`.
pub fn implementation_modules(src: &Path) -> Result<BTreeMap<String, u64>, String> {
    let mut out = BTreeMap::new();
    for (rel, prefix) in ROOTS {
        let p = src.join(rel);
        let mut files: Vec<(PathBuf, String)> = vec![];
        if p.is_dir() {
            let mut fs = vec![];
            crate::fetch::files_under(&p, Path::new(""), &[], &mut fs)?;
            for f in fs {
                if f.extension().is_some_and(|e| e == "lean") {
                    let m = format!(
                        "{prefix}.{}",
                        f.with_extension("").to_string_lossy().replace('/', ".")
                    );
                    files.push((p.join(&f), m));
                }
            }
        } else if p.is_file() {
            files.push((p.clone(), prefix.to_string()));
        } else {
            return Err(format!(
                "{} is missing from the lean4 checkout",
                p.display()
            ));
        }
        for (file, module) in files {
            let text =
                std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            out.insert(module, code_lines(&text));
        }
    }
    Ok(out)
}

/// The modules a slean binary replaced (`slean --slean-ported`); none if it does not know the
/// option (it declines it).
pub fn ported_modules(slean: &Path) -> Result<Vec<String>, String> {
    Ok(port_entries(slean)?
        .into_iter()
        .filter(|e| e.ported)
        .map(|e| e.module)
        .collect())
}

/// One line of `slean --slean-ported`: a module of Lean's implementation, whether its Rust
/// port is complete, and for a partial port how many of its required symbols are real Rust.
#[derive(Clone, Debug, PartialEq)]
pub struct PortEntry {
    pub module: String,
    pub ported: bool,
    pub real: Option<u64>,
    pub required: Option<u64>,
}

impl PortEntry {
    /// A port with Rust in it (complete, or partial with real entry points): one that
    /// `SLEAN_RUST` switches, so `--rust each` checks it.
    pub fn switchable(&self) -> bool {
        self.ported || self.real.is_some_and(|r| r > 0)
    }
}

/// Every line of `slean --slean-ported` (none when the binary does not know the option).
pub fn port_entries(slean: &Path) -> Result<Vec<PortEntry>, String> {
    let o = std::process::Command::new(slean)
        .arg("--slean-ported")
        .output()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    if !o.status.success() {
        return Ok(vec![]);
    }
    let mut out = vec![];
    for l in String::from_utf8_lossy(&o.stdout).lines() {
        if l.trim().is_empty() {
            continue;
        }
        let v: serde_json::Value = serde_json::from_str(l)
            .map_err(|e| format!("`slean --slean-ported` printed {l:?}: {e}"))?;
        let module = v["module"]
            .as_str()
            .ok_or_else(|| format!("`slean --slean-ported` printed {l:?}: no module"))?;
        out.push(PortEntry {
            module: module.to_string(),
            ported: v["ported"].as_bool() == Some(true),
            real: v["real"].as_u64(),
            required: v["required"].as_u64(),
        });
    }
    Ok(out)
}

/// The modules `--rust each` checks one at a time: complete ports and partial ones.
pub fn switchable_modules(slean: &Path) -> Result<Vec<String>, String> {
    Ok(port_entries(slean)?
        .into_iter()
        .filter(PortEntry::switchable)
        .map(|e| e.module)
        .collect())
}

/// The share replaced, overall and by top-level area (`Lean.Elab`, `Lean.Meta`, `Lake`, …).
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Progress {
    pub modules: usize,
    pub ported_modules: usize,
    pub lines: u64,
    pub ported_lines: u64,
    /// (area, modules, ported modules, lines, ported lines)
    pub areas: Vec<(String, usize, usize, u64, u64)>,
    /// Modules slean says it ported that are not modules of the implementation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unknown: Vec<String>,
    /// Partial ports, counted as not replaced: (module, real entry points, required ones).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub partial: Vec<(String, u64, u64)>,
    /// The porting rate per agent over the `rate_hours` before the measurement (see
    /// [`owner_rates`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rates: Vec<OwnerRate>,
    #[serde(default)]
    pub rate_hours: f64,
}

/// The progress `slean --slean-ported` reports for the implementation's modules `sizes`.
pub fn progress_of(sizes: &BTreeMap<String, u64>, slean: &Path) -> Result<Progress, String> {
    let entries = port_entries(slean)?;
    let ported: Vec<String> = entries
        .iter()
        .filter(|e| e.ported)
        .map(|e| e.module.clone())
        .collect();
    let mut p = progress(sizes, &ported);
    p.partial = entries
        .iter()
        .filter(|e| !e.ported && e.switchable())
        .map(|e| {
            (
                e.module.clone(),
                e.real.unwrap_or(0),
                e.required.unwrap_or(0),
            )
        })
        .collect();
    Ok(p)
}

/// The area of a module: `Lean.X` when `Lean/X/` is a directory of modules, `Lean` for the
/// files directly under `Lean/`, the first component for the others.
fn area(module: &str, lean_dirs: &std::collections::BTreeSet<String>) -> String {
    let parts: Vec<&str> = module.split('.').collect();
    if parts[0] == "Lean" && parts.len() >= 2 && lean_dirs.contains(parts[1]) {
        format!("{}.{}", parts[0], parts[1])
    } else {
        parts[0].to_string()
    }
}

fn percent(part: u64, total: u64) -> String {
    if total == 0 {
        "—".into()
    } else {
        format!("{:.2}%", part as f64 * 100.0 / total as f64)
    }
}

/// The progress as Markdown: the overall share, then one row per area.
pub fn table(p: &Progress) -> String {
    let mut s = format!(
        "Lean's implementation replaced by Rust: {} of {} code lines ({}), {} of {} modules.\n\n| area | modules | ported | code lines | ported lines | share |\n|---|--:|--:|--:|--:|--:|\n",
        p.ported_lines,
        p.lines,
        percent(p.ported_lines, p.lines),
        p.ported_modules,
        p.modules
    );
    for (area, m, pm, l, pl) in &p.areas {
        s.push_str(&format!(
            "| {area} | {m} | {pm} | {l} | {pl} | {} |\n",
            percent(*pl, *l)
        ));
    }
    if !p.unknown.is_empty() {
        s.push_str(&format!(
            "\nslean also reports ports of modules that are not part of Lean's implementation at v4.36.0: {}\n",
            p.unknown.join(", ")
        ));
    }
    if !p.partial.is_empty() {
        let list: Vec<String> = p
            .partial
            .iter()
            .map(|(m, real, required)| format!("{m} ({real} of {required} entry points)"))
            .collect();
        s.push_str(&format!(
            "\nPartial ports, counted above as not replaced: {}\n",
            list.join(", ")
        ));
    }
    if !p.rates.is_empty() {
        s.push_str(&format!(
            "\nPorting rate by agent over the {:.0} hours before this measurement (a port counts from the first commit naming its module; partial ports by their share of real entry points):\n\n{}",
            p.rate_hours,
            rate_table(&p.rates, &format!("{:.0} h ago", p.rate_hours))
        ));
    }
    s
}

/// What a cross-check log (`SLEAN_RUST_CHECK_LOG`, `SLEAN_CROSSCHECK_LOG`) holds: how many slean
/// processes ran with the check (each first appends `{"check": …}` or `{"crosscheck": …}`),
/// and the mismatches by module and function: (module, function, count, the first one's
/// expected and actual values).
#[derive(Debug, Default)]
pub struct CheckLog {
    pub processes: usize,
    pub mismatches: Vec<(String, String, usize, String)>,
}

pub fn read_check_log(log: &Path) -> Result<CheckLog, String> {
    let text = match std::fs::read_to_string(log) {
        Ok(t) => t,
        Err(_) => return Ok(CheckLog::default()),
    };
    let mut processes = 0;
    let mut by: BTreeMap<(String, String), (usize, String)> = BTreeMap::new();
    for l in text.lines() {
        if l.trim().is_empty() {
            continue;
        }
        let v: serde_json::Value =
            serde_json::from_str(l).map_err(|e| format!("{}: {l:?}: {e}", log.display()))?;
        if v.get("check").is_some() || v.get("crosscheck").is_some() {
            processes += 1;
            continue;
        }
        let s = |k: &str| match &v[k] {
            serde_json::Value::String(s) => s.clone(),
            serde_json::Value::Null => String::new(),
            other => other.to_string(),
        };
        let e = by
            .entry((s("module"), s("function")))
            .or_insert((0, String::new()));
        if e.0 == 0 {
            e.1 = format!(
                "call {}: expected {}, actual {}",
                s("call"),
                crate::slean::truncate(&s("expected"), 200),
                crate::slean::truncate(&s("actual"), 200)
            );
        }
        e.0 += 1;
    }
    Ok(CheckLog {
        processes,
        mismatches: by
            .into_iter()
            .map(|((m, f), (n, ex))| (m, f, n, ex))
            .collect(),
    })
}

pub fn progress(sizes: &BTreeMap<String, u64>, ported: &[String]) -> Progress {
    let mut p = Progress::default();
    // The directories under Lean/: components X with modules Lean.X.….
    let lean_dirs: std::collections::BTreeSet<String> = sizes
        .keys()
        .filter_map(|m| {
            let parts: Vec<&str> = m.split('.').collect();
            (parts[0] == "Lean" && parts.len() >= 3).then(|| parts[1].to_string())
        })
        .collect();
    let mut areas: BTreeMap<String, (usize, usize, u64, u64)> = BTreeMap::new();
    for (m, lines) in sizes {
        let is_ported = ported.iter().any(|x| x == m);
        let a = areas.entry(area(m, &lean_dirs)).or_default();
        a.0 += 1;
        a.2 += lines;
        p.modules += 1;
        p.lines += lines;
        if is_ported {
            a.1 += 1;
            a.3 += lines;
            p.ported_modules += 1;
            p.ported_lines += lines;
        }
    }
    p.areas = areas
        .into_iter()
        .map(|(k, (m, pm, l, pl))| (k, m, pm, l, pl))
        .collect();
    p.unknown = ported
        .iter()
        .filter(|m| !sizes.contains_key(*m))
        .cloned()
        .collect();
    p
}

/// One agent's porting rate: Lean code lines of the modules it ported (partial ports weighted
/// by their share of real entry points) in total, and since a point in time.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct OwnerRate {
    pub owner: String,
    pub modules: usize,
    pub lines: f64,
    pub lines_since: f64,
    pub hours: f64,
}

/// When each port began: the time (unix seconds) of the first commit under `crates/` that adds
/// the string `"<module>"` (each port names its module so: `const MODULE: &str = "…"`).
pub fn port_start_times(repo: &Path, modules: &[String]) -> BTreeMap<String, i64> {
    let mut out = BTreeMap::new();
    for m in modules {
        let o = std::process::Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(["log", "--reverse", "--format=%at"])
            .arg(format!("-S\"{m}\""))
            .args(["--", "crates/"])
            .output();
        if let Ok(o) = o
            && let Some(t) = String::from_utf8_lossy(&o.stdout)
                .lines()
                .next()
                .and_then(|l| l.trim().parse::<i64>().ok())
        {
            out.insert(m.clone(), t);
        }
    }
    out
}

/// The rate of each owner (`owner` maps a module to its porting agent) of the ports in
/// `entries`, counting as recent the ports begun at or after `since`, over the hours up to
/// `now`.
pub fn owner_rates(
    sizes: &BTreeMap<String, u64>,
    entries: &[PortEntry],
    starts: &BTreeMap<String, i64>,
    owner: &dyn Fn(&str) -> String,
    since: i64,
    now: i64,
) -> Vec<OwnerRate> {
    let mut by: BTreeMap<String, OwnerRate> = BTreeMap::new();
    for e in entries.iter().filter(|e| e.switchable()) {
        let Some(&lines) = sizes.get(&e.module) else {
            continue;
        };
        let share = if e.ported {
            1.0
        } else {
            match (e.real, e.required) {
                (Some(r), Some(q)) if q > 0 => r as f64 / q as f64,
                _ => 0.0,
            }
        };
        let o = owner(&e.module);
        let r = by.entry(o.clone()).or_insert_with(|| OwnerRate {
            owner: o,
            hours: (now - since).max(1) as f64 / 3600.0,
            ..Default::default()
        });
        r.modules += 1;
        r.lines += lines as f64 * share;
        if starts.get(&e.module).is_some_and(|&t| t >= since) {
            r.lines_since += lines as f64 * share;
        }
    }
    let mut v: Vec<OwnerRate> = by.into_values().collect();
    v.sort_by(|a, b| b.lines_since.total_cmp(&a.lines_since));
    v
}

/// The porting-rate table: per agent, ports, Lean code lines ported, lines ported since `since`
/// and lines per hour since then.
pub fn rate_table(rates: &[OwnerRate], since_label: &str) -> String {
    let mut s = format!(
        "| agent | ports | Lean code lines ported | since {since_label} | lines per hour since then |\n|---|--:|--:|--:|--:|\n"
    );
    for r in rates {
        s.push_str(&format!(
            "| {} | {} | {:.0} | {:.0} | {:.0} |\n",
            r.owner,
            r.modules,
            r.lines,
            r.lines_since,
            r.lines_since / r.hours
        ));
    }
    s
}

/// One landed port batch and how its agent spent the time on it, as the agent reports it: a
/// row of `porting/batches.tsv`, appended in the batch's landing commit.
#[derive(Clone, Debug, PartialEq)]
pub struct Batch {
    pub date: String,
    pub agent: String,
    /// The batch's commits (hashes or a range).
    pub commits: String,
    pub modules: String,
    /// Lean code lines the batch ports.
    pub lean_lines: u64,
    /// Hours translating and writing code.
    pub writing_h: f64,
    /// Hours running checks (oracle corpora, gates, tests).
    pub verifying_h: f64,
    /// Hours debugging behavior differences in the ported code.
    pub debugging_porting_h: f64,
    /// Hours debugging the infrastructure: the harness, the build, generated code, other tracks.
    pub debugging_infra_h: f64,
    pub notes: String,
}

/// The columns of `porting/batches.tsv`, its first line.
pub const BATCHES_HEADER: &str = "date\tagent\tcommits\tmodules\tlean_lines\twriting_h\tverifying_h\tdebugging_porting_h\tdebugging_infra_h\tnotes";

/// The rows of a batches file: tab-separated, after the header line; empty lines and lines
/// starting with `#` are skipped. Errors name the line.
pub fn parse_batches(text: &str) -> Result<Vec<Batch>, String> {
    let mut out = vec![];
    let mut header = false;
    for (n, line) in text.lines().enumerate() {
        let n = n + 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        if !header {
            if line.trim_end() != BATCHES_HEADER {
                return Err(format!(
                    "line {n}: the header must be `{}`",
                    BATCHES_HEADER.replace('\t', "<TAB>")
                ));
            }
            header = true;
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 9 || f.len() > 10 {
            return Err(format!(
                "line {n}: {} tab-separated fields, expected 9 or 10 ({})",
                f.len(),
                BATCHES_HEADER.replace('\t', ", ")
            ));
        }
        let hours = |i: usize, what: &str| -> Result<f64, String> {
            f[i].trim()
                .parse::<f64>()
                .ok()
                .filter(|h| *h >= 0.0)
                .ok_or_else(|| format!("line {n}: {what} {:?} is not a number of hours", f[i]))
        };
        out.push(Batch {
            date: f[0].trim().to_string(),
            agent: f[1].trim().to_string(),
            commits: f[2].trim().to_string(),
            modules: f[3].trim().to_string(),
            lean_lines: f[4]
                .trim()
                .parse()
                .map_err(|_| format!("line {n}: lean_lines {:?} is not a count", f[4]))?,
            writing_h: hours(5, "writing_h")?,
            verifying_h: hours(6, "verifying_h")?,
            debugging_porting_h: hours(7, "debugging_porting_h")?,
            debugging_infra_h: hours(8, "debugging_infra_h")?,
            notes: f.get(9).map(|s| s.trim().to_string()).unwrap_or_default(),
        });
    }
    Ok(out)
}

/// `porting/batches.tsv` of the repository at `repo` (no file: no batches).
pub fn read_batches(repo: &Path) -> Result<Vec<Batch>, String> {
    let p = repo.join("porting").join("batches.tsv");
    match std::fs::read_to_string(&p) {
        Ok(text) => parse_batches(&text).map_err(|e| format!("{}: {e}", p.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(vec![]),
        Err(e) => Err(format!("{}: {e}", p.display())),
    }
}

/// Per agent and overall: batches, Lean lines, and hours writing, verifying and debugging
/// (porting bugs, infrastructure bugs), with each share of the total.
pub fn time_split_table(batches: &[Batch]) -> String {
    let mut by: BTreeMap<&str, Vec<&Batch>> = BTreeMap::new();
    for b in batches {
        by.entry(b.agent.as_str()).or_default().push(b);
    }
    let mut rows: Vec<(String, Vec<&Batch>)> =
        by.into_iter().map(|(a, bs)| (a.to_string(), bs)).collect();
    rows.push(("all".to_string(), batches.iter().collect()));
    let mut s = String::from(
        "| agent | batches | Lean lines | writing | verifying | debugging (porting) | debugging (infrastructure) | hours | Lean lines per hour |\n|---|--:|--:|--:|--:|--:|--:|--:|--:|\n",
    );
    for (agent, bs) in rows {
        // `+ 0.0`: an empty sum is -0.0.
        let sum = |f: &dyn Fn(&Batch) -> f64| bs.iter().map(|b| f(b)).sum::<f64>() + 0.0;
        let (w, v, dp, di) = (
            sum(&|b| b.writing_h),
            sum(&|b| b.verifying_h),
            sum(&|b| b.debugging_porting_h),
            sum(&|b| b.debugging_infra_h),
        );
        let total = w + v + dp + di;
        let lines: u64 = bs.iter().map(|b| b.lean_lines).sum();
        let cell = |h: f64| {
            if total > 0.0 {
                format!("{h:.1} h ({:.0}%)", 100.0 * h / total)
            } else {
                "—".to_string()
            }
        };
        s.push_str(&format!(
            "| {agent} | {} | {lines} | {} | {} | {} | {} | {total:.1} | {} |\n",
            bs.len(),
            cell(w),
            cell(v),
            cell(dp),
            cell(di),
            if total > 0.0 {
                format!("{:.0}", lines as f64 / total)
            } else {
                "—".to_string()
            }
        ));
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batches_time_split() {
        let text = format!(
            "# how each landed port batch's time was spent\n{BATCHES_HEADER}\n2026-12-09\tolean/db\tabc123\tLean.Data.SMap\t120\t1.5\t0.5\t1\t0\n\n2026-12-09\tfrontend\tdef456..0a1b2c\tLean.Elab.Foo, Lean.Elab.Bar\t300\t2\t1\t0.5\t0.5\tharness bug\n"
        );
        let b = parse_batches(&text).unwrap();
        assert_eq!(b.len(), 2);
        assert_eq!(
            (b[1].agent.as_str(), b[1].lean_lines, b[1].notes.as_str()),
            ("frontend", 300, "harness bug")
        );
        let t = time_split_table(&b);
        assert!(t.contains("| olean/db | 1 | 120 | 1.5 h (50%) | 0.5 h (17%) | 1.0 h (33%) | 0.0 h (0%) | 3.0 | 40 |"), "{t}");
        assert!(t.contains("| all | 2 | 420 | 3.5 h (50%) | 1.5 h (21%) | 1.5 h (21%) | 0.5 h (7%) | 7.0 | 60 |"), "{t}");
        // Errors name the line.
        let bad = format!("{BATCHES_HEADER}\n2026-12-09\tx\tc\tM\t10\tone\t0\t0\t0\n");
        assert!(
            parse_batches(&bad)
                .unwrap_err()
                .starts_with("line 2: writing_h")
        );
        assert!(
            parse_batches("date agent\n")
                .unwrap_err()
                .starts_with("line 1: the header")
        );
    }

    #[test]
    fn mismatches_by_function() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let log = dir.join("check.jsonl");
        std::fs::write(
            &log,
            "{\"check\":\"all\",\"ported\":[\"Lean.PrivateName\"]}\n{\"module\":\"Lean.Parser.Basic\",\"function\":\"f\",\"call\":3,\"expected\":\"a\",\"actual\":\"b\"}\n{\"check\":\"all\",\"ported\":[\"Lean.PrivateName\"]}\n{\"module\":\"Lean.Parser.Basic\",\"function\":\"f\",\"call\":9,\"expected\":\"c\",\"actual\":\"d\"}\n{\"module\":\"Lean.Elab.App\",\"function\":\"g\",\"call\":1,\"expected\":1,\"actual\":2}\n{\"crosscheck\":\"1\"}\n",
        )
        .unwrap();
        let c = read_check_log(&log).unwrap();
        assert_eq!(c.processes, 3);
        let m = c.mismatches;
        assert_eq!(m.len(), 2);
        assert_eq!(m[0].0, "Lean.Elab.App");
        assert_eq!(m[0].3, "call 1: expected 1, actual 2");
        assert_eq!((m[1].1.as_str(), m[1].2), ("f", 2));
        assert_eq!(m[1].3, "call 3: expected a, actual b");
        let none = read_check_log(&dir.join("missing.jsonl")).unwrap();
        assert_eq!((none.processes, none.mismatches.len()), (0, 0));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn counts_code_lines() {
        let text = "/-! module doc\n  more -/\nimport Lean\n\n-- comment\ndef x := 1 -- trailing\n/- a /- nested -/ comment -/\ndef s := \"-- not a comment\"\ndef c := '-'\n";
        assert_eq!(code_lines(text), 4);
        assert_eq!(code_lines("theorem t : True := by\n  trivial"), 2);
    }

    #[test]
    fn areas_and_shares() {
        let sizes: BTreeMap<String, u64> = [
            ("Lean.Elab.Term".to_string(), 30),
            ("Lean.Elab.App".to_string(), 10),
            ("Lake.Build".to_string(), 60),
        ]
        .into_iter()
        .collect();
        let p = progress(&sizes, &["Lean.Elab.App".into(), "Nope".into()]);
        assert_eq!((p.lines, p.ported_lines, p.ported_modules), (100, 10, 1));
        assert_eq!(p.areas[1], ("Lean.Elab".to_string(), 2, 1, 40, 10));
        assert_eq!(p.unknown, vec!["Nope".to_string()]);
    }
}

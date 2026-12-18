//! Benchmark summaries from result files (spec 004): best runs that read nothing from disk,
//! fast paths proven engaged by their logs in every timed run, and totals computed from the
//! data, never by hand.
//!
//! `cargo xtask bench-summary --dir <results>` reads `<results>/manifest.json`:
//! ```json
//! {"runs": [{"name": "A", "files": ["raw/A/v4.37.0.json", "raw/A/slean-default.json"]},
//!           {"name": "B", "files": ["raw/B/*/v4.37.0.json", "raw/B/*/slean-fast.json"],
//!            "engagement": {"config": "slean-fast", "logs": "raw/engagement/t-{program}-{log}.log",
//!                           "require": {"images": ["core/simp"], "aot": ["mathlib/"]}}}],
//!  "groups": {"versions_13": ["core/", "!core/compiled"], "all": [""]}}
//! ```
//! Each file is lean-bench runner output (`lean-bench run --out-dir`); its file stem names the
//! configuration. A program counts for a configuration with an `engagement` entry only if every
//! required fast path logged its success in every timed run.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// One timed run of a program.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq)]
pub struct Sample {
    pub wall_s: f64,
    #[serde(default)]
    pub major_faults: u64,
}

/// The best run's wall time among the runs that read nothing significant from disk
/// (`crate::perf::MAJOR_FAULTS_LIMIT`), and that run's major faults.
pub fn best(samples: &[Sample]) -> Option<(f64, u64)> {
    samples
        .iter()
        .filter(|s| s.major_faults <= crate::perf::MAJOR_FAULTS_LIMIT)
        .map(|s| (s.wall_s, s.major_faults))
        .fold(None, |acc: Option<(f64, u64)>, x| match acc {
            Some(a) if a.0 <= x.0 => Some(a),
            _ => Some(x),
        })
}

/// What a fast path's logs show over a program's timed runs.
#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq)]
pub struct Engagement {
    pub jit_batches: usize,
    pub jit_errors: usize,
    pub aot_loaded: usize,
    pub aot_not_loaded: usize,
    pub image_hits: usize,
    pub image_misses: usize,
    pub image_rejects: usize,
}

/// Counts the events of a program's logs (`None`: no such log).
pub fn engagement(jit: Option<&str>, aot: Option<&str>, image: Option<&str>) -> Engagement {
    let lines = |t: Option<&str>| -> Vec<String> {
        t.map(|t| {
            t.lines()
                .filter(|l| !l.trim().is_empty())
                .map(String::from)
                .collect()
        })
        .unwrap_or_default()
    };
    let (jit, aot, image) = (lines(jit), lines(aot), lines(image));
    let first = |l: &str| l.split_whitespace().next().unwrap_or("").to_string();
    Engagement {
        jit_batches: jit.iter().filter(|l| l.ends_with("functions)")).count(),
        jit_errors: jit.iter().filter(|l| !l.ends_with("functions)")).count(),
        aot_loaded: aot
            .iter()
            .filter(|l| l.starts_with("slean: loaded"))
            .count(),
        aot_not_loaded: aot.iter().filter(|l| l.contains("not loaded")).count(),
        image_hits: image.iter().filter(|l| first(l) == "hit").count(),
        image_misses: image.iter().filter(|l| first(l) == "miss").count(),
        image_rejects: image.iter().filter(|l| first(l) == "reject").count(),
    }
}

/// The fast paths a program relies on.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Required {
    pub images: bool,
    pub aot: bool,
    pub jit: bool,
}

/// Whether every required fast path engaged in each of `runs` timed runs; the reason if not.
pub fn engaged(e: &Engagement, req: Required, runs: usize) -> Result<(), String> {
    let mut why = vec![];
    if req.images && e.image_hits < runs {
        why.push(format!(
            "import images hit {} time(s) in {runs} run(s) ({} miss(es), {} rejection(s))",
            e.image_hits, e.image_misses, e.image_rejects
        ));
    }
    if req.aot && e.aot_loaded < runs {
        why.push(format!(
            "the AOT library loaded {} time(s) in {runs} run(s)",
            e.aot_loaded
        ));
    }
    if req.jit && e.jit_batches == 0 {
        why.push("the JIT compiled nothing".to_string());
    }
    if e.jit_errors > 0 {
        why.push(format!("{} JIT error(s)", e.jit_errors));
    }
    if why.is_empty() {
        Ok(())
    } else {
        Err(why.join("; "))
    }
}

/// Whether `program` matches a group's patterns: a prefix includes, a `!prefix` excludes.
pub fn in_group(program: &str, patterns: &[String]) -> bool {
    let mut inside = false;
    for p in patterns {
        if let Some(x) = p.strip_prefix('!') {
            if program.starts_with(x) {
                return false;
            }
        } else if program.starts_with(p.as_str()) {
            inside = true;
        }
    }
    inside
}

/// One program's result in one configuration of one run.
#[derive(Clone, Debug, Serialize)]
pub struct Row {
    pub run: String,
    pub config: String,
    pub program: String,
    pub runs_s: Vec<f64>,
    pub major_faults: Vec<u64>,
    /// The best run that read nothing from disk.
    pub best_s: Option<f64>,
    pub ok: bool,
    /// For a configuration whose fast paths must engage: whether they did, and why not.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub engagement: Option<Engagement>,
    pub counted: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub not_counted: Option<String>,
}

/// Totals per (run, configuration) and group: the sum of the counted programs' best runs, the
/// programs summed, and those left out; and the same over the programs every configuration of
/// the run counts (so the configurations' totals compare like with like).
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct Total {
    pub seconds: f64,
    pub programs: usize,
    pub left_out: Vec<String>,
    pub common_seconds: f64,
    pub common_programs: usize,
}

fn counts(r: &Row) -> bool {
    r.counted && r.best_s.is_some() && r.ok
}

pub fn totals(
    rows: &[Row],
    groups: &BTreeMap<String, Vec<String>>,
) -> BTreeMap<String, BTreeMap<String, Total>> {
    let mut out: BTreeMap<String, BTreeMap<String, Total>> = BTreeMap::new();
    let mut keys: Vec<(String, String)> = rows
        .iter()
        .map(|r| (r.run.clone(), r.config.clone()))
        .collect();
    keys.sort();
    keys.dedup();
    for (run, config) in &keys {
        let configs: Vec<&String> = keys
            .iter()
            .filter(|(r, _)| r == run)
            .map(|(_, c)| c)
            .collect();
        let mut by_group = BTreeMap::new();
        for (g, patterns) in groups {
            let members: Vec<&Row> = rows
                .iter()
                .filter(|r| &r.run == run && &r.config == config && in_group(&r.program, patterns))
                .collect();
            if members.is_empty() {
                continue;
            }
            let (counted, left): (Vec<&Row>, Vec<&Row>) =
                members.into_iter().partition(|r| counts(r));
            // The programs every configuration of this run counts.
            let common: Vec<&Row> = counted
                .iter()
                .copied()
                .filter(|r| {
                    configs.iter().all(|c| {
                        rows.iter().any(|x| {
                            &x.run == run && &x.config == *c && x.program == r.program && counts(x)
                        })
                    })
                })
                .collect();
            by_group.insert(
                g.clone(),
                Total {
                    seconds: counted.iter().map(|r| r.best_s.unwrap()).sum::<f64>() + 0.0,
                    programs: counted.len(),
                    left_out: left.iter().map(|r| r.program.clone()).collect(),
                    common_seconds: common.iter().map(|r| r.best_s.unwrap()).sum::<f64>() + 0.0,
                    common_programs: common.len(),
                },
            );
        }
        out.insert(format!("{run}:{config}"), by_group);
    }
    out
}

#[derive(Deserialize)]
struct Manifest {
    runs: Vec<RunSpec>,
    groups: BTreeMap<String, Vec<String>>,
    /// Copied into the summary as is: what was measured, how, and what is left out.
    #[serde(default)]
    about: serde_json::Value,
}

#[derive(Deserialize)]
struct RunSpec {
    name: String,
    files: Vec<String>,
    #[serde(default)]
    engagement: Option<EngagementSpec>,
}

#[derive(Deserialize)]
struct EngagementSpec {
    config: String,
    /// A path with `{program}` (the program's name with `/` as `_`) and `{log}` (jit, aot or
    /// image).
    logs: String,
    /// Fast path → the program prefixes that rely on it.
    require: BTreeMap<String, Vec<String>>,
}

#[derive(Deserialize)]
struct RunnerFile {
    benchmarks: Vec<RunnerBench>,
}

#[derive(Deserialize)]
struct RunnerBench {
    name: String,
    ok: bool,
    samples: Vec<Sample>,
}

/// The files a manifest pattern names (`*` matches one path component).
fn expand(dir: &Path, pattern: &str) -> Vec<PathBuf> {
    let mut paths = vec![dir.to_path_buf()];
    for part in pattern.split('/') {
        let mut next = vec![];
        for p in &paths {
            if part == "*" {
                if let Ok(rd) = std::fs::read_dir(p) {
                    let mut subs: Vec<PathBuf> = rd
                        .flatten()
                        .map(|e| e.path())
                        .filter(|x| x.is_dir())
                        .collect();
                    subs.sort();
                    next.extend(subs);
                }
            } else {
                next.push(p.join(part));
            }
        }
        paths = next;
    }
    paths.retain(|p| p.is_file());
    paths
}

/// The summary of a results directory, from its manifest: every row and the totals.
pub fn summarize(dir: &Path) -> Result<serde_json::Value, String> {
    let m: Manifest = serde_json::from_str(
        &std::fs::read_to_string(dir.join("manifest.json"))
            .map_err(|e| format!("{}: {e}", dir.join("manifest.json").display()))?,
    )
    .map_err(|e| format!("manifest.json: {e}"))?;
    let mut rows = vec![];
    for run in &m.runs {
        for pattern in &run.files {
            let files = expand(dir, pattern);
            if files.is_empty() {
                return Err(format!("run {}: no file matches {pattern}", run.name));
            }
            for f in files {
                let config = f.file_stem().unwrap().to_string_lossy().to_string();
                let r: RunnerFile = serde_json::from_str(
                    &std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?,
                )
                .map_err(|e| format!("{}: {e}", f.display()))?;
                for b in r.benchmarks {
                    let mut row = Row {
                        run: run.name.clone(),
                        config: config.clone(),
                        program: b.name.clone(),
                        runs_s: b.samples.iter().map(|s| s.wall_s).collect(),
                        major_faults: b.samples.iter().map(|s| s.major_faults).collect(),
                        best_s: best(&b.samples).map(|(w, _)| w),
                        ok: b.ok,
                        engagement: None,
                        counted: true,
                        not_counted: None,
                    };
                    if row.best_s.is_none() {
                        row.counted = false;
                        row.not_counted = Some("every run read from disk".into());
                    }
                    if let Some(e) = &run.engagement
                        && e.config == config
                    {
                        let log = |kind: &str| {
                            let p = dir.join(
                                e.logs
                                    .replace("{program}", &b.name.replace('/', "_"))
                                    .replace("{log}", kind),
                            );
                            std::fs::read_to_string(p).ok()
                        };
                        let (j, a, i) = (log("jit"), log("aot"), log("image"));
                        let eng = engagement(j.as_deref(), a.as_deref(), i.as_deref());
                        let req = |path: &str| {
                            e.require
                                .get(path)
                                .is_some_and(|ps| ps.iter().any(|p| b.name.starts_with(p.as_str())))
                        };
                        let required = Required {
                            images: req("images"),
                            aot: req("aot"),
                            jit: req("jit"),
                        };
                        if let Err(why) = engaged(&eng, required, b.samples.len()) {
                            row.counted = false;
                            row.not_counted = Some(why);
                        }
                        row.engagement = Some(eng);
                    }
                    rows.push(row);
                }
            }
        }
    }
    let totals = totals(&rows, &m.groups);
    Ok(serde_json::json!({"about": m.about, "rows": rows, "totals": totals}))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(w: f64, f: u64) -> Sample {
        Sample {
            wall_s: w,
            major_faults: f,
        }
    }

    /// spec 004 FR40: a program counts for a fast configuration only if each fast path it
    /// relies on logged its success in every timed run; a missing log marks it as not counting.
    #[test]
    fn a_missing_engagement_log_marks_the_program_as_not_counting() {
        let req = Required {
            images: true,
            aot: true,
            jit: false,
        };
        let full = engagement(
            None,
            Some("slean: loaded /x.so\nslean: loaded /x.so\nslean: loaded /x.so\n"),
            Some("hit k 1\nhit k 2\nhit k 3\n"),
        );
        assert!(engaged(&full, req, 3).is_ok());
        // No image log at all.
        let no_images = engagement(None, Some("slean: loaded /x.so\n".repeat(3).as_str()), None);
        let e = engaged(&no_images, req, 3).unwrap_err();
        assert!(e.contains("images hit 0 time(s) in 3"), "{e}");
        // One run missed (the key bug of Dec 8), one AOT load short.
        let partial = engagement(
            None,
            Some("slean: loaded /x.so\nslean: loaded /x.so\n"),
            Some("hit k 1\nmiss k 2\nhit k 3\n"),
        );
        let e = engaged(&partial, req, 3).unwrap_err();
        assert!(
            e.contains("1 miss") && e.contains("AOT library loaded 2"),
            "{e}"
        );
        // A JIT error never counts; the JIT is required only where a program relies on it.
        let jit = engagement(
            Some("slean-ir jit: f (2 functions)\nslean-ir jit: g: unsupported\n"),
            None,
            None,
        );
        assert_eq!((jit.jit_batches, jit.jit_errors), (1, 1));
        assert!(engaged(&jit, Required::default(), 1).is_err());
        assert!(
            engaged(
                &engagement(None, None, None),
                Required {
                    jit: true,
                    ..Required::default()
                },
                1
            )
            .is_err()
        );
    }

    /// spec 004 FR42: totals are the sums of the counted programs' best runs, computed from the
    /// data; programs not counted are named, not summed.
    #[test]
    fn summary_totals_equal_the_sum_of_the_selected_runs() {
        let row = |p: &str, runs: &[Sample], counted: bool| Row {
            run: "B".into(),
            config: "slean-fast".into(),
            program: p.into(),
            runs_s: runs.iter().map(|x| x.wall_s).collect(),
            major_faults: runs.iter().map(|x| x.major_faults).collect(),
            best_s: best(runs).map(|(w, _)| w),
            ok: true,
            engagement: None,
            counted,
            not_counted: None,
        };
        let rows = vec![
            row("core/simp", &[s(14.4, 0), s(14.1, 0), s(14.3, 0)], true),
            row("core/compiled", &[s(12.6, 0), s(12.5, 2)], true),
            row("core/lake-parallel", &[s(9.4, 6)], false),
            row("mathlib/startup", &[s(57.1, 16_365), s(2.3, 0)], true),
        ];
        let groups = BTreeMap::from([
            ("all".to_string(), vec!["".to_string()]),
            (
                "versions".to_string(),
                vec!["core/".to_string(), "!core/compiled".to_string()],
            ),
        ]);
        let t = totals(&rows, &groups);
        let b = &t["B:slean-fast"];
        assert!((b["all"].seconds - (14.1 + 12.5 + 2.3)).abs() < 1e-9);
        assert_eq!(
            (b["all"].programs, b["all"].left_out.clone()),
            (3, vec!["core/lake-parallel".to_string()])
        );
        assert!((b["versions"].seconds - 14.1).abs() < 1e-9);
        // Against a reference that counts lake-parallel, the common totals leave it out of both.
        let mut with_ref = rows.clone();
        for r in &rows {
            with_ref.push(Row {
                config: "v4.37.0".into(),
                counted: true,
                ..r.clone()
            });
        }
        let t = totals(&with_ref, &groups);
        assert_eq!(t["B:v4.37.0"]["all"].programs, 4);
        assert_eq!(t["B:v4.37.0"]["all"].common_programs, 3);
        assert!(
            (t["B:v4.37.0"]["all"].common_seconds - t["B:slean-fast"]["all"].common_seconds).abs()
                < 1e-9
        );
        assert_eq!(best(&[s(57.1, 16_365), s(3.6, 0)]), Some((3.6, 0)));
        assert!(
            in_group("core/simp", &groups["versions"])
                && !in_group("core/compiled", &groups["versions"])
        );
    }
}

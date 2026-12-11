//! `cargo xtask batch-check`: the memory-safety runs of SAFETY.md section 5 (spec 003 FR10).
//! After each landed port batch (a new row in porting/batches.tsv), lean-tests-smoke runs with
//! slean-rt's memcheck build (freed objects poisoned and checked); nightly, with `--asan`, the
//! AddressSanitizer build, and with `--full`, all of lean-tests instead of the smoke sample.
//! A report ("slean memcheck: …", "ERROR: AddressSanitizer …") or any failure fails the run.

use crate::oracle::work_dir;
use crate::util::repo_root;
use std::path::PathBuf;

pub const USAGE: &str = "  batch-check [--force] [--asan] [--full] [--mathlib] [--jit] [-j N]
      SAFETY.md section 5: when porting/batches.tsv has rows the last check didn't see (or with
      --force), build slean with memcheck (`xtask slean --memcheck`; --asan: AddressSanitizer
      too) and run lean-tests-smoke with it (--full: all of lean-tests) at -j N (default 4:
      memcheck costs about 2x time and 1.5 GB per Mathlib import). Fails on any memory report or
      failing item; records what it checked in the oracle's work directory. After the memcheck
      smoke, `oracle lean-bench` with the normal build and its instructions against the previous
      run (`xtask perf --slean-only`; over +2% is flagged), and `oracle mathlib-modules -j 20` every 3
      batches and 3 hours, whichever comes later (--mathlib: now). New batches are listed, so a
      failure goes to its owners. Then `xtask ci-watch`: where CI on main went red since the last
      report, with the failing tests and the commits since the last green run. --jit: when Mathlib
      runs, also its JIT variant (SLEAN_JIT=1 against the default; the JIT log must show batches).
";

fn xtask(args: &[&str]) -> Result<std::process::ExitStatus, String> {
    let exe = slean_oracle::process::self_exe().map_err(|e| e.to_string())?;
    std::process::Command::new(exe)
        .args(args)
        .current_dir(repo_root())
        .status()
        .map_err(|e| format!("xtask {}: {e}", args.join(" ")))
}

/// The memory reports in an item's detail.
pub fn memory_report(detail: &str) -> Option<&str> {
    detail.lines().find(|l| {
        l.contains("slean memcheck:")
            || l.contains("ERROR: AddressSanitizer")
            || l.contains("ERROR: LeakSanitizer")
    })
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let flag = |f: &str| args.iter().any(|a| a == f);
    let jobs = args
        .iter()
        .position(|a| a == "-j")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| "4".to_string());
    let asan = flag("--asan");
    let corpus = if flag("--full") {
        "lean-tests"
    } else {
        "lean-tests-smoke"
    };
    let root = repo_root();
    let batches = slean_oracle::porting::read_batches(&root)?;
    let state_file: PathBuf = work_dir(None).join(if asan {
        "batch-check-asan.json"
    } else {
        "batch-check.json"
    });
    let seen = std::fs::read_to_string(&state_file)
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .and_then(|v| v["batches"].as_u64())
        .unwrap_or(0) as usize;
    if batches.len() <= seen && !flag("--force") {
        println!(
            "batch-check: no new batch ({} rows in porting/batches.tsv, all checked); --force to run anyway",
            batches.len()
        );
        return Ok(());
    }
    let kind = if asan { "asan" } else { "memcheck" };
    // The commit built (HEAD can move while the run goes on).
    let commit = std::process::Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    // Lean itself first: a lean-patches change (a new option Lake's loader answers, say) needs
    // the rebuilt stage (incremental, quick when nothing changed).
    let lean_build = xtask(&["lean-build"])?;
    if !lean_build.success() {
        return Err(format!(
            "batch-check: `xtask lean-build` failed ({lean_build})"
        ));
    }
    let build = xtask(&["slean", &format!("--{kind}")])?;
    if !build.success() {
        return Err(format!(
            "batch-check: `xtask slean --{kind}` failed ({build})"
        ));
    }
    let lean = root
        .join("target")
        .join(format!("slean-{kind}-toolchain"))
        .join("bin")
        .join("lean");
    let lean_s = lean.to_string_lossy().to_string();
    let status = xtask(&[
        "oracle",
        corpus,
        "--slean",
        &lean_s,
        "-j",
        &jobs,
        "--details",
        "40",
    ])?;
    // The report the run wrote.
    let report = work_dir(None)
        .join("reports")
        .join(format!("{corpus}-latest.json"));
    let v: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(&report).map_err(|e| format!("{}: {e}", report.display()))?,
    )
    .map_err(|e| format!("{}: {e}", report.display()))?;
    let results = v["results"].as_array().cloned().unwrap_or_default();
    let count = |s: &str| results.iter().filter(|r| r["status"] == s).count();
    let mut reports = vec![];
    for r in &results {
        if let Some(line) = memory_report(r["detail"].as_str().unwrap_or("")) {
            reports.push(format!("{}: {line}", r["id"].as_str().unwrap_or("?")));
        }
    }
    let summary = format!(
        "batch-check ({kind}, {corpus}, -j {jobs}) at {commit}: {} pass, {} fail, {} declined, {} timeout, {} error; {} memory report(s)",
        count("pass"),
        count("fail"),
        count("declined"),
        count("timeout"),
        count("error"),
        reports.len()
    );
    println!("{summary}");
    for r in &reports {
        println!("memory report: {r}");
    }
    let mut failed = !reports.is_empty() || !status.success() || count("fail") + count("error") > 0;
    let mut summaries = vec![summary.clone()];
    // The batches this run is the first to check: whose owners a failure goes to.
    for b in batches.iter().skip(seen) {
        println!(
            "new batch: {} {} {} {}",
            b.date,
            b.agent,
            b.commits,
            b.modules.chars().take(160).collect::<String>()
        );
    }
    let previous = std::fs::read_to_string(&state_file)
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .unwrap_or_default();
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let mut mathlib_batches = previous["mathlib_batches"].as_u64().unwrap_or(0) as usize;
    let mut mathlib_unix = previous["mathlib_unix"].as_u64().unwrap_or(0);
    // The instruction measurements this run wrote (the next run compares against them).
    let mut perf_out: Option<String> = previous["perf_file"].as_str().map(String::from);
    // After landing (spec 004 FR2, DEC-3): lean-bench with the normal build every time, and
    // Mathlib every few batches or every few hours, whichever comes later.
    if !asan && corpus == "lean-tests-smoke" {
        // spec 004 FR18: lean-bench measures the LTO (release) build.
        let build = xtask(&["slean", "--lto"])?;
        if !build.success() {
            return Err(format!("batch-check: `xtask slean` failed ({build})"));
        }
        let normal = root.join("target/slean-toolchain/bin/lean");
        let normal_s = normal.to_string_lossy().to_string();
        let lb = xtask(&[
            "oracle",
            "lean-bench",
            "--slean",
            &normal_s,
            "--details",
            "20",
        ])?;
        summaries.push(format!(
            "lean-bench: {}",
            if lb.success() { "ok" } else { "FAILED" }
        ));
        failed |= !lb.success();
        // Instructions per lean-bench program with this build, against the previous
        // batch-check's (spec 040 FR18): a program more than +2% up is flagged, with the batches
        // this run is the first to check (their owners get it).
        let perf_dir = work_dir(None).join("batch-perf");
        std::fs::create_dir_all(&perf_dir).map_err(|e| e.to_string())?;
        let perf_file = perf_dir.join(format!("{commit}.json"));
        let perf_s = perf_file.to_string_lossy().to_string();
        let p = xtask(&[
            "perf",
            "--corpus",
            "lean-bench",
            "--runs",
            "1",
            "--slean-only",
            "--no-write",
            "--busy-ok",
            "--slean",
            &normal_s,
            "--out",
            &perf_s,
        ])?;
        if p.success() {
            let mut now_instr = read_instructions(&perf_file);
            match previous["perf_file"].as_str() {
                Some(prev) if std::path::Path::new(prev).is_file() => {
                    let prev_instr = read_instructions(std::path::Path::new(prev));
                    // A program over the threshold is measured twice more and keeps its fewest
                    // instructions: parallel runs (the kernel checking an export) vary by a few
                    // percent from run to run (core/deriving's kernel check: 6.71-6.96 G with
                    // no kernel change), so one run's excess is not a regression.
                    let over: Vec<String> = instruction_deltas(&prev_instr, &now_instr)
                        .into_iter()
                        .filter(|d| d.percent > FLAG_PERCENT)
                        .map(|d| d.id)
                        .collect();
                    if !over.is_empty() {
                        let again = perf_dir.join(format!("{commit}-again.json"));
                        let again_s = again.to_string_lossy().to_string();
                        let mut a = vec![
                            "perf", "--corpus", "lean-bench", "--runs", "2", "--slean-only",
                            "--no-write", "--busy-ok", "--slean", &normal_s, "--out", &again_s,
                        ];
                        let ids: Vec<String> = over
                            .iter()
                            .map(|k| k.split(" (").next().unwrap_or(k).to_string())
                            .collect();
                        for id in &ids {
                            a.push("--filter");
                            a.push(id);
                        }
                        if xtask(&a)?.success() {
                            now_instr = keep_fewest(now_instr, &read_instructions(&again));
                            // The baseline the next batch-check compares against: the fewest.
                            write_instructions(&perf_file, &now_instr)?;
                        }
                    }
                    let deltas = instruction_deltas(&prev_instr, &now_instr);
                    let flagged: Vec<&Delta> = deltas
                        .iter()
                        .filter(|d| d.percent > FLAG_PERCENT)
                        .collect();
                    for d in &deltas {
                        println!(
                            "instructions: {} {:.2} G -> {:.2} G ({:+.2}%){}",
                            d.id,
                            d.before as f64 / 1e9,
                            d.after as f64 / 1e9,
                            d.percent,
                            if d.percent > FLAG_PERCENT {
                                "  FLAG"
                            } else {
                                ""
                            }
                        );
                    }
                    summaries.push(format!(
                        "lean-bench instructions against {}: {} program(s) compared, {} over +{FLAG_PERCENT}%{}",
                        previous["commit"].as_str().unwrap_or("?"),
                        deltas.len(),
                        flagged.len(),
                        if flagged.is_empty() {
                            String::new()
                        } else {
                            format!(
                                ": {}",
                                flagged
                                    .iter()
                                    .map(|d| format!("{} {:+.1}%", d.id, d.percent))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        }
                    ));
                }
                _ => summaries.push(format!(
                    "lean-bench instructions: {} program(s) measured (no previous batch-check to compare with)",
                    now_instr.len()
                )),
            }
            perf_out = Some(perf_s);
        } else {
            summaries.push("lean-bench instructions: FAILED to measure".to_string());
        }
        if flag("--mathlib") || mathlib_due(batches.len(), mathlib_batches, now, mathlib_unix) {
            let mm = xtask(&[
                "oracle",
                "mathlib-modules",
                "--slean",
                &normal_s,
                "-j",
                "20",
                "--details",
                "20",
                "--strict",
            ])?;
            let (ok, line) = mathlib_line(
                "mathlib-modules",
                mm.success(),
                &work_dir(None)
                    .join("reports")
                    .join("mathlib-modules-latest.json"),
            );
            summaries.push(line);
            failed |= !ok;
            // `--jit`: the JIT on every module too (SLEAN_JIT=1; its log must show compiled
            // batches), against the default, before the JIT becomes the default (spec 015 FR3).
            if flag("--jit") {
                let jit = xtask(&[
                    "oracle",
                    "mathlib-modules",
                    "--slean",
                    &normal_s,
                    "-j",
                    "20",
                    "--variant",
                    "SLEAN_JIT=1",
                    "--variant-log",
                    "SLEAN_JIT_LOG",
                    "--details",
                    "20",
                ])?;
                // The variant's wall time against the default's (identical results can still cost
                // time).
                let reports = work_dir(None).join("reports");
                let wall = |label: &str| {
                    slean_oracle::report::Report::read(
                        &reports.join(format!("mathlib-modules-variant-{label}.json")),
                    )
                    .ok()
                    .map(|r| r.wall_s)
                };
                let wall_note = match (wall("default"), wall("SLEAN_JIT=1")) {
                    (Some(d), Some(v)) if d > 0.0 => {
                        format!(
                            " (wall {v:.0} s against {d:.0} s, {:+.0}%)",
                            (v / d - 1.0) * 100.0
                        )
                    }
                    _ => String::new(),
                };
                summaries.push(format!(
                    "mathlib-modules with SLEAN_JIT=1: {}{wall_note}",
                    if jit.success() {
                        "identical to the default"
                    } else {
                        "FAILED"
                    }
                ));
                failed |= !jit.success();
            }
            mathlib_batches = batches.len();
            mathlib_unix = now;
        } else {
            summaries.push(format!(
                "mathlib-modules: not due ({} batch(es) and {:.1} h since the last run; every {MATHLIB_EVERY_BATCHES} batches and {} h, whichever comes later)",
                batches.len().saturating_sub(mathlib_batches),
                now.saturating_sub(mathlib_unix) as f64 / 3600.0,
                MATHLIB_EVERY_SECS / 3600
            ));
            // spec 040 FR23: the Mathlib canary on every batch in between.
            let canary = work_dir(None).join("reports").join("mathlib-canary.json");
            let canary_s = canary.to_string_lossy().to_string();
            let c = xtask(&[
                "oracle",
                "mathlib-modules",
                "--canary",
                "--slean",
                &normal_s,
                "-j",
                "20",
                "--details",
                "20",
                "--strict",
                "--no-latest",
                "--json",
                &canary_s,
            ])?;
            let (ok, line) = mathlib_line("mathlib canary", c.success(), &canary);
            summaries.push(line);
            failed |= !ok;
        }
    }
    // CI failures on main reach the committer (spec 004 FR1): where main went red since the
    // last report, with the failing tests and the commits since the last green run.
    let mut reported = crate::ci_watch::load_reported();
    match crate::ci_watch::watch(100, &mut reported, false) {
        Ok(w) => {
            for l in &w.lines {
                println!("{l}");
            }
            summaries.push(format!(
                "CI on main: {} new red transition(s), main is {} now",
                w.new_transitions,
                if w.red_now { "RED" } else { "green" }
            ));
            crate::ci_watch::save_reported(&reported)?;
        }
        Err(e) => summaries.push(format!("CI on main: not checked ({e})")),
    }
    for s in &summaries[1..] {
        println!("batch-check: {s}");
    }
    std::fs::write(
        &state_file,
        serde_json::to_string_pretty(&serde_json::json!({
            "batches": batches.len(),
            "commit": commit,
            "summary": summaries,
            "reports": reports,
            "mathlib_batches": mathlib_batches,
            "mathlib_unix": mathlib_unix,
            "perf_file": perf_out,
        }))
        .map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("{}: {e}", state_file.display()))?;
    if failed {
        return Err(summaries.join("; "));
    }
    Ok(())
}

/// Mathlib runs after this many new batches…
pub const MATHLIB_EVERY_BATCHES: usize = 3;
/// …and this long since the last run, whichever comes later (so it doesn't compete with
/// porters for machines).
pub const MATHLIB_EVERY_SECS: u64 = 3 * 3600;

/// Whether the per-batch Mathlib run is due.
pub fn mathlib_due(batches: usize, last_batches: usize, now: u64, last_unix: u64) -> bool {
    batches >= last_batches + MATHLIB_EVERY_BATCHES && now >= last_unix + MATHLIB_EVERY_SECS
}

/// A program whose instructions grew more than this (percent) since the previous batch-check is
/// flagged to the owners of the batches in between (spec 040 FR18).
pub const FLAG_PERCENT: f64 = 2.0;

/// One program's instructions in two batch-checks.
#[derive(Debug, PartialEq)]
pub struct Delta {
    pub id: String,
    pub before: u64,
    pub after: u64,
    pub percent: f64,
}

/// slean's instructions per program in an `xtask perf --out` report.
pub fn read_instructions(path: &std::path::Path) -> std::collections::BTreeMap<String, u64> {
    let v: serde_json::Value = std::fs::read_to_string(path)
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default();
    v["items"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|i| {
            // Times need runs without disk reads; instructions don't (`slean_instructions`).
            let n = i["slean"]["instructions"]
                .as_u64()
                .or_else(|| i["slean_instructions"].as_u64())?;
            // A program is measured in each mode (elaboration, and the kernel checking its
            // export): the key names both, or the kernel run overwrites the elaboration one.
            (n > 0).then(|| {
                (
                    format!(
                        "{} ({})",
                        i["id"].as_str().unwrap_or("?"),
                        i["mode"].as_str().unwrap_or("?")
                    ),
                    n,
                )
            })
        })
        .collect()
}

/// Writes `instr` (keyed "id (mode)") back into the `xtask perf --out` report at `path`.
pub fn write_instructions(
    path: &std::path::Path,
    instr: &std::collections::BTreeMap<String, u64>,
) -> Result<(), String> {
    let mut v: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?,
    )
    .map_err(|e| format!("{}: {e}", path.display()))?;
    for i in v["items"].as_array_mut().into_iter().flatten() {
        let key = format!(
            "{} ({})",
            i["id"].as_str().unwrap_or("?"),
            i["mode"].as_str().unwrap_or("?")
        );
        if let Some(&n) = instr.get(&key) {
            i["slean_instructions"] = n.into();
            if i["slean"].is_object() {
                i["slean"]["instructions"] = n.into();
            }
        }
    }
    std::fs::write(path, v.to_string()).map_err(|e| format!("{}: {e}", path.display()))
}

/// Each program's fewest instructions over two measurements.
pub fn keep_fewest(
    mut a: std::collections::BTreeMap<String, u64>,
    b: &std::collections::BTreeMap<String, u64>,
) -> std::collections::BTreeMap<String, u64> {
    for (k, &v) in b {
        a.entry(k.clone())
            .and_modify(|x| *x = (*x).min(v))
            .or_insert(v);
    }
    a
}

/// The programs measured both times, with their change, largest increase first.
pub fn instruction_deltas(
    before: &std::collections::BTreeMap<String, u64>,
    after: &std::collections::BTreeMap<String, u64>,
) -> Vec<Delta> {
    let mut out: Vec<Delta> = after
        .iter()
        .filter_map(|(id, &a)| {
            let &b = before.get(id)?;
            Some(Delta {
                id: id.clone(),
                before: b,
                after: a,
                percent: (a as f64 - b as f64) * 100.0 / b as f64,
            })
        })
        .collect();
    out.sort_by(|x, y| {
        y.percent
            .partial_cmp(&x.percent)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    out
}

/// The Mathlib step's verdict and summary line (spec 040 FR20): red unless the run succeeded
/// under `--strict` and its report shows every item passing, with how many did not otherwise.
fn mathlib_line(name: &str, success: bool, report: &std::path::Path) -> (bool, String) {
    match (
        success,
        slean_oracle::report::Report::read(report).map(|r| r.strict_verdict()),
    ) {
        (true, Ok(Ok(()))) => (true, format!("{name}: ok")),
        (_, Ok(Err(e))) => (false, format!("{name}: FAILED: {e}")),
        (false, _) => (false, format!("{name}: FAILED")),
        (true, Err(e)) => (false, format!("{name}: FAILED: no report ({e})")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR20: one Mathlib module that does not pass makes the step red, whatever the
    /// oracle's exit status (batch-check printed "mathlib-modules: ok" over 22 failing modules).
    #[test]
    fn a_failing_mathlib_item_makes_the_step_red() {
        let dir = std::env::temp_dir().join(format!("bc-mathlib-line-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let report = dir.join("mathlib-modules-latest.json");
        let write = |statuses: &[&str]| {
            let results: Vec<serde_json::Value> = statuses
                .iter()
                .enumerate()
                .map(|(i, s)| serde_json::json!({"id": format!("M{i}"), "mode": "elab", "status": s, "reference_ok": true}))
                .collect();
            let r = serde_json::json!({"corpus": "mathlib-modules", "started": 0, "wall_s": 0.0, "reference": "", "slean": null, "notes": [], "results": results});
            std::fs::write(&report, r.to_string()).unwrap();
        };
        write(&["pass", "pass"]);
        assert_eq!(
            mathlib_line("mathlib-modules", true, &report),
            (true, "mathlib-modules: ok".to_string())
        );
        write(&["pass", "fail"]);
        let (ok, line) = mathlib_line("mathlib-modules", true, &report);
        assert!(
            !ok && line.starts_with(
                "mathlib-modules: FAILED: 1 of 2 item(s) did not pass: M1 (elab): fail"
            ),
            "{line}"
        );
        write(&["pass", "pass"]);
        assert!(
            !mathlib_line("mathlib-modules", false, &report).0,
            "a failed run is red"
        );
        assert!(
            !mathlib_line("mathlib-modules", true, &dir.join("missing.json")).0,
            "no report is red"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 003 FR10: memcheck's and ASan's reports are recognized in an item's output.
    #[test]
    fn memory_reports_are_recognized() {
        assert!(memory_report("x\nslean memcheck: inc of a freed object 0x1\n").is_some());
        assert!(memory_report("==1==ERROR: AddressSanitizer: heap-use-after-free").is_some());
        assert!(memory_report("error: unknown identifier").is_none());
    }

    /// spec 004 FR2: Mathlib runs every few batches or every few hours, whichever comes later.
    #[test]
    fn mathlib_runs_every_few_batches_and_hours() {
        let h = 3600;
        assert!(mathlib_due(33, 30, 10 * h, 6 * h));
        assert!(!mathlib_due(32, 30, 10 * h, 6 * h), "too few batches");
        assert!(!mathlib_due(40, 30, 8 * h, 6 * h), "too soon");
        assert!(mathlib_due(3, 0, 4 * h, 0));
    }

    /// spec 040 FR18: instructions are compared program by program with the previous
    /// batch-check; more than +2% is flagged, a program measured only once is not compared.
    #[test]
    fn instruction_deltas_flag_programs_over_two_percent() {
        let before = std::collections::BTreeMap::from([
            ("a".to_string(), 100_000u64),
            ("b".to_string(), 100_000),
            ("gone".to_string(), 5),
        ]);
        let after = std::collections::BTreeMap::from([
            ("a".to_string(), 101_000u64),
            ("b".to_string(), 125_000),
            ("new".to_string(), 7),
        ]);
        let d = instruction_deltas(&before, &after);
        assert_eq!(d.len(), 2);
        assert_eq!((d[0].id.as_str(), d[0].percent), ("b", 25.0));
        let flagged: Vec<&str> = d
            .iter()
            .filter(|x| x.percent > FLAG_PERCENT)
            .map(|x| x.id.as_str())
            .collect();
        assert_eq!(flagged, vec!["b"]);
        // The report format `xtask perf --out` writes.
        let path = std::env::temp_dir().join(format!("slean-deltas-{}.json", std::process::id()));
        std::fs::write(
            &path,
            r#"{"items":[{"id":"x","mode":"elab","slean":{"instructions":42}},{"id":"x","mode":"kernel","slean":{"instructions":5}},{"id":"y","mode":"elab","slean":null},{"id":"z","mode":"elab","slean":null,"slean_instructions":9}]}"#,
        )
        .unwrap();
        let m = read_instructions(&path);
        assert_eq!(m.get("x (elab)"), Some(&42));
        assert_eq!(
            m.get("x (kernel)"),
            Some(&5),
            "each mode keeps its own measurement"
        );
        assert_eq!(
            m.get("z (elab)"),
            Some(&9),
            "a run that read from disk still counts its instructions"
        );
        assert_eq!(m.len(), 3);
        // A flagged program is measured again: the fewest counts, and becomes the baseline.
        let again = std::collections::BTreeMap::from([
            ("x (elab)".to_string(), 40u64),
            ("x (kernel)".to_string(), 6),
        ]);
        let fewest = keep_fewest(m, &again);
        assert_eq!((fewest["x (elab)"], fewest["x (kernel)"]), (40, 5));
        write_instructions(&path, &fewest).unwrap();
        assert_eq!(read_instructions(&path)["x (elab)"], 40);
        let _ = std::fs::remove_file(&path);
    }
}

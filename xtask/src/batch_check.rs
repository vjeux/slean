//! `cargo xtask batch-check`: the memory-safety runs of SAFETY.md section 5 (spec 003 FR10).
//! After each landed port batch (a new row in porting/batches.tsv), lean-tests-smoke runs with
//! slean-rt's memcheck build (freed objects poisoned and checked); nightly, with `--asan`, the
//! AddressSanitizer build, and with `--full`, all of lean-tests instead of the smoke sample.
//! A report ("slean memcheck: …", "ERROR: AddressSanitizer …") or any failure fails the run.

use crate::oracle::work_dir;
use crate::util::repo_root;
use std::path::PathBuf;

pub const USAGE: &str = "  batch-check [--force] [--asan] [--full] [--mathlib] [-j N]
      SAFETY.md section 5: when porting/batches.tsv has rows the last check didn't see (or with
      --force), build slean with memcheck (`xtask slean --memcheck`; --asan: AddressSanitizer
      too) and run lean-tests-smoke with it (--full: all of lean-tests) at -j N (default 4:
      memcheck costs about 2x time and 1.5 GB per Mathlib import). Fails on any memory report or
      failing item; records what it checked in the oracle's work directory. After the memcheck
      smoke, `oracle lean-bench` with the normal build, and `oracle mathlib-modules -j 20` every 3
      batches and 3 hours, whichever comes later (--mathlib: now). New batches are listed, so a
      failure goes to its owners.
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
    // After landing (spec 004 FR2, DEC-3): lean-bench with the normal build every time, and
    // Mathlib every few batches or every few hours, whichever comes later.
    if !asan && corpus == "lean-tests-smoke" {
        let build = xtask(&["slean"])?;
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
            ])?;
            summaries.push(format!(
                "mathlib-modules: {}",
                if mm.success() { "ok" } else { "FAILED" }
            ));
            failed |= !mm.success();
            mathlib_batches = batches.len();
            mathlib_unix = now;
        } else {
            summaries.push(format!(
                "mathlib-modules: not due ({} batch(es) and {:.1} h since the last run; every {MATHLIB_EVERY_BATCHES} batches and {} h, whichever comes later)",
                batches.len().saturating_sub(mathlib_batches),
                now.saturating_sub(mathlib_unix) as f64 / 3600.0,
                MATHLIB_EVERY_SECS / 3600
            ));
        }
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

#[cfg(test)]
mod tests {
    use super::*;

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
}

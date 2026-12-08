//! `cargo xtask batch-check`: the memory-safety runs of SAFETY.md section 5 (spec 003 FR10).
//! After each landed port batch (a new row in porting/batches.tsv), lean-tests-smoke runs with
//! slean-rt's memcheck build (freed objects poisoned and checked); nightly, with `--asan`, the
//! AddressSanitizer build, and with `--full`, all of lean-tests instead of the smoke sample.
//! A report ("slean memcheck: …", "ERROR: AddressSanitizer …") or any failure fails the run.

use crate::oracle::work_dir;
use crate::util::repo_root;
use std::path::PathBuf;

pub const USAGE: &str = "  batch-check [--force] [--asan] [--full] [-j N]
      SAFETY.md section 5: when porting/batches.tsv has rows the last check didn't see (or with
      --force), build slean with memcheck (`xtask slean --memcheck`; --asan: AddressSanitizer
      too) and run lean-tests-smoke with it (--full: all of lean-tests) at -j N (default 4:
      memcheck costs about 2x time and 1.5 GB per Mathlib import). Fails on any memory report or
      failing item; records what it checked in the oracle's work directory.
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
    std::fs::write(
        &state_file,
        serde_json::to_string_pretty(&serde_json::json!({
            "batches": batches.len(),
            "commit": commit,
            "summary": summary,
            "reports": reports,
        }))
        .map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("{}: {e}", state_file.display()))?;
    if !reports.is_empty() || !status.success() || count("fail") + count("error") > 0 {
        return Err(summary);
    }
    Ok(())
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
}

//! `cargo xtask nightly`: the oracle's nightly run (spec 040; SAFETY.md section 5): on the
//! checkout's commit, every long check in one command, each step timed, the results compared
//! with the previous night's. Steps (each a subprocess of this binary, so a step's failure is
//! reported and the next one still runs):
//! - `lean-build` and `slean` (the toolchain under test), `slean build --aot` in the oracle's
//!   Mathlib (the ahead-of-time library, loaded by default: spec 015 FR4);
//! - `oracle mathlib` (Mathlib's export: kernel and declarations);
//! - `oracle mathlib-modules` (every module recompiled, messages and outputs; images on with the
//!   oracle's warm cache; AOT on), then its interpreter variant (`--variant SLEAN_OFF=aot
//!   --variant SLEAN_JIT=0`: neither AOT nor the JIT, whichever defaults they have) and
//!   its images passes (`--images`: off, a cold cache saving every image, then loading them);
//! - `batch-check --asan --force` (lean-tests-smoke under AddressSanitizer) and
//!   `batch-check --full --force` (all of lean-tests under memcheck).

use crate::oracle::work_dir;
use crate::util::repo_root;
use std::time::Instant;

pub const USAGE: &str = "  nightly [--skip STEP]... [--only STEP]... [--list] [-j N]
      The nightly run: lean-build, slean (the profile-guided toolchain, xtask slean --pgo), the AOT
      library, oracle mathlib, mathlib-modules
      (default with AOT, interpreter variant, images passes), ASan smoke, the full memcheck suite;
      each step timed,
      its summary lines kept, and the whole compared with the previous night
      (<oracle work>/nightly/<date>.json). -j bounds the mathlib-modules passes (default 20).
";

/// One step: its name and the xtask arguments (`{lean}` is the toolchain's lean, `{jobs}` the
/// -j bound, `{mathlib}` the oracle's Mathlib checkout).
const STEPS: &[(&str, &[&str])] = &[
    ("lean-build", &["lean-build"]),
    // the release and benchmark toolchain (spec 004 FR21): profile-guided
    ("slean", &["slean", "--pgo"]),
    (
        "mathlib",
        &["oracle", "mathlib", "--slean", "{lean}", "--strict"],
    ),
    (
        "mathlib-modules",
        &[
            "oracle",
            "mathlib-modules",
            "--slean",
            "{lean}",
            "-j",
            "{jobs}",
            "--strict",
        ],
    ),
    (
        "mathlib-modules-interp",
        &[
            "oracle",
            "mathlib-modules",
            "--slean",
            "{lean}",
            "-j",
            "{jobs}",
            "--variant",
            "SLEAN_OFF=aot",
            "--variant",
            "SLEAN_JIT=0",
        ],
    ),
    (
        "mathlib-modules-images",
        &[
            "oracle",
            "mathlib-modules",
            "--slean",
            "{lean}",
            "-j",
            "{jobs}",
            "--images",
        ],
    ),
    ("asan-smoke", &["batch-check", "--asan", "--force"]),
    ("memcheck-full", &["batch-check", "--full", "--force"]),
];

/// The lines of a step's output worth keeping in the summary.
pub fn summary_lines(output: &str) -> Vec<String> {
    output
        .lines()
        .filter(|l| {
            l.starts_with("| elab ")
                || l.starts_with("| kernel ")
                || l.starts_with("| decls ")
                || l.starts_with("results:")
                || l.starts_with("cost:")
                || l.starts_with("note: import images")
                || l.starts_with("note: prepared")
                || l.starts_with("batch-check")
                || l.starts_with("memory report")
                || l.starts_with("error:")
                || l.contains("regression")
                || (l.starts_with("| ") && l.contains(" | ") && l.contains("against"))
        })
        .map(|l| l.chars().take(400).collect())
        .collect()
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let values = |flag: &str| -> Vec<String> {
        args.windows(2)
            .filter(|w| w[0] == flag)
            .map(|w| w[1].clone())
            .collect()
    };
    if args.iter().any(|a| a == "--list") {
        for (name, a) in STEPS {
            println!("{name}: cargo xtask {}", a.join(" "));
        }
        return Ok(());
    }
    let (skip, only) = (values("--skip"), values("--only"));
    let jobs = values("-j").pop().unwrap_or_else(|| "20".to_string());
    let root = repo_root();
    let lean = root.join("target/slean-pgo-toolchain/bin/lean");
    let commit = std::process::Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let exe = slean_oracle::process::self_exe().map_err(|e| e.to_string())?;
    let mathlib = work_dir(None).join("src").join("mathlib4");
    let mut steps = vec![];
    let start_all = Instant::now();
    for (name, template) in STEPS {
        if skip.iter().any(|s| s == name) || (!only.is_empty() && !only.iter().any(|s| s == name)) {
            continue;
        }
        // AOT is the default (spec 015 FR4): the library is built before the default pass.
        if *name == "mathlib-modules" {
            let t = Instant::now();
            let o = std::process::Command::new(&lean)
                .args(["build", "--aot", "-j", "40"])
                .current_dir(&mathlib)
                .env(
                    "PATH",
                    format!(
                        "{}:{}",
                        lean.parent().unwrap().display(),
                        std::env::var("PATH").unwrap_or_default()
                    ),
                )
                .output()
                .map_err(|e| format!("slean build --aot: {e}"))?;
            let text = String::from_utf8_lossy(&o.stdout).to_string()
                + &String::from_utf8_lossy(&o.stderr);
            let lines: Vec<String> = text
                .lines()
                .rev()
                .take(2)
                .map(String::from)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect();
            println!(
                "nightly: aot-library {} in {:.0} s",
                o.status,
                t.elapsed().as_secs_f64()
            );
            steps.push(serde_json::json!({
                "step": "aot-library", "ok": o.status.success(),
                "seconds": t.elapsed().as_secs_f64(), "summary": lines,
            }));
        }
        let a: Vec<String> = template
            .iter()
            .map(|s| {
                s.replace("{lean}", &lean.to_string_lossy())
                    .replace("{jobs}", &jobs)
                    .replace("{mathlib}", &mathlib.to_string_lossy())
            })
            .collect();
        let t = Instant::now();
        eprintln!("nightly: {name}: cargo xtask {}", a.join(" "));
        let o = std::process::Command::new(&exe)
            .args(&a)
            .current_dir(&root)
            .output()
            .map_err(|e| format!("{name}: {e}"))?;
        let text =
            String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr);
        let log = work_dir(None)
            .join("nightly")
            .join(format!("{commit}-{name}.log"));
        std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&log, &text).map_err(|e| e.to_string())?;
        let secs = t.elapsed().as_secs_f64();
        let lines = summary_lines(&text);
        println!(
            "nightly: {name} {} in {secs:.0} s (log {})",
            if o.status.success() { "ok" } else { "FAILED" },
            log.display()
        );
        for l in &lines {
            println!("  {l}");
        }
        steps.push(serde_json::json!({
            "step": name, "ok": o.status.success(), "seconds": secs, "summary": lines,
        }));
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let date = slean_oracle::perf::utc(now);
    let report = serde_json::json!({
        "date": date, "commit": commit, "seconds": start_all.elapsed().as_secs_f64(), "steps": steps,
    });
    let dir = work_dir(None).join("nightly");
    // The previous night, for the comparison.
    let mut previous: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "json"))
                .collect()
        })
        .unwrap_or_default();
    previous.sort();
    let file = dir.join(format!("{}.json", date.replace(':', "")));
    std::fs::write(
        &file,
        serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "nightly: {commit} in {:.0} s; wrote {}",
        start_all.elapsed().as_secs_f64(),
        file.display()
    );
    if let Some(prev) = previous.last()
        && let Ok(t) = std::fs::read_to_string(prev)
        && let Ok(p) = serde_json::from_str::<serde_json::Value>(&t)
    {
        println!(
            "nightly: previous night {} at {}:",
            p["date"].as_str().unwrap_or("?"),
            p["commit"].as_str().unwrap_or("?")
        );
        for s in p["steps"].as_array().into_iter().flatten() {
            println!(
                "  {} {} in {:.0} s: {}",
                s["step"].as_str().unwrap_or("?"),
                if s["ok"].as_bool() == Some(true) {
                    "ok"
                } else {
                    "FAILED"
                },
                s["seconds"].as_f64().unwrap_or(0.0),
                s["summary"]
                    .as_array()
                    .and_then(|a| a
                        .iter()
                        .find(|l| l.as_str().is_some_and(|l| l.starts_with("| elab"))))
                    .and_then(|l| l.as_str())
                    .unwrap_or("")
            );
        }
    }
    if steps.iter().any(|s| s["ok"] != true) {
        return Err("nightly: some steps failed (see above)".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nightly_keeps_the_summary_lines() {
        let out = "oracle: checking\n| elab | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 10/10 |\nresults: slean 0 cached / 10 run\nnote: import images on, cache x\nnoise\n";
        assert_eq!(summary_lines(out).len(), 3);
        assert!(STEPS.iter().any(|(n, _)| *n == "mathlib-modules-interp"));
    }
}

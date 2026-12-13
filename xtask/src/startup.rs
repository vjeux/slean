//! `cargo xtask startup [--slean BIN] [--write]`: `lean` on an empty file, its retired
//! user-space instructions, against main's count in `perf/startup.txt` (spec 004 FR2: the landing
//! gate fails over +5%, Dec 10: a tenfold startup regression passed every gate, which checks
//! pass/fail only).

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  startup [--slean BIN] [--write | --bisect [--off M,...]]
      `lean` on an empty file: the fewest retired user-space instructions of 3 runs after 2
      warm-up runs (the import image), against main's count in perf/startup.txt; fails over +5%
      (the landing gate runs the same check). --write records the count in perf/startup.txt.
      Then `import Lean` with SLEAN_IMAGES=0 against perf/import(-gate).txt, failing over +10%;
      --write-import records that count alone.
      --bisect switches groups of ported modules off (SLEAN_RUST) and names the modules that
      cost startup instructions (every ported module but --off on is the reference). BIN
      defaults to target/slean-toolchain/bin/lean.
";

/// The allowed growth over main's count, in percent.
pub const ALLOWED_PERCENT: f64 = 5.0;

/// The baseline file, relative to the repository root.
pub const BASELINE: &str = "perf/startup.txt";

/// `slean` itself when it sits in a toolchain (`<bin>/../lib/lean`), else a toolchain made for it
/// next to it: a hard link (or copy) of the binary in `bin/`, with the reference toolchain's
/// `lib` and `include` (a bare `target/release/slean` finds no library: kernel-perf, Dec 10).
fn runnable(slean: &Path) -> Result<PathBuf, String> {
    let dir = slean.parent().unwrap_or(Path::new("."));
    if dir.join("../lib/lean").exists() {
        return Ok(slean.to_path_buf());
    }
    let tc = dir.join("slean-startup-toolchain");
    std::fs::create_dir_all(tc.join("bin")).map_err(|e| e.to_string())?;
    let lean = tc.join("bin/lean");
    let _ = std::fs::remove_file(&lean);
    if std::fs::hard_link(slean, &lean).is_err() {
        std::fs::copy(slean, &lean).map_err(|e| format!("{}: {e}", lean.display()))?;
    }
    let sysroot = crate::gen_check::lean_sysroot()?;
    for d in ["lib", "include"] {
        if !tc.join(d).exists() {
            std::os::unix::fs::symlink(sysroot.join(d), tc.join(d))
                .map_err(|e| format!("{}: {e}", tc.join(d).display()))?;
        }
    }
    Ok(lean)
}

/// The fewest retired user-space instructions of `lean` (`slean`) on an empty file over 3 runs,
/// after 2 warm-up runs that build and load the import image.
pub fn measure(slean: &Path) -> Result<u64, String> {
    measure_with(slean, None)
}

/// [`measure`] with `SLEAN_RUST` set to `rust` when given.
pub fn measure_with(slean: &Path, rust: Option<&str>) -> Result<u64, String> {
    let slean = &runnable(slean)?;
    let dir = std::env::temp_dir().join(format!("slean-startup-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("empty.lean");
    std::fs::write(&file, "").map_err(|e| e.to_string())?;
    let out = dir.join("perf.txt");
    let mut best: Option<u64> = None;
    for run in 0..5 {
        let mut cmd = std::process::Command::new("perf");
        cmd.args(["stat", "-x,", "-e", "instructions:u", "-o"])
            .arg(&out)
            .arg(slean)
            .arg(&file)
            .current_dir(&dir);
        if let Some(r) = rust {
            cmd.env("SLEAN_RUST", r);
        }
        let o = cmd
            .output()
            .map_err(|e| format!("perf stat (the startup check needs perf): {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "startup: `{} empty.lean` failed: {}",
                slean.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        let text = std::fs::read_to_string(&out).map_err(|e| e.to_string())?;
        let n = slean_oracle::process::parse_perf_instructions(&text)
            .ok_or_else(|| format!("startup: no instruction count in perf's output: {text}"))?;
        if run >= 2 {
            best = Some(best.map_or(n, |b| b.min(n)));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    best.ok_or_else(|| "startup: no measured run".into())
}

/// Main's count from the baseline file's text (`<instructions> <note>`).
pub fn read_baseline(text: &str) -> Option<u64> {
    text.split_whitespace().next()?.parse().ok()
}

/// The verdict on `measured` against `baseline`: a line to print, or an error over the allowed
/// growth.
#[cfg(test)]
pub fn verdict(measured: u64, baseline: Option<u64>) -> Result<String, String> {
    verdict_in(measured, baseline, BASELINE)
}

/// [`verdict`] against the baseline file `name` (the gate profile's or the LTO build's).
pub fn verdict_in(measured: u64, baseline: Option<u64>, name: &str) -> Result<String, String> {
    let Some(b) = baseline else {
        return Ok(format!(
            "startup: `lean` on an empty file retired {:.3} G instructions (no baseline in {name})",
            measured as f64 / 1e9
        ));
    };
    let pct = 100.0 * (measured as f64 - b as f64) / b.max(1) as f64;
    let line = format!(
        "startup: `lean` on an empty file retired {:.3} G instructions, {pct:+.1}% against main's {:.3} G ({name})",
        measured as f64 / 1e9,
        b as f64 / 1e9
    );
    if pct > ALLOWED_PERCENT {
        Err(format!(
            "{line}: over the allowed +{ALLOWED_PERCENT}%. A port costs startup time: `cargo xtask originals --init-interp` lists the modules whose init! interprets, and SLEAN_RUST=<modules> narrows it down"
        ))
    } else {
        Ok(line)
    }
}

/// The landing gate's check: `slean` on an empty file against the baseline under `root`, then
/// `import Lean` without import images against its own baseline (spec 004 FR2).
pub fn check(slean: &Path, root: &Path) -> Result<String, String> {
    let measured = measure(slean)?;
    let name = baseline_for(slean);
    let baseline = std::fs::read_to_string(root.join(name))
        .ok()
        .and_then(|t| read_baseline(&t));
    let empty = verdict_in(measured, baseline, name)?;
    let import = measure_import(slean)?;
    let iname = import_baseline_for(slean);
    let ibase = std::fs::read_to_string(root.join(iname))
        .ok()
        .and_then(|t| read_baseline(&t));
    let import = import_verdict(import, ibase, iname)?;
    Ok(format!("{empty}\n{import}"))
}

/// The allowed growth of an image-less `import Lean` over main's count, in percent.
pub const ALLOWED_IMPORT_PERCENT: f64 = 10.0;

/// The image-less `import Lean` baselines (spec 004 FR2), by profile like the empty file's.
pub const IMPORT_BASELINE: &str = "perf/import.txt";
pub const IMPORT_GATE_BASELINE: &str = "perf/import-gate.txt";

/// The image-less import baseline for a toolchain's `lean`, by its profile.
pub fn import_baseline_for(slean: &Path) -> &'static str {
    if baseline_for(slean) == GATE_BASELINE {
        IMPORT_GATE_BASELINE
    } else {
        IMPORT_BASELINE
    }
}

/// spec 004 FR2: the fewest retired user-space instructions of `lean` on a file holding `import
/// Lean` with import images off (`SLEAN_IMAGES=0`), over 2 runs after a warm-up: the import path
/// the image-hit startup check never runs (the coordinator, Dec 12: a dladdr in perf-jit's
/// 6113588a took it from 2.5 G to 25 G while the startup gate stayed green).
pub fn measure_import(slean: &Path) -> Result<u64, String> {
    let slean = &runnable(slean)?;
    let dir = std::env::temp_dir().join(format!("slean-import-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("import.lean");
    std::fs::write(&file, "import Lean\n").map_err(|e| e.to_string())?;
    let out = dir.join("perf.txt");
    let mut best: Option<u64> = None;
    for run in 0..3 {
        let o = std::process::Command::new("perf")
            .args(["stat", "-x,", "-e", "instructions:u", "-o"])
            .arg(&out)
            .arg(slean)
            .arg(&file)
            .env("SLEAN_IMAGES", "0")
            .current_dir(&dir)
            .output()
            .map_err(|e| format!("perf stat (the startup check needs perf): {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "startup: `SLEAN_IMAGES=0 {} import.lean` failed: {}",
                slean.display(),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        let text = std::fs::read_to_string(&out).map_err(|e| e.to_string())?;
        let n = slean_oracle::process::parse_perf_instructions(&text)
            .ok_or_else(|| format!("startup: no instruction count in perf's output: {text}"))?;
        if run >= 1 {
            best = Some(best.map_or(n, |b| b.min(n)));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    best.ok_or_else(|| "startup: no measured import run".into())
}

/// The verdict on an image-less `import Lean` against its baseline: a line, or an error over the
/// allowed growth (without a baseline it only reports).
pub fn import_verdict(measured: u64, baseline: Option<u64>, name: &str) -> Result<String, String> {
    let Some(b) = baseline else {
        return Ok(format!(
            "startup: `import Lean` without import images retired {:.3} G instructions (no baseline in {name})",
            measured as f64 / 1e9
        ));
    };
    let pct = 100.0 * (measured as f64 - b as f64) / b.max(1) as f64;
    let line = format!(
        "startup: `import Lean` without import images retired {:.3} G instructions, {pct:+.1}% against main's {:.3} G ({name})",
        measured as f64 / 1e9,
        b as f64 / 1e9
    );
    if pct > ALLOWED_IMPORT_PERCENT {
        Err(format!(
            "{line}: over the allowed +{ALLOWED_IMPORT_PERCENT}%. The image-less import path (reading .olean files) got slower: profile `SLEAN_IMAGES=0 lean import.lean` against main's"
        ))
    } else {
        Ok(line)
    }
}

/// The no-LTO `gate` profile's baseline (spec 004 FR18): the gates and the lander build without LTO.
pub const GATE_BASELINE: &str = "perf/startup-gate.txt";

/// The baseline for a toolchain's `lean`: by the profile it was built with (`slean-profile.txt`
/// in the toolchain, written by `cargo xtask slean`), the gate's or the LTO build's.
pub fn baseline_for(slean: &Path) -> &'static str {
    let profile = slean
        .parent()
        .and_then(|b| b.parent())
        .and_then(|tc| std::fs::read_to_string(tc.join("slean-profile.txt")).ok())
        .unwrap_or_default();
    if profile.trim() == "gate" {
        GATE_BASELINE
    } else {
        BASELINE
    }
}
/// `--bisect [--off M,...]`: which ported modules cost startup instructions. Every ported module
/// but `--off` on is the reference; each group of 8 is switched off in turn (SLEAN_RUST) and
/// groups saving more than 20 M instructions split down to single modules.
fn bisect(slean: &Path, off: &[String]) -> Result<(), String> {
    let o = std::process::Command::new(slean)
        .arg("--slean-ported")
        .output()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    let mut modules: Vec<String> = String::from_utf8_lossy(&o.stdout)
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .filter(|v| v["ported"] == true)
        .filter_map(|v| v["module"].as_str().map(String::from))
        .filter(|m| !off.contains(m))
        .collect();
    modules.sort();
    modules.dedup();
    let on = |ms: &[String]| -> Result<u64, String> {
        let list = if ms.is_empty() {
            "none".to_string()
        } else {
            ms.join(",")
        };
        measure_with(slean, Some(&list))
    };
    let all = on(&modules)?;
    let none = on(&[])?;
    println!(
        "startup bisect: {} ports on: {:.3} G; every port off: {:.3} G",
        modules.len(),
        all as f64 / 1e9,
        none as f64 / 1e9
    );
    let threshold: u64 = 20_000_000;
    let mut queue: Vec<Vec<String>> = vec![modules.clone()];
    let mut found: Vec<(String, u64)> = vec![];
    while let Some(group) = queue.pop() {
        let size = group.len().div_ceil(8).max(1);
        for part in group.chunks(size) {
            let rest: Vec<String> = modules
                .iter()
                .filter(|m| !part.contains(m))
                .cloned()
                .collect();
            // A configuration can fail (a port reading a static another, switched-off one sets):
            // it is skipped, named.
            let saved = match on(&rest) {
                Ok(n) => all.saturating_sub(n),
                Err(_) => {
                    println!(
                        "startup bisect: {} ports ({} … {}) off: the binary fails; skipped",
                        part.len(),
                        part[0],
                        part[part.len() - 1]
                    );
                    continue;
                }
            };
            if saved < threshold {
                continue;
            }
            if part.len() == 1 {
                found.push((part[0].clone(), saved));
            } else {
                println!(
                    "startup bisect: {} ports ({} … {}) save {:.3} G",
                    part.len(),
                    part[0],
                    part[part.len() - 1],
                    saved as f64 / 1e9
                );
                queue.push(part.to_vec());
            }
        }
    }
    found.sort_by_key(|(_, s)| std::cmp::Reverse(*s));
    println!("\n| module | owner | startup instructions saved off |\n|---|---|--:|");
    for (m, s) in found {
        println!(
            "| {m} | {} | {:.0} M |",
            crate::porting::owner(&m),
            s as f64 / 1e6
        );
    }
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = crate::util::repo_root();
    let slean = args
        .iter()
        .position(|a| a == "--slean")
        .and_then(|i| args.get(i + 1))
        .map_or_else(
            || root.join("target/slean-toolchain/bin/lean"),
            PathBuf::from,
        );
    if args.iter().any(|a| a == "--bisect") {
        let off: Vec<String> = args
            .iter()
            .position(|a| a == "--off")
            .and_then(|i| args.get(i + 1))
            .map(|s| s.split(',').map(String::from).collect())
            .unwrap_or_default();
        return bisect(&slean, &off);
    }
    if args.iter().any(|a| a == "--write-import") {
        // spec 004 FR2: records the image-less `import Lean` count alone (the empty file's
        // baseline is the gate's cap, re-recorded only by its owners' decision).
        let n = measure_import(&slean)?;
        let head = std::process::Command::new("git")
            .args(["rev-parse", "--short=8", "HEAD"])
            .current_dir(&root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        let path = root.join(import_baseline_for(&slean));
        if let Some(d) = path.parent() {
            std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        std::fs::write(
            &path,
            format!(
                "{n} retired user-space instructions of `lean` on `import Lean` with SLEAN_IMAGES=0 at {head} (cargo xtask startup --write-import; the landing gate allows +{ALLOWED_IMPORT_PERCENT}%)\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        println!(
            "startup: image-less import {} G recorded in {}",
            n as f64 / 1e9,
            import_baseline_for(&slean)
        );
        return Ok(());
    }
    if args.iter().any(|a| a == "--write") {
        let n = measure(&slean)?;
        let head = std::process::Command::new("git")
            .args(["rev-parse", "--short=8", "HEAD"])
            .current_dir(&root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        let path = root.join(baseline_for(&slean));
        if let Some(d) = path.parent() {
            std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        std::fs::write(
            &path,
            format!(
                "{n} retired user-space instructions of `lean` on an empty file at {head} (cargo xtask startup --write; the landing gate allows +{ALLOWED_PERCENT}%)\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        println!(
            "startup: {} G recorded in {}",
            n as f64 / 1e9,
            baseline_for(&slean)
        );
        return Ok(());
    }
    println!("{}", check(&slean, &root)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2: the landing gate fails when `lean` on an empty file retires more than 5%
    /// over main's recorded count; without a baseline it only reports.
    #[test]
    fn startup_over_five_percent_fails_the_gate() {
        assert_eq!(
            read_baseline("889000000 retired ... at aa32c156\n"),
            Some(889_000_000)
        );
        assert!(verdict(900_000_000, Some(889_000_000)).is_ok());
        assert!(verdict(11_330_000_000, Some(889_000_000)).is_err());
        assert!(verdict(940_000_000, Some(889_000_000)).is_err());
        assert!(verdict(11_330_000_000, None).is_ok());
    }

    /// spec 004 FR2: an image-less `import Lean` more than 10% over main's count fails the gate
    /// (the 2.5 G -> 25 G dladdr regression); within it, or without a baseline, it reports.
    #[test]
    fn an_image_less_import_regression_fails_the_gate() {
        let name = IMPORT_GATE_BASELINE;
        assert!(import_verdict(2_600_000_000, Some(2_500_000_000), name).is_ok());
        assert!(import_verdict(25_000_000_000, Some(2_500_000_000), name).is_err());
        assert!(import_verdict(2_800_000_000, Some(2_500_000_000), name).is_err());
        assert!(import_verdict(25_000_000_000, None, name).is_ok());
    }
}

//! `cargo xtask startup [--slean BIN] [--write]`: `lean` on an empty file, its retired
//! user-space instructions, against main's count in `perf/startup.txt` (spec 004 FR2: the landing
//! gate fails over +5%, Dec 10: a tenfold startup regression passed every gate, which checks
//! pass/fail only).

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  startup [--slean BIN] [--write]
      `lean` on an empty file: the fewest retired user-space instructions of 3 runs after 2
      warm-up runs (the import image), against main's count in perf/startup.txt; fails over +5%
      (the landing gate runs the same check). --write records the count in perf/startup.txt.
      BIN defaults to target/slean-toolchain/bin/lean.
";

/// The allowed growth over main's count, in percent.
pub const ALLOWED_PERCENT: f64 = 5.0;

/// The baseline file, relative to the repository root.
pub const BASELINE: &str = "perf/startup.txt";

/// The fewest retired user-space instructions of `lean` (`slean`) on an empty file over 3 runs,
/// after 2 warm-up runs that build and load the import image.
pub fn measure(slean: &Path) -> Result<u64, String> {
    let dir = std::env::temp_dir().join(format!("slean-startup-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("empty.lean");
    std::fs::write(&file, "").map_err(|e| e.to_string())?;
    let out = dir.join("perf.txt");
    let mut best: Option<u64> = None;
    for run in 0..5 {
        let o = std::process::Command::new("perf")
            .args(["stat", "-x,", "-e", "instructions:u", "-o"])
            .arg(&out)
            .arg(slean)
            .arg(&file)
            .current_dir(&dir)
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
pub fn verdict(measured: u64, baseline: Option<u64>) -> Result<String, String> {
    let Some(b) = baseline else {
        return Ok(format!(
            "startup: `lean` on an empty file retired {:.3} G instructions (no baseline in {BASELINE})",
            measured as f64 / 1e9
        ));
    };
    let pct = 100.0 * (measured as f64 - b as f64) / b.max(1) as f64;
    let line = format!(
        "startup: `lean` on an empty file retired {:.3} G instructions, {pct:+.1}% against main's {:.3} G ({BASELINE})",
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

/// The landing gate's check: `slean` on an empty file against the baseline under `root`.
pub fn check(slean: &Path, root: &Path) -> Result<String, String> {
    let measured = measure(slean)?;
    let baseline = std::fs::read_to_string(root.join(BASELINE))
        .ok()
        .and_then(|t| read_baseline(&t));
    verdict(measured, baseline)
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
    if args.iter().any(|a| a == "--write") {
        let n = measure(&slean)?;
        let head = std::process::Command::new("git")
            .args(["rev-parse", "--short=8", "HEAD"])
            .current_dir(&root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        let path = root.join(BASELINE);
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
        println!("startup: {} G recorded in {BASELINE}", n as f64 / 1e9);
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
}

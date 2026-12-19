//! `cargo xtask startup [--slean BIN] [--write]`: `lean` on an empty file, its retired
//! user-space instructions, against main's count in `perf/startup-gate.txt` (spec 004 FR2: the landing
//! gate fails over +5%, Dec 10: a tenfold startup regression passed every gate, which checks
//! pass/fail only).

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  startup [--slean BIN] [--write | --write-import | --write-served]
      `lean` on an empty file, by itself (not through the fork server): the fewest retired
      user-space instructions of 3 runs after 2 warm-up runs, against main's count in
      perf/startup-gate.txt; fails over +5% (the landing gate runs the same check). --write
      records the count there. Then `import Lean`, by itself too, against perf/import-gate.txt,
      failing over +10%; --write-import
      records that count alone. Then `import Lean` served by the fork server from its import
      parent (runs 3 to 5 of a fork server of its own: the forked run's instructions:u, which the
      zygote counts, spec 042 FR4) against perf/served-gate.txt, failing over +10%;
      --write-served records that count alone. The baselines are the gate build's (the no-LTO `gate` profile the
      gates and the lander build): another build's counts are reported, not judged, and not
      written. BIN defaults to target/slean-toolchain/bin/lean.
";

/// spec 004 FR2: the environment of the measured runs: each `lean` runs by itself (spec 004
/// FR48): since 45fd0fb9 (Dec 18) a `lean` asks the fork server by default, and the asking process
/// retires 8 M instructions however much work it asks for (post-merge cycle 317: 0.008 G for both).
pub const STARTUP_ENV: &[(&str, &str)] = &[crate::perf::NO_FORK_SERVER];

/// The allowed growth over main's count, in percent.
pub const ALLOWED_PERCENT: f64 = 5.0;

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
    let sysroot = crate::util::lean_sysroot()?;
    for d in ["lib", "include"] {
        if !tc.join(d).exists() {
            crate::util::symlink_any(&sysroot.join(d), &tc.join(d))
                .map_err(|e| format!("{}: {e}", tc.join(d).display()))?;
        }
    }
    Ok(lean)
}

/// The fewest retired user-space instructions of `lean` (`slean`) on an empty file over 3 runs,
/// after 2 warm-up runs.
pub fn measure(slean: &Path) -> Result<u64, String> {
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
            .current_dir(&dir)
            .envs(STARTUP_ENV.iter().copied());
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
    verdict_in(measured, baseline, GATE_BASELINE)
}

/// [`verdict`] against the baseline file `name`.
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
            "{line}: over the allowed +{ALLOWED_PERCENT}%. A port costs startup time: `cargo xtask abi-verify --init-gaps` lists the modules left without Rust initializer steps"
        ))
    } else {
        Ok(line)
    }
}

/// The landing gate's check: `slean` on an empty file against the baseline under `root`, then
/// `import Lean` against its own baseline (spec 004 FR2).
pub fn check(slean: &Path, root: &Path) -> Result<String, String> {
    // The baselines are the gate build's: another build's counts are only reported.
    let gate = gate_build(slean);
    let read = |name: &str| {
        std::fs::read_to_string(root.join(name))
            .ok()
            .and_then(|t| read_baseline(&t))
            .filter(|_| gate)
    };
    let (name, iname) = if gate {
        (GATE_BASELINE, IMPORT_GATE_BASELINE)
    } else {
        ("a gate build's", "a gate build's")
    };
    let baseline = read(GATE_BASELINE);
    let empty = remeasured(|| measure(slean), |m| verdict_in(m, baseline, name))?;
    let ibase = read(IMPORT_GATE_BASELINE);
    let import = remeasured(
        || measure_import(slean),
        |m| import_verdict(m, ibase, iname),
    )?;
    // spec 004 FR50: the served `import Lean`, measured again once over its allowance too.
    let sname = if gate {
        SERVED_GATE_BASELINE
    } else {
        "a gate build's"
    };
    let sbase = read(SERVED_GATE_BASELINE);
    let first = measure_served(slean)?;
    let served = match served_verdict(first, sbase, sname) {
        Ok(line) => line,
        Err(_) => served_verdict(measure_served(slean)?, sbase, sname).map(|line| {
            format!(
                "{line} (measured again: the first count, {:.3} G, was over)",
                first.unwrap_or(0) as f64 / 1e9
            )
        })?,
    };
    Ok(format!("{empty}\n{import}\n{served}"))
}

/// spec 004 FR2: a count over its allowance is measured once more, and only a second count over
/// it fails the gate: one build's counts hold to about 1%, so a lone outlier is the box's, not
/// the build's (Dec 14: a post-merge cycle's `import Lean` counted 2.150 G, and the
/// same build counted 0.839 G when measured again at once).
fn remeasured(
    measure: impl Fn() -> Result<u64, String>,
    judge: impl Fn(u64) -> Result<String, String>,
) -> Result<String, String> {
    let first = measure()?;
    if let Ok(line) = judge(first) {
        return Ok(line);
    }
    let second = measure()?;
    judge(second).map(|line| {
        format!(
            "{line} (measured again: the first count, {:.3} G, was over)",
            first as f64 / 1e9
        )
    })
}

/// The allowed growth of `import Lean` over main's count, in percent.
pub const ALLOWED_IMPORT_PERCENT: f64 = 10.0;

/// The `import Lean` baseline (spec 004 FR2), the gate build's like the empty file's.
pub const IMPORT_GATE_BASELINE: &str = "perf/import-gate.txt";

/// spec 004 FR2: the fewest retired user-space instructions of `lean` on a file holding `import
/// Lean`, by itself ([`STARTUP_ENV`]), over 2 runs after a warm-up: the import path an empty file
/// barely runs (the coordinator, Dec 12: a dladdr in perf-jit's 6113588a took it from 2.5 G to
/// 25 G while the startup gate stayed green).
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
            .envs(STARTUP_ENV.iter().copied())
            .current_dir(&dir)
            .output()
            .map_err(|e| format!("perf stat (the startup check needs perf): {e}"))?;
        if !o.status.success() {
            return Err(format!(
                "startup: `{} import.lean` failed: {}",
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

/// spec 004 FR50: the baseline of `import Lean` served by the fork server.
pub const SERVED_GATE_BASELINE: &str = "perf/served-gate.txt";

/// The allowed growth of the served `import Lean` over main's count, in percent.
pub const ALLOWED_SERVED_PERCENT: f64 = 10.0;

/// The served run's retired user-space instructions in a `SLEAN_LOG=zygote` text: the last
/// `worker used ..., N instructions:u` line's N (spec 042 FR4; none where the machine counts no
/// instructions).
pub fn served_instructions(log: &str) -> Option<u64> {
    log.lines()
        .rev()
        .filter(|l| l.contains("worker used"))
        .find_map(|l| {
            let (before, _) = l.rsplit_once(" instructions:u")?;
            before.rsplit(' ').next()?.parse().ok()
        })
}

/// spec 004 FR50: `import Lean` served by the fork server from its import parent: the forked
/// run's retired user-space instructions, which the forking zygote counts and the shim logs
/// (spec 042 FR4, `SLEAN_LOG=zygote`), the fewest of runs 3 to 5 of a fork server of its own
/// (a private `XDG_RUNTIME_DIR`; the first run starts it, a header's later runs come from its
/// import parent). `None` where the machine counts no instructions.
pub fn measure_served(slean: &Path) -> Result<Option<u64>, String> {
    let slean = &runnable(slean)?;
    let dir = std::env::temp_dir().join(format!("slean-served-{}", std::process::id()));
    // A short runtime directory: a socket's path holds at most 107 bytes.
    let runtime = PathBuf::from(format!("/tmp/slean-served-{}", std::process::id()));
    for d in [&dir, &runtime] {
        std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let file = dir.join("import.lean");
    std::fs::write(&file, "import Lean\n").map_err(|e| e.to_string())?;
    // One log for every run: the environment names the server, so it must not change.
    let log = dir.join("zygote.log");
    let mut best: Option<u64> = None;
    let mut counted = true;
    let result = (|| {
        for run in 0..5 {
            let before = std::fs::metadata(&log).map_or(0, |m| m.len() as usize);
            let o = std::process::Command::new(slean)
                .arg(&file)
                .env("XDG_RUNTIME_DIR", &runtime)
                .env("SLEAN_LOG", format!("zygote={}", log.display()))
                .env_remove(crate::perf::NO_FORK_SERVER.0)
                .current_dir(&dir)
                .output()
                .map_err(|e| format!("startup: {}: {e}", slean.display()))?;
            if !o.status.success() {
                return Err(format!(
                    "startup: served `{} import.lean` failed: {}",
                    slean.display(),
                    String::from_utf8_lossy(&o.stderr)
                ));
            }
            let text = std::fs::read(&log).unwrap_or_default();
            let new = String::from_utf8_lossy(text.get(before..).unwrap_or_default());
            if run >= 2 {
                match served_instructions(&new) {
                    Some(n) => best = Some(best.map_or(n, |b| b.min(n))),
                    None => counted = false,
                }
            }
        }
        Ok(())
    })();
    slean_oracle::tree::end(&runtime.join("slean"), &Default::default());
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&runtime);
    result?;
    Ok(best.filter(|_| counted))
}

/// The verdict on the served `import Lean` against its baseline: a line, or an error over the
/// allowed growth (without a baseline, or a count, it only reports).
pub fn served_verdict(
    measured: Option<u64>,
    baseline: Option<u64>,
    name: &str,
) -> Result<String, String> {
    let Some(m) = measured else {
        return Ok(
            "startup: served `import Lean`: the fork server counted no instructions (no PMU here)"
                .into(),
        );
    };
    let Some(b) = baseline else {
        return Ok(format!(
            "startup: served `import Lean` retired {:.3} G instructions in its forked run (no baseline in {name})",
            m as f64 / 1e9
        ));
    };
    let pct = 100.0 * (m as f64 - b as f64) / b.max(1) as f64;
    let line = format!(
        "startup: served `import Lean` retired {:.3} G instructions in its forked run, {pct:+.1}% against main's {:.3} G ({name})",
        m as f64 / 1e9,
        b as f64 / 1e9
    );
    if pct > ALLOWED_SERVED_PERCENT {
        Err(format!(
            "{line}: over the allowed +{ALLOWED_SERVED_PERCENT}%. The fork server's run from its import parent got slower: compare `SLEAN_LOG=zygote lean import.lean` (third run on) with main's"
        ))
    } else {
        Ok(line)
    }
}

/// The verdict on `import Lean` against its baseline: a line, or an error over the
/// allowed growth (without a baseline it only reports).
pub fn import_verdict(measured: u64, baseline: Option<u64>, name: &str) -> Result<String, String> {
    let Some(b) = baseline else {
        return Ok(format!(
            "startup: `import Lean` retired {:.3} G instructions (no baseline in {name})",
            measured as f64 / 1e9
        ));
    };
    let pct = 100.0 * (measured as f64 - b as f64) / b.max(1) as f64;
    let line = format!(
        "startup: `import Lean` retired {:.3} G instructions, {pct:+.1}% against main's {:.3} G ({name})",
        measured as f64 / 1e9,
        b as f64 / 1e9
    );
    if pct > ALLOWED_IMPORT_PERCENT {
        Err(format!(
            "{line}: over the allowed +{ALLOWED_IMPORT_PERCENT}%. The import path got slower: profile `SLEAN_INTERNAL_NO_FORK_SERVER=1 lean import.lean` against main's"
        ))
    } else {
        Ok(line)
    }
}

/// The no-LTO `gate` profile's baseline (spec 004 FR18): the gates and the lander build without LTO.
pub const GATE_BASELINE: &str = "perf/startup-gate.txt";

/// Whether a toolchain's `lean` is a gate build, by the profile it was built with
/// (`slean-profile.txt` in the toolchain, written by `cargo xtask slean`): the build the baselines
/// are recorded with.
pub fn gate_build(slean: &Path) -> bool {
    slean
        .parent()
        .and_then(|b| b.parent())
        .and_then(|tc| std::fs::read_to_string(tc.join("slean-profile.txt")).ok())
        .is_some_and(|p| p.trim() == "gate")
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
    let writing = args
        .iter()
        .any(|a| a == "--write" || a == "--write-import" || a == "--write-served");
    if writing && !gate_build(&slean) {
        return Err(format!(
            "startup: {} is not a gate build: the baselines are the gate profile's (`cargo xtask slean`'s default build, not --lto)",
            slean.display()
        ));
    }
    if args.iter().any(|a| a == "--write-served") {
        // spec 004 FR50: records the served `import Lean` count alone.
        let n = measure_served(&slean)?.ok_or(
            "startup: the fork server counted no instructions here (no PMU): nothing to record",
        )?;
        let head = std::process::Command::new("git")
            .args(["rev-parse", "--short=8", "HEAD"])
            .current_dir(&root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        let path = root.join(SERVED_GATE_BASELINE);
        std::fs::write(
            &path,
            format!(
                "{n} retired user-space instructions of the forked run of `lean` on `import Lean` served from the fork server's import parent at {head} (cargo xtask startup --write-served; the landing gate allows +{ALLOWED_SERVED_PERCENT}%)\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        println!(
            "startup: served import {} G recorded in {}",
            n as f64 / 1e9,
            SERVED_GATE_BASELINE
        );
        return Ok(());
    }
    if args.iter().any(|a| a == "--write-import") {
        // spec 004 FR2: records the `import Lean` count alone (the empty file's
        // baseline is the gate's cap, re-recorded only by its owners' decision).
        let n = measure_import(&slean)?;
        let head = std::process::Command::new("git")
            .args(["rev-parse", "--short=8", "HEAD"])
            .current_dir(&root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        let path = root.join(IMPORT_GATE_BASELINE);
        if let Some(d) = path.parent() {
            std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        std::fs::write(
            &path,
            format!(
                "{n} retired user-space instructions of `lean` on `import Lean` by itself at {head} (cargo xtask startup --write-import; the landing gate allows +{ALLOWED_IMPORT_PERCENT}%)\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        println!(
            "startup: import {} G recorded in {}",
            n as f64 / 1e9,
            IMPORT_GATE_BASELINE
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
        let path = root.join(GATE_BASELINE);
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
            GATE_BASELINE
        );
        return Ok(());
    }
    println!("{}", check(&slean, &root)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2: a count over its allowance is measured again, and passes when the second
    /// count is within it; two counts over it fail; a first count within it is never re-measured.
    #[test]
    fn an_outlier_count_is_measured_again() {
        let judge = |m: u64| verdict_in(m, Some(1_000), "base");
        let seq = |v: Vec<u64>| {
            let v = std::cell::RefCell::new(v.into_iter());
            move || Ok(v.borrow_mut().next().expect("measured too often"))
        };
        let r = remeasured(seq(vec![2_000, 1_000]), judge).unwrap();
        assert!(r.contains("measured again"), "{r}");
        assert!(remeasured(seq(vec![2_000, 2_000]), judge).is_err());
        assert!(
            !remeasured(seq(vec![1_000]), judge)
                .unwrap()
                .contains("measured again")
        );
    }

    /// spec 004 FR50: the served run's count is the last `worker used` line's instructions:u in
    /// the shim's zygote log; a line without one (no PMU) gives none.
    #[test]
    fn the_served_count_is_read_from_the_zygote_log() {
        let log = "zygote: replica ready\n\
                   worker used 0.410 s user, 0.050 s system, peak 512000 KB, 806000000 instructions:u\n\
                   worker used 0.081 s user, 0.010 s system, peak 300000 KB, 85000000 instructions:u\n";
        assert_eq!(served_instructions(log), Some(85_000_000));
        assert_eq!(
            served_instructions("worker used 0.081 s user, 0.010 s system, peak 300000 KB\n"),
            None
        );
        assert_eq!(served_instructions(""), None);
    }

    /// spec 004 FR50: the served `import Lean` fails over +10% of main's count, reports without
    /// a baseline, and only reports where the machine counts nothing (positive controls).
    #[test]
    fn the_served_import_fails_over_ten_percent() {
        let name = SERVED_GATE_BASELINE;
        assert!(served_verdict(Some(110_000_000), Some(100_000_000), name).is_ok());
        let e = served_verdict(Some(111_000_000), Some(100_000_000), name).unwrap_err();
        assert!(
            e.contains("+11.0%") && e.contains("over the allowed +10%"),
            "{e}"
        );
        assert!(
            served_verdict(Some(1), None, name)
                .unwrap()
                .contains("no baseline")
        );
        assert!(
            served_verdict(None, Some(1), name)
                .unwrap()
                .contains("no PMU")
        );
    }

    /// spec 004 FR2: both checks measure a `lean` that runs by itself, never the client of the
    /// fork server (which retires 8 M instructions whatever it asks for).
    #[test]
    fn startup_checks_measure_lean_by_itself() {
        assert!(STARTUP_ENV.contains(&("SLEAN_INTERNAL_NO_FORK_SERVER", "1")));
    }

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

    /// spec 004 FR2: an `import Lean` more than 10% over main's count fails the gate (the
    /// 2.5 G -> 25 G dladdr regression); within it, or without a baseline, it reports.
    #[test]
    fn an_import_regression_fails_the_gate() {
        let name = IMPORT_GATE_BASELINE;
        assert!(import_verdict(2_600_000_000, Some(2_500_000_000), name).is_ok());
        assert!(import_verdict(25_000_000_000, Some(2_500_000_000), name).is_err());
        assert!(import_verdict(2_800_000_000, Some(2_500_000_000), name).is_err());
        assert!(import_verdict(25_000_000_000, None, name).is_ok());
    }
}

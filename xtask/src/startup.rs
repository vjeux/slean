//! `cargo xtask startup [--slean BIN] [--write]`: `lean` on an empty file, its retired
//! user-space instructions, against main's count in `perf/startup-gate.txt` (spec 004 FR2: over 5% more
//! fails; Dec 10: a startup ten times as long passed every check, all of which ask only whether
//! something passes).

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  startup [--slean BIN] [--write | --write-import]
      `lean` on an empty file: the fewest retired user-space instructions of 3 runs after 2
      warm-up runs, against main's count in
      perf/startup-gate.txt; fails over +5% (spec 004 FR2). --write
      records the count there. Then `import Lean` against perf/import-gate.txt,
      failing over +10%; --write-import records that count alone. The baselines are a release
      build's (`cargo xtask slean --lto`): another build's counts are reported, not judged, and not
      written. Then how often `import Lean` names a file to the system (`strace`), at most 1,500
      times. BIN defaults to target/slean-toolchain/bin/lean.
";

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
            .current_dir(&dir);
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

/// The check: `slean` on an empty file against the baseline under `root`, then
/// `import Lean` against its own baseline, and how often it names a file (spec 004 FR2).
pub fn check(slean: &Path, root: &Path) -> Result<String, String> {
    // The baselines are a release build's: another build's counts are only reported.
    let released = release_build(slean);
    let read = |name: &str| {
        std::fs::read_to_string(root.join(name))
            .ok()
            .and_then(|t| read_baseline(&t))
            .filter(|_| released)
    };
    let (name, iname) = if released {
        (GATE_BASELINE, IMPORT_GATE_BASELINE)
    } else {
        ("a release build's", "a release build's")
    };
    let baseline = read(GATE_BASELINE);
    let empty = remeasured(|| measure(slean), |m| verdict_in(m, baseline, name))?;
    let ibase = read(IMPORT_GATE_BASELINE);
    let import = remeasured(
        || measure_import(slean),
        |m| import_verdict(m, ibase, iname),
    )?;
    let files = match count_file_calls(slean) {
        // (the full check's machine has `strace`, which `lake-plan-check --strace` needs too)
        Err(e) if !released => {
            format!("{e}: how often `import Lean` names a file isn't counted here")
        }
        calls => file_calls_verdict(calls?)?,
    };
    Ok(format!("{empty}\n{import}\n{files}"))
}

/// spec 004 FR2: a count over its allowance is measured once more, and only a second count over
/// it fails: one build's counts hold to about 1%, so a lone outlier is the box's, not
/// the build's (Dec 14: an `import Lean` counted 2.150 G, and the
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

/// The `import Lean` baseline (spec 004 FR2), a release build's like the empty file's.
pub const IMPORT_GATE_BASELINE: &str = "perf/import-gate.txt";

/// spec 004 FR2: the fewest retired user-space instructions of `lean` on a file holding `import
/// Lean` over 2 runs after a warm-up: the import path an empty file barely runs (the coordinator, Dec 12: a dladdr in perf-jit's 6113588a took it from 2.5 G to
/// 25 G while the empty file's count stayed).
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
            "{line}: over the allowed +{ALLOWED_IMPORT_PERCENT}%. The import path got slower: profile `lean import.lean` against main's"
        ))
    } else {
        Ok(line)
    }
}

/// spec 004 FR2: the most calls that may name a file while `lean` imports `Lean`. The 2,420 modules are in one pack, and
/// one listing of its directory says that none has a file of its own (spec 044 FR22). (Dec 23: each was opened
/// six times, 15,168 calls in place of 673, a tenth of the import's time, which no count of user-space
/// instructions shows.)
pub const MAX_FILE_CALLS: usize = 1_500;

/// How many system calls that name a file `lean` makes on a file holding `import Lean`.
fn count_file_calls(slean: &Path) -> Result<usize, String> {
    let slean = &runnable(slean)?;
    let dir = std::env::temp_dir().join(format!("slean-file-calls-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    std::fs::write(dir.join("import.lean"), "import Lean\n").map_err(|e| e.to_string())?;
    let (calls, args) = (
        dir.join("calls.txt"),
        ["-f", "-qq", "-e", "trace=%file", "-o"],
    );
    let o = std::process::Command::new("strace")
        .args(args)
        .args([&calls, slean, Path::new("import.lean")])
        .current_dir(&dir)
        .output()
        .map_err(|e| format!("strace (the startup check needs it): {e}"))?;
    if !o.status.success() {
        let said = String::from_utf8_lossy(&o.stderr);
        return Err(format!(
            "startup: `strace {} import.lean` failed: {said}",
            slean.display()
        ));
    }
    let calls = std::fs::read_to_string(&calls).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_dir_all(&dir);
    // (one that another thread's interrupts is on two lines, of which the second has the result)
    Ok(calls.lines().filter(|l| l.contains(" = ")).count())
}

/// The verdict on [`count_file_calls`].
pub fn file_calls_verdict(calls: usize) -> Result<String, String> {
    let line = format!("startup: `import Lean` names a file to the system {calls} times");
    match calls <= MAX_FILE_CALLS {
        true => Ok(line),
        false => Err(format!(
            "{line}, more than {MAX_FILE_CALLS}: something looks for each module's own files. `strace -f -k -e trace=%file` shows who"
        )),
    }
}

/// An empty file's baseline, of a release build (spec 004 FR18): what users run.
pub const GATE_BASELINE: &str = "perf/startup-gate.txt";

/// The profile that a toolchain's `lean` was built with (`slean-profile.txt` in the toolchain, written by `cargo xtask
/// slean`): `release`, which is what users run and what the baselines are of, or `gate`, whose code differs.
pub fn profile(slean: &Path) -> Option<String> {
    let toolchain = slean.parent()?.parent()?;
    let named = std::fs::read_to_string(toolchain.join("slean-profile.txt")).ok()?;
    Some(named.trim().to_string())
}

/// Whether a toolchain's `lean` is built as a release is.
pub fn release_build(slean: &Path) -> bool {
    profile(slean).as_deref() == Some("release")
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
    let writing = args.iter().any(|a| a == "--write" || a == "--write-import");
    if writing && !release_build(&slean) {
        return Err(format!(
            "startup: {} is not a release build: the baselines are the ones of `cargo xtask slean --lto`",
            slean.display()
        ));
    }
    if args.iter().any(|a| a == "--write-import") {
        // spec 004 FR2: records the `import Lean` count alone (the empty file's
        // is recorded by itself).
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
                "{n} retired user-space instructions of `lean` on `import Lean` by itself at {head} (cargo xtask startup --write-import; the full check allows +{ALLOWED_IMPORT_PERCENT}%)\n"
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
                "{n} retired user-space instructions of `lean` on an empty file at {head} (cargo xtask startup --write; the full check allows +{ALLOWED_PERCENT}%)\n"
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

    /// spec 004 FR2: the check fails when `lean` on an empty file retires more than 5%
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

    /// spec 004 FR2: an import that asks for each module's own files fails the check.
    #[test]
    fn an_import_that_looks_for_each_module_fails_the_check() {
        assert!(file_calls_verdict(673).is_ok());
        assert!(file_calls_verdict(15_168).is_err());
    }

    /// spec 004 FR2: an `import Lean` more than 10% over main's count fails (the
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

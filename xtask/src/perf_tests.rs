//! `cargo xtask perf-tests [--slean BIN] [--reference BIN] [--dir DIR] [--sample N] [--jobs N]
//! [--min-ratio R] [--timeout S] [--out FILE]`: retired user-space instructions (`perf stat -e
//! instructions:u`) of slean and of the reference `lean` on each `.lean` file of one of Lean's
//! test directories (default `target/lean4/tests/elab`), each run as `lean FILE` in the file's
//! directory, ranked by their slean/reference ratio (the coordinator's Dec 11 survey of the
//! tests where slean is slower). Prints the files above `--min-ratio` (default 1.3) and the
//! geometric mean over every file both sides ran; `--out` writes all rows as TSV.
//!
//! `--sample N` measures N files spread evenly over the sorted list. A run that exceeds
//! `--timeout` seconds (default 300) or gives no count is left out of the ranking and listed.
//! slean runs `--runs` times per file (default 3) and the fewest instructions count: slean-image
//! writes an import set's image on its second miss, so a first run after a new build or a cold
//! cache costs up to 3x (conv1.lean: 2.5G instructions cold, 0.78G warm, the reference 0.77G).
//! `--no-images` runs slean with `SLEAN_IMAGES=0` (every import read from the `.olean` files).
//! Both sides run in a minimal environment (`PATH`, `HOME`, `TMPDIR`, `USER`; `--inherit-env`
//! keeps this process's).

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};

pub const USAGE: &str = "  perf-tests [--slean BIN] [--reference BIN] [--dir DIR] [--sample N] [--jobs N] [--runs N] [--reference-runs N] [--event E] [--no-images] [--inherit-env] [--min-ratio R] [--timeout S] [--out FILE]
      slean's and the reference's retired user-space instructions (--event: another perf event,
      e.g. cycles:u) on each .lean file of a Lean test directory (default
      target/lean4/tests/elab), ranked by their ratio; rounds interleave the sides, each keeping
      its fewest (--reference-runs: the reference's rounds, e.g. for another slean build).
";

struct Row {
    file: String,
    reference: Option<u64>,
    slean: Option<u64>,
}

/// The smaller of two counts, either of which may be missing.
fn min_of(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (x, None) => x,
        (None, y) => y,
    }
}

/// Elan's `lean` of the branch's Lean release.
fn reference_lean() -> PathBuf {
    crate::stdlib::official_toolchain_path()
        .unwrap_or_default()
        .join("bin/lean")
}

/// `bin file` in `dir` under `perf stat`, its count written to `out`: the instructions, or
/// `None` on a timeout or a missing count (a nonzero exit is fine: tests expect errors).
fn measure(
    bin: &Path,
    file: &str,
    dir: &Path,
    timeout: u64,
    out: &Path,
    inherit_env: bool,
    env: &[(&str, &str)],
    event: &str,
) -> Option<u64> {
    let _ = std::fs::remove_file(out);
    let mut cmd = Command::new("timeout");
    if !inherit_env {
        // A minimal environment, the same for both sides: a caller's `LEAN_SYSROOT`/`LEAN_PATH`
        // would point slean at the reference's `.olean` files (3x its instructions on
        // `stxMacro.lean`), and `cargo run`'s environment changes what a side does.
        cmd.env_clear().envs(
            ["HOME", "TMPDIR", "USER"]
                .iter()
                .filter_map(|k| std::env::var(k).ok().map(|v| (*k, v))),
        );
    }
    // `PATH` starts with the measured binary's directory: a test running `lean` (`findSysroot`'s
    // `lean --print-prefix`) runs that binary, not elan's shim, which picks the lean4 checkout's
    // stage1 toolchain inside it (the reference then fails early: importStructure.lean measured
    // 2.95x where it is 0.87x, olean/db).
    let path = std::env::var("PATH").unwrap_or_default();
    let dir_of_bin = bin
        .parent()
        .map(|d| d.display().to_string())
        .unwrap_or_default();
    cmd.env("PATH", format!("{dir_of_bin}:{path}"));
    cmd.envs(env.iter().copied());
    let status = cmd
        .arg(timeout.to_string())
        .args(["perf", "stat", "-x,", "-e", event, "-o"])
        .arg(out)
        .arg(bin)
        .arg(file)
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .ok()?;
    // `timeout` exits 124 when it killed the command.
    if status.code() == Some(124) {
        return None;
    }
    let text = std::fs::read_to_string(out).ok()?;
    slean_oracle::process::parse_perf_count(&text, event.split(':').next().unwrap_or(event))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{USAGE}");
        return Ok(());
    }
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    let root = crate::util::repo_root();
    let slean = value("--slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    let reference = value("--reference")
        .map(PathBuf::from)
        .unwrap_or_else(reference_lean);
    let dir = value("--dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/lean4/tests/elab"));
    let jobs: usize = value("--jobs")
        .or_else(|| value("-j"))
        .and_then(|s| s.parse().ok())
        .unwrap_or(16)
        .max(1);
    let sample: Option<usize> = value("--sample").and_then(|s| s.parse().ok());
    let min_ratio: f64 = value("--min-ratio")
        .and_then(|s| s.parse().ok())
        .unwrap_or(1.3);
    let timeout: u64 = value("--timeout")
        .and_then(|s| s.parse().ok())
        .unwrap_or(300);
    // `--inherit-env`: run both sides in this process's environment (to compare with the minimal one).
    let inherit_env = args.iter().any(|a| a == "--inherit-env");
    // `--runs N` (default 3): slean runs per file, the fewest instructions kept (warm images).
    let runs: usize = value("--runs")
        .and_then(|s| s.parse().ok())
        .unwrap_or(3)
        .max(1);
    // `--reference-runs N` (default 1): the reference's runs per file, the fewest kept (for a
    // reference that is another slean build, or a noisy `--event`).
    let reference_runs: usize = value("--reference-runs")
        .and_then(|s| s.parse().ok())
        .unwrap_or(1)
        .max(1);
    // `--event E` (default `instructions:u`): the `perf stat` event counted, e.g. `cycles:u`.
    let event: String = value("--event").unwrap_or_else(|| "instructions:u".to_string());
    // `--no-images`: slean with `SLEAN_IMAGES=0` (every import from the `.olean` files).
    let slean_env: Vec<(&'static str, &'static str)> = if args.iter().any(|a| a == "--no-images") {
        vec![("SLEAN_IMAGES", "0")]
    } else {
        vec![]
    };
    for (what, p) in [("slean", &slean), ("the reference", &reference)] {
        if !p.is_file() {
            return Err(format!(
                "perf-tests: {what} `{}` does not exist",
                p.display()
            ));
        }
    }
    let mut files: Vec<String> = std::fs::read_dir(&dir)
        .map_err(|e| format!("perf-tests: {}: {e}", dir.display()))?
        .flatten()
        .filter_map(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            (name.ends_with(".lean") && e.path().is_file()).then_some(name)
        })
        .collect();
    files.sort();
    if let Some(n) = sample.filter(|&n| n > 0 && n < files.len()) {
        let step = files.len() as f64 / n as f64;
        files = (0..n)
            .map(|i| files[(i as f64 * step) as usize].clone())
            .collect();
    }
    let total = files.len();
    eprintln!(
        "perf-tests: {total} file(s) of {}, {jobs} job(s), slean {} vs {}",
        dir.display(),
        slean.display(),
        reference.display()
    );
    let tmp = std::env::temp_dir().join(format!("slean-perf-tests-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let queue = Arc::new(Mutex::new(files));
    let rows: Arc<Mutex<Vec<Row>>> = Arc::new(Mutex::new(Vec::new()));
    let mut handles = Vec::new();
    for w in 0..jobs {
        let (queue, rows) = (queue.clone(), rows.clone());
        let (slean, reference, dir, tmp) =
            (slean.clone(), reference.clone(), dir.clone(), tmp.clone());
        let slean_env = slean_env.clone();
        let event = event.clone();
        handles.push(std::thread::spawn(move || {
            let out = tmp.join(format!("perf-{w}.txt"));
            loop {
                let Some(file) = queue.lock().unwrap().pop() else {
                    break;
                };
                // Rounds interleave the sides, each keeping its fewest: slean's import images
                // (slean-image) are written on an import set's second miss, so the fewest of
                // `runs` runs is the warm count (with `--no-images`, every run imports anew);
                // `--reference-runs` does the same for a reference that is another slean build.
                let (mut r, mut s): (Option<u64>, Option<u64>) = (None, None);
                for round in 0..runs.max(reference_runs) {
                    if round < reference_runs {
                        let n = measure(
                            &reference,
                            &file,
                            &dir,
                            timeout,
                            &out,
                            inherit_env,
                            &[],
                            &event,
                        );
                        r = min_of(r, n);
                    }
                    if round < runs {
                        let n = measure(
                            &slean,
                            &file,
                            &dir,
                            timeout,
                            &out,
                            inherit_env,
                            &slean_env,
                            &event,
                        );
                        s = min_of(s, n);
                    }
                }
                let mut rows = rows.lock().unwrap();
                rows.push(Row {
                    file,
                    reference: r,
                    slean: s,
                });
                if rows.len() % 100 == 0 {
                    eprintln!("perf-tests: {}/{total}", rows.len());
                }
            }
        }));
    }
    for h in handles {
        h.join()
            .map_err(|_| "perf-tests: a worker panicked".to_string())?;
    }
    let _ = std::fs::remove_dir_all(&tmp);
    let mut rows = Arc::try_unwrap(rows)
        .map_err(|_| "perf-tests: rows still shared".to_string())?
        .into_inner()
        .unwrap();
    let ratio = |r: &Row| match (r.reference, r.slean) {
        (Some(a), Some(b)) if a > 0 => Some(b as f64 / a as f64),
        _ => None,
    };
    // Highest ratio first, the unmeasured last (a total order: `total_cmp`, no NaN).
    rows.sort_by(|a, b| {
        let key = |r: &Row| ratio(r).unwrap_or(f64::NEG_INFINITY);
        key(b).total_cmp(&key(a)).then_with(|| a.file.cmp(&b.file))
    });
    if let Some(path) = value("--out") {
        let what = event.split(':').next().unwrap_or(&event);
        let mut tsv = format!("file\treference_{what}\tslean_{what}\tratio\n");
        for r in &rows {
            tsv.push_str(&format!(
                "{}\t{}\t{}\t{}\n",
                r.file,
                r.reference.map_or("-".into(), |n| n.to_string()),
                r.slean.map_or("-".into(), |n| n.to_string()),
                ratio(r).map_or("-".into(), |x| format!("{x:.3}"))
            ));
        }
        std::fs::write(&path, tsv).map_err(|e| format!("perf-tests: {path}: {e}"))?;
    }
    let measured: Vec<f64> = rows.iter().filter_map(ratio).collect();
    let geomean = if measured.is_empty() {
        f64::NAN
    } else {
        (measured.iter().map(|x| x.ln()).sum::<f64>() / measured.len() as f64).exp()
    };
    let above: Vec<&Row> = rows
        .iter()
        .filter(|r| ratio(r).is_some_and(|x| x > min_ratio))
        .collect();
    println!(
        "perf-tests: {} of {total} file(s) measured on both sides; geometric mean slean/reference {geomean:.3}; {} above {min_ratio}",
        measured.len(),
        above.len()
    );
    let what = event.split(':').next().unwrap_or(&event).to_string();
    println!("| file | reference {what} | slean {what} | ratio |\n|---|--:|--:|--:|");
    for r in &above {
        println!(
            "| {} | {} | {} | {:.2} |",
            r.file,
            r.reference.unwrap_or(0),
            r.slean.unwrap_or(0),
            ratio(r).unwrap_or(f64::NAN)
        );
    }
    let missing: Vec<&str> = rows
        .iter()
        .filter(|r| ratio(r).is_none())
        .map(|r| r.file.as_str())
        .collect();
    if !missing.is_empty() {
        println!(
            "not measured (timeout or no count) on a side: {}",
            missing.join(" ")
        );
    }
    Ok(())
}

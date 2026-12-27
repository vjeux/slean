//! spec 014 FR81: `SLEAN_DEBUG=recheck` checks every declaration again by a worker of its own,
//! nothing learnt from another declaration, and panics when the two verdicts differ.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// The exports of this package's tests: the closed-values chain, the audit's exploits and the
/// gruszka vectors (accepted and rejected alike).
fn exports() -> Vec<PathBuf> {
    let data = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("data");
    let mut out = Vec::new();
    for dir in [data.clone(), data.join("audit"), data.join("gruszka")] {
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.extension().is_some_and(|x| x == "ndjson") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// How long one check of an export may take before it counts as no verdict: an export whose
/// check does not end (tests/data/eta-struct-major-and-no-whnf.ndjson, an arena corner case on
/// which stock Lean's kernel times out too) decides nothing, so there is nothing to compare.
const BOUND: Duration = Duration::from_secs(30);

/// `slean-kcheck FILE -j 4`, with `SLEAN_DEBUG=recheck` when `recheck`: its exit status, the
/// verdict line it prints and its standard error; `None` when it ran past [`BOUND`] (killed).
fn kcheck(file: &Path, recheck: bool) -> Option<(Option<i32>, String, String)> {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_slean-kcheck"));
    cmd.arg(file)
        .args(["-j", "4"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if recheck {
        cmd.env("SLEAN_DEBUG", "recheck");
    } else {
        cmd.env_remove("SLEAN_DEBUG");
    }
    let mut child = cmd.spawn().expect("run slean-kcheck");
    let start = Instant::now();
    loop {
        if child.try_wait().expect("wait for slean-kcheck").is_some() {
            break;
        }
        if start.elapsed() > BOUND {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let out = child.wait_with_output().expect("slean-kcheck's output");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let verdict = stdout.lines().next().unwrap_or("").to_string();
    Some((
        out.status.code(),
        verdict,
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

/// spec 014 FR81: on every export of this package's tests, the check under `SLEAN_DEBUG=recheck`
/// ends as the check does (exit status and verdict), each verdict confirmed by a fresh worker:
/// no recheck panics, on the exports it accepts as on the ones it rejects.
#[test]
fn a_rechecked_export_ends_as_the_check_does() {
    let files = exports();
    assert!(files.len() >= 20, "{} exports", files.len());
    let mut compared = 0;
    for f in &files {
        // An export whose check does not end within the bound decides nothing: skipped.
        let Some(plain) = kcheck(f, false) else {
            continue;
        };
        let Some(rechecked) = kcheck(f, true) else {
            panic!("{}: the check ends, but not under recheck", f.display());
        };
        compared += 1;
        assert!(
            !rechecked.2.contains("slean recheck (spec 014 FR81)"),
            "{}: {}",
            f.display(),
            rechecked.2
        );
        assert_eq!(
            (plain.0, &plain.1),
            (rechecked.0, &rechecked.1),
            "{}: {}",
            f.display(),
            rechecked.2
        );
    }
    assert!(compared >= 20, "{compared} exports compared");
}

/// spec 014 FR1: the Lean Kernel Arena's entry calls `slean-kcheck check FILE -j 8`, which is the check of the file.
#[test]
fn the_arenas_command_line_checks_the_file() {
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data");
    let run = |args: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_slean-kcheck"));
        let out = cmd.args(args).current_dir(&data).output();
        let out = out.expect("run slean-kcheck");
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        (out.status.code(), said)
    };
    for (file, code) in [
        ("closed-values.ndjson", 0),
        ("gruszka/bad_issue5_unsafe_nat.ndjson", 1),
    ] {
        let is = run(&["check", file, "-j", "8"]);
        assert_eq!(is, run(&[file, "-j", "8"]), "{file}");
        assert_eq!(is.0, Some(code), "{file}: {}", is.1);
    }
    assert_eq!(run(&["check"]).0, Some(2));
}

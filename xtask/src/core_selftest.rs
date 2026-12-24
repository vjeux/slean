//! The selftests of what only slean has, or only slean can check of itself: each `.lean` file of
//! [`DIRS`] is run with the slean toolchain's `lean --run` and must exit 0.

use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  selftests
      What only slean has, or only slean can check of itself (spec 004 FR2): each file of ports/slean-lean/tests/elab/lean
      run by the toolchain in target/ with `lean --run` ends well.
";

/// `cargo xtask selftests`.
pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("unknown argument {a}\n{USAGE}"));
    }
    selftests(Path::new("target/slean-toolchain/bin/lean"))?;
    println!("selftests: ok");
    Ok(())
}

/// The directories of the tests that read one of slean's own files (spec 004 FR2), relative to the repository root.
pub const DIRS: &[&str] = &["ports/slean-lean/tests/elab/lean"];

/// spec 004 FR2: every selftest with the toolchain's `lean`; the failures of
/// all directories together.
fn selftests(lean: &Path) -> Result<(), String> {
    let root = crate::util::repo_root();
    let lean = if lean.is_absolute() {
        lean.to_path_buf()
    } else {
        root.join(lean)
    };
    if !lean.exists() {
        return Err(
            "target/slean-toolchain/bin/lean is missing: run `cargo xtask slean` first".into(),
        );
    }
    let sysroot = crate::util::lean_sysroot()?;
    let lean = lean.canonicalize().map_err(|e| e.to_string())?;
    // Every directory's runs (file and environment), at once: each is its own process (one after another they took 114 s).
    let mut jobs: Vec<(std::path::PathBuf, std::path::PathBuf)> = vec![];
    for d in DIRS {
        let dir = root.join(d);
        if !dir.is_dir() {
            continue;
        }
        let mut files: Vec<_> = std::fs::read_dir(&dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "lean"))
            .collect();
        files.sort();
        for f in files {
            jobs.push((dir.clone(), f));
        }
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8)
        .clamp(1, 32);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results: std::sync::Mutex<Vec<Option<(String, bool, String)>>> =
        std::sync::Mutex::new(vec![None; jobs.len()]);
    slean_base::sync::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some((dir, f)) = jobs.get(i) else {
                        break;
                    };
                    let name = f.display().to_string();
                    let r = match Command::new(&lean)
                        .arg("--run")
                        .arg(f.file_name().unwrap_or_default())
                        .current_dir(dir)
                        .env("LEAN_PATH", Path::new(&sysroot).join("lib").join("lean"))
                        // spec 040 FR54: the oracle's parity defaults (proof cache and CDN off).
                        .envs(slean_oracle::slean::PARITY_DEFAULTS.iter().copied())
                        .output()
                    {
                        Ok(out) => (
                            name,
                            out.status.success(),
                            format!(
                                "{}{}",
                                String::from_utf8_lossy(&out.stdout),
                                String::from_utf8_lossy(&out.stderr)
                            ),
                        ),
                        Err(e) => (name, false, e.to_string()),
                    };
                    if let Ok(mut v) = results.lock() {
                        v[i] = Some(r);
                    }
                }
            });
        }
    });
    let mut failed: Vec<String> = vec![];
    for (name, ok, text) in results
        .into_inner()
        .unwrap_or_default()
        .into_iter()
        .flatten()
    {
        println!("{name}: {}", text.trim_end().lines().last().unwrap_or(""));
        if !ok {
            print!("{text}");
            failed.push(name);
        }
    }
    if failed.is_empty() {
        println!(
            "selftests passed ({} runs; {})",
            jobs.len(),
            DIRS.join(", ")
        );
        Ok(())
    } else {
        Err(format!("failed: {}", failed.join(", ")))
    }
}

#[cfg(test)]
mod tests {
    /// spec 004 FR2: the selftests' directories exist in the checkout (positive
    /// control: a missing toolchain fails instead of passing).
    #[test]
    fn every_selftest_directory_is_there() {
        let root = crate::util::repo_root();
        for d in super::DIRS {
            assert!(root.join(d).is_dir(), "{d}");
        }
        assert!(super::selftests(std::path::Path::new("/nonexistent/lean")).is_err());
    }
}

//! What the Lean differential tests (`bitblast_diff.rs`, `lean_diff.rs`) share: the `lean` that
//! runs their Lean side, and their case counts.

use std::ffi::OsString;

<<<<<<< branch
/// The `lean` to run the Lean side with: `SLEAN_SAT_LEAN`, else `$LEAN_SYSROOT/bin/lean` (CI sets
/// `LEAN_SYSROOT` to the stock toolchain of the branch's release, `slean_base::lean_release`).
/// `None`, with the reason on stderr, and the test is skipped, when there is no such binary or it
/// is not that release: the tests compare with its compiled code (spec 028), and other versions'
/// `Std` and `Lean` modules differ.
||||||| base
/// The `lean` to run the Lean side with: `SLEAN_SAT_LEAN`, else `$LEAN_SYSROOT/bin/lean` (CI sets
/// `LEAN_SYSROOT` to Lean v4.36.0's toolchain). `None`, with the reason on stderr, and the test is
/// skipped, when there is no such binary or it is not Lean v4.36.0: the tests compare with
/// v4.36.0's compiled code (spec 028), and other versions' `Std` and `Lean` modules differ.
=======
/// The `lean` to run the Lean side with, stock Lean v4.36.0's: the tests compare with its compiled
/// code (spec 028), and other versions' `Std` and `Lean` modules differ. `None` when the run may
/// skip them without it (spec 004 FR71).
>>>>>>> main
pub fn lean() -> Option<OsString> {
<<<<<<< branch
    let lean = match (
        std::env::var_os("SLEAN_SAT_LEAN"),
        std::env::var_os("LEAN_SYSROOT"),
    ) {
        (Some(l), _) => PathBuf::from(l),
        (None, Some(root)) => PathBuf::from(root).join("bin").join("lean"),
        (None, None) => {
            eprintln!(
                "skipped: no Lean (set LEAN_SYSROOT to {}'s toolchain)",
                slean_base::lean_release::TOOLCHAIN
            );
            return None;
        }
    };
    if !lean.is_file() {
        eprintln!("skipped: no Lean at {}", lean.display());
        return None;
    }
    let out = std::process::Command::new(&lean)
        .arg("--version")
        .output()
        .expect("run lean --version");
    let version = String::from_utf8_lossy(&out.stdout);
    if !version.contains(&format!("version {},", slean_base::lean_release::VERSION)) {
        eprintln!(
            "skipped: {} is not Lean {}: {}",
            lean.display(),
            slean_base::lean_release::TAG,
            version.trim()
        );
        return None;
    }
    Some(lean.into_os_string())
||||||| base
    let lean = match (
        std::env::var_os("SLEAN_SAT_LEAN"),
        std::env::var_os("LEAN_SYSROOT"),
    ) {
        (Some(l), _) => PathBuf::from(l),
        (None, Some(root)) => PathBuf::from(root).join("bin").join("lean"),
        (None, None) => {
            eprintln!("skipped: no Lean (set LEAN_SYSROOT to Lean v4.36.0's toolchain)");
            return None;
        }
    };
    if !lean.is_file() {
        eprintln!("skipped: no Lean at {}", lean.display());
        return None;
    }
    let out = std::process::Command::new(&lean)
        .arg("--version")
        .output()
        .expect("run lean --version");
    let version = String::from_utf8_lossy(&out.stdout);
    if !version.contains("version 4.36.0,") {
        eprintln!(
            "skipped: {} is not Lean v4.36.0: {}",
            lean.display(),
            version.trim()
        );
        return None;
    }
    Some(lean.into_os_string())
=======
    slean_test_env::stock_lean().map(|p| p.join("bin").join("lean").into_os_string())
>>>>>>> main
}

/// The number of cases: `SLEAN_SAT_CASES` when set (a thorough local run, e.g. 100000), else
/// `default`, sized so that the Lean differential tests together take a few seconds in CI.
pub fn cases(default: usize) -> usize {
    std::env::var("SLEAN_SAT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

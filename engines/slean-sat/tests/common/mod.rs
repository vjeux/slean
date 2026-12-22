//! What the Lean differential tests (`bitblast_diff.rs`, `lean_diff.rs`) share: the `lean` that
//! runs their Lean side, and their case counts.

use std::ffi::OsString;

/// The `lean` to run the Lean side with, stock Lean v4.34.1's: the tests compare with its compiled
/// code (spec 028), and other versions' `Std` and `Lean` modules differ. `None` when the run may
/// skip them without it (spec 004 FR71).
pub fn lean() -> Option<OsString> {
    slean_test_env::stock_lean().map(|p| p.join("bin").join("lean").into_os_string())
}

/// The number of cases: `SLEAN_SAT_CASES` when set (a thorough local run, e.g. 100000), else
/// `default`, sized so that the Lean differential tests together take a few seconds in CI.
pub fn cases(default: usize) -> usize {
    std::env::var("SLEAN_SAT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

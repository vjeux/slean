//! Where a question to the engine runs out of heartbeats (spec 001 FR5), through the toolchain's `lean` (spec 004 FR71).

use std::path::Path;
use std::process::Command;

/// spec 001 FR5: a sum whose 2^n parts are one term, shared, takes more than the 20,000,000 heartbeats of the limit for every
/// `n` of the file. Stock Lean looks at each part, and at `n = 80` never ends; the engine works each out once and charges
/// for all. Such a charge is more than the counter holds from `n = 64` on, and the counter wraps: the comparison went on
/// without a limit.
#[test]
fn a_count_past_the_counters_end_is_past_the_limit() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/heartbeats/shared_sums.lean");
    let out = (Command::new(toolchain.join("bin/lean")).arg(&file))
        .output()
        .expect("run lean");
    let said = String::from_utf8_lossy(&out.stdout);
    let limits = said.lines().filter(|l| l.ends_with(": past the limit"));
    assert!(out.status.success() && limits.count() == 6, "{said}");
}

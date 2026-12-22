//! spec 014 FR30: a check whose weak head normal forms are all regions, rolled back whenever
//! they can be, accepts what a check without them accepts.

use std::path::PathBuf;
use std::process::Command;

/// spec 014 FR30: `slean-kcheck --olean` of the toolchain's `Init.Core` closure accepts every
/// declaration with every closed value's weak head normal form a region and every region that
/// can be rolled back rolled back (`SLEAN_TUNE=nbe-region-from=0,nbe-region-min=1`). Its four
/// workers check after each rollback, in a build with debug assertions, that nothing names a
/// value, environment or local declaration past the arenas (`Vk::verify_after_rollback`).
#[test]
fn every_region_rolled_back_accepts_what_the_check_does() {
    let Some(lib) =
        std::env::var_os("LEAN_SYSROOT").map(|p| PathBuf::from(p).join("lib").join("lean"))
    else {
        eprintln!("LEAN_SYSROOT unset: skipped");
        return;
    };
    for tune in [
        "nbe-region-from=0,nbe-region-min=1",
        "nbe-region-from=1000000000",
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_slean-kcheck"))
            .args(["--olean", "--roots=Init.Core", "-j", "4"])
            .arg(&lib)
            .env("SLEAN_TUNE", tune)
            .output()
            .expect("run slean-kcheck");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.starts_with("accepted"),
            "{tune}: {stdout}{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

//! `cargo xtask core-selftest`: the differential tests of slean-core's Rust twins against Lean's
//! compiled code. Each crates/slean-core/tests/lean/*.lean is run with the slean toolchain's
//! `lean --run` (the twins are reached through `@[extern]` declarations of `namespace
//! SleanCore`) and must exit 0.

use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  core-selftest
      Run slean-core's differential tests (crates/slean-core/tests/lean/*.lean) with
      target/slean-toolchain/bin/lean --run; each compares a Rust twin with Lean's compiled code.
";

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run_dir(Path::new("crates/slean-core/tests/lean"))
}

pub const ABI_USAGE: &str = "  abi-selftest
      Run lean-abi's runtime tests of the generated forwarders (crates/lean-abi/tests/lean/*.lean)
      with target/slean-toolchain/bin/lean --run.
";

/// `cargo xtask abi-selftest`: lean-abi's forwarders against Lean's compiled code.
pub fn run_abi(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run_dir(Path::new("crates/lean-abi/tests/lean"))
}

pub const TACTIC_USAGE: &str = "  tactic-selftest
      Run slean-tactic's differential tests (crates/slean-tactic/tests/lean/*.lean) with
      target/slean-toolchain/bin/lean --run: the generic symbols of ported modules, which Lean
      code reaches only through `@[extern]` entry points, against the compiled originals.
";

/// `cargo xtask tactic-selftest`: slean-tactic's ports of generic code against Lean's compiled
/// code.
pub fn run_tactic(_args: impl Iterator<Item = String>) -> Result<(), String> {
    // The differential tests compare each port, called through its probe, with Lean's compiled
    // original: `SLEAN_RUST=none` keeps the swapped-in ports out of Lean's side.
    run_dir_with(
        Path::new("crates/slean-tactic/tests/lean"),
        &[("SLEAN_RUST", "none")],
    )
}

/// Runs each `.lean` file of `dir` with the slean toolchain's `lean --run`; each must exit 0.
pub fn run_dir(dir: &Path) -> Result<(), String> {
    run_dir_with(dir, &[])
}

/// [`run_dir`] with extra environment variables.
pub fn run_dir_with(dir: &Path, envs: &[(&str, &str)]) -> Result<(), String> {
    let lean = Path::new("target/slean-toolchain/bin/lean");
    if !lean.exists() {
        return Err(
            "target/slean-toolchain/bin/lean is missing: run `cargo xtask slean` first".into(),
        );
    }
    let root = std::env::var("LEAN_SYSROOT").map_err(|_| "set LEAN_SYSROOT")?;
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    files.sort();
    let mut failed = Vec::new();
    for f in &files {
        let out = Command::new(lean.canonicalize().map_err(|e| e.to_string())?)
            .arg("--run")
            .arg(f.file_name().unwrap())
            .current_dir(dir)
            .env("LEAN_PATH", Path::new(&root).join("lib").join("lean"))
            .envs(envs.iter().copied())
            .output()
            .map_err(|e| format!("{}: {e}", f.display()))?;
        let text = String::from_utf8_lossy(&out.stdout);
        println!(
            "{}: {}",
            f.display(),
            text.trim_end().lines().last().unwrap_or("")
        );
        if !out.status.success() {
            print!("{text}{}", String::from_utf8_lossy(&out.stderr));
            failed.push(f.display().to_string());
        }
    }
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("failed: {}", failed.join(", ")))
    }
}

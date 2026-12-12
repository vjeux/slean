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
      Run the runtime tests of the generated glue (crates/slean-core/tests/abi/*.lean: lean-calls'
      import!/global! items, export!'s native entries and hooks, an import! pap, the startup
      registrations check) with target/slean-toolchain/bin/lean --run.
";

/// `cargo xtask abi-selftest`: the generated glue against Lean's compiled code.
pub fn run_abi(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run_dir(Path::new("crates/slean-core/tests/abi"))
}

pub const TACTIC_USAGE: &str = "  tactic-selftest
      Run slean-tactic's differential tests (crates/slean-tactic/tests/lean/*.lean) with
      target/slean-toolchain/bin/lean --run: the generic symbols of ported modules, which Lean
      code reaches only through `@[extern]` entry points, against the compiled originals.
";

/// `cargo xtask tactic-selftest`: slean-tactic's ports of generic code against Lean's compiled
/// code.
pub fn run_tactic(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run_dir(Path::new("crates/slean-tactic/tests/lean"))
}

/// The runs a test file asks for: one per `-- env: KEY=VALUE ...` line, in that environment; a
/// file without one runs once. A differential test whose Lean side calls a swapped-in port's
/// Lean name runs with `SLEAN_RUST=none` (that side is then the compiled original, while its
/// probes call the port directly) and with the ports on (that side is the generated entry).
fn file_runs(text: &str) -> Vec<Vec<(String, String)>> {
    let runs: Vec<Vec<(String, String)>> = text
        .lines()
        .filter_map(|l| l.strip_prefix("-- env:"))
        .map(|l| {
            l.split_whitespace()
                .filter_map(|kv| kv.split_once('='))
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect()
        })
        .collect();
    if runs.is_empty() {
        vec![Vec::new()]
    } else {
        runs
    }
}

/// Runs each `.lean` file of `dir` with the slean toolchain's `lean --run`, once per `-- env:`
/// line; each run must exit 0.
pub fn run_dir(dir: &Path) -> Result<(), String> {
    run_dir_with(Path::new("target/slean-toolchain/bin/lean"), dir)
}

/// [`run_dir`] with a given toolchain's `lean` (the landing gate's `--slean`).
pub fn run_dir_with(lean: &Path, dir: &Path) -> Result<(), String> {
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
        let source = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        for envs in file_runs(&source) {
            let out = Command::new(lean.canonicalize().map_err(|e| e.to_string())?)
                .arg("--run")
                .arg(f.file_name().unwrap())
                .current_dir(dir)
                .env("LEAN_PATH", Path::new(&root).join("lib").join("lean"))
                .envs(envs.iter().map(|(k, v)| (k, v)))
                .output()
                .map_err(|e| format!("{}: {e}", f.display()))?;
            let label: Vec<String> = envs.iter().map(|(k, v)| format!("{k}={v}")).collect();
            let name = if label.is_empty() {
                f.display().to_string()
            } else {
                format!("{} [{}]", f.display(), label.join(" "))
            };
            let text = String::from_utf8_lossy(&out.stdout);
            println!("{name}: {}", text.trim_end().lines().last().unwrap_or(""));
            if !out.status.success() {
                print!("{text}{}", String::from_utf8_lossy(&out.stderr));
                failed.push(name);
            }
        }
    }
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("failed: {}", failed.join(", ")))
    }
}

pub const ELAB_DECL_USAGE: &str = "  elab-decl-selftest
      Run slean-elab-decl's differential tests (crates/slean-elab-decl/tests/lean/*.lean) with
      target/slean-toolchain/bin/lean --run: the generic symbols of ported modules, reached only
      through `@[extern]` entry points, against the compiled originals.
";

/// `cargo xtask elab-decl-selftest`: slean-elab-decl's ports of generic code against Lean's
/// compiled code.
pub fn run_elab_decl(_args: impl Iterator<Item = String>) -> Result<(), String> {
    run_dir(Path::new("crates/slean-elab-decl/tests/lean"))
}

/// The test directories the landing gate runs (spec 004 FR2), relative to the repository root.
pub const GATE_SELFTEST_DIRS: &[&str] = &[
    "crates/slean-core/tests/lean",
    "crates/slean-core/tests/abi",
    "crates/slean-tactic/tests/lean",
    "crates/slean-elab-decl/tests/lean",
];

/// spec 004 FR2: every differential selftest with the gated toolchain's `lean`; the failures of
/// all directories together.
pub fn gate_selftests(lean: &Path) -> Result<(), String> {
    let root = crate::util::repo_root();
    let lean = if lean.is_absolute() {
        lean.to_path_buf()
    } else {
        root.join(lean)
    };
    let failed: Vec<String> = GATE_SELFTEST_DIRS
        .iter()
        .filter(|d| root.join(d).is_dir())
        .filter_map(|d| {
            run_dir_with(&lean, &root.join(d))
                .err()
                .map(|e| format!("{d}: {e}"))
        })
        .collect();
    if failed.is_empty() {
        println!(
            "landing gate: selftests passed ({})",
            GATE_SELFTEST_DIRS.join(", ")
        );
        Ok(())
    } else {
        Err(failed.join("; "))
    }
}

#[cfg(test)]
mod gate_tests {
    /// spec 004 FR2: the landing gate's selftest directories exist in the checkout (positive
    /// control: a missing toolchain fails instead of passing).
    #[test]
    fn the_gate_runs_every_selftest_directory() {
        let root = crate::util::repo_root();
        for d in super::GATE_SELFTEST_DIRS {
            assert!(root.join(d).is_dir(), "{d}");
        }
        assert!(super::gate_selftests(std::path::Path::new("/nonexistent/lean")).is_err());
    }
}

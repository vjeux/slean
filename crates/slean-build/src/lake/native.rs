//! The commands slean's `lake` runs natively (PORT-DESIGN.md: Lake's CLI in plain Rust on
//! slean-build's engine), each only when the Rust path gives Lake's output; any other invocation,
//! and any workspace the Rust path does not cover, goes to Lean's compiled Lake unchanged.

use super::build::{BuildOptions, Plan, Toolchain};
use super::cli_args::Invocation;
use super::workspace::Workspace;
use std::path::PathBuf;

/// Whether every package of the manifest in `dir` has a `lakefile.toml` and no `lakefile.lean`
/// (path packages at their `dir`, others under the manifest's `packagesDir`).
fn all_packages_toml(dir: &std::path::Path) -> bool {
    let Ok(text) = std::fs::read_to_string(dir.join("lake-manifest.json")) else {
        return false;
    };
    let Ok(m) = serde_json::from_str::<serde_json::Value>(&text) else {
        return false;
    };
    let packages_dir = m["packagesDir"].as_str().unwrap_or(".lake/packages");
    let Some(pkgs) = m["packages"].as_array() else {
        return true;
    };
    pkgs.iter().all(|p| {
        let pdir = match (p["type"].as_str(), p["dir"].as_str(), p["name"].as_str()) {
            (Some("path"), Some(d), _) => dir.join(d),
            (_, _, Some(n)) => dir.join(packages_dir).join(n),
            _ => return false,
        };
        pdir.join("lakefile.toml").is_file() && !pdir.join("lakefile.lean").exists()
    })
}

/// Runs `lake <args>` natively when covered: `Some(exit code)`, or `None` to hand the invocation
/// to Lean's Lake. Covered so far: `lake build [lib targets]` in a workspace whose packages are all
/// configured by `lakefile.toml` (decoded with Lake's exact messages), with a manifest, and whose
/// plan slean-build supports (no executables, custom targets or native code), reported with Lake's
/// monitor output (`--lake-output`).
pub fn try_lake(args: &[String]) -> Option<i32> {
    // On by default since Lake's tests pass with it (95 of 95, the same build outputs as Lean's
    // Lake gives); `SLEAN_LAKE_NATIVE=0` turns it off.
    if std::env::var_os("SLEAN_LAKE_NATIVE").is_some_and(|v| v == "0") {
        return None;
    }
    let inv = Invocation::parse(args).ok()?;
    if inv.command.as_deref() != Some("build")
        || !inv.opts.other.is_empty()
        || inv.opts.wants_help
        || inv.opts.json
        || inv.opts.quiet
        || inv.opts.config_file.is_some()
    {
        return None;
    }
    let dir = PathBuf::from(inv.opts.root_dir.as_deref().unwrap_or("."));
    if !dir.join("lakefile.toml").is_file()
        || dir.join("lakefile.lean").exists()
        || !dir.join("lake-manifest.json").is_file()
        // Every package must be configured by `lakefile.toml`: checked from the manifest before
        // loading, since loading a `lakefile.lean` would elaborate it (and write its `.olean`).
        || !all_packages_toml(&dir)
    {
        return None;
    }
    // Lake's Lean is the one installed next to it.
    if std::env::var_os("LEAN_SYSROOT").is_none()
        && let Ok(exe) = std::env::current_exe()
        && let Some(sysroot) = exe.parent().and_then(|b| b.parent())
    {
        // SAFETY: at startup, before any other thread exists.
        unsafe { std::env::set_var("LEAN_SYSROOT", sysroot) };
    }
    let toolchain = Toolchain::detect(&dir).ok()?;
    let ws = Workspace::load(&dir, &toolchain.lake).ok()?;
    if ws
        .packages
        .iter()
        .any(|p| p.config_file.extension().and_then(|e| e.to_str()) != Some("toml"))
    {
        return None;
    }
    let plan = Plan::new(ws, toolchain, &inv.args).ok()?;
    if let Some(log) = std::env::var_os("SLEAN_LAKE_NATIVE_LOG")
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(log)
    {
        use std::io::Write;
        let _ = writeln!(f, "native: lake {}", args.join(" "));
    }
    let opts = BuildOptions {
        jobs: std::thread::available_parallelism().map_or(4, |n| n.get()),
        rehash: inv.opts.rehash,
        no_build: inv.opts.no_build,
        verbose: inv.opts.verbose,
        dry_run: false,
        lake_output: true,
    };
    let report = plan.build(&opts);
    Some(crate::cli::lake_summary(&plan, &opts, &report))
}

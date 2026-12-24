//! spec 044 FR30: `cargo xtask lake-ram-check`: Lake building a package's modules in parallel, as
//! in-process sessions, holds no import of its own for each module that shares its header with
//! another. The package's modules all `import Lean`; built one at a time and then
//! [`JOBS`] at once, the second build's whole-tree peak `Pss_Anon` may exceed the first's by at
//! most [`JOBS`] times [`SESSION_ALLOWANCE_MIB`]: a session taking the shared import holds its own
//! elaboration only, where one importing `Lean` cold holds its constant maps and extension
//! states too (compfiles' 552 modules at 50 at once: 53 GB, against stock Lean's 9.4 GB).

use slean_oracle::process::{self, Exit, Spec};
use std::path::Path;
use std::time::Duration;

pub const USAGE: &str = "  lake-ram-check [--slean LAKE]
      spec 044 FR30: builds a package of 32 modules that all `import Lean` with slean's lake
      (LAKE, default target/slean-toolchain/bin/lake) one module at a time, then 8 at once, each
      from a clean build directory, watching the whole process tree; fails when the parallel
      build's peak Pss_Anon exceeds the sequential build's by more than 8 times a session's
      allowance (the modules' shared import kept once, spec 044 FR17), or when a build fails.
";

/// The modules of the package.
const MODULES: usize = 32;

/// The modules built at once in the parallel build.
const JOBS: usize = 8;

/// What one more session building at once may add to the tree's peak, in MiB: its own elaboration,
/// the shared import's constant maps and extension states held once (spec 044 FR17). A session
/// adds one or two MiB; one importing `Lean` cold 43 to 60 (Dec 24: with the import shared 8 at once
/// took 10 MiB more than one, without 340 to 500. It was 96 here, and the check saw nothing).
const SESSION_ALLOWANCE_MIB: u64 = 24;

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["slean"])?;
    let root = crate::util::repo_root();
    let lake = args
        .value("slean")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    run(&root, &lake)
}

/// [`USAGE`]'s check with `lake`, in `root`'s target directory.
pub fn run(root: &Path, lake: &Path) -> Result<(), String> {
    if !cfg!(target_os = "linux") {
        eprintln!("lake-ram-check: skipped (the tree's Pss_Anon is read on Linux)");
        return Ok(());
    }
    let scratch = root.join("target/lake-ram-check");
    let _ = std::fs::remove_dir_all(&scratch);
    let pkg = scratch.join("pkg");
    write_package(&pkg)?;
    let one = build(lake, &pkg, &scratch, 1)?;
    let many = build(lake, &pkg, &scratch, JOBS)?;
    let bound = one + JOBS as u64 * SESSION_ALLOWANCE_MIB * 1024;
    let gib = |kb: u64| kb as f64 / (1024.0 * 1024.0);
    eprintln!(
        "lake-ram-check: peak Pss_Anon {:.2} GiB one module at a time, {:.2} GiB {JOBS} at once (bound {:.2} GiB)",
        gib(one),
        gib(many),
        gib(bound)
    );
    verdict(one, many)?;
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// The check's verdict on the peaks (KiB) of the sequential and the parallel build.
fn verdict(one_kb: u64, many_kb: u64) -> Result<(), String> {
    let allowed = JOBS as u64 * SESSION_ALLOWANCE_MIB * 1024;
    if many_kb > one_kb + allowed {
        return Err(format!(
            "lake-ram-check: {JOBS} modules at once peaked at {} MiB Pss_Anon, {} MiB over one at a time ({} MiB), past {JOBS} x {SESSION_ALLOWANCE_MIB} MiB: the modules' shared import is no longer kept once (spec 044 FR17, FR30)",
            many_kb / 1024,
            many_kb.saturating_sub(one_kb) / 1024,
            one_kb / 1024
        ));
    }
    Ok(())
}

/// The package: a library whose root imports [`MODULES`] modules, each importing `Lean` and
/// elaborating a few declarations.
fn write_package(pkg: &Path) -> Result<(), String> {
    let write = |rel: &str, text: &str| -> Result<(), String> {
        let p = pkg.join(rel);
        if let Some(d) = p.parent() {
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
    };
    write(
        "lakefile.toml",
        "name = \"ramcheck\"\ndefaultTargets = [\"RamCheck\"]\n\n[[lean_lib]]\nname = \"RamCheck\"\n",
    )?;
    let mut root = String::new();
    for i in 0..MODULES {
        root.push_str(&format!("import RamCheck.M{i}\n"));
        write(
            &format!("RamCheck/M{i}.lean"),
            &format!(
                "import Lean\n\nopen Lean Meta\n\n\
                 def f{i} (n : Nat) : Nat := n * {i} + 1\n\n\
                 theorem t{i} (a b : Nat) : a + b + {i} = b + a + {i} := by omega\n\n\
                 example (xs : List Nat) : (xs ++ []).length = xs.length := by simp\n\n\
                 def names{i} : MetaM (List Name) := do\n  \
                 return (← getEnv).constants.toList.take {i} |>.map (·.1)\n"
            ),
        )?;
    }
    write("RamCheck.lean", &root)
}

/// The whole-tree peak `Pss_Anon` (KiB) of `lake build` of `pkg` from a clean build directory with
/// `jobs` modules at once.
fn build(lake: &Path, pkg: &Path, scratch: &Path, jobs: usize) -> Result<u64, String> {
    let _ = std::fs::remove_dir_all(pkg.join(".lake"));
    let bin = lake
        .parent()
        .ok_or("lake-ram-check: the lake's directory")?;
    let path = std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .map_err(|e| format!("lake-ram-check: PATH: {e}"))?;
    let mut spec = slean_oracle::toolchain::clean_env(Spec::new(lake, pkg));
    spec.args = vec!["build".into()];
    spec.tree = true;
    spec.timeout = Duration::from_secs(900);
    spec.env = vec![
        ("PATH".into(), Some(path)),
        ("LEAN_NUM_THREADS".into(), Some(jobs.to_string().into())),
        (
            "XDG_CACHE_HOME".into(),
            Some(scratch.join(format!("cache-{jobs}")).into()),
        ),
        // No CDN: the package builds on the toolchain's own library.
        ("SLEAN_CDN".into(), Some("0".into())),
        ("LEAN_PATH".into(), None),
        ("ELAN_TOOLCHAIN".into(), None),
        ("SLEAN_TUNE".into(), None),
        ("SLEAN_OFF".into(), None),
    ];
    let log = scratch.join(format!("build-{jobs}.log"));
    let o = process::run(&spec, &log)?;
    if o.exit != Exit::Code(0) {
        let text = std::fs::read_to_string(&log).unwrap_or_default();
        let lines: Vec<&str> = text.lines().collect();
        return Err(format!(
            "lake-ram-check: `lake build` with {jobs} at once: {}; log {}:\n{}",
            o.exit,
            log.display(),
            lines[lines.len().saturating_sub(15)..].join("\n")
        ));
    }
    o.usage
        .pss_anon_kb
        .ok_or_else(|| format!("lake-ram-check: no Pss_Anon read of the build with {jobs} at once"))
}

#[cfg(test)]
mod tests {
    /// spec 044 FR30: the parallel build may exceed the sequential one by the sessions' allowance,
    /// not more (positive control: an import of its own for each session, at the least that one was seen to take, fails it).
    #[test]
    fn the_parallel_peak_may_exceed_the_sequential_one_by_the_sessions_allowance() {
        let one = 1_000_000;
        let allowed = super::JOBS as u64 * super::SESSION_ALLOWANCE_MIB * 1024;
        assert!(super::verdict(one, one).is_ok());
        assert!(super::verdict(one, one + allowed).is_ok());
        let cold = one + super::JOBS as u64 * 43 * 1024;
        let err = super::verdict(one, cold).expect_err("a cold import per session");
        assert!(err.contains("no longer kept once"), "{err}");
    }
}

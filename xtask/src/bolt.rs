//! `cargo xtask bolt` (an experiment: vjeux's ask, through the coordinator, Dec 14): LLVM BOLT on
//! a PGO toolchain's multi-call binary. The binary is instrumented (`llvm-bolt -instrument`),
//! trained on `--pgo`'s training set (every eighth file of lean4's tests/elab,
//! [`crate::stdlib::pgo_training_files`]) plus any `--extra` files, its profiles merged
//! (`merge-fdata`), and laid out again with them. BOLT rewrites a binary linked with its
//! relocations kept (`-Wl,--emit-relocs`), so that it can move functions.
use crate::util::{self, Args, repo_root};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

const USAGE: &str = "usage: cargo xtask bolt [--toolchain DIR] [--out DIR] [--llvm DIR] [--jobs N]
      [--extra FILE]... [--mathlib DIR] [--bolt-args 'ARGS'] [--reuse-profile]
  LLVM BOLT on a PGO toolchain's multi-call binary (default target/slean-pgo-toolchain, built
  with RUSTFLAGS='-C link-arg=-Wl,--emit-relocs'): instrumented, trained on --pgo's training set
  (every eighth file of lean4's tests/elab; each --extra file is elaborated too, from --mathlib's
  directory with its LEAN_PATH), its profiles merged, and optimized into --out (default
  target/slean-bolt-toolchain). --llvm names the directory holding llvm-bolt and merge-fdata
  (else PATH). --bolt-args replaces the optimization's options (default: -reorder-blocks=ext-tsp
  -reorder-functions=cdsort -split-functions -icf=1 -dyno-stats). --reuse-profile skips the
  instrumentation and training and optimizes with target/bolt/slean.fdata.";

const DEFAULT_OPTS: &str =
    "-reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -icf=1 -dyno-stats";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = [
        "toolchain",
        "out",
        "llvm",
        "jobs",
        "extra",
        "mathlib",
        "bolt-args",
    ];
    let args = Args::parse(args, &with_values)?;
    let mut known = with_values.to_vec();
    known.push("reuse-profile");
    args.check(&known).map_err(|e| format!("{e}\n{USAGE}"))?;
    let root = repo_root();
    let toolchain = args
        .value("toolchain")
        .map_or_else(|| root.join("target/slean-pgo-toolchain"), PathBuf::from);
    let out = args
        .value("out")
        .map_or_else(|| root.join("target/slean-bolt-toolchain"), PathBuf::from);
    let tool = |name: &str| {
        args.value("llvm")
            .map_or_else(|| PathBuf::from(name), |d| Path::new(d).join(name))
    };
    let lean = toolchain.join("bin/lean");
    if !lean.is_file() {
        return Err(format!("{}: missing\n{USAGE}", lean.display()));
    }
    let work = root.join("target/bolt");
    let fdata = work.join("slean.fdata");
    if !args.has("reuse-profile") {
        let raw = work.join("raw");
        let logs = work.join("logs");
        for d in [&raw, &logs] {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        let inst = work.join("slean.inst");
        let started = Instant::now();
        run(
            Command::new(tool("llvm-bolt"))
                .arg(&lean)
                .arg("-instrument")
                .arg(format!(
                    "-instrumentation-file={}",
                    raw.join("slean.fdata").display()
                ))
                .arg("-instrumentation-file-append-pid")
                .arg("-o")
                .arg(&inst),
            &work.join("instrument.log"),
        )?;
        eprintln!(
            "bolt: instrumented in {:.0}s",
            started.elapsed().as_secs_f64()
        );
        let gen_toolchain = root.join("target/slean-bolt-gen-toolchain");
        replace_binary(&toolchain, &gen_toolchain, &inst)?;
        let gen_lean = gen_toolchain.join("bin/lean");
        let tests = root.join("target/lean4/tests/elab");
        let files = crate::stdlib::pgo_training_files(&tests)?;
        let mut jobs: Vec<(PathBuf, String, Vec<(String, String)>)> = files
            .iter()
            .map(|f| (tests.clone(), f.clone(), Vec::new()))
            .collect();
        let extra: Vec<&str> = args
            .flags
            .iter()
            .filter(|(k, _)| k == "extra")
            .filter_map(|(_, v)| v.as_deref())
            .collect();
        if !extra.is_empty() {
            let mathlib = args
                .value("mathlib")
                .map(PathBuf::from)
                .ok_or("--extra needs --mathlib (its directory and LEAN_PATH)")?;
            let o = Command::new("lake")
                .args(["env", "printenv", "LEAN_PATH"])
                .current_dir(&mathlib)
                .output()
                .map_err(|e| format!("lake env: {e}"))?;
            let lean_path = String::from_utf8_lossy(&o.stdout).trim().to_string();
            for f in extra {
                jobs.push((
                    mathlib.clone(),
                    f.to_string(),
                    vec![("LEAN_PATH".to_string(), lean_path.clone())],
                ));
            }
        }
        let n = util::jobs(&args);
        eprintln!("bolt: training on {} files ({n} jobs)", jobs.len());
        let started = Instant::now();
        let outcomes = util::par_map(&jobs, n, |(dir, name, env)| {
            let mut spec = slean_oracle::process::Spec::new(&gen_lean, dir)
                .arg(name)
                .timeout(Duration::from_secs(600));
            for (k, v) in env {
                spec = spec.env(k, v);
            }
            let log = logs.join(format!("{}.log", name.replace('/', "_")));
            slean_oracle::process::run(&spec, &log)
        });
        let errors = outcomes.iter().filter(|o| o.is_err()).count();
        eprintln!(
            "bolt: trained in {:.0}s ({errors} runs could not start)",
            started.elapsed().as_secs_f64()
        );
        let profiles: Vec<PathBuf> = std::fs::read_dir(&raw)
            .map_err(|e| format!("{}: {e}", raw.display()))?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "fdata"))
            .collect();
        if profiles.is_empty() {
            return Err(format!("{}: no profiles written", raw.display()));
        }
        let merged = Command::new(tool("merge-fdata"))
            .args(&profiles)
            .output()
            .map_err(|e| format!("merge-fdata: {e}"))?;
        if !merged.status.success() {
            return Err(format!(
                "merge-fdata failed: {}",
                String::from_utf8_lossy(&merged.stderr)
            ));
        }
        std::fs::write(&fdata, &merged.stdout).map_err(|e| format!("{}: {e}", fdata.display()))?;
        eprintln!(
            "bolt: {} profiles merged into {} ({} bytes)",
            profiles.len(),
            fdata.display(),
            merged.stdout.len()
        );
    }
    let bolted = work.join("slean.bolt");
    let opts = args.value("bolt-args").unwrap_or(DEFAULT_OPTS);
    let started = Instant::now();
    run(
        Command::new(tool("llvm-bolt"))
            .arg(&lean)
            .arg("-o")
            .arg(&bolted)
            .arg(format!("-data={}", fdata.display()))
            .args(opts.split_whitespace()),
        &work.join("optimize.log"),
    )?;
    let size = |p: &Path| std::fs::metadata(p).map(|m| m.len()).unwrap_or(0);
    eprintln!(
        "bolt: optimized in {:.0}s: {} -> {} bytes ({})",
        started.elapsed().as_secs_f64(),
        size(&lean),
        size(&bolted),
        work.join("optimize.log").display()
    );
    replace_binary(&toolchain, &out, &bolted)?;
    eprintln!("bolt: toolchain {}", out.display());
    Ok(())
}

/// Runs `cmd`, its output in `log`; an error names the log.
fn run(cmd: &mut Command, log: &Path) -> Result<(), String> {
    let o = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    let mut text = o.stdout;
    text.extend_from_slice(&o.stderr);
    std::fs::write(log, &text).map_err(|e| format!("{}: {e}", log.display()))?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{cmd:?} failed ({}): see {}",
            o.status,
            log.display()
        ))
    }
}

/// `dst`: a copy of the toolchain `src` (hard links kept) whose multi-call binary, every file
/// sharing `bin/lean`'s inode, is `binary`.
fn replace_binary(src: &Path, dst: &Path, binary: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(dst);
    let status = Command::new("cp")
        .arg("-a")
        .arg(src)
        .arg(dst)
        .status()
        .map_err(|e| format!("cp: {e}"))?;
    if !status.success() {
        return Err(format!("cp -a {} {} failed", src.display(), dst.display()));
    }
    let ino = std::fs::metadata(dst.join("bin/lean"))
        .map_err(|e| format!("{}: {e}", dst.join("bin/lean").display()))?
        .ino();
    let staged = dst.join("bin/.slean-bolt");
    std::fs::copy(binary, &staged).map_err(|e| format!("{}: {e}", binary.display()))?;
    let mut links = Vec::new();
    same_inode(dst, ino, &mut links)?;
    for l in &links {
        std::fs::remove_file(l).map_err(|e| format!("{}: {e}", l.display()))?;
        std::fs::hard_link(&staged, l).map_err(|e| format!("{}: {e}", l.display()))?;
    }
    std::fs::remove_file(&staged).map_err(|e| format!("{}: {e}", staged.display()))?;
    eprintln!(
        "bolt: {} with {} names of the new binary",
        dst.display(),
        links.len()
    );
    Ok(())
}

/// The files under `dir` with inode `ino` (symlinks not followed).
fn same_inode(dir: &Path, ino: u64, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let ft = e.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            same_inode(&e.path(), ino, out)?;
        } else if ft.is_file() && e.metadata().map_err(|e| e.to_string())?.ino() == ino {
            out.push(e.path());
        }
    }
    Ok(())
}

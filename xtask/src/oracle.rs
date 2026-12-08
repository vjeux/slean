//! `cargo xtask oracle`: run the reference Lean (v4.36.0) and slean on a corpus and compare
//! them (see the slean-oracle crate).

use clap::Parser;
use slean_oracle::corpora::{self, Options};
use slean_oracle::corpus::{Ctx, Mode};
use slean_oracle::report::Report;
use slean_oracle::slean::Slean;
use slean_oracle::toolchain::Reference;
use slean_oracle::{process, run};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  oracle <corpus> [--mode M] [--filter S] [--slean BIN] [--reference-only] [...]
      Run the reference Lean v4.36.0 and slean on a corpus and compare kernel verdicts,
      messages and per-declaration exports. `cargo xtask oracle list` lists the corpora;
      `cargo xtask oracle --help` lists the options.
";

#[derive(Parser)]
#[command(
    name = "cargo xtask oracle",
    about = "Run the reference Lean (v4.36.0) and slean on a corpus and compare them"
)]
struct OracleArgs {
    /// The corpus (`list` prints them); or `diff <a.ndjson> <b.ndjson>` to compare two exports
    /// declaration by declaration; or `diff-builds <project> <build-a> <build-b>` to compare two
    /// build directories of a Lake project (files, and the declarations of differing .oleans).
    corpus: String,
    /// The files of `diff` and `diff-builds`.
    files: Vec<PathBuf>,
    /// Only these modes: kernel, elab, decls, oleans (all by default).
    #[arg(long)]
    mode: Vec<String>,
    /// Only items whose id contains one of these substrings.
    #[arg(long)]
    filter: Vec<String>,
    /// Skip items whose id contains one of these substrings.
    #[arg(long)]
    exclude: Vec<String>,
    /// Also items that need large downloads or long builds (the arena's real-world projects).
    #[arg(long)]
    full: bool,
    /// Parallel jobs (default: the number of CPUs).
    #[arg(long, short)]
    jobs: Option<usize>,
    /// The slean binary to check (default: build `slean` in release mode and use it).
    #[arg(long)]
    slean: Option<PathBuf>,
    /// Extra environment of every slean process, `KEY=VALUE` (repeatable): a mode switch, for
    /// example. Results are cached per binary and environment.
    #[arg(long)]
    slean_env: Vec<String>,
    /// Only run the reference (and check it against the corpus's own expectations).
    #[arg(long)]
    reference_only: bool,
    /// Do not run the reference kernel on kernel items.
    #[arg(long)]
    no_reference_kernel: bool,
    /// Ignore cached results (and replace them).
    #[arg(long)]
    rerun: bool,
    /// Where sources, builds, caches and logs go (default: $SLEAN_ORACLE_DIR, or
    /// ~/.cache/slean-oracle).
    #[arg(long)]
    work_dir: Option<PathBuf>,
    /// The reference toolchain directory (default: elan's leanprover/lean4:v4.36.0).
    #[arg(long)]
    reference: Option<PathBuf>,
    /// Accept a reference toolchain that is not the v4.36.0 release.
    #[arg(long)]
    allow_other_reference: bool,
    /// Also write the report as JSON to this file (it is always written to
    /// <work-dir>/reports/<corpus>-latest.json).
    #[arg(long)]
    json: Option<PathBuf>,
    /// An earlier JSON report: list the items that passed there and do not pass now, and
    /// fail if there are any.
    #[arg(long)]
    baseline: Option<PathBuf>,
    /// How many failures of each kind to explain.
    #[arg(long, default_value_t = 20)]
    details: usize,
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask lives in the workspace")
        .to_path_buf()
}

pub fn build_slean() -> Result<PathBuf, String> {
    let root = repo_root();
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let status = std::process::Command::new(cargo)
        .args([
            "build",
            "--release",
            "--package",
            "slean-cli",
            "--bin",
            "slean",
        ])
        .current_dir(&root)
        .status()
        .map_err(|e| format!("cargo build: {e}"))?;
    if !status.success() {
        return Err("building slean failed".into());
    }
    Ok(root.join("target").join("release").join("slean"))
}

pub fn work_dir(explicit: Option<PathBuf>) -> PathBuf {
    explicit
        .or_else(|| std::env::var_os("SLEAN_ORACLE_DIR").map(PathBuf::from))
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
                .join(".cache")
                .join("slean-oracle")
        })
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let argv = std::iter::once("cargo xtask oracle".to_string()).chain(args);
    let a = match OracleArgs::try_parse_from(argv) {
        Ok(a) => a,
        Err(e) => {
            // --help and --version print and exit successfully; real errors exit with 2.
            e.exit();
        }
    };
    process::install_signal_handlers();
    if a.corpus == "list" {
        for c in corpora::all() {
            println!("{:<12} {}", c.name(), c.description());
        }
        return Ok(());
    }
    if a.corpus == "diff" {
        let [x, y] = a.files.as_slice() else {
            return Err("usage: cargo xtask oracle diff <a.ndjson> <b.ndjson>".into());
        };
        let (ex, ey) = (
            slean_oracle::export::Export::read(x)?,
            slean_oracle::export::Export::read(y)?,
        );
        let c = slean_oracle::export::compare(&ex, &ey, a.details);
        println!("{}", slean_oracle::corpus::describe_comparison(&c));
        return if c.identical() {
            Ok(())
        } else {
            Err("the exports differ".into())
        };
    }
    if !a.files.is_empty() && a.corpus != "diff-builds" {
        return Err(format!("unexpected arguments: {:?}", a.files));
    }
    let work = work_dir(a.work_dir.clone());
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let work = work.canonicalize().map_err(|e| e.to_string())?;
    let reference = Reference::locate(
        a.reference.as_deref(),
        a.allow_other_reference,
        &work.join("logs"),
    )?;
    if a.corpus == "diff-builds" {
        let [project, x, y] = a.files.as_slice() else {
            return Err(
                "usage: cargo xtask oracle diff-builds <project> <build-dir-a> <build-dir-b>"
                    .into(),
            );
        };
        let ctx = Ctx::new(work.clone(), 1, reference, None, false, false)?;
        let diffs = slean_oracle::edits::compare_build_dirs(&ctx, project, x, y)?;
        for d in &diffs {
            println!("{d}");
        }
        return if diffs.is_empty() {
            println!("identical");
            Ok(())
        } else {
            Err("the builds differ".into())
        };
    }
    let corpus = corpora::by_name(&a.corpus).ok_or_else(|| {
        let names: Vec<&str> = corpora::all().iter().map(|c| c.name()).collect();
        format!(
            "unknown corpus {:?} (known: {})",
            a.corpus,
            names.join(", ")
        )
    })?;
    let modes = a
        .mode
        .iter()
        .map(|m| Mode::parse(m))
        .collect::<Result<Vec<_>, _>>()?;
    let slean = if a.reference_only {
        None
    } else {
        let bin = match a.slean {
            Some(p) => p,
            None => build_slean()?,
        };
        let env = a
            .slean_env
            .iter()
            .map(|kv| {
                kv.split_once('=')
                    .map(|(k, v)| (k.to_string(), v.to_string()))
                    .ok_or_else(|| format!("--slean-env {kv:?}: expected KEY=VALUE"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Some(Slean::with_env(&bin, env)?)
    };
    let jobs = a.jobs.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    });
    let ctx = Ctx::new(
        work.clone(),
        jobs,
        reference,
        slean,
        a.rerun,
        !a.no_reference_kernel,
    )?;
    let opts = Options {
        full: a.full,
        filter: a.filter,
        exclude: a.exclude,
    };
    let report = run::run(&ctx, corpus.as_ref(), &opts, &modes)?;
    let latest = work
        .join("reports")
        .join(format!("{}-latest.json", corpus.name()));
    report.write(&latest)?;
    if let Some(p) = &a.json {
        report.write(p)?;
    }
    println!("{}", report.summary(a.details));
    println!("report: {}", latest.display());
    if let Some(b) = &a.baseline {
        let baseline = Report::read(b)?;
        let reg = report.regressions(&baseline);
        if !reg.is_empty() {
            println!("\n{} regression(s) against {}:", reg.len(), b.display());
            for r in &reg {
                println!("- {r}");
            }
            return Err(format!("{} regression(s)", reg.len()));
        }
        println!("no regressions against {}", b.display());
    }
    Ok(())
}

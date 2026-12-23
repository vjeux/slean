//! `cargo xtask oracle`: run the reference Lean (v4.36.0) and slean on a corpus and compare
//! them (see the slean-oracle crate).

use clap::Parser;
use slean_oracle::corpora::{self, Options};
use slean_oracle::corpus::{Ctx, Mode, Status};
use slean_oracle::report::Report;
use slean_oracle::slean::Slean;
use slean_oracle::toolchain::Reference;
use slean_oracle::{process, run};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  oracle <corpus> [--mode M] [--filter S] [--slean BIN] [--reference-only] [...]
      Run stock Lean and slean on a corpus and compare kernel verdicts,
      messages and per-declaration exports. `cargo xtask oracle list` lists the corpora;
      `cargo xtask oracle --help` lists the options.
";

#[derive(Parser)]
#[command(
    name = "cargo xtask oracle",
    about = "Run stock Lean and slean on a corpus and compare them"
)]
struct OracleArgs {
    /// The corpus (`list` prints them); or `diff <a.ndjson> <b.ndjson>` to compare two exports
    /// declaration by declaration; or `diff-builds <before>[,<before>…] <after>[,<after>…]` to hold what
    /// builds of the same sources wrote before and after a change together (workspaces, toolchains or build
    /// directories; several builds on a side tell a change from what varies from build to build); or
    /// `library` to compare the core library of a slean toolchain with stock Lean's; or `calls
    /// [<module>,…]` to call the core library's functions (those of `Init` and `Std`, or below the
    /// modules) on edge values, on both sides.
    corpus: String,
    /// The files of `diff` and `diff-builds`, the modules of `calls`.
    files: Vec<PathBuf>,
    /// Only these modes: kernel, elab, decls, oleans (all by default).
    #[arg(long)]
    mode: Vec<String>,
    /// Only items whose id contains one of these substrings.
    #[arg(long)]
    filter: Vec<String>,
    /// Only the Mathlib canary (`engines/slean-oracle/data/mathlib-canary.txt`): modules that caught
    /// regressions (spec 040 FR23), with `mathlib-modules`.
    #[arg(long)]
    canary: bool,
    /// Don't write `<corpus>-latest.json` (runs that are not the corpus's latest state).
    #[arg(long)]
    no_latest: bool,
    /// Skip items whose id contains one of these substrings.
    #[arg(long)]
    exclude: Vec<String>,
    /// Only shard `I/N` of the corpus (1 <= I <= N; spec 040 FR91): N parallel runs with I = 1..N
    /// check every item exactly once, split by a stable hash of each item's id; the report
    /// names its shard.
    #[arg(long)]
    shard: Option<String>,
    /// Also items that need large downloads or long builds (the arena's real-world projects).
    #[arg(long)]
    full: bool,
    /// Parallel jobs (default: the number of CPUs; half of them for `heartbeats`, whose
    /// per-command heartbeats depend on task timing).
    #[arg(long, short)]
    jobs: Option<usize>,
    /// Run timing-sensitive corpora (`heartbeats`) even when the machine is busy at the start.
    #[arg(long)]
    busy_ok: bool,
    /// The landing gate (spec 004 FR2): the corpus with the ports switched on (plain mode); fails
    /// unless it passes. On lean-tests it is the risk-tiered fast gate (DEC-6): only what the
    /// change is likely to break, within 5 minutes; --full-corpus runs every test.
    #[arg(long)]
    landing_gate: bool,
    /// With --landing-gate: every test of the corpus (the post-merge run), not the fast gate's
    /// selection.
    #[arg(long)]
    full_corpus: bool,
    /// With --landing-gate: a failing startup gate or snapshot check is reported and fails the gate
    /// once the tests have run, instead of stopping it first (post-merge, spec 004 FR6: a startup
    /// regression must not hide the tests' verdict).
    #[arg(long)]
    startup_report_only: bool,
    /// With --landing-gate: the corpus alone, without the startup instruction count or the
    /// snapshot check the landing gate adds (spec 035 FR34: the release gate checks a shipped
    /// archive on a runner whose kernel refuses `perf`, and its verdict is about Lean's tests).
    #[arg(long)]
    corpus_only: bool,
    /// The slean binary to check (default: build `slean` in release mode and use it).
    #[arg(long)]
    slean: Option<PathBuf>,
    /// Extra environment of every slean process, `KEY=VALUE` (repeatable): a mode switch, for
    /// example. Results are cached per binary and environment.
    #[arg(long)]
    slean_env: Vec<String>,
    /// Keep each compiled module's output files under DIR/<module>/<side>/ (`mathlib-modules`,
    /// `lean-modules`), for a diff of the outputs that differ (spec 040 FR22). Use with a fresh
    /// `--slean-env SLEAN_ORACLE_RUN=<n>`: cached results compile nothing.
    #[arg(long)]
    keep_outputs: Option<PathBuf>,
    /// Run the module corpora's slean side in `lean --lake-worker` processes instead of a `lean`
    /// of its own per module (spec 040 FR86): what slean's `lake build` runs (as fast on a quiet box).
    #[arg(long)]
    lake_workers: bool,
    /// Run first the items that did not pass in the corpus's latest report (spec 040 FR87).
    #[arg(long)]
    failed_first: bool,
    /// After an item fails, errs or times out, start no other item (spec 040 FR87): a broken
    /// build stops within seconds; the rest are reported not run.
    #[arg(long)]
    fail_fast: bool,
    /// Every item must pass: one that declines fails the run too (spec 040 FR20; batch-check and the
    /// nightly run Mathlib with it). Without it, one that fails, times out or errors does, and with
    /// `--baseline` only one that is new or passed there.
    #[arg(long)]
    strict: bool,
    /// A variant of slean's environment (`KEY=VALUE`, repeatable; e.g. `SLEAN_JIT=1`): one run
    /// with the default environment, one with the variant, each compared with the reference,
    /// and the variant's regressions against the default fail the run.
    #[arg(long)]
    variant: Vec<String>,
    /// The baseline's environment for `--variant` (`KEY=VALUE`, repeatable; default: none),
    /// e.g. `--variant-base SLEAN_JIT=0 --variant SLEAN_TUNE=jit-threshold=1`.
    #[arg(long)]
    variant_base: Vec<String>,
    /// A log the variant writes, by its `SLEAN_LOG` area (e.g. `jit`; spec 007 FR4): the variant run
    /// gets `SLEAN_LOG=<area>=<a fresh file>`, and the run fails when the variant logged no success
    /// (`… functions)` for the JIT), so a variant that silently did nothing cannot pass.
    #[arg(long)]
    variant_log: Option<String>,
    /// Only run the reference (and check it against the corpus's own expectations).
    #[arg(long)]
    reference_only: bool,
    /// Do not run the reference kernel on kernel items.
    #[arg(long)]
    no_reference_kernel: bool,
    /// Ignore cached results (and replace them).
    #[arg(long)]
    rerun: bool,
    /// Run the selected items N times, each run with a fresh `SLEAN_ORACLE_RUN` (nothing cached),
    /// and report how often each failed: a flake's rate (spec 040 FR31; frontend, Dec 10:
    /// tests/elab/9366.lean crashed in 5 of 60 runs). Fails when any item failed in any run.
    #[arg(long)]
    repeat: Option<usize>,
    /// Where sources, builds, caches and logs go (default: $SLEAN_ORACLE_DIR, or
    /// ~/.cache/slean-oracle).
    #[arg(long)]
    work_dir: Option<PathBuf>,
    /// Target Lean version (spec 036 FR5: e.g. `4.35.0` or `4.36.0`; default `4.36.0`).
    #[arg(long)]
    lean_version: Option<String>,
    /// The reference toolchain directory (default: elan's leanprover/lean4:v4.36.0).
    #[arg(long, alias = "stock")]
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
    /// Fixed PRNG seed for `soundness-fuzz`, `ir-fuzz`, `elab-fuzz` and `calls` (default deterministic seed; printed on
    /// failure); `kernel-fuzz`, `kernel-rules` and `export-fuzz`: the first case (default: 1).
    #[arg(long)]
    seed: Option<u64>,
    /// Number of random programs to generate for `ir-fuzz` (default: 20), of cases of each family for
    /// `kernel-fuzz` (default: 1000) and `kernel-rules` (default: 2000), of `export-fuzz` (default: 300), or of calls a function gets from `calls` for
    /// each type (default: 60).
    #[arg(long)]
    cases: Option<usize>,
    /// `ir-fuzz`: every program of this family (its number, from 0), not of each by turns.
    #[arg(long)]
    family: Option<usize>,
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

/// Refuses a slean toolchain assembled under this repository's `target/` (by `cargo xtask
/// slean`) whose lean-patches set is not the tree's (spec 031 FR16): its Lean would lack what
/// the tree's Rust expects, and every affected test would fail for that reason alone.
fn check_slean_toolchain(bin: &std::path::Path) -> Result<(), String> {
    let Some(dir) = bin.parent().and_then(|b| b.parent()) else {
        return Ok(());
    };
    let dir = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let Ok(target) = std::fs::canonicalize(crate::util::repo_root().join("target")) else {
        return Ok(());
    };
    if !dir.starts_with(&target) || !dir.join("bin").join("lake").exists() {
        return Ok(());
    }
    // spec 040 FR19: built by the last `cargo xtask slean`, which succeeded, from the tree's
    // sources.
    crate::util::check_build_stamp(&dir, &crate::util::source_key(&crate::util::repo_root())?)
}

/// The corpora xtask runs itself, beside `corpora::all`'s.
pub(crate) const OWN_CORPORA: &[(&str, &str)] = &[
    (
        "library",
        "slean's own core library against stock Lean's: every constant's name, statement and definition",
    ),
    (
        "calls",
        "The core library's functions called on edge values: every answer must be stock Lean's",
    ),
    (
        "soundness-corpus",
        "Permanent adversarial soundness corpus (.lean + .ndjson + stock leanchecker)",
    ),
    (
        "soundness-fuzz",
        "Continuous adversarial differential fuzz generators (speculation, codec, MData, univ)",
    ),
    (
        "ir-fuzz",
        "Random programs run by slean's interpreter, just-in-time compiler, executables and libraries",
    ),
    (
        "ir-ownership",
        "The ownership checkers on the IR slean lowers for Init, and on known bugs",
    ),
    (
        "kernel-fuzz",
        "Random declarations and questions for the kernel, against stock Lean's (spec 040 FR100)",
    ),
    (
        "export-fuzz",
        "Random exports, broken and right, checked on 1 to 64 threads, against stock Lean's (spec 040 FR103)",
    ),
    (
        "kernel-rules",
        "Each rule of the kernel broken alone: whether kernel-fuzz would notice (spec 040 FR108)",
    ),
];

/// The toolchain `cargo xtask slean` builds, with `args`.
pub fn build_slean(args: &[&str]) -> Result<PathBuf, String> {
    // spec 040 FR1: a run without --slean tests the toolchain the gate tests (`cargo xtask
    // slean`). A plain `cargo build -p slean-cli` links no Lean library (its build script needs
    // SLEAN_INTERNAL_LINK_ARGS), so it failed on undefined symbols (perf-snapshot, Dec 12).
    crate::stdlib::build_slean(args.iter().map(|a| a.to_string()))?;
    let lean = repo_root().join("target/slean-toolchain/bin/lean");
    if !lean.exists() {
        return Err(format!("`cargo xtask slean` built no {}", lean.display()));
    }
    Ok(lean)
}

/// The niceness in a `/proc/<pid>/stat` line (its 19th field, counted after the command name,
/// which may hold spaces and parentheses).
pub fn niceness_of(stat: &str) -> Option<i64> {
    let rest = &stat[stat.rfind(')')? + 1..];
    rest.split_whitespace().nth(16)?.parse().ok()
}

/// spec 040 FR58: prunes a directory of the oracle's: every file older than `max_age` goes, then
/// the oldest others while the directory holds more than `max_bytes`, sparing anything younger
/// than `MIN_PRUNE_AGE` (a write in flight writes and renames its own files). Returns the files
/// removed and their bytes.
fn prune_dir(dir: &std::path::Path, max_age: std::time::Duration, max_bytes: u64) -> (usize, u64) {
    let now = std::time::SystemTime::now();
    let Ok(rd) = std::fs::read_dir(dir) else {
        return (0, 0);
    };
    let mut files: Vec<(std::time::SystemTime, u64, std::path::PathBuf)> = rd
        .flatten()
        .filter_map(|e| {
            let m = e.metadata().ok()?;
            m.is_file()
                .then_some((m.modified().ok()?, m.len(), e.path()))
        })
        .collect();
    files.sort();
    let mut total: u64 = files.iter().map(|f| f.1).sum();
    let (mut removed, mut freed) = (0, 0);
    for (modified, len, path) in files {
        let age = now.duration_since(modified).unwrap_or_default();
        if age < MIN_PRUNE_AGE || (age <= max_age && total <= max_bytes) {
            continue;
        }
        if std::fs::remove_file(&path).is_ok() {
            removed += 1;
            freed += len;
            total -= len;
        }
    }
    (removed, freed)
}

/// The youngest file [`prune_dir`] may remove.
const MIN_PRUNE_AGE: std::time::Duration = std::time::Duration::from_secs(600);

/// The exclusive lock of a corpus's run tree in `work` (`runs/<corpus>.lock`), held while the
/// returned file lives; a second run prints that it waits, then waits (spec 040 FR29).
pub fn lock_corpus(work: &std::path::Path, name: &str) -> Result<std::fs::File, String> {
    let dir = work.join("runs");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let f = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(dir.join(format!("{name}.lock")))
        .map_err(|e| e.to_string())?;
    match f.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => {
            eprintln!(
                "oracle: another {name} run uses {}; waiting for it",
                work.display()
            );
            f.lock().map_err(|e| e.to_string())?;
        }
        Err(std::fs::TryLockError::Error(e)) => return Err(e.to_string()),
    }
    Ok(f)
}

pub fn work_dir(explicit: Option<PathBuf>) -> PathBuf {
    explicit
        .or_else(|| std::env::var_os("SLEAN_ORACLE_DIR").map(PathBuf::from))
        .unwrap_or_else(|| {
            // spec 040 FR57: under `XDG_CACHE_HOME` when set (a cache directory outside the home
            // directory a backup copies), else `~/.cache`.
            std::env::var_os("XDG_CACHE_HOME")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".cache")
                })
                .join("slean-oracle")
        })
}

/// One run of a corpus among several (`--variant`): its label and the variables added to slean's
/// environment.
type Pass = (String, Vec<(String, String)>);

/// Says what `held` found; an error where an output changed.
fn diff_builds(held: &slean_oracle::builds::Held) -> Result<(), String> {
    for line in &held.vary {
        println!("varies: {line}");
    }
    for line in &held.differ {
        println!("differs: {line}");
    }
    let (differ, vary) = (held.differ.len(), held.vary.len());
    println!(
        "{} outputs are the same in all builds, {vary} vary from build to build, {differ} differ",
        held.same
    );
    match differ {
        0 => Ok(()),
        _ => Err("the builds differ".into()),
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let argv = std::iter::once("cargo xtask oracle".to_string()).chain(args);
    let mut a = match OracleArgs::try_parse_from(argv) {
        Ok(a) => a,
        Err(e) => {
            // --help and --version print and exit successfully; real errors exit with 2.
            e.exit();
        }
    };
    process::install_signal_handlers();
    // spec 040 FR42: the canary is Mathlib modules, items of mathlib-modules only (`oracle mathlib
    // --canary` once checked 0 items and reported success).
    if a.canary && a.corpus != "mathlib-modules" {
        return Err(format!(
            "--canary selects the Mathlib canary's modules, items of the mathlib-modules corpus, not of {}: run `cargo xtask oracle mathlib-modules --canary` (spec 040 FR42)",
            a.corpus
        ));
    }
    if a.canary {
        a.filter.extend(canary_modules(
            &std::fs::read_to_string(repo_root().join(CANARY_FILE))
                .map_err(|e| format!("{CANARY_FILE}: {e}"))?,
        ));
    }
    if a.corpus == "list" {
        for c in corpora::all() {
            println!("{:<12} {}", c.name(), c.description());
        }
        for (name, description) in OWN_CORPORA {
            println!("{name:<12} {description}");
        }
        return Ok(());
    }
    if a.corpus == "soundness-corpus" {
        return crate::soundness_corpus::run_corpus(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            &a.filter,
        );
    }
    if a.corpus == "ir-ownership" {
        return crate::soundness_corpus::run_ir_ownership(
            a.reference.as_deref(),
            a.allow_other_reference,
        );
    }
    if a.corpus == "soundness-fuzz" {
        return crate::soundness_corpus::run_fuzz(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.repeat,
            a.seed,
        );
    }
    if a.corpus == "kernel-fuzz" {
        return crate::kernel_fuzz::run(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.seed,
            a.cases,
            &a.filter,
        );
    }
    if a.corpus == "export-fuzz" {
        return crate::export_fuzz::run(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.seed,
            a.cases,
        );
    }
    if a.corpus == "kernel-rules" {
        return crate::kernel_rules::run(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.seed,
            a.cases,
        );
    }
    if a.corpus == "ir-fuzz" {
        return crate::ir_fuzz::run_ir_fuzz(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.seed,
            a.cases,
            a.family,
        );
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
    if a.corpus == "diff-builds" {
        let [before, after] = a.files.as_slice() else {
            return Err(
                "usage: cargo xtask oracle diff-builds <before>[,<before>…] <after>[,<after>…]"
                    .into(),
            );
        };
        let each = |list: &PathBuf| -> Vec<PathBuf> {
            let list = list.to_string_lossy();
            list.split(',').map(PathBuf::from).collect()
        };
        return diff_builds(&slean_oracle::builds::hold(&each(before), &each(after))?);
    }
    if !a.files.is_empty() && a.corpus != "calls" {
        return Err(format!("unexpected arguments: {:?}", a.files));
    }
    let work = work_dir(a.work_dir.clone());
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let work = work.canonicalize().map_err(|e| e.to_string())?;
    if let Some(k) = &a.keep_outputs {
        std::fs::create_dir_all(k).map_err(|e| e.to_string())?;
    }
    let expected_version: &str = match a.lean_version.as_deref() {
        Some(v) => crate::lean_src::source_tarball_for(v)?.version,
        None => crate::lean_src::DEFAULT_LEAN_VERSION,
    };
    if expected_version != crate::lean_src::DEFAULT_LEAN_VERSION {
        return Err(format!(
            "oracle: this branch targets Lean v{} only (spec 036 DEC-4); check out the `lean-{expected_version}` branch to test v{expected_version}",
            crate::lean_src::DEFAULT_LEAN_VERSION
        ));
    }
    // spec 040 FR59: the slean under test is of the version the run compares against.
    if let Some(s) = &a.slean {
        check_slean_version(s, expected_version)?;
    }
    let reference = Reference::locate(
        a.reference.as_deref(),
        a.allow_other_reference,
        &work.join("logs"),
    )?;
    let env = a
        .slean_env
        .iter()
        .map(|kv| {
            kv.split_once('=')
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .ok_or_else(|| format!("--slean-env {kv:?}: expected KEY=VALUE"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // spec 040 FR97.
    if a.corpus == "library" {
        let bin = match &a.slean {
            Some(p) => {
                check_slean_toolchain(p)?;
                p.clone()
            }
            None => build_slean(&["--library-from-source"])?,
        };
        let toolchain = bin.parent().and_then(|b| b.parent());
        crate::library_src::built_by_its_lean(
            toolchain.ok_or_else(|| format!("{}: no toolchain's `bin/lean`", bin.display()))?,
        )?;
        let slean = Slean::with_env(&bin, env)?;
        println!(
            "{}",
            slean_oracle::library::check(&reference, &slean, &work, a.rerun)?
        );
        return Ok(());
    }
    // spec 040 FR103.
    if a.corpus == "calls" {
        let bin = match &a.slean {
            Some(p) => {
                check_slean_toolchain(p)?;
                p.clone()
            }
            None => build_slean(&[])?,
        };
        let opts = slean_oracle::calls::Options {
            modules: match a.files.first() {
                Some(m) => m.display().to_string(),
                None => "Init,Std".into(),
            },
            filter: a.filter.first().cloned().unwrap_or_default(),
            types: vec!["Nat".into(), "String".into()],
            calls: a.cases.unwrap_or(60),
            seed: a.seed.unwrap_or(0),
            // (a process takes up to 2 GB)
            jobs: (a.jobs).unwrap_or_else(|| slean_oracle::machine::cpus().min(100)),
            rerun: a.rerun,
            whole: a.filter.is_empty()
                && a.cases.is_none()
                && a.seed.is_none()
                && a.slean_env.is_empty(),
        };
        let slean = Slean::with_env(&bin, env)?;
        println!(
            "{}",
            slean_oracle::calls::check(&reference, &slean, &work, &opts)?
        );
        return Ok(());
    }
    let corpus_name = a.corpus.as_str();
    let corpus = corpora::by_name(corpus_name).ok_or_else(|| {
        let names: Vec<&str> = corpora::all().iter().map(|c| c.name()).collect();
        format!(
            "unknown corpus {:?} (known: {})",
            corpus_name,
            names.join(", ")
        )
    })?;
    // spec 040 FR29: Lean's tests run in place in the corpus's run tree (`runs/<corpus>/side-*`),
    // so a second run of it in the same work directory would delete and overwrite a running one's
    // files (Dec 9: the nightly's memcheck pass got 124 errors and another binary's output from a
    // concurrent lean-tests run). A second run waits for the first.
    // Lean's tests expect a niceness of at most 3: tests/elab/async_systems_info.lean sets its
    // priority to 3, which a process above it may not (EACCES), so a run under `nice` fails it
    // and caches the failure (Dec 10: a gate under `nice` reported 4560/1/2).
    if corpus.name().starts_with("lean-tests")
        && let Some(n) = std::fs::read_to_string("/proc/self/stat")
            .ok()
            .and_then(|s| niceness_of(&s))
        && n > 3
    {
        return Err(format!(
            "oracle: Lean's tests need a niceness of at most 3 (tests/elab/async_systems_info.lean sets its priority to 3); this process runs at nice {n}: run it without `nice`"
        ));
    }
    let _corpus_lock = if corpus.name().starts_with("lean-tests") {
        Some(lock_corpus(&work, corpus.name())?)
    } else {
        None
    };
    let modes = a
        .mode
        .iter()
        .map(|m| Mode::parse(m))
        .collect::<Result<Vec<_>, _>>()?;
    let bin = if a.reference_only {
        None
    } else {
        Some(match a.slean.clone() {
            Some(p) => {
                check_slean_toolchain(&p)?;
                p
            }
            None => build_slean(&[])?,
        })
    };
    let jobs = a.jobs.unwrap_or_else(|| {
        let n = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        if a.corpus == "heartbeats" {
            (n / 2).max(1)
        } else {
            n
        }
    });
    let shard = a
        .shard
        .as_deref()
        .map(slean_oracle::corpora::parse_shard)
        .transpose()?;
    let opts = Options {
        full: a.full,
        filter: a.filter.clone(),
        exclude: a.exclude.clone(),
        busy_ok: a.busy_ok,
        selection: None,
        shard,
        seed: a.seed,
    };
    // spec 040 FR58: the kept `.olean` parts stay bounded: a week (an item whose part was pruned
    // runs both sides again once, keeping them anew).
    if let Ok(rd) = std::fs::read_dir(work.join("olean-store")) {
        for e in rd.flatten() {
            let _ = prune_dir(
                &e.path(),
                std::time::Duration::from_secs(7 * 86400),
                u64::MAX,
            );
        }
    }
    // A context whose slean (if any) runs with `extra` added to its environment.
    let make_ctx = |extra: Vec<(String, String)>| -> Result<Ctx, String> {
        let slean = match &bin {
            Some(b) => Some(Slean::with_env(b, [env.clone(), extra].concat())?),
            None => None,
        };
        Ctx::new(
            work.clone(),
            jobs,
            reference.clone(),
            slean,
            a.rerun,
            !a.no_reference_kernel,
        )
        .map(|mut c| {
            c.keep_outputs = a.keep_outputs.clone();
            c.lake_workers = a.lake_workers;
            c.failed_first = a.failed_first;
            c.fail_fast = a.fail_fast;
            c
        })
    };
    // Several runs of the corpus with different slean environments, each compared with the
    // reference and with the first (the baseline): its regressions fail the run.
    let run_passes = |title: &str,
                      file_tag: &str,
                      passes: Vec<Pass>|
     -> Result<(usize, Vec<(String, slean_oracle::report::Report)>), String> {
        let mut reports = vec![];
        for (label, extra) in passes {
            let ctx = make_ctx(extra)?;
            let r = run::run(&ctx, corpus.as_ref(), &opts, &modes)?;
            r.write(
                &work
                    .join("reports")
                    .join(format!("{}-{file_tag}-{label}.json", corpus.name())),
            )?;
            println!("{file_tag} {label}: {}", r.summary(a.details));
            if corpus.name() == "heartbeats" {
                println!(
                    "{file_tag} {label}: {}",
                    slean_oracle::corpora::heartbeats::aggregate(&r.results)
                );
            }
            reports.push((label, r));
        }
        let count = |r: &slean_oracle::report::Report, s: Status| {
            r.results.iter().filter(|x| x.status == s).count()
        };
        println!(
            "\n{title} ({}, {} items):\n",
            corpus.name(),
            reports[0].1.results.len()
        );
        println!(
            "| pass | pass | fail | declined | timeout/error | regressions against {} | wall |",
            reports[0].0
        );
        println!("|---|--:|--:|--:|--:|--:|--:|");
        let mut total = 0;
        let base_wall = reports[0].1.wall_s;
        for (label, r) in &reports {
            let reg = r.regressions(&reports[0].1);
            total += reg.len();
            // A variant's wall time against the first run: a change that is identical in its
            // results can still cost time (the JIT: +66% on Mathlib).
            let wall = if base_wall > 0.0 && !std::ptr::eq(r, &reports[0].1) {
                format!(
                    "{:.0} s ({:+.0}%)",
                    r.wall_s,
                    (r.wall_s / base_wall - 1.0) * 100.0
                )
            } else {
                format!("{:.0} s", r.wall_s)
            };
            println!(
                "| {label} | {} | {} | {} | {} | {} | {wall} |",
                count(r, Status::Pass),
                count(r, Status::Fail),
                count(r, Status::Declined),
                count(r, Status::Timeout) + count(r, Status::Error),
                reg.len()
            );
            for x in reg.iter().take(a.details) {
                println!("{file_tag} {label}: regression: {x}");
            }
        }
        Ok((total, reports))
    };
    let var = |k: &str, v: &str| (k.to_string(), v.to_string());
    if a.landing_gate {
        let t_gate = std::time::Instant::now();
        // spec 004 FR2 (DEC-3: throughput first): plain mode.
        if bin.is_none() {
            return Err("--landing-gate needs slean (not --reference-only)".into());
        }
        // spec 004 FR2 / DEC-6: on lean-tests, the risk-tiered fast gate: what the change is
        // likely to break, within 5 minutes of build and test (--full-corpus: every test).
        let fast_tier = (corpus.name() == "lean-tests" && !a.full_corpus && a.filter.is_empty())
            .then(|| {
                crate::fast_gate::tier(&crate::fast_gate::changed_paths(
                    &crate::util::repo_root(),
                    "origin/main",
                ))
            });
        if let Some(t) = &fast_tier {
            println!("landing gate: the fast gate, {t:?}");
        }
        match &fast_tier {
            Some(crate::fast_gate::Tier::Docs) => {
                println!(
                    "landing gate: documentation only: spec-check and formatting (pre-push) are its gate"
                );
                let verdict = Ok(());
                if let Some(b) = &bin {
                    record_landing_gate(b, &[], &verdict, t_gate.elapsed().as_secs(), "docs");
                }
                return verdict;
            }
            Some(crate::fast_gate::Tier::Tool) => {
                let verdict = crate::fast_gate::crate_tests(&["xtask".to_string()]);
                if let Some(b) = &bin {
                    record_landing_gate(b, &[], &verdict, t_gate.elapsed().as_secs(), "tool");
                }
                return verdict.map_err(|e| format!("landing gate: {e}"));
            }
            _ => {}
        }
        let core = !matches!(fast_tier, Some(crate::fast_gate::Tier::Local { .. }));
        // spec 004 FR2: startup is part of the gate: `lean` on an empty file against main's count
        // (perf/startup-gate.txt), failing over +5% (Dec 10: a tenfold startup regression passed every
        // gate, which checks pass/fail only). About a second; first, so it fails fast.
        let mut startup_failure: Option<String> = None;
        if let Some(b) = bin.as_ref().filter(|_| core && !a.corpus_only) {
            let t = std::time::Instant::now();
            match crate::startup::check(b, &crate::util::repo_root()) {
                Ok(s) => println!("{s}"),
                Err(e) if a.startup_report_only => {
                    println!("gate startup: {e}");
                    startup_failure = Some(e);
                }
                Err(e) => return Err(e),
            }
            println!("gate startup: {} s", t.elapsed().as_secs());
            // spec 032: the proof-state snapshot RPC end to end (`cargo xtask snapshot test`,
            // about 15 s): the server's hooks and the splice-back agreement with the reference.
            // Reported only as startup is (spec 004 FR6, post-merge): it fails the gate once the tests
            // ran and never stops them (Dec 19: cycles 332 and 333 ran no Lean test, their gate stopped
            // at a failing snapshot check).
            match crate::snapshot::gate(b) {
                Ok(s) => println!("{s}"),
                Err(e) if a.startup_report_only => {
                    println!("gate snapshot: {e}");
                    startup_failure = Some(match startup_failure.take() {
                        Some(s) => format!("{s}; {e}"),
                        None => e,
                    });
                }
                Err(e) => return Err(e),
            }
        }
        // The fast gate's lean-tests: the tier's selection.
        let fast_selection = match &fast_tier {
            Some(t) => {
                let costs = crate::fast_gate::read_costs(
                    &std::fs::read_to_string(
                        crate::util::repo_root().join(crate::fast_gate::COSTS_FILE),
                    )
                    .unwrap_or_default(),
                );
                Some(crate::fast_gate::selection(t, &costs))
            }
            None => None,
        };
        // spec 004 FR2: the gate's lean-tests pass, in plain mode (check mode went with the
        // compiled originals, Phase 1B step 4).
        let ctx = make_ctx(vec![])?;
        let pass_opts = Options {
            full: a.full,
            filter: a.filter.clone(),
            exclude: a.exclude.clone(),
            busy_ok: a.busy_ok,
            selection: fast_selection.clone(),
            shard,
            seed: a.seed,
        };
        let r = run::run(&ctx, corpus.as_ref(), &pass_opts, &modes)?;
        r.write(
            &work
                .join("reports")
                .join(format!("{}-gate-plain.json", corpus.name())),
        )?;
        // A report of this run alone (`--json`): the shared reports directory is every gate's on
        // the box, so a reader of the shared file can get another run's (spec 004 FR6).
        if let Some(p) = &a.json {
            r.write(p)?;
        }
        println!("gate plain: {}", r.summary(a.details));
        let mut reports: Vec<(String, slean_oracle::report::Report)> =
            vec![("plain".to_string(), r)];
        let runs: Vec<(String, Vec<Status>)> = reports
            .iter()
            .map(|(l, r)| (l.clone(), r.results.iter().map(|x| x.status).collect()))
            .collect();
        println!(
            "\nLanding gate ({}): plain mode, {} items",
            corpus.name(),
            runs[0].1.len()
        );
        // spec 004 FR2: the whole corpus runs; a decline beyond the standing ones fails the gate.
        if corpus.name().starts_with("lean-tests")
            && let Some((_, plain)) = reports.iter().find(|(l, _)| l == "plain")
        {
            let extra = slean_oracle::gate::unexpected_declines(
                plain
                    .results
                    .iter()
                    .filter(|x| x.status == Status::Declined)
                    // spec 040 FR45: the kernel's deterministic timeouts are deferred by rule,
                    // as listed heartbeat differences are (spec 040 FR8).
                    .filter(|x| {
                        !x.decline_reason
                            .as_deref()
                            .is_some_and(|r| r.starts_with("deferred: kernel heartbeat"))
                    })
                    .map(|x| x.id.as_str()),
            );
            if !extra.is_empty() {
                for id in &extra {
                    println!("gate: declined beyond the standing ones: {id}");
                }
                return Err(format!(
                    "landing gate: {} item(s) declined beyond the standing {} (the corpus did not fully run: a toolchain without its lake?): {}",
                    extra.len(),
                    slean_oracle::gate::STANDING_DECLINES.len(),
                    extra.iter().take(5).cloned().collect::<Vec<_>>().join(", ")
                ));
            }
        }
        let verdict = slean_oracle::gate::landing_gate_verdict(&runs)
            .map_err(|e| format!("landing gate: {e}"));
        // spec 004 FR2 / DEC-6: the fast gate's other parts: the touched crates' unit tests, and
        // for a core change our own regression suite (slean-tests).
        let verdict = match (verdict, &fast_tier) {
            (
                Ok(()),
                Some(
                    crate::fast_gate::Tier::Local { crates, .. }
                    | crate::fast_gate::Tier::Core { crates },
                ),
            ) => crate::fast_gate::crate_tests(crates).map_err(|e| format!("landing gate: {e}")),
            (v, _) => v,
        };
        let verdict = match (verdict, &bin) {
            (Ok(()), Some(b)) if core && fast_tier.is_some() => {
                let t = std::time::Instant::now();
                let st = corpora::by_name("slean-tests")
                    .ok_or_else(|| "landing gate: no slean-tests corpus".to_string())?;
                let ctx = make_ctx(vec![])?;
                let st_opts = Options {
                    full: a.full,
                    filter: vec![],
                    exclude: vec![],
                    busy_ok: a.busy_ok,
                    selection: None,
                    shard,
                    seed: a.seed,
                };
                let _ = b;
                match run::run(&ctx, st.as_ref(), &st_opts, &modes) {
                    Ok(r) => {
                        println!(
                            "gate slean-tests: {} ({} s)",
                            r.summary(a.details),
                            t.elapsed().as_secs()
                        );
                        let bad = r
                            .results
                            .iter()
                            .filter(|x| {
                                matches!(x.status, Status::Fail | Status::Timeout | Status::Error)
                            })
                            .count();
                        reports.push(("slean-tests".to_string(), r));
                        if bad > 0 {
                            Err(format!(
                                "landing gate: slean-tests: {bad} item(s) fail, time out or error"
                            ))
                        } else {
                            Ok(())
                        }
                    }
                    Err(e) => Err(format!("landing gate: slean-tests: {e}")),
                }
            }
            (v, _) => v,
        };
        // spec 004 FR2: the whole lean-tests gate also runs the selftests (`core_selftest`) with the
        // gated toolchain (the coordinator, Dec 12: no gate ran them, and the JIT broke five).
        let verdict = match (verdict, &bin) {
            (Ok(()), Some(b)) if corpus.name().starts_with("lean-tests") && core => {
                let t = std::time::Instant::now();
                let r = crate::core_selftest::gate_selftests(b)
                    .map_err(|e| format!("landing gate: selftests: {e}"));
                println!("gate selftests: {} s", t.elapsed().as_secs());
                r
            }
            (v, _) => v,
        };
        // spec 004 FR29: a new user's first hour (a language-server session and Lake's day-1
        // commands, ~2 s) with the gated toolchain, in every lean-tests gate (the coordinator, Dec 14).
        let verdict = match (verdict, &bin) {
            (Ok(()), Some(b)) if corpus.name().starts_with("lean-tests") => {
                let t = std::time::Instant::now();
                let r = crate::ide_smoke::run_cmd(
                    ["--slean".to_string(), b.to_string_lossy().to_string()].into_iter(),
                )
                .map_err(|e| format!("landing gate: ide-smoke: {e}"));
                println!("gate ide-smoke: {} s", t.elapsed().as_secs());
                r
            }
            (v, _) => v,
        };
        // spec 004 FR6: a startup gate reported only (post-merge) fails the gate once the tests ran.
        let verdict = match (verdict, startup_failure) {
            (Ok(()), Some(e)) => Err(e),
            (v, _) => v,
        };
        // spec 004 FR16: the verdict, its counts and wall time, for `cargo xtask submit` to carry
        // to the lander's summary (target/landing-gate.txt, keyed by the toolchain's sources).
        if let Some(b) = &bin {
            let kind = match &fast_tier {
                Some(crate::fast_gate::Tier::Local { .. }) => "fast-local",
                Some(_) => "fast-core",
                None => "full",
            };
            record_landing_gate(b, &reports, &verdict, t_gate.elapsed().as_secs(), kind);
        }
        return verdict;
    }
    if !a.variant.is_empty() {
        if bin.is_none() {
            return Err("--variant needs slean (not --reference-only)".into());
        }
        let parse = |list: &[String]| -> Result<Vec<(String, String)>, String> {
            list.iter()
                .map(|kv| {
                    kv.split_once('=')
                        .map(|(k, v)| var(k, v))
                        .ok_or_else(|| format!("{kv:?}: expected KEY=VALUE"))
                })
                .collect()
        };
        // Both runs are fresh: what a variant changes (a native library next to the oleans,
        // say) is not part of the results' key.
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
            .to_string();
        let mut base = parse(&a.variant_base)?;
        base.push(var("SLEAN_ORACLE_RUN", &nonce));
        let mut extra = parse(&a.variant)?;
        extra.push(var("SLEAN_ORACLE_RUN", &nonce));
        let log = a.variant_log.as_ref().map(|v| {
            (
                v.clone(),
                work.join("logs").join(format!("variant-{nonce}-{v}.log")),
            )
        });
        if let Some((v, path)) = &log {
            std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
            let _ = std::fs::remove_file(path);
            extra.push(var("SLEAN_LOG", &format!("{v}={}", path.to_string_lossy())));
        }
        let label = a.variant.join(" ");
        let base_label = if a.variant_base.is_empty() {
            "default".to_string()
        } else {
            a.variant_base.join(" ")
        };
        let (total, _) = run_passes(
            &format!("Variant {label} against {base_label}"),
            "variant",
            vec![
                (base_label.replace([' ', '/'], "_"), base),
                (label.replace([' ', '/'], "_"), extra),
            ],
        )?;
        let mut silent = false;
        if let Some((v, path)) = &log {
            let text = std::fs::read_to_string(path).unwrap_or_default();
            let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
            let ok = |l: &str| l.ends_with("functions)");
            let good = lines.iter().filter(|l| ok(l)).count();
            let other: Vec<&&str> = lines.iter().filter(|l| !ok(l)).collect();
            println!(
                "\n{v} ({}): {} line(s), {good} success(es), {} other",
                path.display(),
                lines.len(),
                other.len()
            );
            for l in other.iter().take(a.details) {
                println!("  {l}");
            }
            silent = good == 0;
        }
        return if total > 0 {
            Err(format!("{total} regression(s) with {label}"))
        } else if silent {
            Err(format!(
                "the variant logged no success in {}: it may have done nothing",
                a.variant_log.as_deref().unwrap_or_default()
            ))
        } else {
            Ok(())
        };
    }
    if let Some(n) = a.repeat {
        let mut failed: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        for i in 0..n {
            let mut extra: Vec<(String, String)> = vec![];
            extra.push((
                "SLEAN_ORACLE_RUN".to_string(),
                format!("repeat-{}-{i}", std::process::id()),
            ));
            let ctx = make_ctx(extra)?;
            let report = run::run(&ctx, corpus.as_ref(), &opts, &modes)?;
            let bad: Vec<_> = report
                .results
                .iter()
                .filter(|r| !matches!(r.status, slean_oracle::corpus::Status::Pass))
                .collect();
            for r in &bad {
                failed
                    .entry(r.id.clone())
                    .or_default()
                    .push(format!("{:?}", r.status).to_lowercase());
            }
            println!(
                "repeat {}/{n}: {} item(s), {} not passing",
                i + 1,
                report.results.len(),
                bad.len()
            );
        }
        for (id, how) in &failed {
            println!("{id}: failed {}/{n} ({})", how.len(), how.join(", "));
        }
        return if failed.is_empty() {
            println!("every item passed all {n} runs");
            Ok(())
        } else {
            Err(format!(
                "{} item(s) failed in some of {n} runs",
                failed.len()
            ))
        };
    }
    let ctx = make_ctx(vec![])?;
    let report = run::run(&ctx, corpus.as_ref(), &opts, &modes)?;
    let latest = work
        .join("reports")
        .join(format!("{}-latest.json", corpus.name()));
    if !a.no_latest {
        report.write(&latest)?;
    }
    if let Some(p) = &a.json {
        report.write(p)?;
    }
    println!("{}", report.summary(a.details));
    if corpus.name() == "heartbeats" {
        println!(
            "{}",
            slean_oracle::corpora::heartbeats::aggregate(&report.results)
        );
    }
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
    match (a.strict, &a.baseline) {
        (true, _) => report.strict_verdict(),
        (false, Some(_)) => Ok(()),
        (false, None) => report.verdict(),
    }
}

/// The Mathlib canary's file (spec 040 FR23).
pub const CANARY_FILE: &str = "engines/slean-oracle/data/mathlib-canary.txt";

/// The modules of the canary file: one per line, `#` comments and blank lines skipped.
pub fn canary_modules(text: &str) -> Vec<String> {
    // The file merges by union (two pushes can append the same module): each module once.
    let mut seen = std::collections::BTreeSet::new();
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .filter(|l| seen.insert(l.to_string()))
        .map(str::to_string)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR58: files older than the age limit go; younger ones stay unless the directory
    /// is over its size budget, oldest first, and a file younger than ten minutes always stays
    /// (positive control: under the budget a 30-minute-old file stays).
    #[test]
    fn old_files_are_pruned_and_young_ones_kept() {
        let dir = std::env::temp_dir().join(format!("slean-prune-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let now = std::time::SystemTime::now();
        let make = |name: &str, age_s: u64| {
            let p = dir.join(name);
            std::fs::write(&p, "parts").unwrap();
            let f = std::fs::File::options().write(true).open(&p).unwrap();
            f.set_modified(now - std::time::Duration::from_secs(age_s))
                .unwrap();
        };
        make("old.olean", 3 * 3600);
        make("mid.olean", 1800);
        make("young.olean", 60);
        let two_hours = std::time::Duration::from_secs(2 * 3600);
        assert_eq!(prune_dir(&dir, two_hours, 1 << 30), (1, 5));
        assert!(!dir.join("old.olean").exists());
        assert!(dir.join("mid.olean").exists() && dir.join("young.olean").exists());
        // Over budget: the oldest goes, a file younger than ten minutes never does.
        assert_eq!(prune_dir(&dir, two_hours, 1), (1, 5));
        assert!(!dir.join("mid.olean").exists() && dir.join("young.olean").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR29: a corpus's run tree is locked while a run uses it; a second lock of it
    /// spec 040 FR29: Lean's tests refuse a niceness above 3 (async_systems_info sets priority
    /// 3); the niceness is read from /proc's stat line, whose command name may hold spaces.
    #[test]
    fn the_niceness_is_read_from_proc_stat() {
        let line =
            "4242 (xtask (a b)) S 1 4242 4242 0 -1 4194304 100 0 0 0 5 1 0 0 20 10 3 0 77 1 2";
        assert_eq!(niceness_of(line), Some(10));
        let own = std::fs::read_to_string("/proc/self/stat").unwrap();
        assert!(niceness_of(&own).is_some());
    }

    /// would wait, and the lock goes with the run.
    #[test]
    fn a_second_corpus_run_waits_for_the_first() {
        let dir = std::env::temp_dir().join(format!("slean-corpus-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let first = lock_corpus(&dir, "lean-tests").unwrap();
        let other = std::fs::OpenOptions::new()
            .write(true)
            .open(dir.join("runs/lean-tests.lock"))
            .unwrap();
        assert!(matches!(
            other.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        drop(first);
        // A process another test forks in this window holds a copy of the lock's descriptor
        // until its exec closes it (O_CLOEXEC), so the release can take a moment under the suite's
        // load (IR, Dec 12: one failure in a full parallel run): wait for it, boundedly.
        let mut released = other.try_lock().is_ok();
        for _ in 0..100 {
            if released {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
            released = other.try_lock().is_ok();
        }
        assert!(released, "the lock goes with the run");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR23: the canary is the file's modules, without its comments; the committed
    /// file holds this morning's regressions.
    #[test]
    fn the_canary_lists_the_modules_that_caught_regressions() {
        assert_eq!(
            canary_modules("# why\nMathlib.A\n\n  Mathlib.B.C \n# more\n"),
            vec!["Mathlib.A", "Mathlib.B.C"]
        );
        // The file merges by union: a module two pushes both appended runs once.
        assert_eq!(
            canary_modules("Mathlib.A\nMathlib.B\nMathlib.A\n"),
            vec!["Mathlib.A", "Mathlib.B"]
        );
        let text = std::fs::read_to_string(repo_root().join(CANARY_FILE)).unwrap();
        let mods = canary_modules(&text);
        assert!(mods.len() >= 60, "{} modules", mods.len());
        assert!(mods.iter().all(|m| m.starts_with("Mathlib.")));
        assert!(mods.contains(&"Mathlib.Algebra.Order.Floor.Defs".to_string()));
    }
}

/// spec 004 FR16: records a landing gate's verdict for `cargo xtask submit` (target/landing-gate.txt
/// in the tree: the toolchain's source key, PASS or FAIL, the plain pass's counts and the gate's
/// wall time), which carries it to the lander's summary.
fn record_landing_gate(
    bin: &std::path::Path,
    reports: &[(String, slean_oracle::report::Report)],
    verdict: &Result<(), String>,
    wall_s: u64,
    kind: &str,
) {
    let source = bin
        .parent()
        .and_then(|b| b.parent())
        .and_then(|tc| std::fs::read_to_string(tc.join(crate::util::BUILD_STAMP)).ok())
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .and_then(|v| v["source"].as_str().map(String::from))
        .unwrap_or_default();
    let (mut pass, mut fail, mut other) = (0, 0, 0);
    if let Some((_, r)) = reports
        .iter()
        .find(|(l, _)| l == "plain")
        .or(reports.first())
    {
        for x in &r.results {
            match x.status {
                Status::Pass => pass += 1,
                Status::Fail => fail += 1,
                _ => other += 1,
            }
        }
    }
    let unix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let line = format!(
        "source={source} verdict={} gate={kind} pass={pass} fail={fail} other={other} wall_s={wall_s} unix={unix}\n",
        if verdict.is_ok() { "PASS" } else { "FAIL" }
    );
    let path = crate::util::repo_root().join("target/landing-gate.txt");
    let _ = std::fs::write(path, &line);
    // Per machine, by source key: agents gate in one worktree and submit from another.
    if let Some(home) = std::env::var_os("HOME") {
        let dir = std::path::PathBuf::from(home).join(".cache/slean/landing-gates");
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(dir.join(format!("{source}.txt")), &line);
    }
}

/// spec 040 FR59: the Lean version a `lean --version` output names (`Lean (version 4.36.0, …`).
pub fn version_in(output: &str) -> Option<String> {
    let rest = output.split("version ").nth(1)?;
    let v: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '.' || *c == '-')
        .collect();
    v.starts_with(|c: char| c.is_ascii_digit()).then_some(v)
}

/// spec 040 FR59: refuses a slean whose `--version` names another Lean version than the
/// run's (an output naming no Lean version slean knows passes: older or wrapped binaries).
pub fn slean_version_matches(reported: Option<&str>, expected: &str) -> Result<(), String> {
    let Some(v) = reported else {
        return Ok(());
    };
    let Ok(exp) = crate::lean_src::source_tarball_for(expected) else {
        return Ok(());
    };
    match crate::lean_src::source_tarball_for(v) {
        Ok(got) if got.version == exp.version => Ok(()),
        // Not a Lean version slean knows (another tool's own version): nothing to compare.
        Err(_) => Ok(()),
        Ok(_) => Err(format!(
            "oracle: the slean under test reports Lean {v}, but the run compares against Lean {}",
            exp.version
        )),
    }
}

fn check_slean_version(bin: &std::path::Path, expected: &str) -> Result<(), String> {
    let Ok(o) = std::process::Command::new(bin).arg("--version").output() else {
        return Ok(());
    };
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    slean_version_matches(version_in(&text).as_deref(), expected)
        .map_err(|e| format!("{e} ({})", bin.display()))
}

#[cfg(test)]
mod version_tests {
    use super::*;

    /// spec 040 FR59: a slean of another Lean version than the run's is refused (positive
    /// controls: the same version, and an output naming none, pass).
    #[test]
    fn a_slean_of_another_version_is_refused() {
        let out = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b, Release)\n";
        assert_eq!(version_in(out).as_deref(), Some("4.36.0"));
        let e = slean_version_matches(Some("4.36.0"), "4.37.0").unwrap_err();
        assert!(
            e.contains("reports Lean 4.36.0") && e.contains("4.37"),
            "{e}"
        );
        assert_eq!(slean_version_matches(Some("4.36.0"), "4.36.0"), Ok(()));
        assert_eq!(slean_version_matches(None, "4.37.0"), Ok(()));
        assert_eq!(slean_version_matches(Some("0.1.0"), "4.37.0"), Ok(()));
        assert_eq!(version_in("no version here"), None);
    }
}

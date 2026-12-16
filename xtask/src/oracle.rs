//! `cargo xtask oracle`: run the reference Lean (v4.36.0) and slean on a corpus and compare
//! them (see the slean-oracle crate).

use clap::Parser;
use slean_oracle::corpora::{self, Options};
use slean_oracle::corpus::{Ctx, Mode, Status};
use slean_oracle::report::Report;
use slean_oracle::slean::Slean;
use slean_oracle::toolchain::Reference;
use slean_oracle::{fetch, process, run};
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
    /// Only the Mathlib canary (`crates/slean-oracle/data/mathlib-canary.txt`): modules that caught
    /// regressions (spec 040 FR23), with `mathlib-modules`.
    #[arg(long)]
    canary: bool,
    /// Don't write `<corpus>-latest.json` (runs that are not the corpus's latest state, such as
    /// `xtask corpus bisect`'s).
    #[arg(long)]
    no_latest: bool,
    /// Skip items whose id contains one of these substrings.
    #[arg(long)]
    exclude: Vec<String>,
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
    /// With --landing-gate: a failing startup gate is reported and fails the gate once the tests
    /// have run, instead of stopping it first (post-merge, spec 004 FR6: a startup regression must
    /// not hide the tests' verdict).
    #[arg(long)]
    startup_report_only: bool,
    /// Only the tests that reach these Lean modules (comma-separated; a trailing `*` matches a
    /// prefix), from the coverage index that `cargo xtask oracle coverage` builds.
    #[arg(long)]
    affected: Option<String>,
    /// Only the tests that reach the Lean modules named in the comments of the Rust files
    /// changed since this revision (e.g. origin/main), from the coverage index.
    #[arg(long)]
    affected_by: Option<String>,
    /// With --affected/--affected-by: at most this many tests, those reaching the most of the
    /// modules' functions (default 300). The landing gate's check pass takes 20 by default, those
    /// with the most coverage per second of the plain pass's run time.
    #[arg(long)]
    affected_max: Option<usize>,
    /// `coverage`: the corpus to run with the coverage build (default lean-tests).
    #[arg(long)]
    coverage_corpus: Option<String>,
    /// `coverage`: the coverage build's object directory (default target/slean-coverage/obj).
    #[arg(long)]
    coverage_obj: Option<PathBuf>,
    /// `coverage`: build the index from the coverage files of an earlier run of the same binary,
    /// without running the tests again.
    #[arg(long)]
    index_only: bool,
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
    /// Every item must pass: one that fails, declines, times out or errors fails the run (spec
    /// 040 FR20; batch-check and the nightly run Mathlib with it). Without it, only cross-check
    /// mismatches and `--baseline` regressions do.
    #[arg(long)]
    strict: bool,
    /// Import images (lean-patches/0040): one run with images off, one saving every import's
    /// image to a fresh directory, one loading them from it; each compared with the reference
    /// and with the images-off run.
    #[arg(long)]
    images: bool,
    /// A variant of slean's environment (`KEY=VALUE`, repeatable; e.g. `SLEAN_JIT=1`): one run
    /// with the default environment, one with the variant, each compared with the reference,
    /// and the variant's regressions against the default fail the run.
    #[arg(long)]
    variant: Vec<String>,
    /// The baseline's environment for `--variant` (`KEY=VALUE`, repeatable; default: none),
    /// e.g. `--variant-base SLEAN_OFF=aot --variant SLEAN_OFF=`.
    #[arg(long)]
    variant_base: Vec<String>,
    /// A log the variant writes, by its `SLEAN_LOG` area (e.g. `jit`, `aot`; spec 007 FR4): the
    /// variant run gets `SLEAN_LOG=<area>=<a fresh file>`, and the run fails when the variant
    /// logged no success (`… functions)` for the JIT, `slean: loaded …` for AOT
    /// libraries), so a variant that silently did nothing cannot pass.
    #[arg(long)]
    variant_log: Option<String>,
    /// `port-progress`: count ports begun at or after this time (unix seconds) in the
    /// per-agent porting rate (default: 24 hours ago).
    #[arg(long)]
    rate_since: Option<i64>,
    /// Only run the reference (and check it against the corpus's own expectations).
    #[arg(long)]
    reference_only: bool,
    /// Do not run the reference kernel on kernel items.
    #[arg(long)]
    no_reference_kernel: bool,
    /// Olean-check items (the `lean-core` and `mathlib` corpora): slean's side runs its own
    /// `leanchecker --fresh <root>`, compared with the reference's by exit code and output (spec
    /// 040 FR51), instead of `slean check --olean`.
    #[arg(long)]
    olean_leanchecker: bool,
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

/// Refuses a slean toolchain assembled under this repository's `target/` (by `cargo xtask
/// slean`) whose lean-patches set is not the tree's (spec 031 FR16): its Lean would lack what
/// the tree's Rust expects, and every affected test would fail for that reason alone.
fn check_slean_toolchain(
    bin: &std::path::Path,
    _minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let Some(dir) = bin.parent().and_then(|b| b.parent()) else {
        return Ok(());
    };
    let dir = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let target = std::fs::canonicalize(crate::util::repo_root().join("target")).unwrap_or_default();
    if !dir.starts_with(&target) || !dir.join("bin").join("lake").exists() {
        return Ok(());
    }
    // spec 040 FR19: built by the last `cargo xtask slean`, which succeeded, from the tree's
    // sources.
    crate::util::check_build_stamp(&dir, &crate::util::source_key(&crate::util::repo_root())?)
}

pub fn build_slean() -> Result<PathBuf, String> {
    // spec 040 FR1: a run without --slean tests the toolchain the gate tests (`cargo xtask
    // slean`). A plain `cargo build -p slean-cli` links no Lean library (its build script needs
    // SLEAN_INTERNAL_LINK_ARGS), so it failed on undefined symbols (perf-snapshot, Dec 12).
    crate::stdlib::build_slean(std::iter::empty())?;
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

/// spec 040 FR56: prunes the oracle's import image directory: every file older than `max_age`
/// goes (an image of an old binary is never read again), then the oldest others while the
/// directory holds more than `max_bytes`, sparing anything younger than `MIN_PRUNE_AGE` (a save
/// in flight writes and renames its own files). Returns the files removed and their bytes.
/// (The coordinator, Dec 13: workers' image directories had grown to 20–32 GB.)
fn prune_images(
    dir: &std::path::Path,
    max_age: std::time::Duration,
    max_bytes: u64,
) -> (usize, u64) {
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

/// The youngest image file [`prune_images`] may remove.
const MIN_PRUNE_AGE: std::time::Duration = std::time::Duration::from_secs(600);

/// The environment of `--images`' saving or loading pass (spec 040 FR17) whose cache home is
/// `cache_home` (its image cache its own, [`crate::util::cache_home_owning`]): images always, and saved in the process (`SLEAN_DEBUG=image-sync`), so that a saving
/// process's image is on disk when it exits (runtime, Dec 13: images are otherwise written by a
/// background child about 1.5 s after the importing process exits, and the loading pass could
/// miss them).
fn image_pass_env(pass: &str, cache_home: &str, nonce: &str) -> Vec<(String, String)> {
    [
        ("SLEAN_IMAGES", "always".to_string()),
        ("SLEAN_DEBUG", "image-sync".to_string()),
        ("XDG_CACHE_HOME", cache_home.to_string()),
        ("SLEAN_IMAGE_PASS", format!("{pass}-{nonce}")),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_string(), v))
    .collect()
}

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

/// A work directory of its own next to the shared one (`<shared>/../<name>`), its sources,
/// toolchains, tools and result cache shared read-mostly through symlinks, its run trees its own:
/// for a run beside others of the same corpus (spec 040 FR29: Lean's tests run in place).
pub fn isolated_work(name: &str) -> Result<PathBuf, String> {
    let shared = work_dir(None);
    let work = shared.with_file_name(name);
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    for d in ["src", "toolchains", "tools", "cache"] {
        if !work.join(d).exists() && shared.join(d).exists() {
            crate::util::symlink_any(&shared.join(d), &work.join(d))
                .map_err(|e| format!("{}: {e}", work.join(d).display()))?;
        }
    }
    Ok(work)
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

/// One run of a corpus among several (`--images`, `--variant`): its label, the variables added
/// to slean's environment, and a log variable given one file per item (its directory).
type Pass = (String, Vec<(String, String)>, Option<(String, PathBuf)>);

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
    if let Some(k) = &a.keep_outputs {
        std::fs::create_dir_all(k).map_err(|e| e.to_string())?;
    }
    let minor = match a.lean_version.as_deref() {
        Some(v) => slean_version::LeanMinor::parse(v)?,
        None => slean_version::LeanMinor::V4_36,
    };
    if !minor.is_default() {
        if a.corpus == "lean-tests" {
            a.corpus = format!("lean-tests-{}", minor.minor_str());
        } else if a.corpus == "lean-tests-smoke" {
            a.corpus = format!("lean-tests-smoke-{}", minor.minor_str());
        }
        if a.reference.is_none() {
            // The version's first installed elan toolchain (v4.37.0, else v4.37.0-rc2 …).
            let home = std::env::var_os("HOME").unwrap_or_default();
            let toolchains = PathBuf::from(home).join(".elan/toolchains");
            let elan_tc = minor
                .elan_toolchain_dirs()
                .iter()
                .map(|d| toolchains.join(d))
                .find(|p| p.exists())
                .unwrap_or_else(|| {
                    toolchains.join(format!(
                        "leanprover--lean4---v{}",
                        minor.default_version_str()
                    ))
                });
            a.reference = Some(elan_tc);
            a.allow_other_reference = true;
        }
        if a.slean.is_none() && !a.reference_only {
            let tc = format!("target/slean-toolchain-{}", minor.minor_str());
            let tc_lean = repo_root().join(&tc).join("bin/lean");
            if !tc_lean.exists() {
                // spec 040 FR59: never the default version's slean against this version's
                // reference (tactics, Dec 15: a failed 4.37 build left 4.36 tested silently).
                return Err(format!(
                    "oracle: --lean-version {v}: no slean toolchain for it at {tc} (build it with `cargo xtask slean --lean-version {v}`, or name one with --slean)",
                    v = minor.default_version_str()
                ));
            }
            a.slean = Some(tc_lean);
        }
    }
    // spec 040 FR59: the slean under test is of the version the run compares against.
    if let Some(s) = &a.slean {
        check_slean_version(s, minor)?;
    }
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
    if a.corpus == "port-progress" {
        // The share of Lean's implementation that slean replaced with Rust.
        let src = work.join("src").join("lean4");
        fetch::git_checkout(
            corpora::lean_tests::URL,
            corpora::lean_tests::REV,
            &src,
            &work.join("logs"),
        )?;
        let sizes = slean_oracle::porting::implementation_modules(&src.join("src"))?;
        let bin = match a.slean.clone() {
            Some(p) => p,
            None => build_slean()?,
        };
        let p = slean_oracle::porting::progress_of(&sizes, &bin)?;
        println!("{}", slean_oracle::porting::table(&p));
        // The porting rate per agent: ports begun since `--rate-since` (default: 24 hours ago).
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs() as i64)
            .unwrap_or(0);
        let since = a.rate_since.unwrap_or(now - 24 * 3600);
        let entries = slean_oracle::porting::port_entries(&bin)?;
        let modules: Vec<String> = entries
            .iter()
            .filter(|e| e.switchable())
            .map(|e| e.module.clone())
            .collect();
        let starts = slean_oracle::porting::port_start_times(&repo_root(), &modules);
        let rates = slean_oracle::porting::owner_rates(
            &sizes,
            &entries,
            &starts,
            &|m| crate::porting::owner(m).to_string(),
            since,
            now,
        );
        println!(
            "Porting rate by agent (a port counts from the first commit naming its module; partial ports by their share of real entry points; {:.1} hours):\n\n{}",
            (now - since) as f64 / 3600.0,
            slean_oracle::porting::rate_table(&rates, &format!("unix {since}"))
        );
        return Ok(());
    }
    let corpus_name = if a.corpus == "coverage" {
        a.coverage_corpus.as_deref().unwrap_or("lean-tests")
    } else {
        a.corpus.as_str()
    };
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
                check_slean_toolchain(&p, minor)?;
                p
            }
            None => build_slean()?,
        })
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
    // Coverage selection: the tests the coverage index says reach the modules matching
    // `patterns`, with a line describing the selection.
    let select =
        |patterns: &[String]| -> Result<(std::collections::BTreeSet<String>, String), String> {
            let index = slean_oracle::coverage::Index::load(&work)?;
            let sel = index.select(patterns, a.affected_max.unwrap_or(300));
            if sel.modules.is_empty() {
                return Err(format!(
                    "no module of the coverage index matches {}",
                    patterns.join(", ")
                ));
            }
            let matched = &sel.modules;
            let shown: Vec<&str> = matched.iter().take(12).map(|s| s.as_str()).collect();
            let capped = if sel.reaching > sel.tests.len() {
                format!(
                    " (the {} of their {} tests that reach the most of their functions: --affected-max)",
                    sel.tests.len(),
                    sel.reaching
                )
            } else {
                String::new()
            };
            Ok((
                sel.tests.clone(),
                format!(
                    "coverage selection (index of unix {}, {} tests, binary {}): the tests reaching {}{}{capped}",
                    index.created,
                    index.test_ids.len(),
                    &index.binary[..index.binary.len().min(12)],
                    shown.join(", "),
                    if matched.len() > shown.len() {
                        format!(" and {} more modules", matched.len() - shown.len())
                    } else {
                        String::new()
                    }
                ),
            ))
        };
    // `--affected` / `--affected-by`: only the tests the coverage index says reach the modules.
    let mut patterns: Vec<String> = a
        .affected
        .iter()
        .flat_map(|l| l.split(','))
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    if let Some(rev) = &a.affected_by {
        let named = slean_oracle::coverage::modules_changed_since(&repo_root(), rev)?;
        if named.is_empty() && patterns.is_empty() {
            return Err(format!(
                "--affected-by {rev}: the Rust files changed since {rev} name no Lean source file (a port's comment names it, e.g. Lean/Meta/InferType.lean)"
            ));
        }
        patterns.extend(named);
    }
    // The landing gate selects only its check pass (spec 004 FR2); its plain pass runs the
    // whole corpus.
    let affected = if patterns.is_empty() || a.landing_gate {
        None
    } else {
        Some(select(&patterns)?)
    };
    let opts = Options {
        full: a.full,
        filter: a.filter.clone(),
        exclude: a.exclude.clone(),
        busy_ok: a.busy_ok,
        affected,
    };
    // spec 040 FR56: the image directory stays bounded: two hours, 8 GB.
    let (pruned, freed) = prune_images(
        &slean_config::cache_dir_in(&oracle_cache_home(&work), "images"),
        std::time::Duration::from_secs(2 * 3600),
        8 << 30,
    );
    if pruned > 0 {
        eprintln!(
            "oracle: pruned {pruned} import image file(s), {} MB",
            freed >> 20
        );
    }
    // spec 040 FR58: the kept `.olean` parts stay bounded: a week (an item whose part was pruned
    // runs both sides again once, keeping them anew).
    if let Ok(rd) = std::fs::read_dir(work.join("olean-store")) {
        for e in rd.flatten() {
            let _ = prune_images(
                &e.path(),
                std::time::Duration::from_secs(7 * 86400),
                u64::MAX,
            );
        }
    }
    // A context whose slean (if any) runs with `extra` added to its environment.
    let make_ctx = |extra: Vec<(String, String)>| -> Result<Ctx, String> {
        let slean = match &bin {
            Some(b) => {
                // spec 040 FR17: images on (slean's default) with the oracle's own image cache (its
                // own cache home, the user's other caches linked), unless the run sets its own
                // (`--images` passes, `--slean-env`).
                let mut all = [env.clone(), extra].concat();
                if !all.iter().any(|(k, _)| k == "XDG_CACHE_HOME") {
                    let home =
                        crate::util::cache_home_owning(&oracle_cache_home(&work), &["images"])?;
                    all.push((
                        "XDG_CACHE_HOME".to_string(),
                        home.to_string_lossy().to_string(),
                    ));
                }
                Some(Slean::with_env(b, all)?)
            }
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
            c.olean_leanchecker = a.olean_leanchecker;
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
        for (label, extra, item_logs) in passes {
            let mut ctx = make_ctx(extra)?;
            ctx.item_logs = item_logs;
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
        let fast_tier = (corpus.name() == "lean-tests"
            && !a.full_corpus
            && patterns.is_empty()
            && a.filter.is_empty())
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
        if let Some(b) = bin.as_ref().filter(|_| core) {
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
            println!("{}", crate::snapshot::gate(b)?);
        }
        // The fast gate's lean-tests: the tier's selection and the tests the coverage index
        // says reach the changed Lean modules.
        let fast_selection = match &fast_tier {
            Some(t) => {
                let costs = crate::fast_gate::read_costs(
                    &std::fs::read_to_string(
                        crate::util::repo_root().join(crate::fast_gate::COSTS_FILE),
                    )
                    .unwrap_or_default(),
                );
                let (mut sel, mut what) = crate::fast_gate::selection(t, &costs);
                let named = slean_oracle::coverage::modules_changed_since(
                    &crate::util::repo_root(),
                    "origin/main",
                )
                .unwrap_or_default();
                if !named.is_empty() {
                    match slean_oracle::coverage::Index::load(&work) {
                        Ok(index) => {
                            let c = index.select_cheap(&named, crate::fast_gate::COVERAGE_MAX, &costs);
                            what.push_str(&format!(
                                ", and {} of the {} tests reaching {}",
                                c.tests.len(),
                                c.reaching,
                                c.modules.join(", ")
                            ));
                            sel.extend(c.tests);
                        }
                        Err(_) => what.push_str(
                            " (no coverage index here: `cargo xtask oracle coverage` adds the tests reaching the changed modules)",
                        ),
                    }
                }
                Some((sel, what))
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
            affected: fast_selection.clone(),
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
            && patterns.is_empty()
            && let Some((_, plain)) = reports.iter().find(|(l, _)| l == "plain")
        {
            let extra = slean_oracle::gate::unexpected_declines(
                plain
                    .results
                    .iter()
                    .filter(|x| x.status == Status::Declined)
                    // spec 040 FR45: the kernel's deterministic timeouts are deferred by rule,
                    // as listed heartbeat differences are (spec 004 FR11).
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
                    affected: None,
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
        // spec 004 FR2: the whole lean-tests gate also runs the differential selftests (core,
        // abi, tactic, elab-decl: Rust twins against the compiled originals) with the gated
        // toolchain (the coordinator, Dec 12: the JIT default broke five core-selftest container
        // tests and no gate ran them).
        let verdict = match (verdict, &bin) {
            (Ok(()), Some(b))
                if corpus.name().starts_with("lean-tests") && patterns.is_empty() && core =>
            {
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
            (Ok(()), Some(b)) if corpus.name().starts_with("lean-tests") && patterns.is_empty() => {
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
    if a.corpus == "coverage" {
        // Lean's tests with the coverage build: which tests reach which modules.
        let Some(b) = &bin else {
            return Err(
                "coverage needs --slean: the coverage build's lean (target/slean-coverage-toolchain/bin/lean, from `cargo xtask slean --coverage`)"
                    .into(),
            );
        };
        let binary = slean_oracle::hash::file(b)?.hex();
        let runs = work.join("coverage").join("runs").join(&binary);
        let ids: Vec<String> = if a.index_only {
            // The items of the corpus, as prepared now.
            corpus
                .prepare(&make_ctx(vec![])?, &opts)?
                .items
                .into_iter()
                .map(|i| i.id)
                .collect()
        } else {
            let _ = std::fs::remove_dir_all(&runs);
            let mut ctx = make_ctx(vec![])?;
            ctx.coverage = Some(runs.clone());
            let r = run::run(&ctx, corpus.as_ref(), &opts, &modes)?;
            println!("coverage run: {}", r.summary(a.details));
            r.results.iter().map(|x| x.id.clone()).collect()
        };
        let obj = a
            .coverage_obj
            .clone()
            .unwrap_or_else(|| repo_root().join("target/slean-coverage/obj"));
        let lean_abs = b
            .canonicalize()
            .map_err(|e| format!("{}: {e}", b.display()))?;
        let lake = lean_abs.with_file_name("lake");
        let _ = std::fs::remove_dir_all(runs.join(slean_oracle::coverage::BASELINE));
        slean_oracle::coverage::baseline_runs(&runs, &lean_abs, &lake)?;
        let index = slean_oracle::coverage::build_index(&runs, &obj, &ids, corpus.name(), &binary)?;
        let path = slean_oracle::coverage::Index::path(&work);
        let json = serde_json::to_string(&index).map_err(|e| e.to_string())?;
        slean_oracle::cache::write_atomic(&path, json.as_bytes())?;
        let mut sizes: Vec<usize> = index.modules.values().map(|t| t.len()).collect();
        sizes.sort_unstable();
        let median = sizes.get(sizes.len() / 2).copied().unwrap_or(0);
        println!(
            "coverage index: {} (binary {}): {} of {} tests wrote coverage; {} modules reached; tests per module: median {median}, max {}",
            path.display(),
            &binary[..12],
            index.test_ids.len(),
            ids.len(),
            index.modules.len(),
            sizes.last().copied().unwrap_or(0)
        );
        if !index.without_coverage.is_empty() {
            println!(
                "tests without coverage ({}): {}",
                index.without_coverage.len(),
                index
                    .without_coverage
                    .iter()
                    .take(a.details)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
        return if index.test_ids.is_empty() {
            Err("no test wrote coverage: is --slean the coverage build?".into())
        } else {
            Ok(())
        };
    }
    if a.images {
        if bin.is_none() {
            return Err("--images needs slean (not --reference-only)".into());
        }
        // A fresh image directory per invocation; the pass variable (part of the key) keeps
        // the saving and loading runs from reusing each other's cached results, and the nonce
        // keeps a later invocation from reusing either.
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
            .to_string();
        let home =
            crate::util::cache_home_owning(&work.join("image-passes").join(&nonce), &["images"])?;
        let dir = slean_config::cache_dir_in(&home, "images");
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let dir_s = home.to_string_lossy().to_string();
        // Each item's slean processes log to a file of their own, so that every item whose
        // saving pass saved an image must hit it in the loading pass.
        let save_logs = dir.with_extension("save-logs");
        let hit_logs = dir.with_extension("hit-logs");
        for d in [&save_logs, &hit_logs] {
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        let log_area = "image".to_string();
        let passes = vec![
            ("off".to_string(), vec![var("SLEAN_IMAGES", "0")], None),
            (
                "save".to_string(),
                image_pass_env("save", &dir_s, &nonce),
                Some((log_area.clone(), save_logs.clone())),
            ),
            (
                "hit".to_string(),
                image_pass_env("hit", &dir_s, &nonce),
                Some((log_area.clone(), hit_logs.clone())),
            ),
        ];
        let (total, reports) = run_passes(
            &format!("Import images (directory {})", dir.display()),
            "images",
            passes,
        )?;
        let images = std::fs::read_dir(&dir).map(|d| d.count()).unwrap_or(0);
        // Per item (spec 040 FR17): a loading-pass miss on the key the saving pass saved is an
        // eviction at the cache's size cap; a miss on another key, or a rejection, is a failure.
        let (mut saves, mut hits, mut evicted) = (0, 0, 0);
        let mut unhit = vec![];
        for x in &reports[2].1.results {
            let key = format!("{}.log", slean_oracle::coverage::item_key(&x.id));
            let read = |p: std::path::PathBuf| std::fs::read_to_string(p).unwrap_or_default();
            let o = slean_oracle::slean::image_outcome(
                &read(save_logs.join(&key)),
                &read(hit_logs.join(&key)),
            );
            saves += o.saved;
            hits += o.hits;
            evicted += o.evicted;
            if o.hits == 0
                && let Some(p) = o.problem
            {
                unhit.push(format!("{}: saved {}, then {p}", x.id, o.saved));
            }
        }
        println!(
            "\n{images} file(s) in the image directory; saving pass: {saves} image(s) saved; loading pass: {hits} hit(s), {evicted} miss(es) on an image evicted at the cache's size cap (SLEAN_LOG=image, one file per item)"
        );
        for u in unhit.iter().take(a.details.max(10)) {
            println!("images: no hit after a save: {u}");
        }
        return if total > 0 {
            Err(format!("{total} regression(s) with import images"))
        } else if images == 0 || saves == 0 {
            Err("the saving pass wrote no image: the image passes checked nothing".into())
        } else if hits == 0 {
            Err("the loading pass hit no image: it checked nothing".into())
        } else if !unhit.is_empty() {
            Err(format!(
                "{} item(s) saved an image and did not hit it when run again (not an eviction)",
                unhit.len()
            ))
        } else {
            Ok(())
        };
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
                (base_label.replace([' ', '/'], "_"), base, None),
                (label.replace([' ', '/'], "_"), extra, None),
            ],
        )?;
        let mut silent = false;
        if let Some((v, path)) = &log {
            let text = std::fs::read_to_string(path).unwrap_or_default();
            let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
            let ok = |l: &str| l.ends_with("functions)") || l.starts_with("slean: loaded");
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
    if a.strict {
        report.strict_verdict()?;
    }
    Ok(())
}

/// The Mathlib canary's file (spec 040 FR23).
pub const CANARY_FILE: &str = "crates/slean-oracle/data/mathlib-canary.txt";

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

    /// spec 040 FR56: image files older than the age limit go; younger ones stay unless the
    /// directory is over its size budget, oldest first, and a file younger than ten minutes always
    /// stays (positive control: under the budget a 30-minute-old file stays).
    #[test]
    fn old_images_are_pruned_and_young_ones_kept() {
        let dir = std::env::temp_dir().join(format!("slean-prune-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let now = std::time::SystemTime::now();
        let make = |name: &str, age_s: u64| {
            let p = dir.join(name);
            std::fs::write(&p, "image").unwrap();
            let f = std::fs::File::options().write(true).open(&p).unwrap();
            f.set_modified(now - std::time::Duration::from_secs(age_s))
                .unwrap();
        };
        make("old.img", 3 * 3600);
        make("mid.img", 1800);
        make("young.img", 60);
        let two_hours = std::time::Duration::from_secs(2 * 3600);
        assert_eq!(prune_images(&dir, two_hours, 1 << 30), (1, 5));
        assert!(!dir.join("old.img").exists());
        assert!(dir.join("mid.img").exists() && dir.join("young.img").exists());
        // Over budget: the oldest goes, a file younger than ten minutes never does.
        assert_eq!(prune_images(&dir, two_hours, 1), (1, 5));
        assert!(!dir.join("mid.img").exists() && dir.join("young.img").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR17: both `--images` passes always use images and save in the process
    /// (`SLEAN_DEBUG=image-sync`: a background save could land after its process exits and the
    /// loading pass miss it), each with a pass name of its own.
    #[test]
    fn image_passes_save_in_the_process() {
        let has =
            |e: &[(String, String)], k: &str, v: &str| e.iter().any(|(a, b)| a == k && b == v);
        let save = image_pass_env("save", "/tmp/img", "7");
        let hit = image_pass_env("hit", "/tmp/img", "7");
        for e in [&save, &hit] {
            assert!(has(e, "SLEAN_DEBUG", "image-sync"));
            assert!(has(e, "SLEAN_IMAGES", "always"));
            assert!(has(e, "XDG_CACHE_HOME", "/tmp/img"));
        }
        assert!(has(&save, "SLEAN_IMAGE_PASS", "save-7") && has(&hit, "SLEAN_IMAGE_PASS", "hit-7"));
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

/// spec 040 FR17: the oracle's cache home in its work directory `work`: its image cache its own,
/// the user's other caches linked ([`crate::util::cache_home_owning`]).
fn oracle_cache_home(work: &std::path::Path) -> std::path::PathBuf {
    work.join("cache-home")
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

/// spec 040 FR59: refuses a slean whose `--version` names another Lean minor version than the
/// run's (an output naming no Lean version slean knows passes: older or wrapped binaries).
pub fn slean_version_matches(
    reported: Option<&str>,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let Some(v) = reported else {
        return Ok(());
    };
    match slean_version::LeanMinor::parse(v) {
        Ok(m) if m == minor => Ok(()),
        // Not a Lean version slean knows (another tool's own version): nothing to compare.
        Err(_) => Ok(()),
        Ok(_) => Err(format!(
            "oracle: the slean under test reports Lean {v}, but the run compares against Lean {}",
            minor.default_version_str()
        )),
    }
}

fn check_slean_version(
    bin: &std::path::Path,
    minor: slean_version::LeanMinor,
) -> Result<(), String> {
    let Ok(o) = std::process::Command::new(bin).arg("--version").output() else {
        return Ok(());
    };
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    slean_version_matches(version_in(&text).as_deref(), minor)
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
        let v437 = slean_version::LeanMinor::parse("4.37.0").unwrap();
        let v436 = slean_version::LeanMinor::parse("4.36.0").unwrap();
        let e = slean_version_matches(Some("4.36.0"), v437).unwrap_err();
        assert!(
            e.contains("reports Lean 4.36.0") && e.contains("4.37"),
            "{e}"
        );
        assert_eq!(slean_version_matches(Some("4.36.0"), v436), Ok(()));
        assert_eq!(slean_version_matches(None, v437), Ok(()));
        assert_eq!(slean_version_matches(Some("0.1.0"), v437), Ok(()));
        assert_eq!(version_in("no version here"), None);
    }
}

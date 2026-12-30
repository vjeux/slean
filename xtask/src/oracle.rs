//! `cargo xtask oracle`: run the reference Lean (v4.36.0) and slean on a corpus and compare
//! them (see the slean-oracle crate).

use clap::Parser;
use slean_oracle::corpora::{self, Options};
use slean_oracle::corpus::{Ctx, Mode, Status};
use slean_oracle::machine::cpus;
use slean_oracle::report::Report;
use slean_oracle::room::{AtOnce, GIB};
use slean_oracle::slean::Slean;
use slean_oracle::toolchain::Reference;
use slean_oracle::{process, repo_root, run};
use std::path::PathBuf;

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
    /// The files of `diff` and `diff-builds`, the modules of `calls`; for `decide-runs` the directory of the modules that are checked in Mathlib's place,
    /// and those of their imports.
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
    /// Also items that need large downloads or long builds (the arena's real-world projects), or long runs (`heartbeats`:
    /// every file of Lean's tests/elab, spec 040 FR115).
    #[arg(long)]
    full: bool,
    /// Parallel jobs (default: the number of CPUs; half of them for `heartbeats`, whose
    /// per-command heartbeats depend on task timing).
    #[arg(long, short)]
    jobs: Option<usize>,
    /// Run timing-sensitive corpora (`heartbeats`) even when the machine is busy at the start.
    #[arg(long)]
    busy_ok: bool,
    /// The slean binary to check, or the archive of its toolchain (default: build `slean` in release mode and use it).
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
    /// After so many minutes start no other item, and say what was found so far (spec 040 FR137): the rest are reported not run, and fail the run.
    #[arg(long)]
    minutes: Option<u64>,
    /// Every item must pass: one that declines fails the run too (spec 040 FR20). Without it, one that fails, times out or
    /// errors does, and with `--baseline` only one that is new or passed there.
    #[arg(long)]
    strict: bool,
    /// The run fails, too, when an item takes too many user-space instructions more than its line in perf/instructions.tsv,
    /// or is long and has none (spec 040 FR101; lean-tests and mathlib-modules).
    #[arg(long)]
    costs: bool,
    /// Writes the lines of this corpus's long items in perf/instructions.tsv.
    #[arg(long, conflicts_with = "costs")]
    write_costs: bool,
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
    /// The reference toolchain directory, or its archive (default: elan's leanprover/lean4:v4.36.0).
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
    /// Fixed PRNG seed for `soundness-fuzz`, `ir-fuzz`, `elab-fuzz`, `match-fuzz`, `meta-fuzz`, `goal-fuzz` and `calls` (default deterministic seed; printed on
    /// failure); `kernel-fuzz`, `kernel-rules`, `export-fuzz`, `checker-fuzz` and `decide-runs`: the first case (default: 1).
    #[arg(long)]
    seed: Option<u64>,
    /// Number of random programs to generate for `ir-fuzz` (default: 20), of cases of each family for
    /// `kernel-fuzz` (default: 1000) and `kernel-rules` (default: 2000), of `export-fuzz` (default: 300), of groups for `checker-fuzz` (default: 200), of environments for `decide-runs` (default: 2000), or of calls a function gets from `calls` for
    /// each type (default: 60).
    #[arg(long)]
    cases: Option<usize>,
    /// `ports`: this one call alone, as a difference names it (`[close Nat] Lean.Elab.Mutual.addPreDefsFromUnary #82`), by sixty programs with threads
    /// and sixty without: how often Lean's code and the function give which answer. (`--cases` as in the run that names it.)
    #[arg(long)]
    call: Option<String>,
    /// `ir-fuzz`: every program of this family (its number, from 0), not of each by turns.
    #[arg(long)]
    family: Option<usize>,
    /// How many failures of each kind to explain.
    #[arg(long, default_value_t = 20)]
    details: usize,
}

/// What `oracle calls` and `oracle ports` call, for the `types` in turn: the functions below `modules`, if the
/// command names no others, and `calls` of each.
fn library_calls(
    a: &OracleArgs,
    modules: &str,
    types: [&str; 2],
    calls: usize,
) -> slean_oracle::calls::Options {
    slean_oracle::calls::Options {
        modules: match a.files.first() {
            Some(m) => m.display().to_string(),
            None => modules.into(),
        },
        filter: a.filter.first().cloned().unwrap_or_default(),
        types: types.map(String::from).to_vec(),
        calls: a.cases.unwrap_or(calls),
        seed: a.seed.unwrap_or(0),
        jobs: AtOnce::of(a.jobs, 2 * GIB).at_most(100),
        rerun: a.rerun,
        whole: a.filter.is_empty()
            && a.cases.is_none()
            && a.seed.is_none()
            && a.slean_env.is_empty(),
        call: a.call.clone(),
    }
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
        "ports",
        "Each function that slean has in Rust, beside Lean's own code of it: the same answers on edge values",
    ),
    (
        "depths",
        "The `maxRecDepth` that each command of Lean's tests needs: no more than in stock Lean",
    ),
    (
        "options",
        "Lean's tests with options drawn at random: each must say what it says in stock Lean",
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
        "lcnf",
        "What the compiler's passes on pure code do in Init, each step compared by a comparison that's proved",
    ),
    (
        "registers",
        "The checks of functions' registers, of moves left out, and of choices made without a branch, on Init, beside the proved ones",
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
        "checker-fuzz",
        "Random groups of modules that no kernel has seen, for `leanchecker`, against stock Lean's (spec 040 FR134)",
    ),
    (
        "decide-runs",
        "Every question of Mathlib's that the kernel's machine for `decide` runs, held to its proof and against stock Lean's kernel; the proof's rules, at random (spec 040 FR136)",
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

/// A toolchain's `lean` in its directory.
const LEAN: &str = if cfg!(windows) {
    "bin/lean.exe"
} else {
    "bin/lean"
};

/// spec 040 FR137: the directory of the toolchain that `given` names by its archive (`NAME.tar.zst`, everything in it below `NAME`), unpacked in `work`
/// once: what a machine gets that only checks, and that needs no other program to unpack it. `None`: it names no archive.
fn unpacked(given: &std::path::Path, work: &std::path::Path) -> Result<Option<PathBuf>, String> {
    let name = given.file_name().unwrap_or_default().to_string_lossy();
    let Some(top) = name.strip_suffix(".tar.zst") else {
        return Ok(None);
    };
    let sum = crate::release::sha256_file(given)?;
    let dir = work.join("unpacked").join(&sum[..16]);
    if dir.join(LEAN).is_file() {
        return Ok(Some(dir));
    }
    let of = |e: std::io::Error| format!("{}: {e}", given.display());
    let part = dir.with_extension(std::process::id().to_string());
    std::fs::create_dir_all(&part).map_err(of)?;
    let archive = std::fs::File::open(given).and_then(zstd::stream::read::Decoder::new);
    crate::release::unpack_like_elan(archive.map_err(of)?, &part, top)?;
    // (two at once: whichever is first)
    if std::fs::rename(&part, &dir).is_err() {
        let _ = std::fs::remove_dir_all(&part);
    }
    match dir.join(LEAN).is_file() {
        true => Ok(Some(dir)),
        false => Err(format!("{}: a toolchain without {LEAN}", given.display())),
    }
}

/// The variables that `--slean-env KEY=VALUE` asks for.
fn slean_env(asked: &[String]) -> Result<Vec<(String, String)>, String> {
    let one = |kv: &String| {
        let (k, v) = kv.split_once('=')?;
        Some((k.to_string(), v.to_string()))
    };
    asked
        .iter()
        .map(|kv| one(kv).ok_or_else(|| format!("--slean-env {kv:?}: expected KEY=VALUE")))
        .collect()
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
    let work = work_dir(a.work_dir.clone());
    a.slean = match a.slean.take() {
        Some(p) => Some(unpacked(&p, &work)?.map_or(p, |dir| dir.join(LEAN))),
        None => None,
    };
    a.reference = match a.reference.take() {
        Some(p) => Some(unpacked(&p, &work)?.unwrap_or(p)),
        None => None,
    };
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
            slean_env(&a.slean_env)?,
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            &Options {
                filter: a.filter,
                exclude: a.exclude,
                ..Options::default()
            },
        );
    }
    if a.corpus == "ir-ownership" {
        return crate::soundness_corpus::run_ir_ownership(
            a.reference.as_deref(),
            a.allow_other_reference,
        );
    }
    if a.corpus == "lcnf" {
        return crate::soundness_corpus::run_lcnf(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
        );
    }
    if a.corpus == "registers" {
        return crate::soundness_corpus::run_registers(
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
    if a.corpus == "checker-fuzz" {
        return crate::checker_fuzz::run(
            a.slean.as_deref(),
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            a.seed,
            a.cases,
        );
    }
    if a.corpus == "decide-runs" {
        return crate::soundness_corpus::run_decide_runs(
            a.reference.as_deref(),
            a.allow_other_reference,
            a.jobs,
            (a.seed, a.cases),
            &a.files,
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
    if !a.files.is_empty() && !matches!(&a.corpus[..], "calls" | "ports") {
        return Err(format!("unexpected arguments: {:?}", a.files));
    }
    if a.call.is_some() && a.corpus != "ports" {
        return Err("--call: a call of `ports`".into());
    }
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let work = slean_oracle::normalize::real_path(&work).map_err(|e| e.to_string())?;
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
    let env = slean_env(&a.slean_env)?;
    // spec 040 FR126: it needs no stock Lean.
    if a.corpus == "ports" {
        let bin = match &a.slean {
            Some(p) => {
                check_slean_toolchain(p)?;
                p.clone()
            }
            None => build_slean(&[])?,
        };
        let ports = crate::lean_export::ported(&repo_root())?;
        let slean = Slean::with_env(&bin, env)?;
        let mut opts = library_calls(&a, "Init,Std,Lean,Lake", ["hand Nat", "close Nat"], 100);
        // (the list is that of all four)
        opts.whole &= a.files.is_empty();
        println!(
            "{}",
            slean_oracle::calls::check_ports(&slean, &work, &ports, &opts)?
        );
        return Ok(());
    }
    let reference = Reference::locate(
        a.reference.as_deref(),
        a.allow_other_reference,
        &work.join("logs"),
    )?;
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
        let opts = library_calls(&a, "Init,Std", ["Nat", "String"], 60);
        let slean = Slean::with_env(&bin, env)?;
        println!(
            "{}",
            slean_oracle::calls::check(&reference, &slean, &work, &opts)?
        );
        return Ok(());
    }
    // spec 040 FR114.
    if a.corpus == "depths" {
        let bin = match &a.slean {
            Some(p) => {
                check_slean_toolchain(p)?;
                p.clone()
            }
            None => build_slean(&[])?,
        };
        let opts = slean_oracle::depths::Options {
            filter: a.filter.first().cloned().unwrap_or_default(),
            jobs: slean_oracle::depths::at_once(a.jobs),
            rerun: a.rerun,
        };
        let slean = Slean::with_env(&bin, env)?;
        println!(
            "{}",
            slean_oracle::depths::check(&reference, &slean, &work, &opts)?
        );
        return Ok(());
    }
    // spec 040 FR127.
    if a.corpus == "options" {
        let bin = match &a.slean {
            Some(p) => {
                check_slean_toolchain(p)?;
                p.clone()
            }
            None => build_slean(&[])?,
        };
        let opts = slean_oracle::options::Options {
            filter: a.filter.first().cloned().unwrap_or_default(),
            seed: a.seed.unwrap_or(0),
            jobs: slean_oracle::options::at_once(a.jobs),
        };
        let slean = Slean::with_env(&bin, env)?;
        println!(
            "{}",
            slean_oracle::options::check(&reference, &slean, &work, &opts)?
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
    // files (Dec 9: a memcheck pass got 124 errors and another binary's output from a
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
    let until =
        (a.minutes).map(|n| std::time::Instant::now() + std::time::Duration::from_secs(60 * n));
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
    // (measured with 40 at once: 37 GiB for slean's own tests, 39 for Lean's, 26 for Mathlib's modules. With 176 it's half of that each: a few large
    // ones make the most of it)
    let most = match a.corpus.as_str() {
        "heartbeats" => (cpus() / 2).max(1),
        _ => cpus(),
    };
    let jobs = AtOnce::of(a.jobs, GIB).at_most(most);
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
    let make_ctx =
        |jobs: AtOnce, rerun: bool, extra: Vec<(String, String)>| -> Result<Ctx, String> {
            let slean = match &bin {
                Some(b) => Some(Slean::with_env(b, [env.clone(), extra].concat())?),
                None => None,
            };
            // spec 004 FR98.
            if slean.as_ref().is_some_and(|its| its.sanitizer) {
                crate::checks::many_open_files();
            }
            Ctx::new(
                work.clone(),
                jobs,
                reference.clone(),
                slean,
                rerun,
                !a.no_reference_kernel,
            )
            .map(|mut c| {
                c.keep_outputs = a.keep_outputs.clone();
                c.lake_workers = a.lake_workers;
                c.failed_first = a.failed_first;
                c.fail_fast = a.fail_fast;
                c.until = until;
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
            let ctx = make_ctx(jobs, a.rerun, extra)?;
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
            let ctx = make_ctx(jobs, a.rerun, extra)?;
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
    // (a time that was kept may be another machine's, or of another hour)
    let rerun = a.rerun || corpus.name() == "growth";
    let ctx = make_ctx(jobs, rerun, vec![])?;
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
    if !a.no_latest {
        println!("report: {}", latest.display());
    }
    if let Some(cases) = report.cases() {
        println!("{}", cases.line());
    }
    println!("{}", report.in_a_line());
    let growth = match corpus.name() {
        "growth" => growth(&report, |files| {
            let ctx = make_ctx(AtOnce::Asked(1), true, vec![])?;
            let opts = Options {
                filter: files,
                ..opts.clone()
            };
            run::run(&ctx, corpus.as_ref(), &opts, &modes)
        }),
        _ => Ok(()),
    };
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
    let verdict = match (a.strict, &a.baseline) {
        (true, _) => report.strict_verdict(),
        (false, Some(_)) => Ok(()),
        (false, None) => report.verdict(),
    };
    let costs = match a.costs || a.write_costs {
        true => {
            let root = crate::util::repo_root();
            crate::costs::check(&root, corpus.name(), &costs_of(&report), a.write_costs)
        }
        false => Ok(()),
    };
    let wrong: Vec<String> = [verdict, costs, growth]
        .into_iter()
        .filter_map(Result::err)
        .collect();
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// spec 040 FR121: says how the time of each kind of file grew in `report`, and refuses what grew faster than it may or takes too
/// long. `again` measures some files by themselves: what looks so, and a known file that doesn't, up to [`AGAIN`] times; the least time
/// counts. What something else on the machine kept from being measured, each time, is neither right nor wrong, and is refused as such.
///
/// [`AGAIN`]: slean_oracle::corpora::growth::AGAIN
fn growth(
    report: &Report,
    again: impl Fn(Vec<String>) -> Result<Report, String>,
) -> Result<(), String> {
    use slean_oracle::corpora::growth::{
        AGAIN, KNOWN, Wrong, answers_beside_others, besides_known, is_nearly_wrong, least,
        not_measured, to_measure_again, unanswered, verdict,
    };
    let mut results = report.results.clone();
    for _ in 0..AGAIN {
        let files = to_measure_again(KNOWN, &results);
        if files.is_empty() {
            break;
        }
        least(&mut results, again(files)?.results);
    }
    let (lines, wrong) = verdict(&results);
    println!("{}", lines.join("\n"));
    let busy = not_measured(&results);
    let unanswered = unanswered(&results);
    if !unanswered.is_empty() {
        println!(
            "no answer for {}: a run was ended before it was through",
            unanswered.join(", ")
        );
    }
    let (answers, beside) = answers_beside_others(&results);
    println!(
        "{answers} kinds and benchmarks, {beside} of them by a time that something else kept the machine busy beside (spec 004 FR7)"
    );
    let measured: Vec<&str> = (results.iter())
        // (both sides: a file whose reference was ended by its limit is no answer)
        .filter(|r| r.slean_usage.is_some() && r.reference_usage.is_some() && !busy.contains(&r.id))
        .map(|r| r.id.as_str())
        .filter(|id| !is_nearly_wrong(&results, id))
        .collect();
    let (wrong, right) = besides_known(KNOWN, wrong, &measured);
    for (file, why) in KNOWN.iter().filter(|(k, _)| !right.contains(k)) {
        println!("known: {file}: {why}");
    }
    if !right.is_empty() {
        return Err(format!(
            "{} is right now: its line goes out of `growth::KNOWN` (spec 040 FR121)",
            right.join(", ")
        ));
    }
    let of = |w: &Wrong| w.files.iter().any(|f| busy.contains(f));
    if let Some(w) = wrong.iter().find(|w| of(w)) {
        return Err(format!(
            "no measurement (spec 004 FR7): something else kept the machine busy each time that {} was looked at; \
             run it again on a quiet one",
            w.what
        ));
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "slean's time grows faster than the reference's, or is over twice as long, for {}",
            wrong
                .iter()
                .map(|w| &*w.what)
                .collect::<Vec<_>>()
                .join("; ")
        )),
    }
}

/// What each item of `report` took ([`crate::costs`]).
fn costs_of(report: &Report) -> Vec<crate::costs::Cost> {
    let count = |u: &Option<process::Usage>| {
        let n = u.as_ref().and_then(|u| u.instructions);
        n.map(|n| n as f64 / 1e9)
    };
    let items = report.results.iter();
    items
        .map(|r| {
            (
                r.id.clone(),
                count(&r.slean_usage),
                count(&r.reference_usage),
            )
        })
        .collect()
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
        #[cfg(target_os = "linux")]
        {
            let own = std::fs::read_to_string("/proc/self/stat").unwrap();
            assert!(niceness_of(&own).is_some());
        }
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

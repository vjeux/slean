//! `cargo xtask corpus` (spec 040): real-world Lean packages built end to end by the reference
//! Lean (the branch's release) and by slean's toolchain from the same prepared tree, compared by
//! exit code, messages and every file each build writes, with each side's wall time and peak
//! memory.
//!
//! Tiers are manifests under `corpus/` ([`manifest::TIERS`]); `--manifest` names any other. A
//! package is fetched at its pinned commit and prepared once with the reference's Lake
//! ([`prepare::prepare`]); each side then builds a copy-on-write copy of the prepared tree at
//! the same path ([`prepare::build_side`]), and the two builds are compared
//! ([`compare::compare`]). Reports go to `<out>/report.{json,md}`, rewritten after every
//! package so an interrupted run keeps what it measured.

#![forbid(unsafe_code)]

pub mod bench;
pub mod census;
pub mod closure;
pub mod compare;
pub mod equiv;
pub mod golden;
pub mod local;
pub mod manifest;
pub mod modules;
pub mod oleandiff;
pub mod prepare;
pub mod programs;
pub mod report;
pub mod untested;

use crate::util::repo_root;
use clap::Parser;
use compare::Verdict;
use manifest::{Manifest, Package};
use prepare::{BuildSetup, Prepared, SideRun};
use report::{PackageResult, Report};
use slean_oracle::process;
use slean_oracle::toolchain::Reference;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str =
    "  corpus [run] [--tier smoke|reservoir|mega | --manifest FILE] [--slean DIR] [--filter S]...
      Build real-world Lake packages end to end with stock Lean and with slean's
      toolchain from the same prepared tree (spec 040); compare exit codes, messages and every
      file each build writes, with wall time and peak RSS; write <out>/report.{json,md}.
      `corpus list` prints a selection, `corpus report FILE` reprints a report's table, and
      `corpus import --harvest FILE --out FILE` makes a manifest from a harvested package list, and
      `corpus bench TREE --toolchain A --toolchain B --rounds N -- lake build …` times a command by turns (with --from-nothing a whole
      build): each round a run of each toolchain, from a new copy of it, the order turned by one, and what each takes by the first one's
      time. The toolchains have to be built alike (`xtask alike`).
      `corpus mirror [MANIFEST]... [--tier T] [--out DIR]` fetches what a run needs into the directory where a run without a network
      looks for it, <work directory>/<tier>/repositories: all but Mathlib.
      `cargo xtask corpus --help` lists the options.
";

/// Bumped when what a cached reference result holds changes, or how its log and outputs are
/// normalized (a cached result keeps the normalization it was made with).
const RESULT_VERSION: u64 = 5;

#[derive(Parser)]
#[command(
    name = "cargo xtask corpus",
    about = "Build real-world Lake packages with stock Lean and with slean, and compare (spec 040)"
)]
struct CorpusArgs {
    /// `run` (the default), `list`, `report FILE`, `closure DIR...`, `import` or `mirror`.
    #[arg(default_value = "run")]
    command: String,
    /// The report `report` prints (or `closure`'s directories, `bench`'s tree).
    files: Vec<PathBuf>,
    /// `bench`: the toolchains to time the command with (each `bin/` first on PATH), the one to compare with first.
    #[arg(long)]
    toolchain: Vec<PathBuf>,
    /// Explain differing `.olean` files declaration by declaration (the oracle's `diff-builds`:
    /// an export of each side's module, minutes apiece on Mathlib dependents).
    #[arg(long)]
    explain_oleans: bool,
    /// `slice`: packages with more modules than this build a slice of them.
    #[arg(long, default_value_t = 1500)]
    max_modules: usize,
    /// `slice`: how many modules a sliced package builds (with their import closures).
    #[arg(long, default_value_t = 40)]
    slice_targets: usize,
    /// `import-repos`: take the repositories a web page links.
    #[arg(long)]
    from_page: Option<String>,
    /// `import-repos`: the packages' category.
    #[arg(long)]
    category: Option<String>,
    /// `golden`: a side, `TREE=TOOLCHAIN` (a build tree and the toolchain that built it).
    #[arg(long)]
    side: Vec<String>,
    /// `golden`: the directory of the tree the tests run in.
    #[arg(long, default_value = ".")]
    golden_cwd: String,
    /// `golden`: the tests' directory, relative to `--golden-cwd` (`*.in`, `*.expected.out`).
    #[arg(long, default_value = "test")]
    golden_tests: String,
    /// `golden`: seconds before a test is stopped.
    #[arg(long, default_value_t = 600)]
    golden_timeout: u64,
    /// `bench`: count user-space instructions too (`perf stat`); `run`: count each build's
    /// user-space instructions and cycles (FR19), which a loaded shared machine does not skew.
    #[arg(long)]
    instructions: bool,
    /// `bench`: each run is a build from nothing: TREE's `.lake/build` goes before it (what's built of its packages stays).
    #[arg(long)]
    from_nothing: bool,
    /// `bench`: the command to time, after `--` (its program is the toolchain's).
    #[arg(last = true)]
    command_args: Vec<String>,
    /// `closure`: only these modules' closures.
    #[arg(long)]
    module: Vec<String>,
    /// `closure`: only modules whose names start with this.
    #[arg(long)]
    prefix: Option<String>,
    /// `closure`: the smallest closure listed.
    #[arg(long, default_value_t = 20)]
    min: usize,
    /// `closure`: the largest closure listed.
    #[arg(long, default_value_t = 300)]
    max: usize,
    /// The tier: smoke, mathlib-source or release (`main` has those of Lean v4.36.0's packages).
    #[arg(long, default_value = "smoke")]
    tier: String,
    /// A manifest instead of the tier's.
    #[arg(long)]
    manifest: Option<PathBuf>,
    /// Only packages whose name contains one of these substrings.
    #[arg(long)]
    filter: Vec<String>,
    /// Skip packages whose name contains one of these substrings.
    #[arg(long)]
    exclude: Vec<String>,
    /// slean's toolchain directory or its `bin/lean` (default target/slean-toolchain).
    #[arg(long)]
    slean: Option<PathBuf>,
    /// Extra environment of slean's builds (`K=V`).
    #[arg(long)]
    slean_env: Vec<String>,
    /// The reference toolchain directory (default: elan's copy of the branch's release).
    #[arg(long)]
    reference: Option<PathBuf>,
    /// `report`: the verdicts again from the recorded runs with the current comparison rules
    /// (the report is rewritten).
    #[arg(long)]
    recompare: bool,
    /// Build with the reference only.
    #[arg(long)]
    reference_only: bool,
    /// Fetch and prepare the packages; build nothing.
    #[arg(long)]
    prepare_only: bool,
    /// Work directory: checkouts, prepared trees, build trees, cached reference results
    /// (default $SLEAN_CORPUS_DIR, else ~/.cache/slean-corpus).
    #[arg(long)]
    cache: Option<PathBuf>,
    /// FR113: Git repositories on this machine, or directories that hold some: every source comes from
    /// them, and nothing is fetched. A run that names neither these nor `--mathlib` takes what the work
    /// directory keeps for its tier: `<work directory>/<tier>/repositories` and `…/mathlib-<commit>`.
    #[arg(long)]
    sources: Vec<PathBuf>,
    /// FR113: a Mathlib workspace that the reference built on this machine, its packages too: every
    /// package on Mathlib is moved to its commit and built on it.
    #[arg(long)]
    mathlib: Option<PathBuf>,
    /// Report directory (default <cache>/reports/<tier>-<UTC time>); for `import`, the manifest
    /// to write.
    #[arg(long)]
    out: Option<PathBuf>,
    /// How many modules each build runs at once (`LEAN_NUM_THREADS`, which bounds Lake's jobs; each
    /// module's `lean` uses every processor it may, which `--cpus` bounds).
    #[arg(long, default_value_t = 12)]
    jobs: usize,
    /// Pin every build to these CPUs (a taskset list such as 0-11).
    #[arg(long)]
    cpus: Option<String>,
    /// Builds per side, by turns; the fastest run without major faults counts (spec 004). `bench`: rounds, as many as
    /// there are toolchains or a multiple; six at least say whether a difference is one.
    #[arg(long, default_value_t = 1)]
    rounds: usize,
    /// Packages fetched and prepared at once.
    #[arg(long, default_value_t = 4)]
    fetch_jobs: usize,
    /// Keep every build tree (by default slean's trees of agreeing packages are removed).
    #[arg(long)]
    keep_trees: bool,
    /// Remove each package's prepared tree and build trees after its builds (large tiers).
    #[arg(long)]
    prune: bool,
    /// Build all that a package declares, not its default targets alone, run each of its programs without
    /// arguments, and its tests (`lake test`), and compare how they end and what they say (FR123).
    #[arg(long)]
    everything: bool,
    /// Reuse the results of an earlier report's packages (same slean toolchain), building only
    /// the others: resumes an interrupted run.
    #[arg(long)]
    resume: Option<PathBuf>,
    /// Stop the run (its report written) when the cache's file system has less free space.
    #[arg(long, default_value_t = 40)]
    min_free_gb: u64,
    /// With `--resume`: reuse the earlier report's identical results even when another slean made
    /// them (each says so; every other package is built again), to finish a long tier with a
    /// newer toolchain.
    #[arg(long)]
    resume_any: bool,
    /// Build with the reference even when a cached reference result exists.
    #[arg(long)]
    fresh_reference: bool,
    /// Measure slean as users get it (FR18): no parity defaults and no `--slean-env` (slean's
    /// own defaults: native `.slean` files, the CDN, the proof-term cache), and compare Lean's
    /// results (exit status, failing targets, every module's messages), not output bytes.
    #[arg(long)]
    out_of_the_box: bool,
    /// Fail on what takes too long, by name (FR104): a module or a package that takes slean more than twice
    /// stock Lean's time, or a package that takes slean a quarter more instructions than ever before on this
    /// machine (kept in the work directory). For a machine that does nothing else.
    #[arg(long)]
    times: bool,
    /// Accept a `--reference` toolchain of another Lean version (FR20): both sides build with that
    /// version (with `--slean` that version's slean).
    #[arg(long)]
    allow_other_reference: bool,
    /// FR23: an A/B experiment: slean's builds alternate between its own environment and this
    /// extra one (`K=V`, repeatable; `{log}` in a value is the run's log path prefix), the only
    /// extra environment `--out-of-the-box` takes.
    #[arg(long)]
    ab_env: Vec<String>,
    /// FR23: builds of each A/B mode per package.
    #[arg(long, default_value_t = 2)]
    ab_rounds: usize,
    /// Each side keeps one XDG cache home across the run's builds (FR18), as a user's `~/.cache`:
    /// slean's import regions, images and proof cache warm up across packages and rounds.
    #[arg(long)]
    persistent_cache: bool,
    /// spec 031 FR85: after each successful build and its no-op rebuild, time `lake setup-file`
    /// of the module built last and a rebuild after a one-line edit of it (undone afterwards).
    #[arg(long)]
    lake_probes: bool,
    /// Timeout of each build in seconds (default: the manifest's, else 3600).
    #[arg(long)]
    timeout: Option<u64>,
    /// `import`: the harvested package list (a JSON array of objects with `fullName`, `url`,
    /// `rev`, `toolchain`, `source` and `v436_verified`).
    #[arg(long)]
    harvest: Option<PathBuf>,
    /// `import`: only packages verified on v4.36.0.
    #[arg(long)]
    verified_only: bool,
    /// `import`: only packages whose lean-toolchain is exactly the branch's release.
    #[arg(long)]
    exact_toolchain: bool,
    /// `import`: only packages from this source (github, reservoir).
    #[arg(long)]
    source: Option<String>,
    /// `import`, `import-repos`: the manifest's description.
    #[arg(long, default_value = "")]
    description: String,
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let argv = std::iter::once("cargo xtask corpus".to_string()).chain(args);
    let a = match CorpusArgs::try_parse_from(argv) {
        Ok(a) => a,
        Err(e) => e.exit(),
    };
    match a.command.as_str() {
        "import" => import(&a),
        "report" => {
            let f = a
                .files
                .first()
                .ok_or("usage: cargo xtask corpus report <report.json>")?;
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let mut r: Report = serde_json::from_str(&text).map_err(|e| e.to_string())?;
            if a.recompare {
                recompare(&mut r);
                if let Some(dir) = f.parent() {
                    write_report(&r, dir)?;
                }
            }
            print!("{}", r.markdown());
            Ok(())
        }
        "list" => {
            let (_, m) = selection(&a)?;
            for p in &m.packages {
                println!(
                    "{}\t{}\t{}\t{}",
                    p.name,
                    &p.rev[..12],
                    p.category,
                    p.targets.join(" ")
                );
            }
            Ok(())
        }
        "run" => run_corpus(&a),
        "olean-diff" => {
            let (Some(x), Some(y)) = (a.files.first(), a.files.get(1)) else {
                return Err("usage: cargo xtask corpus olean-diff <a.olean> <b.olean>".into());
            };
            for l in oleandiff::run(x, y, 8)? {
                println!("{l}");
            }
            Ok(())
        }
        "slice" => {
            let input = a
                .files
                .first()
                .ok_or("usage: cargo xtask corpus slice MANIFEST --out MANIFEST [--max-modules N] [--slice-targets K]")?;
            let text =
                std::fs::read_to_string(input).map_err(|e| format!("{}: {e}", input.display()))?;
            let mut m: manifest::Manifest =
                serde_json::from_str(&text).map_err(|e| format!("{}: {e}", input.display()))?;
            for l in census::slice(&mut m, a.max_modules, a.slice_targets) {
                println!("{l}");
            }
            let out = a.out.clone().ok_or("corpus slice: --out MANIFEST")?;
            let text = serde_json::to_string_pretty(&m).map_err(|e| e.to_string())?;
            std::fs::write(&out, text + "\n").map_err(|e| format!("{}: {e}", out.display()))?;
            Ok(())
        }
        "import-repos" => {
            // The repositories: a page's GitHub links (--from-page) or a file of URLs.
            let urls: Vec<String> = if let Some(page) = &a.from_page {
                let body = slean_pack::cdn::curl_get(std::path::Path::new("curl"), page, Some(120))
                    .map_err(|e| format!("{page}: could not be fetched ({e})"))?;
                census::github_repos(&String::from_utf8_lossy(&body))
            } else {
                let f = a
                    .files
                    .first()
                    .ok_or("usage: cargo xtask corpus import-repos (--from-page URL | FILE) --out MANIFEST")?;
                let text =
                    std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
                census::github_repos(&text)
            };
            eprintln!("corpus import-repos: {} repositories", urls.len());
            let infos = crate::util::par_map(&urls, 8, |u| census::inspect(u));
            for l in census::summary(&infos) {
                println!("{l}");
            }
            let out = a.out.clone().ok_or("corpus import-repos: --out MANIFEST")?;
            let m = census::manifest_of(
                &infos,
                if a.description.is_empty() {
                    "Repositories a page links"
                } else {
                    &a.description
                },
                a.category.as_deref().unwrap_or(""),
            );
            let text = serde_json::to_string_pretty(&m).map_err(|e| e.to_string())?;
            std::fs::write(&out, text + "\n").map_err(|e| format!("{}: {e}", out.display()))?;
            println!("wrote {} packages to {}", m.packages.len(), out.display());
            Ok(())
        }
        "golden" => {
            let sides = a
                .side
                .iter()
                .map(|s| golden::parse_side(s))
                .collect::<Result<Vec<_>, _>>()?;
            let out = a
                .out
                .clone()
                .unwrap_or_else(|| std::env::temp_dir().join("corpus-golden"));
            let rows = golden::run(
                &sides,
                &a.golden_cwd,
                &a.golden_tests,
                &a.command_args,
                &out,
                a.golden_timeout,
            )?;
            for l in golden::report(&rows, sides.len()) {
                println!("{l}");
            }
            println!("outputs: {}", out.display());
            Ok(())
        }
        "bench" => {
            let tree = a.files.first().ok_or(
                "usage: cargo xtask corpus bench <tree> --toolchain DIR... -- lake build …",
            )?;
            let env: Vec<(String, String)> = a
                .slean_env
                .iter()
                .filter_map(|kv| kv.split_once('='))
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect();
            bench::run(
                tree,
                &a.toolchain,
                a.rounds,
                a.jobs,
                &env,
                &a.command_args,
                a.instructions,
                a.from_nothing,
            )
        }
        "closure" => closure::run(&a.files, &a.module, a.prefix.as_deref(), a.min, a.max),
        "mirror" => {
            let of_files = a.files.iter().map(|f| manifest::load(f));
            let mut named = of_files.collect::<Result<Vec<_>, _>>()?;
            if named.is_empty() {
                named.push(selection(&a)?.1);
            }
            let packages: Vec<Package> = named.into_iter().flat_map(|m| m.packages).collect();
            let dir = a.out.clone().unwrap_or_else(|| {
                let cache = a.cache.clone();
                let cache = cache.unwrap_or_else(slean_oracle::corpora::corpus_dir);
                cache.join(&a.tier).join("repositories")
            });
            let n = local::mirror(&packages, &dir, a.fetch_jobs)?;
            println!(
                "{n} commits for {} packages in {}",
                packages.len(),
                dir.display()
            );
            Ok(())
        }
        other => Err(format!(
            "unknown corpus command `{other}` (run, list, report, import, mirror)"
        )),
    }
}

fn import(a: &CorpusArgs) -> Result<(), String> {
    let h = a
        .harvest
        .as_ref()
        .ok_or("corpus import needs --harvest FILE")?;
    let out = a.out.as_ref().ok_or("corpus import needs --out FILE")?;
    let text = std::fs::read_to_string(h).map_err(|e| format!("{}: {e}", h.display()))?;
    let m = manifest::import(
        &text,
        &manifest::ImportFilter {
            verified_only: a.verified_only,
            exact_toolchain: a.exact_toolchain,
            source: a.source.clone(),
        },
        &a.description,
    )?;
    std::fs::write(out, serde_json::to_string_pretty(&m).unwrap() + "\n")
        .map_err(|e| format!("{}: {e}", out.display()))?;
    eprintln!(
        "corpus: {} packages written to {}",
        m.packages.len(),
        out.display()
    );
    Ok(())
}

/// The manifest's path and its packages the filters select.
fn selection(a: &CorpusArgs) -> Result<(PathBuf, Manifest), String> {
    let path = match &a.manifest {
        Some(p) => p.clone(),
        None => manifest::tier_path(&repo_root(), &a.tier)?,
    };
    let mut m = manifest::load(&path)?;
    m.packages.retain(|p| {
        (a.filter.is_empty() || a.filter.iter().any(|f| p.name.contains(f.as_str())))
            && !a.exclude.iter().any(|x| p.name.contains(x.as_str()))
    });
    if m.packages.is_empty() {
        return Err("no package selected".into());
    }
    Ok((path, m))
}

/// slean's toolchain directory from `--slean` (a directory holding `bin/lake`, or a binary in
/// its `bin`).
fn slean_toolchain(arg: Option<&Path>) -> Result<PathBuf, String> {
    let p = match arg {
        Some(p) => p.to_path_buf(),
        None => repo_root().join("target").join("slean-toolchain"),
    };
    let dir = if p.is_file() {
        p.parent()
            .and_then(|b| b.parent())
            .map(Path::to_path_buf)
            .unwrap_or(p.clone())
    } else {
        p.clone()
    };
    let dir = std::path::absolute(&dir).map_err(|e| e.to_string())?;
    for tool in ["lean", "lake"] {
        if !dir.join("bin").join(tool).is_file() {
            return Err(format!(
                "{} has no bin/{tool}: build it with `cargo xtask slean`",
                dir.display()
            ));
        }
    }
    Ok(dir)
}

/// slean's toolchain for reports: its build stamp's commit and source key, and its binary's hash.
fn describe_slean(dir: &Path, env: &[(String, String)]) -> String {
    let stamp: serde_json::Value = std::fs::read_to_string(dir.join(crate::util::BUILD_STAMP))
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default();
    let bin = slean_oracle::hash::file(&dir.join("bin").join("lean"))
        .map(|h| h.hex()[..12].to_string())
        .unwrap_or_default();
    let mut s = format!(
        "commit {} (source key {}), bin/lean {bin}",
        stamp["commit"].as_str().unwrap_or("?"),
        stamp["source"]
            .as_str()
            .map(|s| &s[..s.len().min(12)])
            .unwrap_or("?"),
    );
    if !env.is_empty() {
        let e: Vec<String> = env.iter().map(|(k, v)| format!("{k}={v}")).collect();
        s.push_str(&format!(", environment {}", e.join(" ")));
    }
    s
}

fn unix_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn run_corpus(a: &CorpusArgs) -> Result<(), String> {
    process::install_signal_handlers();
    if let Some(cpus) = a.cpus.as_deref().filter(|c| !crate::checks::stays_on(c)) {
        return Err(format!(
            "--cpus {cpus}: a process that `taskset` starts so has other processors here, and the report would say these. (In some containers `taskset` does \
             nothing, and ends well.)"
        ));
    }
    let (manifest_path, m) = selection(a)?;
    let cache = match &a.cache {
        Some(c) => c.clone(),
        None => slean_oracle::corpora::corpus_dir(),
    };
    let cache = std::path::absolute(&cache).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&cache).map_err(|e| format!("{}: {e}", cache.display()))?;
    let started = unix_now();
    let stamp = slean_oracle::perf::utc(started).replace([':', '-'], "");
    let tier_name = match &a.manifest {
        Some(p) => p
            .file_stem()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string(),
        None => a.tier.clone(),
    };
    let out = match &a.out {
        Some(o) => o.clone(),
        None => cache.join("reports").join(format!("{tier_name}-{stamp}")),
    };
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let reference = Reference::locate(
        a.reference.as_deref(),
        a.allow_other_reference,
        &cache.join("logs"),
    )?;
    let mut slean_env: Vec<(String, String)> = a
        .slean_env
        .iter()
        .map(|e| {
            e.split_once('=')
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .ok_or_else(|| format!("--slean-env {e}: not K=V"))
        })
        .collect::<Result<_, _>>()?;
    // spec 040 FR54: builds compared with the reference get the oracle's parity defaults (the
    // proof-term cache and the CDN off, spec 017 DEC-8) unless `--slean-env` sets them. Out of the
    // box (FR18) slean runs as users get it: no parity defaults and no extra environment.
    if a.out_of_the_box && !slean_env.is_empty() {
        return Err("--out-of-the-box runs slean with its own defaults: no --slean-env".into());
    }
    if !a.ab_env.is_empty() {
        parse_env(&a.ab_env, "--ab-env")?;
        if a.rounds > 1 {
            return Err("--ab-env alternates --ab-rounds builds of each mode: no --rounds".into());
        }
    }
    for (k, v) in slean_oracle::slean::PARITY_DEFAULTS {
        if !a.out_of_the_box && !slean_env.iter().any(|(e, _)| e == k) {
            slean_env.push((k.to_string(), v.to_string()));
        }
    }
    let slean = if a.reference_only || a.prepare_only {
        None
    } else {
        Some(slean_toolchain(a.slean.as_deref())?)
    };
    let mut rep = Report {
        tier: tier_name,
        manifest: manifest_path
            .strip_prefix(repo_root())
            .unwrap_or(&manifest_path)
            .display()
            .to_string(),
        reference: reference.version.clone(),
        slean: slean.as_ref().map(|d| describe_slean(d, &slean_env)),
        jobs: a.jobs,
        rounds: a.rounds.max(1),
        cpus: a.cpus.clone(),
        machine: report::machine(),
        started_utc: slean_oracle::perf::utc(started),
        out_of_the_box: a.out_of_the_box,
        ab_env: a.ab_env.clone(),
        packages: vec![],
    };
    eprintln!(
        "corpus: {} package(s) from {}; report in {}",
        m.packages.len(),
        rep.manifest,
        out.display()
    );
    // Results reused from an earlier report of the same slean toolchain (`--resume`).
    let resumed: Vec<PackageResult> = match &a.resume {
        Some(f) => {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let old: Report = serde_json::from_str(&text).map_err(|e| e.to_string())?;
            if old.slean != rep.slean && !a.resume_any {
                eprintln!(
                    "corpus: --resume: {} was made with another slean ({}): nothing reused",
                    f.display(),
                    old.slean.as_deref().unwrap_or("none")
                );
            }
            reusable(old, rep.slean.as_deref(), a.resume_any)
        }
        None => vec![],
    };
    let todo: Vec<Package> = m
        .packages
        .iter()
        .filter(|p| !resumed.iter().any(|r| r.key == p.key()))
        .cloned()
        .collect();
    // Fetch and prepare ahead of the builds, `fetch_jobs` at once, at most `fetch_jobs + 1`
    // packages ahead of the build (a prepared tree can hold gigabytes: Mathlib's cache).
    let (tx, rx) = std::sync::mpsc::channel::<(usize, Result<Prepared, String>)>();
    let gate = std::sync::Arc::new((std::sync::Mutex::new(0usize), std::sync::Condvar::new()));
    let prep_gate = gate.clone();
    let pkgs = todo.clone();
    let prep_cache = cache.clone();
    let prep_ref = reference.clone();
    let prep_out = out.clone();
    let everything = a.everything;
    // FR113: what the run names, else what the work directory keeps for the tier.
    let (sources, mathlib) = match (&a.sources[..], &a.mathlib, &a.manifest) {
        ([], None, None) => local::kept(&cache.join(&a.tier), prepare::MATHLIB_REV),
        _ => (a.sources.clone(), a.mathlib.clone()),
    };
    let local = local::Local::of(&sources, mathlib.as_deref())?;
    let fetch_jobs = a.fetch_jobs.max(1);
    let preparer = slean_base::thread::spawn(move || {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let ahead = fetch_jobs + 1;
        slean_base::sync::scope(|s| {
            for _ in 0..fetch_jobs {
                s.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if i >= pkgs.len() {
                            break;
                        }
                        {
                            let (started, cv) = &*prep_gate;
                            let mut n = started.lock().unwrap();
                            while i >= *n + ahead {
                                n = cv.wait(n).unwrap();
                            }
                        }
                        let p = &pkgs[i];
                        let logs = prep_out.join(p.key());
                        let r = prepare::prepare(
                            p,
                            &prep_cache,
                            &prep_ref,
                            &logs,
                            local.as_ref(),
                            everything,
                        );
                        if tx.send((i, r)).is_err() {
                            break;
                        }
                    }
                });
            }
        });
    });
    let mut ready: Vec<Option<Result<Prepared, String>>> = vec![None; todo.len()];
    let mut next_todo = 0;
    for pkg in &m.packages {
        if let Some(old) = resumed.iter().find(|r| r.key == pkg.key()) {
            eprintln!("corpus: {} {} (resumed)", pkg.name, old.verdict.as_str());
            rep.packages.push(old.clone());
            write_report(&rep, &out)?;
            continue;
        }
        // A full disk stalls every process on the machine: stop before it fills (the report so far
        // is written; `--resume` continues).
        if let Some(free) = free_gb(&cache)
            && free < a.min_free_gb
        {
            return Err(format!(
                "corpus: only {free} GB free under {} (--min-free-gb {}): stopping before {}; resume with --resume {}",
                cache.display(),
                a.min_free_gb,
                pkg.name,
                out.join("report.json").display()
            ));
        }
        let i = next_todo;
        next_todo += 1;
        while ready[i].is_none() {
            match rx.recv() {
                Ok((j, r)) => ready[j] = Some(r),
                Err(_) => break,
            }
        }
        let prepared = ready[i]
            .take()
            .unwrap_or_else(|| Err("preparation stopped".into()));
        {
            let (started, cv) = &*gate;
            *started.lock().unwrap() = i + 1;
            cv.notify_all();
        }
        let result = run_package(
            a,
            pkg,
            prepared,
            &cache,
            &out,
            &reference,
            slean.as_deref(),
            &slean_env,
        );
        let modules = result.modules.as_ref().map_or(String::new(), |m| {
            format!(" (modules same/different/not built: {})", m.counts())
        });
        let verdict = result.verdict.as_str();
        eprintln!("corpus: {} {verdict}{modules}", result.label());
        rep.packages.push(result);
        write_report(&rep, &out)?;
    }
    let _ = preparer.join();
    print!("{}", rep.markdown());
    eprintln!(
        "corpus: report written to {}",
        out.join("report.md").display()
    );
    let agree = verdicts(&rep.packages);
    if !a.times {
        return agree;
    }
    match (agree, in_time(&rep.packages, &cache.join("lowest.json"))) {
        (Err(a), Err(b)) => Err(format!("{a}\n{b}")),
        (a, b) => a.and(b),
    }
}

/// spec 040 FR104: an error for what takes slean too long, by name: against stock Lean's time
/// ([`PackageResult::too_slow`]), and against the fewest instructions each package took so far, which
/// `lowest` keeps.
fn in_time(packages: &[PackageResult], lowest: &Path) -> Result<(), String> {
    let kept = std::fs::read(lowest).ok();
    let mut kept: slean_oracle::report::Lowest = kept
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or_default();
    let count = |runs: &[SideRun]| report::best(runs).and_then(|r| r.usage.instructions);
    let items = packages.iter().map(|p| {
        (
            p.key.clone(),
            p.label(),
            count(&p.slean),
            count(&p.reference),
        )
    });
    let mut slow = slean_oracle::report::too_many(&mut kept, items);
    let text = serde_json::to_vec_pretty(&kept).map_err(|e| e.to_string())?;
    slean_oracle::cache::write_atomic(lowest, &text)?;
    for p in packages {
        let of = |what: String| format!("{}: {what}", p.label());
        slow.extend(p.too_slow().into_iter().map(of));
    }
    match slow.is_empty() {
        true => Ok(()),
        false => Err(format!("corpus: too slow:\n{}", slow.join("\n"))),
    }
}

/// Whether every package was built on both sides and they agree; what a run ends with. (Until Dec 22 it
/// ended with success whatever it found: one that could fetch no package did.)
fn verdicts(packages: &[PackageResult]) -> Result<(), String> {
    let wrong: Vec<String> = packages
        .iter()
        .filter(|p| !p.verdict.agrees() && p.verdict != Verdict::ReferenceOnly)
        .map(|p| format!("{} {}", p.label(), p.verdict.as_str()))
        .collect();
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!(
        "corpus: {} of {} packages: {}",
        wrong.len(),
        packages.len(),
        wrong.join("; ")
    ))
}

fn write_report(rep: &Report, out: &Path) -> Result<(), String> {
    let json = serde_json::to_string_pretty(rep).map_err(|e| e.to_string())?;
    slean_oracle::cache::write_atomic(&out.join("report.json"), json.as_bytes())?;
    slean_oracle::cache::write_atomic(&out.join("report.md"), rep.markdown().as_bytes())
}

/// The key of a package's cached reference result.
/// `K=V` arguments as pairs; `flag` names them in the error.
fn parse_env(args: &[String], flag: &str) -> Result<Vec<(String, String)>, String> {
    args.iter()
        .map(|e| {
            e.split_once('=')
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .ok_or_else(|| format!("{flag} {e}: not K=V"))
        })
        .collect()
}

/// FR23: the A/B experiment's slean builds after the first plain one: for each of `--ab-rounds`
/// rounds an A/B build (slean's environment plus `--ab-env`, `{log}` in a value replaced by the
/// build's log path prefix), each round after the first preceded by another plain build, so the
/// modes alternate plain, A/B, plain, A/B ….
fn ab_sides(
    a: &CorpusArgs,
    slean_env: &[(String, String)],
    logs: &Path,
) -> Vec<(&'static str, usize, Vec<(String, String)>)> {
    let Ok(ab) = parse_env(&a.ab_env, "--ab-env") else {
        return vec![];
    };
    if ab.is_empty() {
        return vec![];
    }
    let mut out = vec![];
    for round in 0..a.ab_rounds.max(1) {
        if round > 0 {
            out.push(("slean", round, slean_env.to_vec()));
        }
        let prefix = logs.join(format!("slean-ab-{round}"));
        let mut env = slean_env.to_vec();
        env.extend(
            ab.iter()
                .map(|(k, v)| (k.clone(), v.replace("{log}", &prefix.to_string_lossy()))),
        );
        out.push(("slean-ab", round, env));
    }
    out
}

fn reference_key(a: &CorpusArgs, pkg: &Package, reference: &Reference) -> String {
    let mut k = slean_oracle::hash::KeyBuilder::new("corpus-reference");
    k.u64(RESULT_VERSION)
        .u64(prepare::PREPARE_VERSION)
        .str(prepare::MATHLIB_REV)
        .str(&reference.githash)
        .str(&serde_json::to_string(pkg).unwrap_or_default())
        .u64(a.jobs as u64)
        .str(a.cpus.as_deref().unwrap_or(""));
    if a.everything {
        k.str("everything");
    }
    k.finish().hex()
}

#[allow(clippy::too_many_arguments)]
fn run_package(
    a: &CorpusArgs,
    pkg: &Package,
    prepared: Result<Prepared, String>,
    cache: &Path,
    out: &Path,
    reference: &Reference,
    slean: Option<&Path>,
    slean_env: &[(String, String)],
) -> PackageResult {
    let mut res = PackageResult {
        name: pkg.name.clone(),
        key: pkg.key(),
        rev: pkg.rev.clone(),
        category: pkg.category.clone(),
        targets: pkg.targets.clone(),
        verdict: Verdict::NotPrepared,
        modules: None,
        problems: vec![],
        prepared: None,
        reference: vec![],
        reference_cached: false,
        slean: vec![],
        olean_diffs: vec![],
        slean_ab: vec![],
        ab_verdict: None,
        notes: vec![],
    };
    let prepared = match prepared {
        Ok(p) => p,
        Err(e) => {
            res.problems.push(e);
            return res;
        }
    };
    res.prepared = Some(prepared.clone());
    let toolchain = reference.name();
    if !prepared.lean_toolchain.is_empty() && prepared.lean_toolchain != toolchain {
        res.notes.push(format!(
            "the workspace pins {} (both sides build with {})",
            prepared.lean_toolchain, toolchain
        ));
    }
    if let Some(r) = &prepared.mathlib_retargeted_from {
        res.notes.push(format!(
            "the workspace pins Mathlib {}; both sides build with Mathlib {}",
            &r[..12.min(r.len())],
            prepare::mathlib_pin(&prepared.base.join(&prepared.workspace_rel)).unwrap_or_default()
        ));
    }
    if a.prepare_only {
        res.verdict = Verdict::ReferenceOnly;
        return res;
    }
    let logs = out.join(pkg.key());
    let base_listing = match compare::listing(&prepared.base) {
        Ok(l) => l,
        Err(e) => {
            res.problems.push(e);
            return res;
        }
    };
    let timeout = Duration::from_secs(a.timeout.or(pkg.timeout_s).unwrap_or(3600));
    let setup =
        |toolchain: &'_ Path, side: &'static str, round: usize, own: Vec<(String, String)>| {
            (toolchain.to_path_buf(), side, round, own)
        };
    let rounds = a.rounds.max(1);
    let ref_cache = cache
        .join("reference")
        .join(format!("{}.json", reference_key(a, pkg, reference)));
    let mut sides = vec![];
    for round in 0..rounds {
        let r = setup(&reference.dir, "reference", round, vec![]);
        let s = slean.map(|d| setup(d, "slean", round, slean_env.to_vec()));
        // By turns (spec 004 FR38, FR46).
        let of = [Some(r), s];
        let order = slean_oracle::turns::order(of.len(), round);
        sides.extend(order.into_iter().filter_map(|side| of[side].clone()));
    }
    // FR23: the A/B experiment's builds, alternating with plain ones after the first round.
    if let Some(d) = slean {
        for (side, round, env) in ab_sides(a, slean_env, &logs) {
            sides.push(setup(d, side, round, env));
        }
    }
    for (toolchain, side, round, own) in sides {
        if side == "reference" && rounds == 1 && !a.fresh_reference {
            if let Some(cached) = std::fs::read_to_string(&ref_cache)
                .ok()
                .and_then(|t| serde_json::from_str::<SideRun>(&t).ok())
                // FR19, FR2: whether the cached result serves this run.
                .filter(|c| {
                    (!a.times || !c.seconds.is_empty())
                        && prepare::reference_reusable(
                            c,
                            a.out_of_the_box,
                            a.instructions,
                            prepare::resolved_work(cache, &pkg.key()).as_deref(),
                        )
                })
            {
                res.reference.push(cached);
                res.reference_cached = true;
                continue;
            }
        }
        let b = BuildSetup {
            cache,
            toolchain: &toolchain,
            side,
            jobs: a.jobs,
            cpus: a.cpus.as_deref(),
            own_env: own,
            timeout,
            logs: &logs,
            round,
            perf: a.instructions,
            persistent_cache: a.persistent_cache,
            lake_probes: a.lake_probes,
            probe_file: if side == "reference" {
                None
            } else {
                res.reference
                    .first()
                    .and_then(|r| r.probes.as_ref())
                    .map(|p| p.file.clone())
            },
        };
        eprintln!("corpus: {} — {side} build (round {})", pkg.name, round + 1);
        match prepare::build_side(pkg, &prepared, &base_listing, &b) {
            Ok(run) => {
                if side == "reference" {
                    if !run.exit.limit() {
                        let _ = std::fs::create_dir_all(ref_cache.parent().unwrap());
                        let _ = slean_oracle::cache::write_atomic(
                            &ref_cache,
                            serde_json::to_string(&run).unwrap_or_default().as_bytes(),
                        );
                    }
                    res.reference.push(run);
                } else if side == "slean-ab" {
                    res.slean_ab.push(run);
                } else {
                    res.slean.push(run);
                }
            }
            Err(e) => {
                res.problems.push(format!("{side} build: {e}"));
                res.verdict = Verdict::NotPrepared;
                return res;
            }
        }
    }
    let Some(r0) = res.reference.first().cloned() else {
        return res;
    };
    let Some(s0) = res.slean.first().cloned() else {
        res.verdict = Verdict::ReferenceOnly;
        // FR15: a reference-only run (pre-staging a tier's reference results) keeps no build
        // tree (its result is cached), nor with --prune the prepared tree.
        for r in &res.reference {
            if let Some(t) = &r.tree
                && !a.keep_trees
            {
                let _ = prepare::remove(t);
            }
        }
        if a.prune {
            let _ = prepare::remove(&prepared.base);
            let _ = prepare::remove(
                &cache
                    .join("base")
                    .join(format!("{}.prepared.json", pkg.key())),
            );
        }
        return res;
    };
    rejudge(&mut res, a.out_of_the_box);
    // FR23: the A/B builds' trees go unless asked to keep them.
    for r in &res.slean_ab {
        if let Some(t) = &r.tree
            && !a.keep_trees
        {
            let _ = prepare::remove(t);
        }
    }
    if res.verdict == Verdict::Differs && a.explain_oleans {
        res.olean_diffs = olean_diffs(&r0, &s0);
    }
    // Trees: slean's of an agreeing package go; everything goes with --prune, except the first
    // round's trees of a package that differs, kept to look into.
    let agree = res.verdict.agrees();
    let differs = matches!(
        res.verdict,
        Verdict::Differs | Verdict::LeanDiffers | Verdict::HeartbeatTimeouts | Verdict::MvarNumbers
    );
    let first: Vec<&Option<PathBuf>> = [res.reference.first(), res.slean.first()]
        .into_iter()
        .flatten()
        .map(|r| &r.tree)
        .collect();
    for r in res
        .slean
        .iter()
        .chain(res.reference.iter().skip(if a.prune { 0 } else { 1 }))
    {
        let is_slean = res.slean.iter().any(|s| std::ptr::eq(s, r));
        let kept_for_bisect = differs && first.iter().any(|t| std::ptr::eq(*t, &r.tree));
        if let Some(t) = &r.tree
            && !a.keep_trees
            && !kept_for_bisect
            && (a.prune || (is_slean && agree) || !is_slean)
        {
            let _ = prepare::remove(t);
        }
    }
    // Each side's parked toolchain copy (kept only so that its rounds share one binary) goes.
    let _ = prepare::remove(&cache.join("toolchain-parked").join(pkg.key()));
    if a.prune {
        let _ = prepare::remove(&prepared.base);
        let _ = prepare::remove(
            &cache
                .join("base")
                .join(format!("{}.prepared.json", pkg.key())),
        );
    }
    res
}

/// What differs in the modules whose `.olean` files do ([`slean_oracle::builds`]), of at most three
/// build directories.
fn olean_diffs(r: &SideRun, s: &SideRun) -> Vec<String> {
    let (Some(rt), Some(st)) = (&r.tree, &s.tree) else {
        return vec![];
    };
    if !rt.is_dir() || !st.is_dir() {
        return vec![
            "(build trees gone: rerun with --fresh-reference to explain .olean differences)".into(),
        ];
    }
    let (differ, _, _) = compare::output_differences(&r.outputs, &s.outputs);
    let mut roots: Vec<String> = vec![];
    for f in differ.iter().filter(|f| f.ends_with(".olean")) {
        if let Some(i) = f.find(".lake/build/") {
            let root = f[..i + ".lake/build".len()].to_string();
            if !roots.contains(&root) {
                roots.push(root);
            }
        }
    }
    let mut out = vec![];
    for root in roots.iter().take(3) {
        match slean_oracle::builds::hold(&[rt.join(root)], &[st.join(root)]) {
            Ok(held) => out.extend(held.differ.into_iter().filter(|l| l.contains(".olean: "))),
            Err(e) => out.push(format!("{root}: {e}")),
        }
    }
    out
}

/// Free space in GB of the file system holding `dir` (`df -Pk`), if `df` answers.
fn free_gb(dir: &Path) -> Option<u64> {
    let o = std::process::Command::new("df")
        .args(["-Pk"])
        .arg(dir)
        .output()
        .ok()?;
    let text = String::from_utf8_lossy(&o.stdout);
    let kb: u64 = text
        .lines()
        .nth(1)?
        .split_whitespace()
        .nth(3)?
        .parse()
        .ok()?;
    Some(kb / (1024 * 1024))
}

/// FR94: the modules of a package's first builds. A build that was stopped says nothing of the
/// modules it did not reach.
fn counted_modules(p: &PackageResult) -> Option<modules::Modules> {
    let (r, s) = (p.reference.first()?, p.slean.first()?);
    (!r.exit.limit() && !s.exit.limit()).then(|| modules::compare(&r.compared(), &s.compared()))
}

/// Ends a note [`rejudge`] makes, so that judging again replaces it.
const JUDGED: [&str; 2] = [
    "differ only in heartbeat counts (not compared: spec 001 FR5, DEC-4)",
    "this report does not say what slean's package packs hold (spec 040 FR94)",
];

/// FR94: how many modules the runs of slean's a verdict rests on (every round, the first A/B
/// build) may be missing, their report not saying what their package packs hold.
fn untold(p: &PackageResult) -> usize {
    let Some(r0) = p.reference.first() else {
        return 0;
    };
    let runs = p.slean.iter().chain(p.slean_ab.first());
    runs.filter(|s| s.packs.is_none() && !s.exit.limit())
        .map(|s| {
            modules::compare(&r0.compared(), &s.compared())
                .unknown
                .len()
        })
        .max()
        .unwrap_or(0)
}

/// A package's verdict, problems and module counts from its recorded runs, replacing any it had,
/// and the A/B experiment's (FR23: the first A/B build's Lean results against the reference's).
fn rejudge(p: &mut PackageResult, lean_results: bool) {
    let (verdict, problems, notes) = judge(&p.reference, &p.slean, lean_results);
    p.verdict = verdict;
    p.problems = problems;
    p.notes.retain(|n| !JUDGED.iter().any(|j| n.ends_with(j)));
    p.notes.extend(notes);
    p.modules = counted_modules(p);
    let n = untold(p);
    if n > 0 {
        p.notes.push(format!(
            "{n} module(s) the reference built may be missing on slean: {}",
            JUDGED[1]
        ));
    }
    if let (Some(r0), Some(ab0)) = (p.reference.first(), p.slean_ab.first()) {
        let (v, ab) = compare::compare_lean_results(&r0.compared(), &ab0.compared());
        p.ab_verdict = Some(v);
        p.problems
            .extend(ab.into_iter().map(|p| format!("A/B build: {p}")));
    }
}

/// `corpus report --recompare`: the verdicts again from the recorded runs, with the current
/// comparison rules. A package that was not prepared, or one of whose builds could not be made,
/// stays that, with its reason.
fn recompare(r: &mut Report) {
    for p in r.packages.iter_mut() {
        if !p.slean.is_empty() && p.verdict != Verdict::NotPrepared {
            rejudge(p, r.out_of_the_box);
        }
    }
}

/// The results of an earlier report a run of `slean` reuses (`--resume`), with their modules
/// counted (FR94). A verdict on Lean's results made before modules were counted is made again from
/// the runs it recorded, and a package those cannot tell of is built again. A byte comparison's
/// stands: it compared the outputs, and may have read build trees that are gone.
fn reusable(old: Report, slean: Option<&str>, any: bool) -> Vec<PackageResult> {
    let other = old.slean.as_deref() != slean;
    if other && !any {
        return vec![];
    }
    let from = old.slean.as_deref().unwrap_or("none");
    let mut kept = vec![];
    for mut p in old.packages {
        if p.key.is_empty() || p.verdict == Verdict::NotPrepared {
            continue;
        }
        if p.modules.is_none() && !p.slean.is_empty() {
            if old.out_of_the_box {
                rejudge(&mut p, true);
                if untold(&p) > 0 {
                    continue;
                }
            } else {
                p.modules = counted_modules(&p);
            }
        }
        if other {
            // From another slean only agreement is kept: the rest is built again.
            if !matches!(p.verdict, Verdict::Identical | Verdict::LeanMatch) {
                continue;
            }
            p.notes.push(format!(
                "result of an earlier run with another slean ({from})"
            ));
        }
        kept.push(p);
    }
    kept
}

/// A package's verdict and problems from its runs (FR3–FR5, FR9): the first rounds compared, the
/// no-op rebuilds compared, and every later round checked against its side's first; out of the
/// box (FR18, `lean_results`) on Lean's results only, without comparing outputs.
pub fn judge(
    reference: &[SideRun],
    slean: &[SideRun],
    lean_results: bool,
) -> (Verdict, Vec<String>, Vec<String>) {
    let (Some(r0), Some(s0)) = (reference.first(), slean.first()) else {
        return (Verdict::ReferenceOnly, vec![], vec![]);
    };
    let mut notes = vec![];
    let hb = compare::heartbeat_only_blocks(&r0.log, &s0.log);
    if hb > 0 {
        notes.push(format!(
            "{hb} job block(s) differ only in heartbeat counts (not compared: spec 001 FR5, DEC-4)"
        ));
    }
    // FR22 (spec 001 DEC-7): a module whose `.olean` parts differ in bytes but are the same module
    // but for theorem proofs is accepted, read from both sides' kept trees.
    let accepted = if lean_results {
        None
    } else {
        Some(equiv::accept_equivalent(
            &r0.outputs,
            &s0.outputs,
            r0.tree.as_deref(),
            s0.tree.as_deref(),
        ))
    };
    if let Some(a) = &accepted {
        if !a.equivalent.is_empty() {
            let proofs: usize = a.equivalent.iter().map(|(_, n)| n).sum();
            let names: Vec<&str> = a.equivalent.iter().map(|(m, _)| m.as_str()).collect();
            notes.push(format!(
                "{} module(s)' .olean parts differ in bytes but are equivalent, {proofs} theorem proof(s) differing (spec 001 DEC-7): {}",
                a.equivalent.len(),
                names.join(", ")
            ));
        }
    }
    let accepted_side = compare::Side {
        outputs: accepted.as_ref().map_or(&s0.outputs, |a| &a.outputs),
        ..s0.compared()
    };
    let sides = (r0.compared(), accepted_side);
    let (verdict, mut problems) = if lean_results {
        compare::compare_lean_results(&sides.0, &sides.1)
    } else {
        compare::compare(&sides.0, &sides.1, 8)
    };
    // FR123, FR135: what the package's programs and tests do.
    let (differ, untested) = programs::compare(&r0.programs, &s0.programs);
    let verdict = match verdict.agrees() && !untested.is_empty() {
        true => Verdict::NotAllTested,
        false => verdict,
    };
    problems.extend(untested);
    let compared = problems.len();
    problems.extend(differ);
    if let Some(a) = &accepted {
        for (module, why) in &a.not_equivalent {
            problems.push(format!("{module}.olean is not equivalent: {why}"));
        }
    }
    // FR9: the no-op rebuilds end alike and write nothing on either side.
    if let (Some(rn), Some(sn)) = (&r0.noop, &s0.noop) {
        if rn.exit != sn.exit {
            problems.push(format!(
                "the no-op rebuild ends with {} on the reference, {} on slean",
                rn.exit, sn.exit
            ));
        }
        if rn.changed != sn.changed && !lean_results {
            problems.push(format!(
                "the no-op rebuild writes {:?} on the reference, {:?} on slean",
                rn.changed, sn.changed
            ));
        }
    }
    // Later rounds must repeat the first round's outputs on each side (determinism).
    for (name, runs) in [("reference", reference), ("slean", slean)] {
        for (i, r) in runs.iter().enumerate().skip(1) {
            if (r.outputs != runs[0].outputs && !lean_results) || r.exit != runs[0].exit {
                problems.push(format!(
                    "the {name}'s round {} differs from its first round",
                    i + 1
                ));
            }
        }
    }
    // FR94: slean's later rounds too, whose caches are warm: every module, on Lean's results (a
    // byte comparison holds each round's outputs to the first's).
    if lean_results {
        for (i, s) in slean.iter().enumerate().skip(1) {
            for l in modules::missing(&r0.compared(), &s.compared()) {
                problems.push(format!("slean's round {}: {l}", i + 1));
            }
        }
    }
    // A difference only in heartbeat timeouts or metavariable numbers stays one, and so does what wasn't tested, unless
    // the no-op or later rounds add a problem of their own.
    let verdict = if problems.is_empty()
        || verdict == Verdict::Timeout
        || (matches!(
            verdict,
            Verdict::HeartbeatTimeouts | Verdict::MvarNumbers | Verdict::NotAllTested
        ) && problems.len() == compared)
    {
        verdict
    } else if lean_results {
        Verdict::LeanDiffers
    } else {
        Verdict::Differs
    };
    (verdict, problems, notes)
}

#[cfg(test)]
mod verdict_tests {
    use super::{PackageResult, verdicts};

    /// spec 040 FR94, spec 004 FR82: a run ends with an error when a package's builds do not agree, and
    /// when one could not be fetched or built, naming it; and with success when they all agree.
    #[test]
    fn a_run_whose_packages_do_not_agree_fails() {
        let package = |verdict: &str| -> PackageResult {
            let json = serde_json::json!({"name": "a/b", "rev": "0", "verdict": verdict});
            serde_json::from_value(json).unwrap()
        };
        let good = ["identical", "same-failure", "lean-match", "reference-only"];
        assert_eq!(verdicts(&good.map(package)), Ok(()));
        for bad in [
            "differs",
            "lean-differs",
            "timeout",
            "not-prepared",
            "not-all-tested",
        ] {
            let e = verdicts(&[package("identical"), package(bad)]).unwrap_err();
            assert!(e.starts_with("corpus: 1 of 2 packages: a/b "), "{e}");
        }
    }
}

#[cfg(test)]
mod args_tests {
    use clap::Parser;

    /// spec 040 FR80: `--allow-other-reference` lets a run take another Lean version's stock
    /// toolchain as its reference; without it the reference must be the branch's release.
    #[test]
    fn other_lean_versions_need_allow_other_reference() {
        let parse = |extra: &[&str]| {
            let argv = ["cargo xtask corpus", "run"]
                .into_iter()
                .chain(extra.iter().copied());
            super::CorpusArgs::try_parse_from(argv).unwrap()
        };
        assert!(parse(&["--allow-other-reference"]).allow_other_reference);
        assert!(!parse(&[]).allow_other_reference);
    }
}

#[cfg(test)]
mod ab_tests {
    use clap::Parser;

    /// spec 040 FR83: an A/B run alternates plain and A/B builds after the first plain round,
    /// `--ab-rounds` of each, the A/B builds with the extra environment (`{log}` expanded).
    #[test]
    fn ab_builds_alternate_with_plain_ones() {
        let argv = [
            "cargo xtask corpus",
            "run",
            "--out-of-the-box",
            "--ab-env",
            "SLEAN_TUNE=jit-threshold=2",
            "--ab-env",
            "SLEAN_LOG=jit={log}.jit.log",
        ];
        let a = super::CorpusArgs::try_parse_from(argv).unwrap();
        assert_eq!(a.ab_rounds, 2);
        let base = vec![("X".to_string(), "1".to_string())];
        let sides = super::ab_sides(&a, &base, std::path::Path::new("/logs/p"));
        let order: Vec<(&str, usize)> = sides.iter().map(|(s, r, _)| (*s, *r)).collect();
        assert_eq!(
            order,
            [("slean-ab", 0), ("slean", 1), ("slean-ab", 1)],
            "after the first plain build: A/B, plain, A/B"
        );
        let ab_env = &sides[0].2;
        assert!(ab_env.contains(&("X".to_string(), "1".to_string())));
        assert!(ab_env.contains(&("SLEAN_TUNE".to_string(), "jit-threshold=2".to_string())));
        assert!(ab_env.contains(&(
            "SLEAN_LOG".to_string(),
            "jit=/logs/p/slean-ab-0.jit.log".to_string()
        )));
        assert_eq!(
            sides[1].2, base,
            "plain builds keep slean's own environment"
        );
        // No --ab-env: no extra builds.
        let plain = super::CorpusArgs::try_parse_from(["cargo xtask corpus", "run"]).unwrap();
        assert!(super::ab_sides(&plain, &base, std::path::Path::new("/l")).is_empty());
    }
}

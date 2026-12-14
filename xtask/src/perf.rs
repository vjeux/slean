//! `cargo xtask perf`: instructions and wall time of slean against the reference Lean on the
//! oracle's items, written to `perf/results/` and `perf/README.md` (see slean-oracle's `perf`).

use crate::oracle::{build_slean, repo_root, work_dir};
use clap::Parser;
use slean_oracle::corpora::{self, Options};
use slean_oracle::corpus::{Ctx, Item, Mode};
use slean_oracle::perf::{self, PerfReport};
use slean_oracle::process;
use slean_oracle::slean::Slean;
use slean_oracle::toolchain::Reference;
use std::path::PathBuf;

pub const USAGE: &str =
    "  perf [--corpus C] [--filter S] [--runs N] [--slean BIN] [--no-write] [...]
      Measure instructions and wall time of slean against the reference Lean v4.36.0 on the
      oracle's items (default: lean-bench), and write perf/results/<date>-<commit>.json and
      the table perf/README.md. `cargo xtask perf --help` lists the options.
";

#[derive(Parser)]
#[command(
    name = "cargo xtask perf",
    about = "Measure slean against the reference Lean on the oracle's items"
)]
struct PerfArgs {
    /// Corpora whose kernel and program items are measured (default: lean-bench).
    #[arg(long)]
    corpus: Vec<String>,
    /// Only items whose id contains one of these substrings (`corpus:S`: in that corpus only).
    #[arg(long)]
    filter: Vec<String>,
    /// Skip items whose id contains one of these substrings (`corpus:S`: in that corpus only).
    #[arg(long)]
    exclude: Vec<String>,
    /// Only these modes: kernel, elab (both by default).
    #[arg(long)]
    mode: Vec<String>,
    /// Rounds: each side runs this many times per item, alternating; the best is kept.
    #[arg(long, default_value_t = 3)]
    runs: u32,
    /// Extra environment of slean's measured runs, `KEY=VALUE` (repeatable), e.g. `SLEAN_RUST=none`.
    #[arg(long)]
    slean_env: Vec<String>,
    /// The slean binary (default: build `slean` in release mode).
    #[arg(long)]
    slean: Option<PathBuf>,
    /// The reference toolchain directory (default: elan's leanprover/lean4:v4.36.0).
    #[arg(long)]
    reference: Option<PathBuf>,
    /// The reference may be another Lean release than v4.36.0: another version's stock toolchain
    /// as `--reference`, measured against slean's build for it (spec 036 FR5).
    #[arg(long)]
    allow_other_reference: bool,
    /// Only measure slean (a comparison of slean builds by instructions needs no reference runs).
    #[arg(long)]
    slean_only: bool,
    /// Only measure the reference.
    #[arg(long)]
    reference_only: bool,
    /// Also items that need large downloads or long builds.
    #[arg(long)]
    full: bool,
    /// A name for the machine in the results.
    #[arg(long)]
    machine_id: Option<String>,
    /// Measure even when the machine is busy at the start (spec 004 FR7 refuses by default).
    #[arg(long)]
    busy_ok: bool,
    /// Also write the report (JSON) to this file, e.g. with --no-write for a one-off comparison.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Print the table without writing perf/.
    #[arg(long)]
    no_write: bool,
    /// Parallel jobs for the oracle checks that come first (measurements run one at a time).
    #[arg(long, short)]
    jobs: Option<usize>,
    /// The oracle's work directory (default: $SLEAN_ORACLE_DIR, or ~/.cache/slean-oracle).
    #[arg(long)]
    work_dir: Option<PathBuf>,
    /// Don't compute the measured slean's port progress (it reads the git history of every
    /// ported module).
    #[arg(long)]
    no_port_progress: bool,
}

fn git(args: &[&str]) -> String {
    std::process::Command::new("git")
        .args(args)
        .current_dir(repo_root())
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let argv = std::iter::once("cargo xtask perf".to_string()).chain(args);
    let a = match PerfArgs::try_parse_from(argv) {
        Ok(a) => a,
        Err(e) => e.exit(),
    };
    process::install_signal_handlers();
    // spec 004 FR7: timing refuses a loaded machine (other jobs would be measured too); each
    // measured run records the load next to its major page faults.
    let load = slean_oracle::machine::refuse_if_busy(
        "timing measurements",
        "would include other jobs' noise",
        a.busy_ok,
    )?;
    if let Some(l) = load {
        eprintln!("perf: 1-minute load at the start: {l:.2}");
    }
    // spec 004 FR18: perf numbers come from the LTO (release) build; the gates' no-LTO `gate`
    // build is for correctness, not for perf claims.
    if let Some(s) = &a.slean
        && crate::startup::baseline_for(s) == crate::startup::GATE_BASELINE
    {
        eprintln!(
            "perf: WARNING: {} is a no-LTO gate build: build with `cargo xtask slean --lto` for numbers cited under the 2% rule",
            s.display()
        );
    } else {
        eprintln!("perf: numbers from an LTO (release) build, the build perf claims cite");
    }
    let work = work_dir(a.work_dir);
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let work = work.canonicalize().map_err(|e| e.to_string())?;
    let reference = Reference::locate(
        a.reference.as_deref(),
        a.allow_other_reference,
        &work.join("logs"),
    )?;
    let slean = if a.reference_only {
        None
    } else {
        let bin = match a.slean {
            Some(p) => p,
            None => build_slean()?,
        };
        // `--slean-env KEY=VALUE`: measured with that environment (e.g. SLEAN_RUST=none).
        let env = a
            .slean_env
            .iter()
            .map(|kv| {
                kv.split_once('=')
                    .map(|(k, v)| (k.to_string(), v.to_string()))
                    .ok_or_else(|| format!("--slean-env {kv}: expected KEY=VALUE"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        // Timing A/B: import images off unless asked (spec 040 FR17), so no measured run saves
        // or loads an image.
        let mut env = env;
        if !env.iter().any(|(k, _)| k == "SLEAN_IMAGES") {
            env.push(("SLEAN_IMAGES".to_string(), "0".to_string()));
        }
        Some(Slean::with_env(&bin, env)?)
    };
    let jobs = a.jobs.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    });
    let ctx = Ctx::new(work.clone(), jobs, reference, slean, false, true)?;
    let modes = a
        .mode
        .iter()
        .map(|m| Mode::parse(m))
        .collect::<Result<Vec<_>, _>>()?;
    let names = if a.corpus.is_empty() {
        vec!["lean-bench".to_string()]
    } else {
        a.corpus
    };
    // `--filter corpus:S` and `--exclude corpus:S` apply to that corpus only.
    let scoped = |list: &[String], name: &str| -> Vec<String> {
        list.iter()
            .filter_map(|f| match f.split_once(':') {
                Some((c, s)) if names.iter().any(|n| n == c) => (c == name).then(|| s.to_string()),
                _ => Some(f.clone()),
            })
            .collect()
    };
    let mut items: Vec<(String, Item)> = vec![];
    for name in &names {
        let c = corpora::by_name(name).ok_or_else(|| format!("unknown corpus {name:?}"))?;
        eprintln!("perf: preparing {name}");
        let opts = Options {
            full: a.full,
            filter: scoped(&a.filter, name),
            exclude: scoped(&a.exclude, name),
            busy_ok: true,
            affected: None,
        };
        for i in c.prepare(&ctx, &opts)?.items {
            let mode = i.mode();
            let kind_ok = matches!(
                i.task,
                slean_oracle::corpus::Task::Kernel(_)
                    | slean_oracle::corpus::Task::Cmd(_)
                    | slean_oracle::corpus::Task::OleanCheck(_)
                    | slean_oracle::corpus::Task::Module(_)
            );
            if kind_ok && (modes.is_empty() || modes.contains(&mode)) {
                items.push((name.clone(), i));
            }
        }
    }
    let mut commit = git(&["rev-parse", "--short=12", "HEAD"]);
    if !git(&["status", "--porcelain", "--untracked-files=no"]).is_empty() {
        commit.push_str("-dirty");
    }
    let mut report = perf::measure_sides(
        &ctx,
        &items,
        a.runs,
        &commit,
        perf::describe_machine(a.machine_id),
        !a.slean_only,
    )?;
    // Port progress of the measured slean (the share of Lean's implementation in Rust).
    // (`--no-port-progress`: skipped; it reads the git history of every ported module.)
    if let Some(sl) = ctx.slean.as_ref().filter(|_| !a.no_port_progress) {
        let src = work.join("src").join("lean4");
        slean_oracle::fetch::git_checkout(
            corpora::lean_tests::URL,
            corpora::lean_tests::REV,
            &src,
            &work.join("logs"),
        )?;
        let sizes = slean_oracle::porting::implementation_modules(&src.join("src"))?;
        let mut p = slean_oracle::porting::progress_of(&sizes, &sl.bin)?;
        // The porting rate per agent over the last 24 hours.
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs() as i64)
            .unwrap_or(0);
        let since = now - 24 * 3600;
        let entries = slean_oracle::porting::port_entries(&sl.bin)?;
        let modules: Vec<String> = entries
            .iter()
            .filter(|e| e.switchable())
            .map(|e| e.module.clone())
            .collect();
        let starts = slean_oracle::porting::port_start_times(&repo_root(), &modules);
        p.rates = slean_oracle::porting::owner_rates(
            &sizes,
            &entries,
            &starts,
            &|m| crate::porting::owner(m).to_string(),
            since,
            now,
        );
        p.rate_hours = 24.0;
        report.port = Some(p);
    }
    ctx.save_file_hashes()?;
    let dir = repo_root().join("perf");
    let results = dir.join("results");
    if let Some(out) = &a.out {
        slean_oracle::cache::write_atomic(
            out,
            &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
        )?;
        eprintln!("perf: wrote {}", out.display());
    }
    let page = page(Some(&report))?;
    if a.no_write {
        println!("{page}");
        return Ok(());
    }
    let name = format!("{}-{}.json", report.date.replace(':', ""), report.commit);
    let file = results.join(name);
    slean_oracle::cache::write_atomic(
        &file,
        &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
    )?;
    slean_oracle::cache::write_atomic(&dir.join("README.md"), page.as_bytes())?;
    let (n, ins, wall) = perf::summary(&report);
    println!(
        "perf: {} items, {n} compared; geometric mean of slean/Lean: instructions {}, wall {}",
        report.items.len(),
        ins.map(|v| format!("{v:.3}")).unwrap_or_else(|| "—".into()),
        wall.map(|v| format!("{v:.3}"))
            .unwrap_or_else(|| "—".into())
    );
    println!(
        "wrote {} and {}",
        file.display(),
        dir.join("README.md").display()
    );
    Ok(())
}

/// The scoreboard page (perf/README.md): the committed results (plus `new`, not yet written),
/// then the repository's spec coverage and unsafe code (`crate::scoreboard`).
pub fn page(new: Option<&PerfReport>) -> Result<String, String> {
    let results = repo_root().join("perf").join("results");
    let mut history: Vec<PerfReport> = vec![];
    if let Ok(entries) = std::fs::read_dir(&results) {
        for e in entries.flatten() {
            if e.path().extension().is_some_and(|x| x == "json") {
                let text = std::fs::read(e.path()).map_err(|e| e.to_string())?;
                history.push(
                    serde_json::from_slice(&text)
                        .map_err(|err| format!("{}: {err}", e.path().display()))?,
                );
            }
        }
    }
    if let Some(r) = new {
        history.push(r.clone());
    }
    history.sort_by(|x, y| x.date.cmp(&y.date));
    Ok(perf::table(&history) + &crate::scoreboard::sections()?)
}

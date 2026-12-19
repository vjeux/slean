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
    /// Extra environment of slean's measured runs, `KEY=VALUE` (repeatable), e.g. `SLEAN_IMAGES=1`.
    #[arg(long)]
    slean_env: Vec<String>,
    /// The slean binary (default: build `slean` in release mode).
    #[arg(long)]
    slean: Option<PathBuf>,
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
    /// spec 004 FR49: measure the default path: the fork server on (no FR48 variable), import
    /// images as slean defaults them, each run watched whole (wall time, the tree's CPU time and
    /// peak `Pss_Anon`, the fork server it starts included) instead of counted with `perf stat`.
    /// Writes nothing under perf/ (its numbers are no instruction counts).
    #[arg(long)]
    default_path: bool,
    /// Parallel jobs for the oracle checks that come first (measurements run one at a time).
    #[arg(long, short)]
    jobs: Option<usize>,
    /// The oracle's work directory (default: $SLEAN_ORACLE_DIR, or ~/.cache/slean-oracle).
    #[arg(long)]
    work_dir: Option<PathBuf>,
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

/// spec 004 FR48: the environment every measured `lean` gets unless the caller sets it: a `lean`
/// that runs by itself, not the fork server's client (post-merge cycle 317, Dec 18: core/simp read
/// 8 M instructions instead of 47 G, core/structural 8 M instead of 70 G).
pub const MEASURED_ENV: &[(&str, &str)] = &[NO_FORK_SERVER];

/// spec 004 FR48: spec 042 FR4's variable for a `lean` that runs by itself.
pub const NO_FORK_SERVER: (&str, &str) = ("SLEAN_INTERNAL_NO_FORK_SERVER", "1");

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
        && crate::startup::gate_build(s)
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
    let reference = Reference::locate(None, false, &work.join("logs"))?;
    let slean = if a.reference_only {
        None
    } else {
        let bin = match a.slean {
            Some(p) => p,
            None => build_slean()?,
        };
        // `--slean-env KEY=VALUE`: measured with that environment (e.g. SLEAN_IMAGES=1).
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
        if !a.default_path && !env.iter().any(|(k, _)| k == "SLEAN_IMAGES") {
            env.push(("SLEAN_IMAGES".to_string(), "0".to_string()));
        }
        // spec 004 FR48: a measured `lean` runs by itself: one the fork server serves (spec 042 FR4,
        // the default since 45fd0fb9) retires its client's 8 M instructions whatever the work.
        for (k, v) in MEASURED_ENV.iter().filter(|_| !a.default_path) {
            if !env.iter().any(|(e, _)| e == k) {
                env.push((k.to_string(), v.to_string()));
            }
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
            selection: None,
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
    let report = perf::measure_sides(
        &ctx,
        &items,
        a.runs,
        &commit,
        perf::describe_machine(a.machine_id),
        !a.slean_only,
        a.default_path,
    )?;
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
    if a.no_write || a.default_path {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR48: every measured `lean` runs by itself (the fork server's client retires 8 M
    /// instructions whatever the item's work), unless the caller sets the variable.
    #[test]
    fn measured_runs_run_lean_by_itself() {
        assert!(MEASURED_ENV.contains(&("SLEAN_INTERNAL_NO_FORK_SERVER", "1")));
    }

    /// spec 004 FR44: no hostname or home path anywhere under perf/, whose results the gates
    /// write and commit.
    #[test]
    fn perf_results_have_no_hostnames_or_home_paths() {
        let perf = repo_root().join("perf");
        let mut files = vec![];
        crate::util::walk(&perf, &mut files);
        assert!(!files.is_empty(), "no perf/ results");
        let mut bad = vec![];
        for f in &files {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            for needle in crate::lander::INTERNAL_NEEDLES {
                if text.contains(needle) {
                    bad.push(format!("{}: contains {needle:?}", f.display()));
                }
            }
            // A home path in its short form (`~/work/…`); the tools' own dot directories
            // (`~/.cache/slean-oracle/…`, named in reports) are no one's.
            if text
                .match_indices("~/")
                .any(|(i, _)| !text[i + 2..].starts_with('.'))
            {
                bad.push(format!("{}: contains a home path (~/…)", f.display()));
            }
        }
        assert!(bad.is_empty(), "{bad:#?}");
    }
}

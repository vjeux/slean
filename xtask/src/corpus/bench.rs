//! `corpus bench` (spec 041 FR10): one command timed in one tree with each of several
//! toolchains, alternating their order every round, in the environment the corpus builds use.
//! It measures what a no-op `lake build` costs (loading, planning, trace checks) for a change to
//! Lake's code paths, before against after. With `--rust-bisect`, it finds which of slean's
//! ports cost user-space instructions on the command (`cargo xtask perf --rust-bisect`'s search,
//! spec 040 FR24, over a command instead of benchmark items): instruction counts do not depend
//! on the machine's load.

use super::prepare;
use slean_oracle::process::{self, Exit, Usage};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The runs of one toolchain: wall seconds, peak RSS in KB and user-space instructions.
type Runs = Vec<(f64, u64, Option<u64>)>;

/// One run of `cmd` in `tree` with `toolchain`, `own` set, under `perf stat` when `perf`.
fn run_once(
    tree: &Path,
    toolchain: &Path,
    jobs: usize,
    own: &[(String, String)],
    cmd: &[String],
    perf: bool,
    scratch: &Path,
    tag: &str,
) -> Result<Usage, String> {
    let (prog, args) = cmd.split_first().ok_or("corpus bench: no command")?;
    let bin = toolchain.join("bin");
    let mut spec = prepare::build_spec(
        &bin.join(prog),
        args,
        tree,
        &bin,
        jobs,
        &scratch.join(format!("cache-{tag}")),
        &[],
        own,
        None,
        Duration::from_secs(3600),
    );
    spec.perf = perf;
    let log = scratch.join(format!("{tag}.log"));
    let o = process::run(&spec, &log)?;
    if o.exit != Exit::Code(0) {
        return Err(format!(
            "{}: `{}` ended with {} (log: {})",
            toolchain.display(),
            cmd.join(" "),
            o.exit,
            log.display()
        ));
    }
    Ok(o.usage)
}

fn scratch_dir() -> Result<PathBuf, String> {
    let scratch = std::env::temp_dir().join(format!("corpus-bench-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    Ok(scratch)
}

#[allow(clippy::too_many_arguments)]
pub fn run(
    tree: &Path,
    toolchains: &[PathBuf],
    rounds: usize,
    jobs: usize,
    env: &[(String, String)],
    cmd: &[String],
    perf: bool,
) -> Result<(), String> {
    if cmd.is_empty() {
        return Err(
            "usage: cargo xtask corpus bench <tree> --toolchain DIR... [--rounds N] -- lake build …"
                .into(),
        );
    }
    if toolchains.is_empty() {
        return Err("corpus bench: no --toolchain".into());
    }
    let scratch = scratch_dir()?;
    let mut runs: Vec<Runs> = vec![vec![]; toolchains.len()];
    for round in 0..rounds.max(1) {
        for k in 0..toolchains.len() {
            let i = if round % 2 == 0 {
                k
            } else {
                toolchains.len() - 1 - k
            };
            let u = run_once(
                tree,
                &toolchains[i],
                jobs,
                env,
                cmd,
                perf,
                &scratch,
                &format!("{i}-{round}"),
            )?;
            runs[i].push((u.wall_s, u.max_rss_kb, u.instructions));
        }
    }
    for (tc, r) in toolchains.iter().zip(&runs) {
        println!("{}: {}", tc.display(), summary(r));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// `min, median, max` wall time, the peak RSS and the fewest instructions of a toolchain's runs.
pub fn summary(runs: &Runs) -> String {
    let mut w: Vec<f64> = runs.iter().map(|r| r.0).collect();
    w.sort_by(f64::total_cmp);
    let rss = runs.iter().map(|r| r.1).max().unwrap_or(0);
    let instructions = runs
        .iter()
        .filter_map(|r| r.2)
        .min()
        .map(|n| format!(", {:.3} G instructions", n as f64 / 1e9))
        .unwrap_or_default();
    match (w.first(), w.last()) {
        (Some(min), Some(max)) => format!(
            "min {min:.3} s, median {:.3} s, max {max:.3} s, peak RSS {} MB{instructions} ({} runs)",
            w[w.len() / 2],
            rss / 1024,
            w.len()
        ),
        _ => "no runs".into(),
    }
}

/// `--rust-bisect`: the ports (Lake's included) whose cost on `cmd` exceeds `threshold_pct` of
/// what every port together costs, by instructions with every port on against every port but
/// the group on.
pub fn rust_bisect(
    tree: &Path,
    toolchain: &Path,
    jobs: usize,
    env: &[(String, String)],
    cmd: &[String],
    fanout: usize,
    threshold_pct: f64,
    always_on: &[String],
) -> Result<(), String> {
    let lean = toolchain.join("bin").join("lean");
    // Ports that cannot be switched off alone stay on in every configuration.
    let ported: Vec<String> = super::bisect::ported_modules_with(&lean, true)?
        .into_iter()
        .filter(|m| !always_on.contains(m))
        .collect();
    let on_always: Vec<String> = always_on.to_vec();
    let scratch = scratch_dir()?;
    let counter = std::sync::atomic::AtomicUsize::new(0);
    let measure = |configs: &[Vec<String>]| -> Result<Vec<u64>, String> {
        let results = crate::util::par_map(configs, 4, |on| {
            let n = counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let mut own = env.to_vec();
            let all_on: Vec<String> = on.iter().chain(&on_always).cloned().collect();
            let rust = if all_on.is_empty() {
                "none".to_string()
            } else {
                all_on.join(",")
            };
            own.push(("SLEAN_RUST".to_string(), rust));
            run_once(
                tree,
                toolchain,
                jobs,
                &own,
                cmd,
                true,
                &scratch,
                &format!("b{n}"),
            )
            .and_then(|u| {
                u.instructions
                    .ok_or_else(|| "no instruction count".to_string())
            })
            .map_err(|e| {
                // A configuration that fails names the ports it had off.
                let off: Vec<&str> = ported
                    .iter()
                    .filter(|m| !on.contains(m))
                    .map(|s| s.as_str())
                    .collect();
                format!(
                    "{e}\n  with these {} ports off: {}",
                    off.len(),
                    off.join(",")
                )
            })
        });
        results.into_iter().collect()
    };
    // The threshold in instructions, from what every port costs on the command.
    let base = measure(&[ported.clone(), vec![]])?;
    let threshold = ((base[0] as f64 - base[1] as f64).abs() * threshold_pct / 100.0) as i64;
    let (total, costs, savings) =
        crate::perf_bisect::search(&ported, fanout, threshold.max(1), &measure, &|l| {
            eprintln!("{l}")
        })?;
    println!(
        "every port together: {:+.3} G instructions on `{}`",
        total as f64 / 1e9,
        cmd.join(" ")
    );
    for c in costs.iter().chain(&savings) {
        println!(
            "{:+.3} G\t{}",
            c.instructions as f64 / 1e9,
            c.ports.join(", ")
        );
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041 FR10: a toolchain's runs are summarized by their minimum, median and maximum,
    /// with the fewest instructions when counted.
    #[test]
    fn bench_summaries_are_min_median_max() {
        let r = vec![(2.0, 1024, None), (1.0, 4096, None), (3.0, 2048, None)];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 3.000 s, peak RSS 4 MB (3 runs)"
        );
        let r = vec![
            (2.0, 1024, Some(3_000_000_000)),
            (1.0, 1024, Some(2_500_000_000)),
        ];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 2.000 s, peak RSS 1 MB, 2.500 G instructions (2 runs)"
        );
    }
}

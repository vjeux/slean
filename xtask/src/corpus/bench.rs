//! `corpus bench` (spec 040 FR72): one command timed in one tree with each of several
//! toolchains, alternating their order every round, in the environment the corpus builds use.
//! It measures what a no-op `lake build` costs (loading, planning, trace checks) for a change to
//! Lake's code paths, before against after.

use super::prepare;
use slean_oracle::machine::busy_beside;
use slean_oracle::process::{self, Exit, Usage};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The runs of one toolchain.
type Runs = Vec<Usage>;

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
            runs[i].push(u);
        }
    }
    for (tc, r) in toolchains.iter().zip(&runs) {
        println!("{}: {}", tc.display(), summary(r));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// `min, median, max` wall time, the peak RSS and the fewest instructions of a toolchain's runs, and how much else the machine did
/// beside them (spec 004 FR7).
pub fn summary(runs: &Runs) -> String {
    let sorted = |of: fn(&Usage) -> Option<f64>| {
        let mut all: Vec<f64> = runs.iter().filter_map(of).collect();
        all.sort_by(f64::total_cmp);
        all
    };
    let w = sorted(|r| Some(r.wall_s));
    let rss = runs.iter().map(|r| r.max_rss_kb).max().unwrap_or(0);
    let instructions = runs
        .iter()
        .filter_map(|r| r.instructions)
        .min()
        .map(|n| format!(", {:.3} G instructions", n as f64 / 1e9))
        .unwrap_or_default();
    let others = sorted(|r| Some(r.others?.busy));
    let beside = others.last().map(|most| {
        let median = others[others.len() / 2];
        let busy = runs.iter().filter_map(|r| r.others);
        let busy = busy.max_by(|a, b| a.busy.total_cmp(&b.busy));
        let busy = busy_beside(busy).map(|b| format!("; NO MEASUREMENT: {b} in one"));
        format!(
            "; beside them everything else kept {median:.1} processors busy, at most {most:.1}{}",
            busy.unwrap_or_default()
        )
    });
    match (w.first(), w.last()) {
        (Some(min), Some(max)) => format!(
            "min {min:.3} s, median {:.3} s, max {max:.3} s, peak RSS {} MB{instructions} ({} runs){}",
            w[w.len() / 2],
            rss / 1024,
            w.len(),
            beside.unwrap_or_default()
        ),
        _ => "no runs".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_oracle::machine::Others;

    /// spec 040 FR72: a toolchain's runs are summarized by their minimum, median and maximum,
    /// with the fewest instructions when counted.
    #[test]
    fn bench_summaries_are_min_median_max() {
        let run = |wall_s: f64, mb: u64, instructions| Usage {
            max_rss_kb: mb * 1024,
            instructions,
            ..Usage::wall(Duration::from_secs_f64(wall_s))
        };
        let r = vec![run(2.0, 1, None), run(1.0, 4, None), run(3.0, 2, None)];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 3.000 s, peak RSS 4 MB (3 runs)"
        );
        let r = vec![
            run(2.0, 1, Some(3_000_000_000)),
            run(1.0, 1, Some(2_500_000_000)),
        ];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 2.000 s, peak RSS 1 MB, 2.500 G instructions (2 runs)"
        );
    }

    /// spec 004 FR7: beside a command's times stands what else the machine did, and that they're no measurement where that was much.
    #[test]
    fn what_ran_beside_a_benchmark_is_said() {
        let beside = |busy| Usage {
            others: Some(Others { busy, of: 176 }),
            ..Usage::wall(Duration::from_secs(1))
        };
        let quiet = summary(&vec![beside(0.1), beside(0.3), beside(0.2)]);
        assert!(
            quiet.ends_with("everything else kept 0.2 processors busy, at most 0.3"),
            "{quiet}"
        );
        let much = summary(&vec![beside(0.1), beside(170.0)]);
        assert!(
            much.ends_with(
                "at most 170.0; NO MEASUREMENT: something else kept 170 of the machine's 176 processors busy in one"
            ),
            "{much}"
        );
    }
}

//! `corpus bench` (spec 041 FR10): one command timed in one tree with each of several
//! toolchains, alternating their order every round, in the environment the corpus builds use.
//! It measures what a no-op `lake build` costs (loading, planning, trace checks) for a change to
//! Lake's code paths, before against after.

use super::prepare;
use slean_oracle::process::{self, Exit};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The runs of one toolchain: wall seconds and peak RSS in KB.
type Runs = Vec<(f64, u64)>;

pub fn run(
    tree: &Path,
    toolchains: &[PathBuf],
    rounds: usize,
    jobs: usize,
    env: &[(String, String)],
    cmd: &[String],
) -> Result<(), String> {
    let (prog, args) = cmd.split_first().ok_or(
        "usage: cargo xtask corpus bench <tree> --toolchain DIR... [--rounds N] -- lake build …",
    )?;
    if toolchains.is_empty() {
        return Err("corpus bench: no --toolchain".into());
    }
    let scratch = std::env::temp_dir().join(format!("corpus-bench-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut runs: Vec<Runs> = vec![vec![]; toolchains.len()];
    for round in 0..rounds.max(1) {
        for k in 0..toolchains.len() {
            let i = if round % 2 == 0 {
                k
            } else {
                toolchains.len() - 1 - k
            };
            let bin = toolchains[i].join("bin");
            let spec = prepare::build_spec(
                &bin.join(prog),
                args,
                tree,
                &bin,
                jobs,
                &scratch.join(format!("cache-{i}")),
                &[],
                env,
                None,
                Duration::from_secs(3600),
            );
            let log = scratch.join(format!("{i}-{round}.log"));
            let o = process::run(&spec, &log)?;
            if o.exit != Exit::Code(0) {
                return Err(format!(
                    "{}: `{}` ended with {} (log: {})",
                    toolchains[i].display(),
                    cmd.join(" "),
                    o.exit,
                    log.display()
                ));
            }
            runs[i].push((o.usage.wall_s, o.usage.max_rss_kb));
        }
    }
    for (tc, r) in toolchains.iter().zip(&runs) {
        println!("{}: {}", tc.display(), summary(r));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// `min, median, max` wall time and the peak RSS of a toolchain's runs.
pub fn summary(runs: &Runs) -> String {
    let mut w: Vec<f64> = runs.iter().map(|r| r.0).collect();
    w.sort_by(f64::total_cmp);
    let rss = runs.iter().map(|r| r.1).max().unwrap_or(0);
    match (w.first(), w.last()) {
        (Some(min), Some(max)) => format!(
            "min {min:.3} s, median {:.3} s, max {max:.3} s, peak RSS {} MB ({} runs)",
            w[w.len() / 2],
            rss / 1024,
            w.len()
        ),
        _ => "no runs".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041 FR10: a toolchain's runs are summarized by their minimum, median and maximum.
    #[test]
    fn bench_summaries_are_min_median_max() {
        let r = vec![(2.0, 1024), (1.0, 4096), (3.0, 2048)];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 3.000 s, peak RSS 4 MB (3 runs)"
        );
    }
}

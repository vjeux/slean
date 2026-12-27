//! `corpus bench` (spec 040 FR72): one command timed in one tree with each of several toolchains, by turns (spec 004 FR46), each round with a new copy of
//! each toolchain, in the environment the corpus builds use. It measures what a no-op `lake build` costs (loading, planning, trace checks) for a change to
//! Lake's code paths, before against after, what a file costs (`-- lean FILE`), and with `--from-nothing` what a whole build does.

use super::prepare;
use crate::terms_check;
use slean_oracle::machine::busy_beside;
use slean_oracle::process::{self, Exit, Usage};
use slean_oracle::turns;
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
    from_nothing: bool,
    scratch: &Path,
    tag: &str,
) -> Result<Usage, String> {
    if from_nothing {
        let built = tree.join(".lake/build");
        match std::fs::remove_dir_all(&built) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("{}: {e}", built.display()));
            }
            _ => {}
        }
    }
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
    spec.tree = true;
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
    from_nothing: bool,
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
    // spec 004 FR94
    let programs: Vec<PathBuf> = toolchains.iter().map(|t| t.join("bin/lean")).collect();
    crate::alike::check(&programs)?;
    let rounds = turns::whole(rounds, toolchains.len());
    let scratch = scratch_dir()?;
    let place = terms_check::disk_that_tells(None).unwrap_or_else(std::env::temp_dir);
    let copies = terms_check::own_directory(&place, "corpus-bench");
    let runs = measured(rounds, toolchains, &copies, |round, side, toolchain| {
        let tag = format!("{side}-{round}");
        run_once(
            tree,
            toolchain,
            jobs,
            env,
            cmd,
            perf,
            from_nothing,
            &scratch,
            &tag,
        )
    });
    let _ = std::fs::remove_dir_all(&copies);
    let runs = runs?;
    if from_nothing {
        println!(
            "each run builds the tree's own modules from nothing; its packages were built before the first"
        );
    }
    for (side, tc) in toolchains.iter().enumerate() {
        println!("{}: {}", tc.display(), summary(&runs[side]));
        if side > 0 {
            println!("  {}", by_the_first(&runs[0], &runs[side]));
        }
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// `rounds` rounds of a run of each of `toolchains`, by turns, each round with a new copy of each in `copies`: where a copy's pages lie decides about a
/// percent or more of its times, for as long as it's there.
fn measured(
    rounds: usize,
    toolchains: &[PathBuf],
    copies: &Path,
    mut run: impl FnMut(usize, usize, &Path) -> Result<Usage, String>,
) -> Result<Vec<Runs>, String> {
    let mut runs: Vec<Runs> = vec![vec![]; toolchains.len()];
    for round in 0..rounds {
        let copy = |side: usize| copies.join(side.to_string());
        for side in 0..toolchains.len() {
            prepare::remove(&copy(side))?;
        }
        // (they're made by turns, too: what's made first lies otherwise)
        for side in turns::order(toolchains.len(), round) {
            let toolchain = &toolchains[side];
            let at = |e: std::io::Error| format!("{}: {e}", toolchain.display());
            prepare::cow_copy(&toolchain.canonicalize().map_err(at)?, &copy(side))?;
            prepare::warm_page_cache(&copy(side))?;
        }
        // (of a file that was written just now slean can't say that it's done, and reads it whole)
        std::thread::sleep(terms_check::MOMENT);
        for side in turns::order(toolchains.len(), round) {
            runs[side].push(run(round, side, &copy(side))?);
        }
    }
    Ok(runs)
}

/// What `runs` took by the runs of the first toolchain, each by the one of the same round (spec 004 FR46).
fn by_the_first(first: &Runs, runs: &Runs) -> String {
    let quotients = |of: fn(&Usage) -> f64| {
        let both = first.iter().zip(runs);
        turns::said(both.map(|(a, b)| of(b) / of(a)).collect())
    };
    format!(
        "by the first one's of the same round: {}; its processor time {}",
        quotients(|u| u.wall_s),
        quotients(|u| u.user_s + u.sys_s)
    )
}

/// `min, median, max` wall time, the processors' in the middle, the peak RSS, the most memory that was the command's alone (its whole tree's,
/// where it was watched), and the fewest instructions of a toolchain's runs, and how much else the machine did beside them (spec 004 FR7).
pub fn summary(runs: &Runs) -> String {
    let sorted = |of: fn(&Usage) -> Option<f64>| {
        let mut all: Vec<f64> = runs.iter().filter_map(of).collect();
        all.sort_by(f64::total_cmp);
        all
    };
    let w = sorted(|r| Some(r.wall_s));
    let processors = sorted(|r| Some(r.user_s + r.sys_s));
    let own = runs.iter().filter_map(|r| r.pss_anon_kb).max();
    let own = own.map_or(String::new(), |kb| format!(", {} MB its own", kb / 1024));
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
            "min {min:.3} s, median {:.3} s, max {max:.3} s, processors {:.2} s, peak RSS {} MB{own}{instructions} ({} runs){}",
            w[w.len() / 2],
            processors[processors.len() / 2],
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

    /// spec 040 FR72: a toolchain's runs are summarized by their minimum, median and maximum, with the processors' time, the memory that's the
    /// command's alone, and the fewest instructions when counted.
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
            "min 1.000 s, median 2.000 s, max 3.000 s, processors 0.00 s, peak RSS 4 MB (3 runs)"
        );
        let r = vec![
            run(2.0, 1, Some(3_000_000_000)),
            Usage {
                user_s: 5.0,
                sys_s: 1.25,
                pss_anon_kb: Some(3 << 10),
                ..run(1.0, 1, Some(2_500_000_000))
            },
        ];
        assert_eq!(
            summary(&r),
            "min 1.000 s, median 2.000 s, max 2.000 s, processors 6.25 s, peak RSS 1 MB, 3 MB its own, 2.500 G instructions (2 runs)"
        );
    }

    /// spec 040 FR72, spec 004 FR46: each toolchain runs in each place equally often, from a copy that's new in each round, and is held against the first
    /// one's run of the same round.
    #[test]
    fn a_benchmark_goes_by_turns() {
        let dir = std::env::temp_dir().join(format!("corpus-bench-turns-{}", std::process::id()));
        let toolchains = ["a", "b", "c"].map(|t| dir.join(t));
        for t in &toolchains {
            std::fs::create_dir_all(t).unwrap();
            std::fs::write(t.join("name"), t.file_name().unwrap().as_encoded_bytes()).unwrap();
        }
        let mut asked = String::new();
        // (each run leaves something in its toolchain, and the machine gets slower from run to run; `b` takes a tenth more)
        let runs = measured(
            6,
            &toolchains,
            &dir.join("copies"),
            |round, side, toolchain| {
                assert!(
                    !toolchain.join("left").exists(),
                    "round {round}: an old copy"
                );
                std::fs::write(toolchain.join("left"), "").unwrap();
                asked += &std::fs::read_to_string(toolchain.join("name")).unwrap();
                let slower = 1.0 + 0.001 * asked.len() as f64;
                let own = if side == 1 { 1.1 } else { 1.0 };
                Ok(Usage {
                    user_s: 1.0,
                    ..Usage::wall(Duration::from_secs_f64(own * slower))
                })
            },
        );
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(asked, "abcbcacababcbcacab");
        let runs = runs.unwrap();
        let [b, c] = [1, 2].map(|side| by_the_first(&runs[0], &runs[side]));
        assert!(b.contains(": longer; its processor time 1.000"), "{b}");
        assert!(c.contains(": no difference that shows; its"), "{c}");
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

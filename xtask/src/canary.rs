//! spec 004 FR49: the default-path canary. Three lean-bench programs run the way users run them,
//! with the session server on (spec 044 FR23: no `SLEAN_INTERNAL_NO_SESSION_SERVER`) and the JIT
//! and the kernel's threads as slean defaults them. Each run is watched whole
//! (slean_oracle::tree): its wall time, the CPU time of its tree (the session server it starts
//! included) and the tree's peak `Pss_Anon`. FR48's measurements count a `lean` that runs by
//! itself, so they could not see what the default path does: Dec 18, a server process that skipped
//! the frontend's startup hooks ran every served `lean` without parallel kernel checking
//! (big-proof 3.3 s -> 11.4 s), and `leanchecker --fresh` went single-threaded (2.74 s ->
//! 40.86 s), while every gate stayed green.

use slean_oracle::process::{self, Exit, Spec};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::Duration;

const USAGE: &str = "\
cargo xtask canary [--slean BIN] [--filter ID]... [--rounds N] | --memcheck [--slean BIN]
  spec 004 FR49: the default-path canary: lean-bench's big-proof (`lean BigProof.lean`),
  kernel-check (`leanchecker --fresh Mathlib.Logic.Relation`, with the oracle's Mathlib) and
  lake-parallel (a cold `lake build` of a 40-module package), with the session server on, each run
  watched whole: wall time, the tree's CPU time and its peak Pss_Anon (best of N rounds,
  default 3). BIN defaults to target/slean-toolchain/bin/lean.
  --memcheck: spec 004 FR52's multi-session memory check instead: lake-parallel built cold by the
  `cargo xtask slean --memcheck` toolchain (BIN defaults to target/slean-memcheck-toolchain/bin/lean)
  with SLEAN_DEBUG=memcheck-sites, failing on any memory report.
";

/// The canary's programs, by lean-bench name.
pub const ITEMS: &[&str] = &["big-proof", "kernel-check", "lake-parallel"];

/// The programs the session server serves (a file's `lean`, the module runs Lake runs as
/// processes): each round also runs them by themselves (spec 044 FR23's
/// `SLEAN_INTERNAL_NO_SESSION_SERVER=1`), for the parity check.
pub const SERVED: &[&str] = &["big-proof", "lake-parallel"];

/// spec 004 FR49: the most a served program's wall time may be over its run by itself.
pub const PARITY: f64 = 1.15;

/// spec 004 FR49: the most a program's whole-tree `Pss_Anon` in the release layout may be over its
/// build layout's (its wall time: [`PARITY`]).
pub const PSS_PARITY: f64 = 1.20;

/// lean-bench's main with its `benchmarks/` layout (Dec 18 2026).
pub const REV: &str = "3cd70c85a6030e7a87ebf4180351b192bebe9b6b";

/// Rounds per item, interleaved; each measure keeps its best (the first round of a new binary
/// fills its caches).
pub const ROUNDS: u32 = 3;

/// The Mathlib module kernel-check replays, with its imports.
const KERNEL_CHECK_MODULE: &str = "Mathlib.Logic.Relation";

/// One item's best: wall time, the tree's CPU time (user and system), its peak `Pss_Anon`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Measure {
    pub wall_s: f64,
    pub cpu_s: f64,
    pub pss_anon_kb: u64,
    /// The best wall time of its runs by themselves, for a [`SERVED`] program.
    pub alone_wall_s: Option<f64>,
}

impl Measure {
    /// An item's measure from its rounds (`None` without one): the fastest round's wall and CPU
    /// time (a busy moment only adds time), the median peak `Pss_Anon` (a parallel build's peak
    /// depends on how many of its runs overlap at once, both ways: Dec 18, lake-parallel's rounds
    /// read 3.01, 1.54 and 1.63 GiB on one build), the fastest run by itself.
    pub fn of(rounds: &[Measure]) -> Option<Measure> {
        let fast = rounds.iter().min_by(|a, b| a.wall_s.total_cmp(&b.wall_s))?;
        let mut pss: Vec<u64> = rounds.iter().map(|m| m.pss_anon_kb).collect();
        pss.sort_unstable();
        Some(Measure {
            wall_s: fast.wall_s,
            cpu_s: fast.cpu_s,
            pss_anon_kb: pss[pss.len() / 2],
            alone_wall_s: rounds
                .iter()
                .filter_map(|m| m.alone_wall_s)
                .min_by(f64::total_cmp),
        })
    }
}

/// One line of measures, `big-proof 3.30 s wall (2.90 s by itself), 12.1 s CPU (3.7x),
/// 1.21 GiB Pss_Anon; ...`.
pub fn line(m: &BTreeMap<String, Measure>) -> String {
    m.iter()
        .map(|(id, x)| {
            format!(
                "{id} {:.2} s wall{}, {:.1} s CPU ({:.1}x), {:.2} GiB Pss_Anon",
                x.wall_s,
                x.alone_wall_s
                    .map(|a| format!(" ({a:.2} s by itself)"))
                    .unwrap_or_default(),
                x.cpu_s,
                x.cpu_s / x.wall_s.max(1e-3),
                x.pss_anon_kb as f64 / (1024.0 * 1024.0)
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

/// spec 004 FR49: the served programs whose wall time is over [`PARITY`] times their run by
/// themselves, one line each: the default path must not cost more than a `lean` by itself.
pub fn parity(m: &BTreeMap<String, Measure>) -> Vec<String> {
    m.iter()
        .filter_map(|(id, x)| {
            let alone = x.alone_wall_s?;
            (x.wall_s > alone * PARITY).then(|| {
                format!(
                    "{id}: served {:.2} s, by itself {alone:.2} s ({:.2}x, over {PARITY}x)",
                    x.wall_s,
                    x.wall_s / alone.max(1e-3)
                )
            })
        })
        .collect()
}

/// spec 004 FR49: the programs whose run in the release layout (spec 035 FR8: the Lean core one
/// package pack) costs over [`PARITY`] times the wall time or [`PSS_PARITY`] times the whole-tree
/// `Pss_Anon` of their run in the build's layout, one line each (Dec 18: `leanchecker --fresh` read
/// the pack single-threaded, 35.5 s against 2.09 s).
pub fn layout_parity(
    build: &BTreeMap<String, Measure>,
    release: &BTreeMap<String, Measure>,
) -> Vec<String> {
    let mut out = vec![];
    for (id, r) in release {
        let Some(b) = build.get(id) else {
            continue;
        };
        if b.wall_s > 0.0 && r.wall_s > b.wall_s * PARITY {
            out.push(format!(
                "{id}: {:.2} s wall in the release layout, {:.2} s in the build's ({:.2}x, over {PARITY}x)",
                r.wall_s,
                b.wall_s,
                r.wall_s / b.wall_s
            ));
        }
        if b.pss_anon_kb > 0 && r.pss_anon_kb as f64 > b.pss_anon_kb as f64 * PSS_PARITY {
            out.push(format!(
                "{id}: {:.2} GiB Pss_Anon in the release layout, {:.2} GiB in the build's ({:.2}x, over {PSS_PARITY}x)",
                r.pss_anon_kb as f64 / (1024.0 * 1024.0),
                b.pss_anon_kb as f64 / (1024.0 * 1024.0),
                r.pss_anon_kb as f64 / b.pss_anon_kb as f64
            ));
        }
    }
    out
}

/// The toolchain directory of a `lean` binary (`<dir>/bin/lean`).
fn toolchain_of(lean: &Path) -> PathBuf {
    lean.parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_default()
}

/// The `LEAN_PATH` of a Mathlib checkout's build, after the toolchain's own library: Mathlib's
/// and each package's `.lake/build/lib/lean`.
fn mathlib_path(toolchain: &Path, mathlib: &Path) -> OsString {
    let mut dirs = vec![
        toolchain.join("lib").join("lean"),
        mathlib.join(".lake/build/lib/lean"),
    ];
    let mut packages: Vec<PathBuf> = std::fs::read_dir(mathlib.join(".lake/packages"))
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path().join(".lake/build/lib/lean"))
        .collect();
    packages.sort();
    dirs.extend(packages);
    std::env::join_paths(dirs).unwrap_or_default()
}

/// The run of `id` in `dir` (made fresh): its program, arguments and environment, served by a
/// session server of its own unless `alone`; `None` for kernel-check without a built Mathlib.
fn item_spec(
    id: &str,
    lean: &Path,
    bench: &Path,
    mathlib: &Path,
    dir: &Path,
    cache_home: &Path,
    alone: bool,
) -> Result<Option<Spec>, String> {
    let toolchain = toolchain_of(lean);
    let bin = toolchain.join("bin");
    let _ = slean_oracle::fetch::remove_tree(dir);
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut spec = match id {
        "big-proof" => {
            slean_oracle::fetch::copy_tree(&bench.join("benchmarks/big-proof"), dir, &[])?;
            let mut s = Spec::new(lean, dir);
            s.args = vec!["BigProof.lean".into()];
            s
        }
        "kernel-check" => {
            let olean = mathlib.join(".lake/build/lib/lean/Mathlib/Logic/Relation.olean");
            if !olean.is_file() {
                return Ok(None);
            }
            let mut s = Spec::new(bin.join("leanchecker"), dir);
            s.args = vec!["--fresh".into(), KERNEL_CHECK_MODULE.into()];
            s.env
                .push(("LEAN_PATH".into(), Some(mathlib_path(&toolchain, mathlib))));
            s
        }
        "lake-parallel" => {
            slean_oracle::fetch::copy_tree(&bench.join("benchmarks/lake-parallel"), dir, &[])?;
            let mut s = Spec::new(bin.join("lake"), dir);
            s.args = vec!["build".into()];
            // A cold build: an empty artifact cache of its own (spec 031 FR105 would restore the
            // last round's modules).
            s.env.push((
                "LAKE_CACHE_DIR".into(),
                Some(dir.join(".lake-cache").into_os_string()),
            ));
            s
        }
        other => return Err(format!("canary: unknown item {other}")),
    };
    let path = std::env::var_os("PATH").unwrap_or_default();
    let mut dirs = vec![bin];
    dirs.extend(std::env::split_paths(&path));
    spec.env.extend([
        (
            "PATH".into(),
            Some(std::env::join_paths(dirs).unwrap_or_default()),
        ),
        // Its own caches: kept from run to run (warm after a binary's first round), early cut-off
        // snapshots (spec 043) dropped before each run.
        ("XDG_CACHE_HOME".into(), Some(cache_home.into())),
        (
            "SLEAN_INTERNAL_NO_SESSION_SERVER".into(),
            alone.then(|| "1".into()),
        ),
        ("CI".into(), None),
    ]);
    spec.tree = true;
    spec.timeout = Duration::from_secs(600);
    Ok(Some(spec))
}

/// spec 003 FR23, spec 004 FR52: the multi-session memory check. lake-parallel's 40-module package
/// is built cold by the `--memcheck` toolchain of `lean`, on the default path: lake's worker
/// processes run the modules as in-process sessions. `SLEAN_DEBUG=memcheck-sites` makes a report
/// name where the offending block was allocated and freed, so a cross-thread `inc`/`dec` or a
/// cross-session use after free aborts at its site instead of corrupting memory later.
/// `Ok(Ok(wall seconds))` when it built with no memory report, `Ok(Err(why))` when it failed (the
/// report, or the end of its log), `Err` when it could not run.
pub fn memcheck_lake(lean: &Path) -> Result<Result<f64, String>, String> {
    let work = crate::oracle::work_dir(None);
    let root = work.join("memcheck");
    let logs = root.join("logs");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let bench = work.join("src").join("lean-bench-canary");
    slean_oracle::fetch::git_checkout(slean_oracle::corpora::lean_bench::URL, REV, &bench, &logs)?;
    let cache_home = root.join("cache-home");
    let _ = slean_oracle::fetch::remove_tree(&cache_home);
    let dir = root.join("run");
    let mathlib = work.join("src").join("mathlib4");
    let mut spec = item_spec(
        "lake-parallel",
        lean,
        &bench,
        &mathlib,
        &dir,
        &cache_home,
        false,
    )?
    .ok_or("memcheck: no lake-parallel run")?;
    spec.env
        .push(("SLEAN_DEBUG".into(), Some("memcheck-sites".into())));
    spec.timeout = Duration::from_secs(1800);
    let log = logs.join("lake-parallel.log");
    let o = process::run(&spec, &log)?;
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    Ok(memcheck_verdict(&o.exit, &text, &log).map(|()| o.usage.wall_s))
}

/// A memcheck run's verdict: a memory report anywhere in its output fails it, with the report; so
/// does a run that did not exit 0, with the end of its log.
fn memcheck_verdict(exit: &Exit, text: &str, log: &Path) -> Result<(), String> {
    if let Some(report) = crate::batch_check::memory_report(text) {
        return Err(format!("{} (log {})", report.trim(), log.display()));
    }
    if *exit != Exit::Code(0) {
        let lines: Vec<&str> = text.lines().collect();
        let tail = lines[lines.len().saturating_sub(12)..].join("\n");
        return Err(format!("{exit}; log {}:\n{tail}", log.display()));
    }
    Ok(())
}

/// Measures `ids` (of [`ITEMS`]) with the toolchain of `lean`: [`ROUNDS`] interleaved rounds
/// (`rounds` when given), each run watched whole; an item whose run fails is an error.
pub fn measure(
    lean: &Path,
    ids: &[String],
    rounds: Option<u32>,
) -> Result<BTreeMap<String, Measure>, String> {
    let work = crate::oracle::work_dir(None);
    let root = work.join("canary");
    let logs = root.join("logs");
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let bench = work.join("src").join("lean-bench-canary");
    slean_oracle::fetch::git_checkout(slean_oracle::corpora::lean_bench::URL, REV, &bench, &logs)?;
    let mathlib = work.join("src").join("mathlib4");
    let cache_home = root.join("cache-home");
    let mut rounds_of: BTreeMap<String, Vec<Measure>> = BTreeMap::new();
    for round in 0..rounds.unwrap_or(ROUNDS) {
        for id in ids {
            let _ = slean_oracle::fetch::remove_tree(&cache_home.join("slean").join("incr"));
            let dir = root.join("runs").join(id);
            let Some(spec) = item_spec(id, lean, &bench, &mathlib, &dir, &cache_home, false)?
            else {
                if round == 0 {
                    eprintln!("canary: {id}: no built Mathlib under {}", mathlib.display());
                }
                continue;
            };
            let log = logs.join(format!("{id}-{}.log", round + 1));
            let o = process::run(&spec, &log)?;
            if o.exit != Exit::Code(0) {
                return Err(format!(
                    "canary: {id} failed ({}) in round {}; log {}",
                    o.exit,
                    round + 1,
                    log.display()
                ));
            }
            let alone_wall_s = if SERVED.contains(&id.as_str()) {
                let _ = slean_oracle::fetch::remove_tree(&cache_home.join("slean").join("incr"));
                let alone = item_spec(id, lean, &bench, &mathlib, &dir, &cache_home, true)?
                    .ok_or_else(|| format!("canary: {id}: no run by itself"))?;
                let alog = logs.join(format!("{id}-alone-{}.log", round + 1));
                let a = process::run(&alone, &alog)?;
                if a.exit != Exit::Code(0) {
                    return Err(format!(
                        "canary: {id} by itself failed ({}) in round {}; log {}",
                        a.exit,
                        round + 1,
                        alog.display()
                    ));
                }
                Some(a.usage.wall_s)
            } else {
                None
            };
            let m = Measure {
                wall_s: o.usage.wall_s,
                cpu_s: o.usage.user_s + o.usage.sys_s,
                pss_anon_kb: o.usage.pss_anon_kb.unwrap_or(0),
                alone_wall_s,
            };
            eprintln!(
                "canary: round {} {}",
                round + 1,
                line(&BTreeMap::from([(id.clone(), m)]))
            );
            rounds_of.entry(id.clone()).or_default().push(m);
        }
    }
    Ok(rounds_of
        .into_iter()
        .filter_map(|(id, r)| Measure::of(&r).map(|m| (id, m)))
        .collect())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut ids: Vec<String> = vec![];
    let mut memcheck = false;
    let mut slean: Option<PathBuf> = None;
    let mut rounds = None;
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--slean" => slean = Some(args.next().ok_or("--slean needs a binary")?.into()),
            "--memcheck" => memcheck = true,
            "--filter" => ids.push(args.next().ok_or("--filter needs an item")?),
            "--rounds" => {
                rounds = Some(
                    args.next()
                        .and_then(|n| n.parse().ok())
                        .ok_or("--rounds needs a number")?,
                )
            }
            "-h" | "--help" => {
                print!("{USAGE}");
                return Ok(());
            }
            other => return Err(format!("canary: unknown argument {other}\n{USAGE}")),
        }
    }
    let root = crate::util::repo_root();
    if memcheck {
        let lean = slean.unwrap_or_else(|| root.join("target/slean-memcheck-toolchain/bin/lean"));
        return match memcheck_lake(&lean)? {
            Ok(wall) => {
                println!("canary: memcheck multi-session lake build PASS ({wall:.1} s)");
                Ok(())
            }
            Err(why) => Err(format!(
                "canary: memcheck multi-session lake build FAIL: {why}"
            )),
        };
    }
    let lean = slean.unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    if ids.is_empty() {
        ids = ITEMS.iter().map(|s| s.to_string()).collect();
    }
    if let Some(bad) = ids.iter().find(|i| !ITEMS.contains(&i.as_str())) {
        return Err(format!(
            "canary: unknown item {bad} (items: {})",
            ITEMS.join(", ")
        ));
    }
    let m = measure(&lean, &ids, rounds)?;
    println!("canary: {}", line(&m));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR23, spec 004 FR52: a memory report fails a memcheck run whatever its exit, with
    /// the report; a run that did not exit 0 fails with the end of its log; a clean run that exited
    /// 0 passes (positive control).
    #[test]
    fn memcheck_runs_fail_on_a_report_or_a_bad_exit() {
        let log = Path::new("/tmp/l.log");
        let report = "built A\nslean memcheck: dec of a freed object 0x10\n";
        let e = memcheck_verdict(&Exit::Code(0), report, log).unwrap_err();
        assert!(
            e.starts_with("slean memcheck: dec of a freed object"),
            "{e}"
        );
        let e = memcheck_verdict(&Exit::Code(134), "a\nb\nlast line", log).unwrap_err();
        assert!(e.ends_with("last line"), "{e}");
        assert!(memcheck_verdict(&Exit::Code(0), "Build completed successfully", log).is_ok());
    }

    /// spec 004 FR49: an item's measure keeps its fastest round's wall and CPU time, the median
    /// peak (a parallel build's peak swings both ways from round to round) and the fastest run by
    /// itself; no round, no measure.
    #[test]
    fn a_canary_item_keeps_its_fastest_round_and_median_peak() {
        let r = |wall_s, cpu_s, pss_anon_kb, alone_wall_s| Measure {
            wall_s,
            cpu_s,
            pss_anon_kb,
            alone_wall_s,
        };
        let rounds = [
            r(1.93, 24.8, 3010, Some(1.71)),
            r(1.43, 19.3, 1540, Some(1.68)),
            r(1.31, 19.5, 1630, None),
        ];
        assert_eq!(Measure::of(&rounds), Some(r(1.31, 19.5, 1630, Some(1.68))));
        assert_eq!(Measure::of(&rounds[..1]), Some(rounds[0]));
        assert_eq!(Measure::of(&[]), None);
    }

    /// spec 004 FR49: kernel-check reads Mathlib's build after the toolchain's own library, its
    /// packages in a fixed order.
    #[test]
    fn kernel_check_reads_the_toolchains_library_first() {
        let root = std::env::temp_dir().join(format!("slean-canary-{}", std::process::id()));
        let m = root.join("mathlib4");
        for p in ["batteries", "aesop"] {
            std::fs::create_dir_all(m.join(".lake/packages").join(p)).unwrap();
        }
        let path = mathlib_path(Path::new("/tc"), &m);
        let dirs: Vec<PathBuf> = std::env::split_paths(&path).collect();
        assert_eq!(dirs[0], Path::new("/tc/lib/lean"));
        assert_eq!(dirs[1], m.join(".lake/build/lib/lean"));
        assert_eq!(dirs[2], m.join(".lake/packages/aesop/.lake/build/lib/lean"));
        assert_eq!(
            dirs[3],
            m.join(".lake/packages/batteries/.lake/build/lib/lean")
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 004 FR49: a served program over 1.15 times its wall time by itself fails the parity
    /// check (Dec 18: big-proof served 10.50 s, by itself 2.85 s); within it, or a program run
    /// by itself only, it passes (positive controls).
    #[test]
    fn a_served_program_costs_no_more_than_by_itself() {
        let item = |wall_s, alone_wall_s| Measure {
            wall_s,
            cpu_s: 1.0,
            pss_anon_kb: 1,
            alone_wall_s,
        };
        let m = BTreeMap::from([
            ("big-proof".to_string(), item(10.5, Some(2.85))),
            ("kernel-check".to_string(), item(2.07, None)),
            ("lake-parallel".to_string(), item(1.5, Some(1.32))),
        ]);
        let p = parity(&m);
        assert_eq!(p.len(), 1, "{p:?}");
        assert!(
            p[0].starts_with("big-proof: served 10.50 s, by itself 2.85 s (3.68x"),
            "{p:?}"
        );
        assert_eq!(
            line(&BTreeMap::from([(
                "big-proof".to_string(),
                item(3.3, Some(2.9))
            )])),
            "big-proof 3.30 s wall (2.90 s by itself), 1.0 s CPU (0.3x), 0.00 GiB Pss_Anon"
        );
    }

    /// spec 004 FR49: a program over 1.15 times its wall time or 1.2 times its whole-tree
    /// Pss_Anon in the release layout, against the build's layout, fails (Dec 18: kernel-check
    /// 35.47 s against 2.09 s); within both, or a program the build's layout did not measure,
    /// passes (positive controls).
    #[test]
    fn the_release_layout_costs_no_more_than_the_builds() {
        let item = |wall_s, pss_anon_kb| Measure {
            wall_s,
            cpu_s: 1.0,
            pss_anon_kb,
            alone_wall_s: None,
        };
        let build = BTreeMap::from([
            ("kernel-check".to_string(), item(2.09, 1000)),
            ("big-proof".to_string(), item(2.85, 1000)),
            ("lake-parallel".to_string(), item(1.31, 1000)),
        ]);
        let release = BTreeMap::from([
            ("kernel-check".to_string(), item(35.47, 1000)),
            ("big-proof".to_string(), item(3.0, 2400)),
            ("lake-parallel".to_string(), item(1.45, 1190)),
            ("new".to_string(), item(9.0, 9)),
        ]);
        let p = layout_parity(&build, &release);
        assert_eq!(p.len(), 2, "{p:?}");
        assert!(
            p[0].starts_with("big-proof: 0.00 GiB Pss_Anon in the release layout"),
            "{p:?}"
        );
        assert!(p[0].contains("(2.40x, over 1.2x)"), "{p:?}");
        assert!(
            p[1].starts_with(
                "kernel-check: 35.47 s wall in the release layout, 2.09 s in the build's (16.97x"
            ),
            "{p:?}"
        );
    }

    #[test]
    fn the_canary_line_names_each_items_measures() {
        let m = BTreeMap::from([(
            "big-proof".to_string(),
            Measure {
                wall_s: 2.0,
                cpu_s: 8.0,
                pss_anon_kb: 1024 * 1024,
                alone_wall_s: None,
            },
        )]);
        assert_eq!(
            line(&m),
            "big-proof 2.00 s wall, 8.0 s CPU (4.0x), 1.00 GiB Pss_Anon"
        );
    }
}

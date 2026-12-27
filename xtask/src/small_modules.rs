//! `cargo xtask small-modules-over-mathlib` (spec 004 FR91): a `lake build` of many small modules over Mathlib, by the clock, beside stock
//! Lean's.
//!
//! In a large project's build most modules are small, and most of their time is their import. (Dec 26, 2026: Lake's walk below each module
//! had got quicker, so all 96 modules began at once, each asked for all of Lean's library again and again under one lock, and the build
//! took twice as long. Three had measured small modules that day, each with one list of imports for all, where nothing of it is seen.)

use crate::util::Args;
use slean_base::random::Random;
use slean_oracle::process::{self, Exit, Spec, Usage};
use slean_oracle::toolchain::{Reference, clean_env};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  small-modules-over-mathlib [--toolchain DIR] [--older DIR] [--mathlib DIR] [--rounds N] [--write]
      A `lake build` of 96 modules of one theorem each, with six imports each of twenty modules of Mathlib, from nothing, over the oracle's
      Mathlib (or DIR) as `.olean` files: by slean's toolchain (default target/slean-toolchain) and by stock Lean's, by turns, with 32
      threads, and with 160 on a machine that has as many processors. Each side's quickest of N rounds (default 3) counts. Fails when a
      build does, and when slean's takes a sixth longer, against stock Lean's, than its line in perf/small-modules.tsv says, or its largest
      process holds a sixth more memory; --write writes these lines. With --older, the toolchain of the release before, also when it takes
      a sixth longer than that one's. Where slean's toolchain or Mathlib lies on a file system that doesn't tell of every change to a file,
      as a container's does, a copy on one that does is measured, which takes 8 GB there for as long (spec 004 FR91).
";

/// The file with slean's time over stock Lean's, and the memory that it takes, for each number of threads.
const LIST: &str = "perf/small-modules.tsv";

/// Modules that small files of a project over Mathlib import, from different corners of it.
const IMPORTED: [&str; 20] = [
    "Mathlib.Algebra.Homology.ShortComplex.Exact",
    "Mathlib.Algebra.MvPolynomial.Basic",
    "Mathlib.Analysis.Normed.Group.Basic",
    "Mathlib.CategoryTheory.Limits.Shapes.Biproducts",
    "Mathlib.Combinatorics.SimpleGraph.Basic",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Nat.Choose.Basic",
    "Mathlib.Data.Real.Basic",
    "Mathlib.Data.ZMod.Basic",
    "Mathlib.GroupTheory.Perm.Fin",
    "Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
    "Mathlib.LinearAlgebra.TensorProduct.Basic",
    "Mathlib.Order.Filter.Basic",
    "Mathlib.RingTheory.Ideal.Quotient.Basic",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Ring",
    "Mathlib.Topology.Homotopy.Basic",
    "Mathlib.Topology.MetricSpace.Basic",
];

/// How many modules there are, and how many each imports: another six, so that no two sessions come to the same modules in the same order.
const MODULES: usize = 96;
const IMPORTS: usize = 6;

/// How much more than its line says slean's build may take: what one run differs from another by, on a machine that has nothing else to do.
const NOISE: f64 = 7.0 / 6.0;

/// The threads that a build is given: as a large desktop has, and nearly all of a large server's. (Never "all there are": a line of [`LIST`]
/// says what one number of threads takes.)
const THREADS: [usize; 2] = [32, 160];

/// The text of module `i`, in the round `round`: what no build has built before.
fn module(i: usize, round: &str) -> String {
    let mut r = Random::of_case(261226, i as u64);
    let mut left = IMPORTED.to_vec();
    let six = (0..IMPORTS).map(|_| left.swap_remove(r.below(left.len())));
    let imports: String = six.map(|m| format!("import {m}\n")).collect();
    format!("{imports}\ntheorem t{i}_{round} (a b : Nat) : a + b = b + a := by omega\n")
}

/// What the builds cost with one number of threads.
#[derive(Clone, Copy, Default)]
struct Cost {
    /// slean's quickest build in seconds, stock Lean's, and that of the release before if it was asked for.
    took: [Option<f64>; 3],
    /// What the largest process of slean's builds held, in GiB.
    held: f64,
}

/// By the number of threads.
type Costs = BTreeMap<usize, Cost>;

/// What slean's build may take with one number of threads, by [`LIST`].
#[derive(Debug, PartialEq)]
struct Limit {
    /// Of stock Lean's time.
    ratio: f64,
    gib: f64,
}

fn limits(list: &str) -> Result<BTreeMap<usize, Limit>, String> {
    let lines = list
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let line = |l: &str| {
        let mut of = l.split('\t');
        let threads = of.next()?.parse().ok()?;
        let [ratio, gib] = [of.next()?.parse().ok()?, of.next()?.parse().ok()?];
        of.next()
            .is_none()
            .then_some((threads, Limit { ratio, gib }))
    };
    let read = |l| line(l).ok_or_else(|| format!("{LIST}: not `threads<tab>ratio<tab>GiB`: {l}"));
    lines.map(read).collect()
}

/// Where slean takes more than it may.
fn too_much(costs: &Costs, limits: &BTreeMap<usize, Limit>) -> Vec<String> {
    let mut out = Vec::new();
    for (threads, Cost { took, held }) in costs {
        let [Some(slean), Some(stock), older] = took else {
            continue;
        };
        let ratio = slean / stock;
        let Some(limit) = limits.get(threads) else {
            out.push(format!("{threads} threads: no line in {LIST}"));
            continue;
        };
        if ratio > limit.ratio * NOISE {
            out.push(format!(
                "{threads} threads: {ratio:.2} of stock Lean's time, {:.2} by {LIST}",
                limit.ratio
            ));
        }
        if *held > limit.gib * NOISE {
            out.push(format!(
                "{threads} threads: a process with {held:.1} GiB, {:.1} by {LIST}",
                limit.gib
            ));
        }
        if let Some(older) = older.filter(|older| *slean > older * NOISE) {
            out.push(format!(
                "{threads} threads: {slean:.1} s, the release before {older:.1}"
            ));
        }
    }
    out
}

/// The toolchain of slean's in the directory `toolchain`, where it makes the types and values of its library when they're read, as on most
/// users' disks: as it lies there, or, where that's a file system that doesn't tell of every change to a file (a container's overlay, NFS), as a
/// copy in the new directory `copy` on one that does.
fn as_users_have_it(toolchain: PathBuf, copy: &Path) -> Result<PathBuf, String> {
    let Err(why) = makes_terms_late(&toolchain) else {
        return Ok(toolchain);
    };
    println!("small-modules-over-mathlib: {why}");
    println!("small-modules-over-mathlib: a copy in {}", copy.display());
    crate::terms_check::install(&toolchain, copy)?;
    makes_terms_late(copy)?;
    Ok(copy.to_path_buf())
}

/// The Mathlib in the directory `mathlib`, where slean has checked each `.olean` file once and knows that it's the same since; or, where that's a
/// file system that doesn't tell of every change to a file, a copy in the new directory `copy`. (There each of the 96 imports checks its files
/// again: with 32 threads slean took 0.98 of stock Lean's time so, and 0.82 with Mathlib on the disk that its toolchain lay on.)
fn mathlib_as_users_have_it(mathlib: PathBuf, copy: &Path) -> Result<PathBuf, String> {
    let tells = |dir: &Path| crate::terms_check::tells(&dir.join(".lake")).unwrap_or(false);
    if tells(&mathlib) {
        return Ok(mathlib);
    }
    println!("small-modules-over-mathlib: Mathlib in {}", copy.display());
    slean_oracle::fetch::copy_tree(&mathlib, copy, &[])?;
    match tells(copy) {
        true => Ok(copy.to_path_buf()),
        false => Err(format!(
            "{}: this machine has no disk that tells of every change to a file (ext4, XFS, btrfs) for Mathlib",
            copy.display()
        )),
    }
}

/// Refuses slean's toolchain in the directory `toolchain` where it makes the types and values of its library at each import, as on a file
/// system that doesn't tell of every change to a file (an overlay, NFS): the lines of [`LIST`] are of builds that make them when they're
/// read, and such a build takes a third longer.
fn makes_terms_late(toolchain: &Path) -> Result<(), String> {
    let mut lean = slean_oracle::toolchain::users_command(toolchain.join("bin/lean"));
    let said = lean.args(["--slean-version", "--verbose"]).output();
    let said = said.map_err(|e| format!("{}: {e}", toolchain.display()))?;
    is_made_late(&String::from_utf8_lossy(&said.stdout))
        .map_err(|why| format!("{}: not here: {why}", toolchain.display()))
}

/// Whether `lean --slean-version --verbose`, which says `said`, makes types and values when they're read; else what it says of them.
fn is_made_late(said: &str) -> Result<(), String> {
    let when = said.lines().find(|l| l.starts_with("types and values"));
    match when {
        Some(when) if when.ends_with("made when they're read") => Ok(()),
        when => Err(when
            .unwrap_or("it doesn't say when types and values are made")
            .to_string()),
    }
}

/// `cargo xtask small-modules-over-mathlib` ([`USAGE`]).
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = ["toolchain", "older", "mathlib", "rounds"];
    let args = Args::parse(args, &valued)?;
    args.check(&["toolchain", "older", "mathlib", "rounds", "write"])?;
    let root = crate::util::repo_root();
    let absolute = |d: &str| std::path::absolute(d).map_err(|e| format!("{d}: {e}"));
    let given = |name: &str| args.value(name).map(absolute).transpose();
    let toolchain = given("toolchain")?.unwrap_or_else(|| root.join("target/slean-toolchain"));
    let mathlib =
        given("mathlib")?.unwrap_or_else(|| crate::oracle::work_dir(None).join("src/mathlib4"));
    if !mathlib.join(".lake/build/lib/lean/Mathlib.olean").is_file() {
        return Err(format!(
            "{}: no Mathlib in `.olean` files (run `cargo xtask oracle mathlib-modules` once)",
            mathlib.display()
        ));
    }
    let rounds = args.value("rounds").map_or(Ok(3), |n| n.parse());
    let rounds: usize = rounds.map_err(|e| format!("--rounds: {e}"))?;
    let scratch = root.join("target/small-modules");
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let reference = Reference::locate(None, false, &scratch)?;
    reference.check_project(&mathlib)?;
    let older = given("older")?;
    if let Some(older) = &older {
        // spec 004 FR94
        crate::alike::check(&[toolchain.join("bin/lean"), older.join("bin/lean")])?;
    }
    let copies = crate::terms_check::disk_that_tells(None).unwrap_or(scratch.clone());
    let copies = crate::terms_check::own_directory(&copies, "small-modules");
    let slean = as_users_have_it(toolchain, &copies.join("toolchain"));
    let costs = slean.and_then(|slean| {
        let before = older.map(|older| as_users_have_it(older, &copies.join("before")));
        let sides = [Some(slean), Some(reference.dir), before.transpose()?];
        let mathlib = mathlib_as_users_have_it(mathlib, &copies.join("mathlib4"))?;
        let ws = scratch.join("w");
        crate::mathlib_edits::write_workspace(&ws, &mathlib, "W")?;
        measured(&ws, &sides, rounds)
    });
    let _ = std::fs::remove_dir_all(&copies);
    let costs = costs?;
    let said = |t: Option<f64>| t.map_or("-".into(), |t| format!("{t:.1} s"));
    for (threads, Cost { took, held }) in &costs {
        let [slean, stock, older] = took.map(said);
        println!(
            "small-modules-over-mathlib: {MODULES} modules, {threads} threads: slean {slean} and {held:.1} GiB, stock Lean {stock}, the \
             release before {older}"
        );
    }
    let file = root.join(LIST);
    if args.has("write") {
        return std::fs::write(&file, list_of(&costs)).map_err(|e| format!("{LIST}: {e}"));
    }
    let list = std::fs::read_to_string(&file).map_err(|e| format!("{LIST}: {e}"))?;
    match &too_much(&costs, &limits(&list)?)[..] {
        [] => Ok(()),
        slow => Err(format!("small-modules-over-mathlib: {}", slow.join("\n"))),
    }
}

/// What the builds of the workspace `ws` cost with the toolchains `sides` (slean's, stock Lean's, the release before), by turns, `rounds` times.
fn measured(ws: &Path, sides: &[Option<PathBuf>; 3], rounds: usize) -> Result<Costs, String> {
    let processors = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (here, elsewhere): (Vec<usize>, _) = THREADS.into_iter().partition(|n| *n <= processors);
    for n in elsewhere {
        println!(
            "small-modules-over-mathlib: not with {n} threads: the machine has {processors} processors"
        );
    }
    if here.is_empty() {
        return Err(format!("no build to compare with {processors} processors"));
    }
    let mut costs = Costs::new();
    for round in 0..rounds {
        for &at in &here {
            for side in slean_oracle::turns::order(sides.len(), round) {
                let Some(toolchain) = &sides[side] else {
                    continue;
                };
                let run = format!("{round}_{side}_{at}");
                let usage = build(ws, toolchain, &run, at)?;
                let cost = costs.entry(at).or_default();
                let best = &mut cost.took[side];
                *best = Some(best.map_or(usage.wall_s, |best| best.min(usage.wall_s)));
                if side == 0 {
                    cost.held = cost.held.max(usage.max_rss_kb as f64 / f64::from(1 << 20));
                }
            }
        }
    }
    Ok(costs)
}

/// [`LIST`] with what was measured.
fn list_of(costs: &Costs) -> String {
    let mut out = String::from(
        "# What a `lake build` of many small modules over Mathlib takes with slean, for each number of threads: its time by\n\
         # stock Lean's, and the GiB that its largest process holds, mapped files among them\n\
         # (cargo xtask small-modules-over-mathlib --write; spec 004 FR91).\n",
    );
    for (threads, Cost { took, held }) in costs {
        if let [Some(slean), Some(stock), _] = took {
            out.push_str(&format!("{threads}\t{:.2}\t{held:.1}\n", slean / stock));
        }
    }
    out
}

/// What a `lake build` of the modules, new ones, costs with the toolchain in the directory `toolchain`.
fn build(ws: &Path, toolchain: &Path, run: &str, threads: usize) -> Result<Usage, String> {
    let _ = std::fs::remove_dir_all(ws.join(".lake"));
    for i in 0..MODULES {
        let file = ws.join(format!("W/M{i}.lean"));
        std::fs::write(&file, module(i, run)).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    let bin = toolchain.join("bin");
    let mut lake = clean_env(Spec::new(bin.join("lake"), ws))
        .args(["build", "W"])
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("SLEAN_CDN", "0")
        .env("LAKE_ARTIFACT_CACHE", "false")
        .env("XDG_CACHE_HOME", ws.with_file_name("cache"))
        .env("LEAN_NUM_THREADS", threads.to_string());
    lake.max_rss_kb = crate::mathlib_edits::BUILD_RSS_KB;
    let log = ws.with_file_name(format!("{run}.log"));
    let ran = process::run(&lake, &log)?;
    let said = std::fs::read_to_string(&log).unwrap_or_default();
    let modules = crate::mathlib_edits::built(&said).len();
    if ran.exit != Exit::Code(0) || modules < MODULES {
        return Err(format!(
            "{}: `lake build`: {}, {modules} of {MODULES} modules built ({})",
            toolchain.display(),
            ran.exit,
            log.display()
        ));
    }
    Ok(ran.usage)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR91: each module imports six others than its neighbours, and none is what a build before had.
    #[test]
    fn small_modules_import_from_different_corners() {
        let imports = |i| {
            let text = module(i, "0");
            let names = text.lines().filter_map(|l| l.strip_prefix("import "));
            let names: Vec<String> = names.map(str::to_string).collect();
            assert!(names.iter().all(|m| IMPORTED.contains(&&**m)), "{names:?}");
            names
        };
        let all: std::collections::BTreeSet<Vec<String>> = (0..MODULES).map(imports).collect();
        assert_eq!(all.len(), MODULES);
        for mut six in all {
            six.sort();
            six.dedup();
            assert_eq!(six.len(), IMPORTS);
        }
        assert_ne!(module(3, "0"), module(3, "1"));
        assert_eq!(module(3, "1"), module(3, "1"));
    }

    /// spec 004 FR91: a build that takes a sixth longer than its line says, or than the release before did, or holds a sixth more memory,
    /// is said to, and one of a number of threads that has no line.
    #[test]
    fn a_build_of_small_modules_that_takes_more_is_said_to() {
        let limits = limits("# threads\n32\t0.90\t6.0\n160\t0.60\t8.0\n").unwrap();
        let of = |slean, stock, older, held| Cost {
            took: [Some(slean), Some(stock), older],
            held,
        };
        let few = of(9.0, 10.0, Some(8.0), 6.5);
        let said = |many: Cost| too_much(&[(160, many), (32, few)].into(), &limits);
        assert!(said(of(6.5, 10.0, Some(6.0), 9.0)).is_empty());
        assert!(said(of(6.5, 10.0, None, 9.0)).is_empty());
        let slow = said(of(9.5, 10.0, Some(9.0), 7.0));
        let by_the_list = "160 threads: 0.95 of stock Lean's time, 0.60 by perf/small-modules.tsv";
        assert_eq!(slow, [by_the_list]);
        let slow = said(of(6.5, 10.0, Some(4.0), 7.0));
        assert_eq!(slow, ["160 threads: 6.5 s, the release before 4.0"]);
        let large = said(of(6.5, 10.0, Some(6.0), 9.5));
        let by_the_list = "160 threads: a process with 9.5 GiB, 8.0 by perf/small-modules.tsv";
        assert_eq!(large, [by_the_list]);
        assert_eq!(too_much(&[(8, few)].into(), &limits).len(), 1);
        for line in ["32 0.9 6.0", "32\t0.9", "32\t0.9\t6.0\t1"] {
            assert!(super::limits(line).is_err(), "{line}");
        }
    }

    /// spec 004 FR91: what `--write` writes is read back, a line for each number of threads.
    #[test]
    fn the_list_has_each_number_of_threads() {
        let one = Cost {
            took: [Some(3.0), Some(4.0), None],
            held: 6.0,
        };
        let written = limits(&list_of(&THREADS.map(|n| (n, one)).into())).unwrap();
        let there = std::fs::read_to_string(crate::util::repo_root().join(LIST)).unwrap();
        let (ratio, gib) = (0.75, 6.0);
        let all: Vec<Limit> = written.into_values().collect();
        assert_eq!(all, THREADS.map(|_| Limit { ratio, gib }));
        let of_list: Vec<usize> = limits(&there).unwrap().into_keys().collect();
        assert_eq!(of_list, THREADS);
    }

    /// spec 004 FR91: a toolchain that makes terms at each import is refused with its own words, and so is one that doesn't say.
    #[test]
    fn a_toolchain_on_a_file_system_that_does_not_tell_is_refused() {
        let version = "slean dev (0123456789ab)\ntypes and values in imported modules: ";
        let late = format!("{version}made when they're read\n");
        assert_eq!(is_made_late(&late), Ok(()));
        let why = "made at the import: the kernel doesn't tell of every change to its file: another file system than ext4";
        let refused = is_made_late(&format!("{version}{why}\n")).unwrap_err();
        assert!(refused.ends_with(why), "{refused}");
        assert!(is_made_late("slean 1.9.0\n").is_err());
    }
}

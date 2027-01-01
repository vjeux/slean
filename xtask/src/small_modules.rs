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

pub const USAGE: &str = "  small-modules-over-mathlib [--toolchain DIR] [--older DIR] [--mathlib DIR] [--rounds N] [--write | --many]
      A `lake build` of 96 modules of one theorem each, with six imports each of twenty modules of Mathlib, from nothing, over the oracle's
      Mathlib (or DIR) as `.olean` files: by slean's toolchain (default target/slean-toolchain) and by stock Lean's, by turns, with 32
      threads, and with 160 on a machine that has as many processors. Each side's quickest of N rounds (default 3) counts. Fails when a
      build does, and when slean's takes a sixth longer, against stock Lean's, than its line in perf/small-modules.tsv says, or its largest
      process holds a sixth more memory; --write writes these lines. And when slean's build of 384 such modules with 32 threads holds a
      quarter more than the one of 96. With --older, the toolchain of the release before, also when it takes
      a sixth longer than that one's. Where slean's toolchain or Mathlib lies on a file system that doesn't tell of every change to a file,
      as a container's does, a copy on one that does is measured, which takes 8 GB there for as long (spec 004 FR91).
      --many --older DIR: 1,000 modules in place of 96, then 3,000 that `import Lean` alone, each kind by a `lake build` of its own, with
      as many threads as the machine has processors, 160 at least, by slean's toolchain, by the release before and by stock Lean's,
      N rounds (6 to 20, 6 by default); each round's time and the system's is said. Fails when slean's takes longer than the release
      before by more than a twentieth by the middle one, and chance would have such rounds less than once in twenty times, or is slower
      than stock Lean's where that wasn't. A kind with a line in perf/small-modules-older.tsv may take as long as that says, and a
      twentieth more. `release gate` runs it on the release's archive.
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

/// How many times as many modules another build of slean's has, with the fewest of [`THREADS`], and how much more memory its largest process may hold than that of
/// [`MODULES`]: it goes by how many are built at once, and not by how many there are, if what a module leaves goes with it. (Dec 29, 2026: `17f8a6acd6` left that
/// until the build's last second. 300 modules held 14.7 GiB for 7.1 and 600 26.1 for 6.9, and 96 were as quick as before, so nobody saw it.)
const TIMES: usize = 4;
const MORE_HELD: f64 = 1.25;

/// What `--many` builds, each kind by itself.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Many {
    /// 1,000 modules of [`module`]. (Dec 29, 2026: 1.28.0 took as long as 1.27.0 for 96 modules, and for 1,000 of them half as long again: one lock of the whole
    /// process, asked 11,000 times a module, which costs nothing until two threads meet there, and once they do, they go on meeting.)
    OverMathlib,
    /// 3,000 files that `import Lean` and hold one definition: whatever each import does by itself is most of what they take. (Dec 29, 2026: each import made its
    /// own parsers, macros and elaborators from then on. Such files took 5.7 s for 4.0, with 32 threads 10.5 for 3.7, and modules over Mathlib 13.6 for 13.6. As
    /// many processes of their own, one for each file, took no longer: 37 s for 38.)
    OverLean,
}

impl Many {
    const ALL: [Many; 2] = [Many::OverMathlib, Many::OverLean];

    fn count(self) -> usize {
        match self {
            Many::OverMathlib => 1000,
            Many::OverLean => 3000,
        }
    }

    /// The text of module `i`, in the round `round`: what no build has built before.
    fn module(self, i: usize, round: &str) -> String {
        match self {
            Many::OverMathlib => module(i, round),
            Many::OverLean => format!("import Lean\n\ndef n{i}_{round} : Nat := {i}\n"),
        }
    }

    /// What they're called.
    fn said(self) -> String {
        let count = self.count();
        match self {
            Many::OverMathlib => format!("{count} modules over Mathlib"),
            Many::OverLean => format!("{count} modules that import Lean alone"),
        }
    }
}

/// How much longer than the release before one kind of [`Many`] may take by the middle round, how seldom chance has to have such rounds ([`slean_oracle::turns::chance`]) for
/// more to be a loss, and how many rounds that takes. (A sixth, as for few modules, called 1.28.0 right for Lean 4.36.0: 11.7 s for 10.4, longer in five rounds
/// of five. With both programs the same, whose rounds scatter by 3 to 5%, one release in 40 to 250 is red.)
const LONGER: f64 = 1.05;
const CHANCE: f64 = 0.05;
/// The file with the losses that a release goes out with all the same, since somebody has decided it: a kind of [`Many`] and slean's time over the release
/// before's.
const KNOWN: &str = "perf/small-modules-older.tsv";
const ROUNDS: usize = 6;
/// And how many are too many: each more doubles the ways to turn them.
const MOST_ROUNDS: usize = 20;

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

/// The lines of [`KNOWN`], which says `list`: how much longer than the release before's a kind's builds are known to take.
fn known_losses(list: &str) -> Result<Vec<(Many, f64)>, String> {
    let lines = list
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let line = |l: &str| {
        let (kind, by) = l.split_once('\t')?;
        let of = Many::ALL.into_iter().find(|of| of.said() == kind)?;
        Some((of, by.parse().ok()?))
    };
    let read = |l| line(l).ok_or_else(|| format!("{KNOWN}: not `kind<tab>ratio`: {l}"));
    lines.map(read).collect()
}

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

/// What the largest process of a build of [`TIMES`] times as many modules by `toolchain` holds, in GiB, in the workspace `ws`.
fn held_by_more(ws: &Path, toolchain: &Path) -> Result<f64, String> {
    let text = |i| module(i, "more");
    let usage = build(ws, toolchain, "more", THREADS[0], TIMES * MODULES, &text)?;
    Ok(gib(&usage))
}

/// What the largest process of a build held, in GiB.
fn gib(usage: &Usage) -> f64 {
    usage.max_rss_kb as f64 / f64::from(1 << 20)
}

/// What's said of a build of [`TIMES`] times as many modules that held `many` GiB, where [`MODULES`] held `few`: an error where the memory grows with the modules.
fn grown(few: f64, many: f64) -> Result<String, String> {
    let (count, threads, times) = (TIMES * MODULES, THREADS[0], many / few);
    let said = format!(
        "{count} modules, {threads} threads: slean {many:.1} GiB, {times:.2} of what {MODULES} hold"
    );
    match many <= few * MORE_HELD {
        true => Ok(said),
        false => Err(format!(
            "{said}: what a module leaves stays while others are built"
        )),
    }
}

/// The toolchain of slean's in the directory `toolchain`, where it makes the types and values of its library when they're read, as on most
/// users' disks: as it lies there, or, where that's a file system that doesn't tell of every change to a file (a container's overlay, NFS), as a
/// copy in the new directory `copy` on one that does, for the check `check`.
pub(crate) fn as_users_have_it(
    check: &str,
    toolchain: PathBuf,
    copy: &Path,
) -> Result<PathBuf, String> {
    let Err(why) = makes_terms_late(&toolchain) else {
        return Ok(toolchain);
    };
    println!("{check}: {why}");
    println!("{check}: a copy in {}", copy.display());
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
    args.check(&["toolchain", "older", "mathlib", "rounds", "write", "many"])?;
    if args.has("many") && (args.has("write") || args.value("older").is_none()) {
        return Err(format!(
            "small-modules-over-mathlib: --many goes by the release before, --older DIR, and writes no lines\n{USAGE}"
        ));
    }
    let root = crate::util::repo_root();
    let absolute = |d: &str| std::path::absolute(d).map_err(|e| format!("{d}: {e}"));
    let given = |name: &str| args.value(name).map(absolute).transpose();
    let toolchain = given("toolchain")?.unwrap_or_else(|| root.join("target/slean-toolchain"));
    let mathlib =
        given("mathlib")?.unwrap_or_else(|| crate::oracle::work_dir(None).join("src/mathlib4"));
    if !mathlib.join(".lake/build/lib/lean/Mathlib.olean").is_file() {
        return Err(format!(
            "{}: no Mathlib in `.olean` files (run `cargo xtask oracle mathlib-modules --cycle` once)",
            mathlib.display()
        ));
    }
    let by_default = if args.has("many") { ROUNDS } else { 3 };
    let rounds = (args.value("rounds")).map_or(Ok(by_default), |n| n.parse());
    let rounds: usize = rounds.map_err(|e| format!("--rounds: {e}"))?;
    if args.has("many") && !(ROUNDS..=MOST_ROUNDS).contains(&rounds) {
        return Err(format!(
            "small-modules-over-mathlib: --many: {ROUNDS} to {MOST_ROUNDS} rounds, not {rounds}: fewer can't tell a loss from chance"
        ));
    }
    let scratch = root.join("target/small-modules");
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let reference = Reference::locate(None, false, &scratch)?;
    reference.check_project(&mathlib)?;
    let older = given("older")?;
    if let Some(older) = &older {
        // spec 004 FR94
        crate::alike::check_since(&toolchain.join("bin/lean"), &older.join("bin/lean"))?;
    }
    let copies = crate::terms_check::disk_that_tells(None).unwrap_or(scratch.clone());
    let copies = crate::terms_check::own_directory(&copies, "small-modules");
    let as_users = |dir, name| {
        let copy = copies.join(name);
        as_users_have_it("small-modules-over-mathlib", dir, &copy)
    };
    let slean = as_users(toolchain, "toolchain");
    let costs = slean.and_then(|slean| {
        let before = older.map(|older| as_users(older, "before"));
        let before = before.transpose()?;
        let mathlib = mathlib_as_users_have_it(mathlib, &copies.join("mathlib4"))?;
        let ws = scratch.join("w");
        crate::mathlib_edits::write_workspace(&ws, &mathlib, "W")?;
        match (args.has("many"), before) {
            (true, Some(before)) => {
                many(&ws, &[slean, reference.dir, before], rounds).map(|()| None)
            }
            (_, before) => {
                let sides = [Some(slean), Some(reference.dir), before];
                let costs = measured(&ws, &sides, rounds)?;
                let few = costs.get(&THREADS[0]).map(|cost| cost.held);
                let more = few.map(|few| match &sides[0] {
                    Some(slean) => held_by_more(&ws, slean).map(|many| grown(few, many)),
                    None => Err("no toolchain of slean's".into()),
                });
                Ok(Some((costs, more.transpose()?)))
            }
        }
    });
    let _ = std::fs::remove_dir_all(&copies);
    let Some((costs, more)) = costs? else {
        return Ok(());
    };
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
    let mut wrong = too_much(&costs, &limits(&list)?);
    match more {
        Some(Ok(said)) => println!("small-modules-over-mathlib: {said}"),
        Some(Err(said)) => wrong.push(said),
        None => {}
    }
    match &wrong[..] {
        [] => Ok(()),
        slow => Err(format!("small-modules-over-mathlib: {}", slow.join("\n"))),
    }
}

/// What one build of [`Many`] took, in seconds, by the clock and of the system's own time.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Took {
    wall: f64,
    system: f64,
}

/// The sides of `--many`, in this order.
const SIDES: [&str; 3] = ["slean", "stock Lean", "the release before"];

/// What the builds of the modules `of` took, by the side, a round after the other: for whoever reads it, and an error where slean's take too long by the
/// middle one. (The quickest counts for few modules, since another program on the machine only makes a build longer. Here it would hide what's looked for: a
/// build that goes wrong by chance, five times of six.) `known`: the kind's line in [`KNOWN`].
fn many_said(of: Many, rounds: &[Vec<Took>; 3], known: Option<f64>) -> (Vec<String>, Vec<String>) {
    let modules = of.said();
    let middle = |of: &[Took]| slean_oracle::turns::median(of.iter().map(|t| t.wall).collect());
    let all = |of: &[Took]| {
        let one = |t: &Took| format!("{:.1} s (system {:.0})", t.wall, t.system);
        of.iter().map(one).collect::<Vec<_>>().join(", ")
    };
    let said = SIDES.iter().zip(rounds).map(|(side, of)| {
        let middle = middle(of).unwrap_or(f64::NAN);
        format!(
            "{modules}, {side}: {middle:.1} s by the middle one of {}",
            all(of)
        )
    });
    let mut wrong = Vec::new();
    let [slean, _, older] = rounds;
    let quotients: Vec<f64> = (slean.iter().zip(older))
        .map(|(a, b)| a.wall / b.wall)
        .collect();
    let chance = slean_oracle::turns::chance(&quotients);
    if let Some((by, chance)) = slean_oracle::turns::median(quotients).zip(chance)
        && by > known.unwrap_or(1.0) * LONGER
        && chance < CHANCE
    {
        let often = (1.0 / chance).round();
        wrong.push(format!(
            "{modules}: {by:.2} of the release before's time by the middle round, and chance has such rounds once in {often} times"
        ));
    }
    if let [Some(slean), Some(stock), Some(older)] = rounds.each_ref().map(|of| middle(of))
        && slean > stock
        && older <= stock
    {
        wrong.push(format!(
            "{modules}: {slean:.1} s, stock Lean {stock:.1}, and the release before was quicker than that: {older:.1}"
        ));
    }
    (said.collect(), wrong)
}

/// The machine's processors: which numbers of [`THREADS`] it can be asked with, and how many threads a build has that gets no number, as a user's.
pub(crate) fn processors() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// `--many`: [`many_said`] of builds in the workspace `ws`, and of those that need no Mathlib in one beside it, by the toolchains `sides` in the order of
/// [`SIDES`], by turns.
fn many(ws: &Path, sides: &[PathBuf; 3], rounds: usize) -> Result<(), String> {
    let threads = processors();
    if threads < THREADS[1] {
        return Err(format!(
            "small-modules-over-mathlib: --many: this machine has {threads} processors, and what's looked for shows with {} (with 64 1.28.0 was as quick as \
             1.27.0)",
            THREADS[1]
        ));
    }
    println!("small-modules-over-mathlib: {threads} threads");
    // spec 004 FR98: 1.28.0's `lake` runs out of a login's 1,024 open files with so many modules at once, and builds 970 of 1,000.
    crate::checks::many_open_files();
    let list = crate::util::repo_root().join(KNOWN);
    let list = std::fs::read_to_string(&list).map_err(|e| format!("{KNOWN}: {e}"))?;
    let known = known_losses(&list)?;
    let mut slow = Vec::new();
    for of in Many::ALL {
        let ws = match of {
            Many::OverMathlib => ws.to_path_buf(),
            Many::OverLean => over_lean(&ws.with_file_name("lean"))?,
        };
        let mut took: [Vec<Took>; 3] = Default::default();
        // (the first round reads the files, and isn't counted)
        for round in 0..=rounds {
            for side in slean_oracle::turns::order(sides.len(), round) {
                let run = format!("{round}_{side}");
                let texts = |i| of.module(i, &run);
                let usage = build(&ws, &sides[side], &run, threads, of.count(), &texts)?;
                if round > 0 {
                    took[side].push(Took {
                        wall: usage.wall_s,
                        system: usage.sys_s,
                    });
                }
            }
        }
        let by = known
            .iter()
            .find(|(kind, _)| *kind == of)
            .map(|(_, by)| *by);
        if let Some(by) = by {
            println!(
                "small-modules-over-mathlib: {}: {by:.2} of the release before's time by {KNOWN}",
                of.said()
            );
        }
        let (said, wrong) = many_said(of, &took, by);
        said.iter()
            .for_each(|l| println!("small-modules-over-mathlib: {l}"));
        slow.extend(wrong);
    }
    match &slow[..] {
        [] => Ok(()),
        slow => Err(format!("small-modules-over-mathlib: {}", slow.join("\n"))),
    }
}

/// What the builds of the workspace `ws` cost with the toolchains `sides` (slean's, stock Lean's, the release before), by turns, `rounds` times.
fn measured(ws: &Path, sides: &[Option<PathBuf>; 3], rounds: usize) -> Result<Costs, String> {
    let processors = processors();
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
                let usage = build(ws, toolchain, &run, at, MODULES, &|i| module(i, &run))?;
                let cost = costs.entry(at).or_default();
                let best = &mut cost.took[side];
                *best = Some(best.map_or(usage.wall_s, |best| best.min(usage.wall_s)));
                if side == 0 {
                    cost.held = cost.held.max(gib(&usage));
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

/// The new workspace `ws`, whose library `W` needs no other package.
fn over_lean(ws: &Path) -> Result<PathBuf, String> {
    let at = |e: std::io::Error| format!("{}: {e}", ws.display());
    std::fs::create_dir_all(ws.join("W")).map_err(at)?;
    let config = "name = \"project\"\n\n[[lean_lib]]\nname = \"W\"\nglobs = [\"W.+\"]\n";
    std::fs::write(ws.join("lakefile.toml"), config).map_err(at)?;
    std::fs::write(ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE).map_err(at)?;
    Ok(ws.to_path_buf())
}

/// What a `lake build` of `count` modules, new ones with the texts `texts`, costs with the toolchain in the directory `toolchain`.
fn build(
    ws: &Path,
    toolchain: &Path,
    run: &str,
    threads: usize,
    count: usize,
    texts: &dyn Fn(usize) -> String,
) -> Result<Usage, String> {
    let _ = std::fs::remove_dir_all(ws.join(".lake"));
    for i in 0..count {
        let file = ws.join(format!("W/M{i}.lean"));
        std::fs::write(&file, texts(i)).map_err(|e| format!("{}: {e}", file.display()))?;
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
    if ran.exit != Exit::Code(0) || modules < count {
        return Err(format!(
            "{}: `lake build`: {}, {modules} of {count} modules built ({})",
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

    /// spec 004 FR91: a build of four times as many modules may hold a quarter more memory, and no more. (What was measured on Dec 29, 2026, with `17f8a6acd6` and without it.)
    #[test]
    fn a_build_whose_memory_grows_with_its_modules_is_said_to() {
        assert_eq!(
            grown(6.4, 7.1).unwrap(),
            "384 modules, 32 threads: slean 7.1 GiB, 1.11 of what 96 hold"
        );
        assert!(grown(6.4, 8.0).is_ok());
        assert_eq!(
            grown(8.0, 18.0).unwrap_err(),
            "384 modules, 32 threads: slean 18.0 GiB, 2.25 of what 96 hold: what a module leaves stays while others are built"
        );
    }

    /// spec 004 FR91: a thousand modules go by the middle round, since the quickest hides what goes wrong by chance. slean's may take a twentieth longer than the
    /// release before, or more where chance has such rounds, and no longer than stock Lean's where that didn't. The rounds are of Dec 29, 2026.
    #[test]
    fn many_modules_go_by_the_middle_round() {
        let of = |walls: &[f64]| -> Vec<Took> {
            let one = |wall: &f64| Took {
                wall: *wall,
                system: 70.0,
            };
            walls.iter().map(one).collect()
        };
        let wrong = |slean: &[f64], stock: &[f64], before: &[f64]| {
            many_said(Many::OverMathlib, &[of(slean), of(stock), of(before)], None).1
        };
        // Lean 4.36.0: 1.27.0, 1.28.0, and stock Lean's
        let before = [10.8, 10.4, 10.5, 10.2, 10.2, 10.4];
        let slow = [11.8, 12.0, 11.7, 11.7, 11.7, 11.8];
        let stock = [63.2, 63.2, 62.9, 65.0, 63.2, 63.1];
        assert_eq!(
            wrong(&slow, &stock, &before),
            [
                "1000 modules over Mathlib: 1.14 of the release before's time by the middle round, and chance has such rounds once in 64 times"
            ]
        );
        // Lean 4.37.0, where it went wrong in five rounds of six, and it's slower than stock Lean's now
        let before = [12.8, 11.1, 10.7, 10.8, 11.5, 10.9];
        let slow = [15.5, 10.4, 15.7, 12.0, 15.9, 15.8];
        let said = wrong(&slow, &[12.8; 6], &before);
        assert!(said[0].contains("once in 32 times"), "{said:?}");
        assert!(said[1].contains("stock Lean 12.8"), "{said:?}");
        assert_eq!(said.len(), 2);
        // half as long again in two rounds of six: chance has that
        let twice = [12.8, 16.5, 10.6, 10.9, 16.9, 10.8];
        assert_eq!(wrong(&twice, &stock, &before), [""; 0]);
        // with the repair
        let repaired = [10.6, 10.7, 11.6, 10.7, 10.4, 10.3];
        assert_eq!(wrong(&repaired, &stock, &before), [""; 0]);
        // a little longer, always: no more than another training may have it
        let little: Vec<f64> = before.iter().map(|t| t * 1.04).collect();
        assert_eq!(wrong(&little, &stock, &before), [""; 0]);
        let sides = [of(&repaired), of(&stock), of(&before)];
        let (said, _) = many_said(Many::OverMathlib, &sides, None);
        assert_eq!(said.len(), 3);
        assert!(said[0].starts_with(
            "1000 modules over Mathlib, slean: 10.6 s by the middle one of 10.6 s (system 70), "
        ));
    }

    /// spec 004 FR91: 3,000 files that import Lean and nothing else are a build of their own, in a workspace without another package, with texts that no build before had; and
    /// what's said of them names them. (The rounds are of Dec 29, 2026, `baf6afc989` beside the commit before it.)
    #[test]
    fn files_that_import_lean_alone_are_built_by_themselves() {
        let of = Many::OverLean;
        assert_eq!(
            of.module(7, "1_0"),
            "import Lean\n\ndef n7_1_0 : Nat := 7\n"
        );
        assert_eq!(Many::OverMathlib.module(7, "1_0"), module(7, "1_0"));
        assert_eq!(Many::ALL.map(Many::count), [1000, 3000]);
        let dir = std::env::temp_dir().join(format!("small-modules-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let ws = over_lean(&dir).unwrap();
        let config = std::fs::read_to_string(ws.join("lakefile.toml")).unwrap();
        assert!(!config.contains("require") && ws.join("W").is_dir());
        std::fs::remove_dir_all(&dir).unwrap();
        let of = |walls: [f64; 6]| {
            let system = 16.0;
            walls.map(|wall| Took { wall, system }).to_vec()
        };
        let after = of([5.9, 5.7, 5.6, 6.0, 5.8, 5.7]);
        let before = of([4.5, 4.0, 4.0, 4.0, 4.0, 4.0]);
        let stock = of([29.9; 6]);
        let (said, wrong) = many_said(Many::OverLean, &[after, stock, before], None);
        assert!(said[0].starts_with(
            "3000 modules that import Lean alone, slean: 5.8 s by the middle one of "
        ));
        assert_eq!(
            wrong,
            [
                "3000 modules that import Lean alone: 1.43 of the release before's time by the middle round, and chance has such rounds once in 64 times"
            ]
        );
    }

    /// spec 004 FR91: a loss that somebody has decided to go out with has a line, which allows that much and no more, and nothing for the other kind. The rounds
    /// are those of a gate of 1.30.0's for Lean 4.33.1, Dec 31, 2026.
    #[test]
    fn a_known_loss_is_allowed_and_no_larger_one() {
        let known = known_losses("# kind\n1000 modules over Mathlib\t1.05\n").unwrap();
        assert_eq!(known, [(Many::OverMathlib, 1.05)]);
        assert!(known_losses("1000 modules over Lean\t1.05\n").is_err());
        assert!(known_losses("1000 modules over Mathlib\n").is_err());
        let of = |walls: [f64; 6]| {
            let system = 70.0;
            walls.map(|wall| Took { wall, system }).to_vec()
        };
        let sides = |more: f64| {
            let slean = [9.6, 9.4, 9.6, 9.3, 9.4, 9.5].map(|wall| wall * more);
            let before = [8.9, 9.0, 8.8, 9.7, 8.8, 9.0];
            [of(slean), of([56.9; 6]), of(before)]
        };
        let wrong = |more, by| many_said(Many::OverMathlib, &sides(more), by).1;
        assert_eq!(wrong(1.0, None).len(), 1);
        assert_eq!(wrong(1.0, Some(1.05)), [""; 0]);
        assert_eq!(wrong(1.05, Some(1.05)).len(), 1);
        // the file that the check reads
        let there = std::fs::read_to_string(crate::util::repo_root().join(KNOWN)).unwrap();
        assert!(known_losses(&there).is_ok());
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

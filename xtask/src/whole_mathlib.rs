//! `cargo xtask whole-mathlib` (spec 004 FR97): all of Mathlib built from nothing by one `lake build` on a large machine, beside the same by an older commit of slean's.
//!
//! What an import costs is little beside one module, and what threads do to each other costs nothing where there are few. (Dec 28, 2026, 18:36: helpers read an import's
//! modules ahead of it, and `import Mathlib` took 1.8 s for 2.4. All of Mathlib on 174 processors took 13% more user time from then on, and five times the system's, 28,000 s
//! for 23,100. By the clock that was 3%, so nobody saw it for seven hours, and every check was right: single modules, small ones over Mathlib, 1,000 of these.)

use crate::util::Args;
use slean_oracle::process::{self, Exit, Spec, Usage};
use slean_oracle::toolchain::clean_env;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  whole-mathlib [--toolchain DIR] [--beside DIR] [--rounds N]
      Builds all of Mathlib, with its packages, from nothing by one `lake build` on all processors, 160 at least: with slean's toolchain (default
      target/slean-toolchain) and with that of the commit in the last line of perf/whole-mathlib.tsv, by turns, N rounds (default 2). Fails when slean's takes a
      twentieth longer than that one's in every round, by the processors' time, the system's with it, or by the clock (spec 004 FR97). The older commit's
      toolchain is built once, by `xtask slean --lto --library` as the other one's, and stays in the oracle's directory; --beside gives one. Needs the
      oracle's Mathlib (`cargo xtask oracle mathlib-modules --cycle`, once).
";

/// The commit that slean's build is held against, and why it's that one: a line for each time that it moved, the last one counts.
const LIST: &str = "perf/whole-mathlib.tsv";

/// How much longer than the older one's a build may take, by either time. (Builds by one toolchain differ by 1 to 3%, so by chance that's never in two rounds of two.)
const LONGER: f64 = 1.05;

/// How many processors it takes: with 24 the reading ahead of Dec 28 cost 5% of user time, and nothing of the system's.
const PROCESSORS: usize = 160;

const ROUNDS: usize = 2;

/// The commit that the list `text` says, by its last line.
fn commit_of(text: &str) -> Result<&str, String> {
    let lines = text
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let mut last = None;
    for line in lines {
        let of: Vec<&str> = line.split('\t').collect();
        let is_right = |commit: &str, day: &str, why: &str| {
            let is_hash = commit.len() == 40 && slean_base::hash::is_hex(commit, 40);
            is_hash && !day.trim().is_empty() && why.trim().len() > 10
        };
        match of[..] {
            [commit, day, why] if is_right(commit, day, why) => last = Some(commit),
            _ => {
                return Err(format!(
                    "{LIST}: not `commit<tab>day<tab>why`, the commit with all its 40 digits: {line}"
                ));
            }
        }
    }
    last.ok_or_else(|| format!("{LIST}: no commit"))
}

/// The toolchain of slean's commit `commit`, built as `slean --lto --library` builds one: once for all runs on this machine, in the directory `kept`.
fn toolchain_of(root: &Path, commit: &str, kept: &Path) -> Result<PathBuf, String> {
    let there = kept.join(commit);
    if there.join("bin/lean").is_file() {
        return Ok(there);
    }
    println!("whole-mathlib: the toolchain of {commit} isn't there yet: it's built");
    let tree = root.join("target/whole-mathlib-older");
    crate::util::worktree_of(root, &tree, commit)?;
    let run = |program: &Path, args: &[&str]| {
        let done = std::process::Command::new(program)
            .args(args)
            .current_dir(&tree)
            .status();
        let said = format!(
            "{} {} in {}",
            program.display(),
            args.join(" "),
            tree.display()
        );
        match done {
            Ok(done) if done.success() => Ok(()),
            Ok(done) => Err(format!("{said}: {done}")),
            Err(e) => Err(format!("{said}: {e}")),
        }
    };
    let cargo = ["build", "--profile", "xtask", "-p", "xtask"];
    run(Path::new("cargo"), &cargo)?;
    let slean = ["slean", "--lto", "--library"];
    run(&tree.join("target/xtask/xtask"), &slean)?;
    crate::checks::is_a_release_s(&tree.join("target/slean-toolchain"), &tree)?;
    // (whole or not at all: a run that's ended in the middle leaves no part of it there)
    let new = kept.join(format!(".{commit}.{}", std::process::id()));
    crate::corpus::prepare::remove(&new)?;
    crate::corpus::prepare::cow_copy(&tree.join("target/slean-toolchain"), &new)?;
    slean_base::replace::place(&new, &there).map_err(|e| format!("{}: {e}", there.display()))?;
    crate::corpus::prepare::remove(&tree)?;
    crate::git::out(root, &["worktree", "prune"])?;
    Ok(there)
}

/// The Mathlib at `sources`, with its packages, as somebody has it who has cloned them all and built nothing, in the new directory `to`.
fn unbuilt(sources: &Path, to: &Path) -> Result<Vec<PathBuf>, String> {
    let packages = Path::new(".lake/packages");
    let mut all = vec![to.to_path_buf()];
    slean_oracle::fetch::copy_tree(sources, to, &[".git", ".lake"])?;
    let from = sources.join(packages);
    for package in std::fs::read_dir(&from).map_err(|e| at(&from, e))? {
        let package = package.map_err(|e| at(&from, e))?;
        let its = to.join(packages).join(package.file_name());
        // (with its `.git`: without one Lake would clone it again)
        slean_oracle::fetch::copy_tree(&package.path(), &its, &[".lake"])?;
        all.push(its);
    }
    Ok(all)
}

/// What a `lake build` of all of Mathlib costs with the toolchain at `toolchain`, where none of the packages `packages`, Mathlib the first, has anything built.
fn build(packages: &[PathBuf], toolchain: &Path, run: &Path) -> Result<Usage, String> {
    for package in packages {
        crate::corpus::prepare::remove(&package.join(".lake/build"))?;
    }
    let cache = run.with_extension("cache");
    crate::corpus::prepare::remove(&cache)?;
    let bin = toolchain.join("bin");
    let mut lake = clean_env(Spec::new(bin.join("lake"), &packages[0]))
        .args(["build", "Mathlib"])
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("SLEAN_CDN", "0")
        // (nor what a package's own releases have built)
        .env("LAKE_NO_CACHE", "true")
        .env("LAKE_ARTIFACT_CACHE", "false")
        .env("XDG_CACHE_HOME", &cache)
        .env("CI", "1")
        .timeout(Duration::from_secs(3600));
    lake.max_rss_kb = crate::mathlib_edits::BUILD_RSS_KB;
    let log = run.with_extension("log");
    let ran = process::run(&lake, &log)?;
    let said = std::fs::read_to_string(&log).unwrap_or_default();
    let modules = crate::mathlib_edits::built(&said).len();
    crate::corpus::prepare::remove(&cache)?;
    if ran.exit != Exit::Code(0) || modules < MODULES {
        return Err(format!(
            "{}: `lake build Mathlib`: {}, {modules} modules built ({})",
            toolchain.display(),
            ran.exit,
            log.display()
        ));
    }
    Ok(ran.usage)
}

/// So many modules Mathlib and its packages have at least: 9,117 in 4.36.0's.
const MODULES: usize = 8000;

/// Slean's builds and the older ones, a round after the other: what's too long.
fn too_long(slean: &[Usage], older: &[Usage]) -> Vec<String> {
    let kinds: [(&str, fn(&Usage) -> f64); 2] = [
        ("the processors' time", |u| u.user_s + u.sys_s),
        ("the clock", |u| u.wall_s),
    ];
    let mut wrong = Vec::new();
    for (by, of) in kinds {
        let rounds = slean.iter().zip(older);
        let quotients: Vec<f64> = rounds.map(|(a, b)| of(a) / of(b)).collect();
        if !quotients.is_empty() && quotients.iter().all(|q| *q > LONGER) {
            let all: Vec<String> = quotients.iter().map(|q| format!("{q:.2}")).collect();
            wrong.push(format!(
                "all of Mathlib takes {} of the older commit's time by {by}, round by round",
                all.join(" and ")
            ));
        }
    }
    wrong
}

fn at(path: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", path.display())
}

/// `cargo xtask whole-mathlib` ([`USAGE`]).
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = ["toolchain", "beside", "rounds"];
    let args = Args::parse(args, &known)?;
    args.check(&known)?;
    let root = crate::util::repo_root();
    let rounds = (args.value("rounds")).map_or(Ok(ROUNDS), |n| n.parse());
    let rounds: usize = rounds.map_err(|e| format!("--rounds: {e}"))?;
    let processors = crate::small_modules::processors();
    if processors < PROCESSORS || rounds < ROUNDS {
        return Err(format!(
            "whole-mathlib: {PROCESSORS} processors at least, and {ROUNDS} rounds: this machine has {processors}, and {rounds} were asked for (with 24 most of what's \
             looked for doesn't show, and one round can't tell it from chance)"
        ));
    }
    let work = crate::oracle::work_dir(None);
    let sources = work.join("src/mathlib4");
    if !sources.join(".lake/packages").is_dir() {
        return Err(format!(
            "{}: no Mathlib with its packages (run `cargo xtask oracle mathlib-modules --cycle` once)",
            sources.display()
        ));
    }
    let absolute = |d: &str| std::path::absolute(d).map_err(|e| format!("{d}: {e}"));
    let given = |name: &str| args.value(name).map(absolute).transpose();
    let toolchain = given("toolchain")?.unwrap_or_else(|| root.join("target/slean-toolchain"));
    let (older, beside) = match given("beside")? {
        Some(dir) => (dir.display().to_string(), dir),
        None => {
            let list = root.join(LIST);
            let list = std::fs::read_to_string(&list).map_err(|e| at(&list, e))?;
            let commit = commit_of(&list)?;
            let kept = toolchain_of(&root, commit, &work.join("whole-mathlib"))?;
            (commit.to_string(), kept)
        }
    };
    // spec 004 FR94
    crate::alike::check(&[toolchain.join("bin/lean"), beside.join("bin/lean")])?;
    let scratch = root.join("target/whole-mathlib");
    crate::corpus::prepare::remove(&scratch)?;
    std::fs::create_dir_all(&scratch).map_err(|e| at(&scratch, e))?;
    let copies = crate::terms_check::disk_that_tells(None).unwrap_or(scratch.clone());
    let copies = crate::terms_check::own_directory(&copies, "whole-mathlib");
    let measured = || -> Result<[Vec<Usage>; 2], String> {
        let as_users = |dir, name| {
            let copy = copies.join(name);
            crate::small_modules::as_users_have_it("whole-mathlib", dir, &copy)
        };
        let sides = [as_users(toolchain, "slean")?, as_users(beside, "older")?];
        let packages = unbuilt(&sources, &copies.join("mathlib4"))?;
        let mut took: [Vec<Usage>; 2] = Default::default();
        for round in 0..rounds {
            for side in slean_oracle::turns::order(sides.len(), round) {
                let who = ["slean", older.as_str()][side];
                let run = scratch.join(format!("{round}-{side}"));
                let usage = build(&packages, &sides[side], &run)?;
                println!(
                    "whole-mathlib: round {round}, {who}: {:.1} s, user {:.0} s, system {:.0} s, a process with {:.1} GiB",
                    usage.wall_s,
                    usage.user_s,
                    usage.sys_s,
                    usage.max_rss_kb as f64 / (1 << 20) as f64
                );
                took[side].push(usage);
            }
        }
        Ok(took)
    };
    let took = measured();
    let _ = std::fs::remove_dir_all(&copies);
    let [slean, older] = took?;
    match &too_long(&slean, &older)[..] {
        [] => Ok(()),
        wrong => Err(format!("whole-mathlib: {}", wrong.join("\n"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR97: a build that takes a twentieth longer in every round is said to, by the clock or by the processors' time; the numbers are those of Dec 29's
    /// builds, before the reading ahead, with it, and with `baf6afc989`, whose 3% are below that.
    #[test]
    fn a_whole_build_that_takes_longer_is_said_to() {
        let usage = |(wall, user, sys): (f64, f64, f64)| Usage {
            user_s: user,
            sys_s: sys,
            ..Usage::wall(Duration::from_secs_f64(wall))
        };
        let of = |all: [(f64, f64, f64); 2]| all.map(usage);
        let before = of([(313.0, 22890.0, 452.0), (313.7, 22848.0, 449.0)]);
        let ahead = of([(325.8, 25911.0, 2470.0), (318.7, 25445.0, 2454.0)]);
        let wrong = too_long(&ahead, &before);
        assert!(
            matches!(&wrong[..], [one] if one.contains("1.22 and 1.20") && one.contains("processors")),
            "{wrong:?}"
        );
        let a_little = of([(323.7, 23700.0, 460.0), (325.3, 23750.0, 450.0)]);
        assert_eq!(too_long(&a_little, &before), [""; 0]);
        assert_eq!(too_long(&before, &ahead), [""; 0]);
        // (one round of two is chance)
        let [first, _] = ahead;
        let [_, second] = a_little;
        assert_eq!(too_long(&[first, second], &before), [""; 0]);
        // Threads that wait take no time but the clock's.
        let slow = of([(340.0, 22890.0, 452.0), (345.0, 22848.0, 449.0)]);
        let wrong = too_long(&slow, &before);
        assert!(
            matches!(&wrong[..], [one] if one.contains("by the clock")),
            "{wrong:?}"
        );
    }

    /// spec 004 FR97: the commit that builds are held against is the last line's, with a day and a reason.
    #[test]
    fn the_older_commit_is_the_last_lines() {
        let list = crate::util::repo_root().join(LIST);
        let list = std::fs::read_to_string(list).unwrap();
        commit_of(&list).unwrap();
        let (one, two) = ("a".repeat(40), "b".repeat(40));
        let why = "Cause: why it's that one";
        let both = format!("# a list\n{one}\tDec 29\t{why}\n\n{two}\tJan 3\t{why}\n");
        assert_eq!(commit_of(&both), Ok(&*two));
        for wrong in [
            String::new(),
            format!("{}\tDec 29\t{why}\n", &one[..10]),
            format!("{one}\tDec 29\n"),
            format!("{one}\t\t{why}\n"),
            format!("{one}\tDec 29\t\n"),
        ] {
            assert!(commit_of(&wrong).is_err(), "{wrong}");
        }
    }
}

//! `cargo xtask alike DIR DIR...` (spec 004 FR94): whether slean's toolchains in these directories are built alike, so that their times can stand beside each
//! other.
//!
//! (Dec 27, 2026: a pair had a program with link-time optimization on one side, copied into a toolchain that was built without. It said that a change made
//! builds 8% quicker by the clock; it was 4%. The files beside the programs, which said how the toolchain was built, were the other build's: so each program
//! says it itself.)

use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  alike DIR DIR...
      Whether the slean toolchains in the directories are built alike: the profile, rustc's options, whether they were trained, and rustc, as each
      program says of itself. Exits 1 and says what differs where they aren't: their times say nothing then (spec 004 FR94). `corpus bench` and
      `module-ab` ask it first, and so do `op-bench --older` and `small-modules-over-mathlib --older`, which take two releases as they are. Stock Lean's toolchains
      aren't compared, and of a release that doesn't say it (1.25.0 and those before) it's said that nobody knows.
";

/// What a program says of how it was built.
#[derive(Debug, PartialEq, Eq)]
enum Built {
    So(String),
    /// It's a release's from before Dec 27, 2026, which doesn't say it.
    NobodyKnows,
    /// It's stock Lean's.
    Stock,
}

/// What the program `lean` says of how it was built.
fn built(lean: &Path) -> Result<Built, String> {
    let said = users_command(lean)
        .args(["--slean-version", "--verbose"])
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if !said.status.success() {
        return slean_is_not_here(&String::from_utf8_lossy(&said.stderr))
            .map(|()| Built::Stock)
            .map_err(|why| format!("{}: {why}", lean.display()));
    }
    match how(&String::from_utf8_lossy(&said.stdout)) {
        Some(how) => Ok(Built::So(how.to_string())),
        None if is_a_releases(lean) => Ok(Built::NobodyKnows),
        None => Err(format!(
            "{}: it doesn't say how it was built, and it's no release: build it from a commit that has spec 004 FR94",
            lean.display()
        )),
    }
}

/// Whether the program `lean` lies in a release's toolchain.
fn is_a_releases(lean: &Path) -> bool {
    let its = lean.ancestors().nth(2);
    its.is_some_and(|its| its.join(crate::release::MANIFEST).is_file())
}

/// Whether what a program answered to `--slean-version` is stock Lean's answer.
fn slean_is_not_here(says: &str) -> Result<(), String> {
    match says.contains("Unknown command line option") {
        true => Ok(()),
        false => Err(format!("neither slean nor stock Lean: {says:?}")),
    }
}

/// How `lean --slean-version --verbose`, which says `said`, was built.
fn how(said: &str) -> Option<&str> {
    said.lines().find_map(|l| l.strip_prefix("built: "))
}

/// An error that says how each was built unless all of `programs` are built alike, stock Lean's left out. A release that doesn't say it is named as one of
/// which nobody knows.
pub fn check(programs: &[PathBuf]) -> Result<(), String> {
    let mut all = Vec::new();
    for lean in programs {
        let at = lean.display().to_string();
        match built(lean)? {
            Built::So(how) => all.push((at, how)),
            Built::NobodyKnows => eprintln!(
                "{at}: a release that doesn't say how it was built: whether it's built as the others, nobody knows"
            ),
            Built::Stock => {}
        }
    }
    unlike(&all).map_or(Ok(()), |what| {
        Err(format!(
            "not built alike, so their times say nothing beside each other (spec 004 FR94):\n{what}"
        ))
    })
}

/// As [`check`], for what got slower since: the program `now` beside `before`, an older one. Two releases are held against each other as their users have them, and how each was built is
/// a part of what changed: where that differs it's said, and nothing is refused. (But for one with a training beside one without: no two releases are.)
pub fn check_since(now: &Path, before: &Path) -> Result<(), String> {
    let both = [now, before];
    if both.into_iter().all(is_a_releases) {
        if let [Built::So(a), Built::So(b)] = [built(now)?, built(before)?] {
            let is_trained = |how: &str| how.contains("-Cprofile-use");
            if a != b && is_trained(&a) == is_trained(&b) {
                let [at, older] = both.map(|lean| lean.display());
                eprintln!(
                    "two releases, each as its users have it, built in two ways:\n  {at}: {a}\n  {older}: {b}"
                );
                return Ok(());
            }
        }
    }
    check(&both.map(Path::to_path_buf))
}

/// Where these programs, each with how it was built, aren't built alike.
fn unlike(all: &[(String, String)]) -> Option<String> {
    let lines = || all.iter().map(|(at, how)| format!("  {at}: {how}\n"));
    let is_one = |pair: &[(String, String)]| pair[0].1 == pair[1].1;
    (!all.windows(2).all(is_one)).then(|| lines().collect())
}

/// `cargo xtask alike` ([`USAGE`]).
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let dirs: Vec<PathBuf> = args.map(PathBuf::from).collect();
    if dirs.len() < 2 {
        return Err(USAGE.to_string());
    }
    let programs: Vec<PathBuf> = dirs.iter().map(|d| d.join("bin/lean")).collect();
    check(&programs)?;
    let first = match built(&programs[0])? {
        Built::So(how) => how,
        Built::NobodyKnows => "a release that doesn't say it".into(),
        Built::Stock => "stock Lean's".into(),
    };
    println!("alike: {first}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR94: programs that were built in two ways are said to be, with how each was.
    #[test]
    fn programs_that_are_built_in_two_ways_are_said_to_be() {
        let of = |at: &str, how: &str| (at.to_string(), how.to_string());
        let release = "profile release; options -Crelocation-model=static; rustc 1.100.1";
        let gate = "profile gate; options none; rustc 1.100.1";
        assert_eq!(unlike(&[of("a", release), of("b", release)]), None);
        let what = unlike(&[of("a", release), of("b", release), of("c", gate)]).unwrap();
        assert!(what.contains(&format!("c: {gate}")), "{what}");
        assert_eq!(what.lines().count(), 3);
    }

    /// spec 004 FR94: one that doesn't say how it was built is refused, but for a release's, which can't be built again. (A program that's copied into a
    /// release's directory says how it was built itself.)
    #[cfg(unix)]
    #[test]
    fn of_a_release_that_doesn_t_say_it_nobody_knows() {
        let dir = std::env::temp_dir().join(format!("slean-alike-{}", std::process::id()));
        let program = |name: &str, says: &str| {
            let lean = dir.join(name).join("bin/lean");
            std::fs::create_dir_all(lean.parent().unwrap()).unwrap();
            slean_test_env::script(&lean, &format!("#!/bin/sh\necho '{says}'\n"));
            lean
        };
        let (older, now) = ("slean 1.25.0", "slean 1.26.0\nbuilt: profile release");
        let release = program("release", older);
        std::fs::write(dir.join("release").join(crate::release::MANIFEST), "{}").unwrap();
        let (own, new) = (program("own", older), program("new", now));
        let so = Built::So("profile release".into());
        assert_eq!(built(&release), Ok(Built::NobodyKnows));
        assert_eq!(built(&new), Ok(so));
        assert!(built(&own).unwrap_err().contains("doesn't say"));
        assert_eq!(check(&[release, new.clone()]), Ok(()));
        assert!(check(&[own, new]).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR94: what got slower since the release before is asked of both releases as they are, also where one was built with other options or by another rustc. One that somebody
    /// built from a checkout has to be built as the other side is, and so has a release without a training.
    #[cfg(unix)]
    #[test]
    fn two_releases_are_compared_as_their_users_have_them() {
        let dir = std::env::temp_dir().join(format!("slean-two-releases-{}", std::process::id()));
        let program = |name: &str, how: &str, is_a_release: bool| {
            let lean = dir.join(name).join("bin/lean");
            std::fs::create_dir_all(lean.parent().unwrap()).unwrap();
            slean_test_env::script(&lean, &format!("#!/bin/sh\necho 'built: {how}'\n"));
            if is_a_release {
                std::fs::write(dir.join(name).join(crate::release::MANIFEST), "{}").unwrap();
            }
            lean
        };
        let (older, newer) = (
            "profile release; options -Cprofile-use; rustc 1.100.0",
            "profile release; options -Cllvm-args=-align-all-functions=6 -Cprofile-use; rustc 1.100.1",
        );
        let before = program("before", older, true);
        let now = program("now", newer, true);
        assert_eq!(check_since(&now, &before), Ok(()));
        assert!(
            check(&[now.clone(), before.clone()]).is_err(),
            "two builds of one day are asked more"
        );
        let own = program("own", newer, false);
        assert!(check_since(&own, &before).is_err());
        assert_eq!(check_since(&own, &now), Ok(()));
        let untrained = program("untrained", "profile release; options none", true);
        assert!(check_since(&now, &untrained).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR94: how a program was built is a line of what it says of itself; stock Lean's, which doesn't know the question, is known by its answer.
    #[test]
    fn a_program_says_how_it_was_built() {
        let said = "slean 1.25.0\ntypes and values in imported modules: made when they're read\nbuilt: profile gate 1c41ee0f; options none; features none; rustc 1.100.1\n";
        let gate = "profile gate 1c41ee0f; options none; features none; rustc 1.100.1";
        assert_eq!(how(said), Some(gate));
        assert_eq!(how("slean 1.24.0\n"), None);
        assert!(
            slean_is_not_here("lean: unrecognized option\nUnknown command line option").is_ok()
        );
        assert!(slean_is_not_here("Segmentation fault").is_err());
    }
}

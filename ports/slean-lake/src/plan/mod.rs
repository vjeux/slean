//! spec 031 FR106–FR111: `lake build`'s plan cache.
//!
//! A `lake build` that slean's `lake` runs through Lake records what it observes of the world, at
//! the IO choke points (slean-rt's `observe`, which Lean's IO primitives report to, and [`obs`],
//! slean-lake's own readers): every file it reads, stats or lists, every environment variable it
//! reads, the read-only git queries it runs (FR107, through their inputs) and what it prints.
//! When the run changed nothing and built nothing (it wrote no file outside slean's caches,
//! started no process but those git queries, and no job went past `replay`), the record is saved
//! as the workspace's plan, `.lake/config/slean-plan.build` ([`plan_path`]). The next `lake build`
//! with the same arguments, directory, executable and terminals checks every observation again
//! before Lean's runtime starts ([`try_replay`]) and, when every one holds, prints what the
//! recorded run printed and exits with its code: what Lake prints for inputs that did not change,
//! without loading the workspace or checking its jobs. Any difference runs Lake, which records
//! the plan again.

use std::ffi::CString;
use std::path::{Path, PathBuf};

mod check;
mod files;
mod git;
pub mod obs;
mod record;

pub(crate) use record::lakes_session;
pub use record::{saw_job, unrecordable};
use slean_base::file::FileId;
pub(crate) use slean_base::plan_file::{FileObs, Plan};

/// The workspace plan's file in the workspace at `root`: beside Lake's own configuration cache
/// (vjeux, Dec 18 2026: "store the plan cache in `.lake/config/`").
pub fn plan_path(root: &Path) -> PathBuf {
    slean_base::layout::in_lake_dir(root, "config").join("slean-plan.build")
}

/// spec 031 FR106: whether an environment variable belongs to every plan, read or not: slean's
/// own code reads some outside Lean's `IO.getEnv` (which the plan observes one by one), all of them in slean-base's
/// lists, and git and the C compiler read their own: those with these prefixes and these names.
pub(crate) fn watched_env(name: &[u8]) -> bool {
    const PREFIXES: &[&[u8]] = &[b"SLEAN_", b"LAKE", b"LEAN", b"ELAN", b"GIT_"];
    const NAMES: &[&[u8]] = &[
        b"TERM",
        b"NO_COLOR",
        b"CC",
        // (whose repositories git trusts when the superuser asks)
        b"SUDO_UID",
    ];
    let read = |name| slean_base::env::known(name).is_some();
    std::str::from_utf8(name).is_ok_and(read)
        || PREFIXES.iter().any(|p| name.starts_with(p))
        || NAMES.contains(&name)
}

/// A `lake build` the plan cache serves: its arguments after `lake` and its workspace directory
/// (the working directory). `build` with target specs only: any option runs Lake (FR106: an
/// unusual command line is never guessed at), but for slean's own two ([`command`]).
pub(crate) struct Command {
    pub args: Vec<Vec<u8>>,
    pub root: PathBuf,
}

/// The [`Command`] of `args`, `lake`'s with the program's name first. slean's own options (spec 031 FR84), which `lake
/// build` reads wherever they stand, since it hands no argument on to a program, are no part of it: `--no-cdn`, since a
/// run that fetched something keeps no plan, and `--olean`, which is `SLEAN_PACK=0`, a variable that every plan watches.
/// The run that has yet to run again under that variable (`slean_files::ask_for_olean`) takes no plan and leaves none.
pub(crate) fn command(args: &[CString]) -> Option<Command> {
    if !cfg!(unix) {
        return None;
    }
    let mut rest: Vec<&[u8]> = args.iter().skip(1).map(|a| a.as_bytes()).collect();
    if rest.contains(&&b"--olean"[..]) && !slean_base::olean_only() {
        return None;
    }
    rest.retain(|a| *a != b"--olean" && *a != b"--no-cdn");
    if rest.first() != Some(&&b"build"[..]) {
        return None;
    }
    if rest[1..]
        .iter()
        .any(|a| a.is_empty() || a[0] == b'-' || a[0] == b'+')
    {
        return None;
    }
    let root = std::env::current_dir().ok()?;
    Some(Command {
        args: rest.iter().map(|a| a.to_vec()).collect(),
        root,
    })
}

/// spec 031 FR106: the recorded run's output and exit code, when the workspace has a plan for
/// this command and every one of its observations still holds; `None` runs Lake.
pub fn try_replay(args: &[CString]) -> Option<i32> {
    let cmd = command(args)?;
    let t0 = std::time::Instant::now();
    let plan = slean_base::plan_file::read(&plan_path(&cmd.root))?;
    let read = t0.elapsed();
    // spec 031 FR106: a replay when every observation holds; else every job runs (FR112).
    let checked = check::holds(&plan, &cmd);
    if let Some(t) = slean_base::log("lake-plan") {
        let times = format!(
            "read {} ms, checked {} ms",
            read.as_millis(),
            (t0.elapsed() - read).as_millis()
        );
        t.write(&match &checked {
            Ok(()) => format!("slean: lake plan: taken ({times})\n"),
            Err(why) => format!("slean: lake plan: not taken ({times}): {why}\n"),
        });
    }
    checked.ok()?;
    replay(&plan);
    Some(plan.code)
}

/// Prints what the plan's run printed.
fn replay(plan: &Plan) {
    use std::io::Write;
    let (mut out, mut err) = (std::io::stdout().lock(), std::io::stderr().lock());
    for (fd, bytes) in &plan.output {
        if *fd == 1 {
            let _ = out.write_all(bytes);
            let _ = out.flush();
        } else {
            let _ = err.write_all(bytes);
            let _ = err.flush();
        }
    }
}

/// spec 031 FR106: starts recording this run when it is a command the plan cache serves.
pub fn begin(args: &[CString]) {
    if let Some(cmd) = command(args) {
        record::begin(cmd);
    }
}

/// spec 031 FR106: ends this run's recording, saving the plan when the run is replayable.
pub fn finish(code: i32) {
    record::finish(code);
}

#[cfg(test)]
mod tests {
    use slean_base::env::{INTERNAL_VARS, OTHER_VARS, USER_VARS};

    /// spec 031 FR106, FR84: a plan is for `lake build` and its targets. slean's own options are no part of it; one that
    /// Lake's `build` has isn't guessed at, and an argument that `lake exe` hands on is no option.
    #[test]
    fn a_plan_is_for_a_build_without_lakes_options() {
        let of = |line: &str| {
            let args = line.split(' ').map(|a| super::CString::new(a).unwrap());
            let command = super::command(&args.collect::<Vec<_>>())?;
            let args = command
                .args
                .into_iter()
                .map(|a| String::from_utf8(a).unwrap());
            Some(args.collect::<Vec<_>>().join(" "))
        };
        let same = |line: &str| Some(line.to_string()).filter(|_| cfg!(unix));
        assert_eq!(of("lake build"), same("build"));
        assert_eq!(of("lake build A B"), same("build A B"));
        assert_eq!(of("lake build --no-cdn A"), same("build A"));
        assert_eq!(of("lake --no-cdn build A"), same("build A"));
        // (once it runs under `SLEAN_PACK=0`)
        let packs_off = |line: &str| same(line).filter(|_| slean_base::olean_only());
        assert_eq!(of("lake build A --olean"), packs_off("build A"));
        for none in [
            "lake",
            "lake --no-cdn",
            "lake build --wfail",
            "lake build --no-cdn=x",
            "lake build -- --no-cdn",
            "lake exe build --no-cdn",
            "lake --no-cdn exe build",
        ] {
            assert_eq!(of(none), None, "{none}");
        }
    }

    /// spec 031 FR106, spec 007 FR12: every plan watches each variable that slean reads itself, and those that git and
    /// the C compiler read; not one that none of them does.
    #[test]
    fn a_plan_watches_what_slean_reads() {
        let watched = |name: &str| super::watched_env(name.as_bytes());
        for var in [USER_VARS, INTERNAL_VARS, OTHER_VARS].concat() {
            assert!(watched(var.name), "{}", var.name);
        }
        for name in [
            "GIT_DIR",
            "LEAN_CC",
            "LAKE_NO_CACHE",
            "NO_COLOR",
            "SUDO_UID",
        ] {
            assert!(watched(name), "{name}");
        }
        assert!(!watched("EDITOR") && !super::watched_env(b"\xff"));
    }
}

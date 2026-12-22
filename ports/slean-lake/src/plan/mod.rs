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
pub mod jobs;
pub mod obs;
mod record;

pub(crate) use record::lakes_session;
pub use record::{saw_aot_update, saw_job, unobserved, unrecordable};
pub use slean_base::observe::Stamp;
pub(crate) use slean_base::plan_file::{FileObs, Plan};

/// The workspace plan's file in the workspace at `root`: beside Lake's own configuration cache
/// (vjeux, Dec 18 2026: "store the plan cache in `.lake/config/`").
pub fn plan_path(root: &Path) -> PathBuf {
    root.join(".lake").join("config").join("slean-plan.build")
}

/// spec 031 FR106: whether an environment variable belongs to every plan, read or not: slean's
/// own code reads some outside Lean's `IO.getEnv` (which the plan observes one by one), and git
/// and the C compiler read their own. Those with these prefixes and these names.
pub(crate) fn watched_env(name: &[u8]) -> bool {
    const PREFIXES: &[&[u8]] = &[b"SLEAN_", b"LAKE", b"LEAN", b"ELAN", b"GIT_"];
    const NAMES: &[&[u8]] = &[
        b"PATH",
        b"HOME",
        b"XDG_CACHE_HOME",
        b"XDG_CONFIG_HOME",
        b"TERM",
        b"NO_COLOR",
        b"CC",
        b"TMPDIR",
    ];
    PREFIXES.iter().any(|p| name.starts_with(p)) || NAMES.contains(&name)
}

/// A `lake build` the plan cache serves: its arguments after `lake` and its workspace directory
/// (the working directory). `build` with target specs only: any option runs Lake (FR106: an
/// unusual command line is never guessed at).
pub(crate) struct Command {
    pub args: Vec<Vec<u8>>,
    pub root: PathBuf,
}

pub(crate) fn command(args: &[CString]) -> Option<Command> {
    if !cfg!(unix) {
        return None;
    }
    let rest: Vec<&[u8]> = args.iter().skip(1).map(|a| a.as_bytes()).collect();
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
    // spec 031 FR106: a replay when every observation holds; FR112: else the plan's jobs reused
    // when only root sources changed (their headers checked once Lean runs).
    let checked = check::holds(&plan, &cmd).and_then(|changed| {
        if changed.is_empty() && plan.replay {
            Ok(None)
        } else if plan.jobs.is_some() {
            Ok(Some(changed))
        } else {
            Err("not a replay, and no jobs kept".to_string())
        }
    });
    if let Some(t) = slean_base::log("lake-plan") {
        let times = format!(
            "read {} ms, checked {} ms",
            read.as_millis(),
            (t0.elapsed() - read).as_millis()
        );
        t.write(&match &checked {
            Ok(None) => format!("slean: lake plan: taken ({times})\n"),
            Ok(Some(changed)) => format!(
                "slean: lake plan: jobs reusable ({times}; {} sources changed)\n",
                changed.len()
            ),
            Err(why) => format!("slean: lake plan: not taken ({times}): {why}\n"),
        });
    }
    match checked {
        Ok(None) => {
            replay(&plan);
            Some(plan.code)
        }
        Ok(Some(changed)) => {
            let path = plan_path(&cmd.root);
            let bytes = plan
                .jobs
                .and_then(|want| slean_base::plan_file::read_jobs(&path, want));
            match bytes {
                Some(bytes) if jobs::install(&bytes, changed) => {
                    *record::PREV.lock().unwrap_or_else(|e| e.into_inner()) = Some(plan);
                }
                _ => record::log("not reusing jobs: the jobs file is missing or damaged"),
            }
            None
        }
        Err(_) => None,
    }
}

/// Prints what the plan's run printed and starts the ahead-of-time update it started.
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
    drop((out, err));
    if let Some(dir) = &plan.aot {
        crate::cli::main::aot_update(Path::new(&*String::from_utf8_lossy(dir)));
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

//! spec 031 FR66: which requests `lean --lake-worker` declines, and the package modules a request
//! imports (lake_worker.rs runs it restarted when they lack one whose initializers ran in the
//! worker), on std and serde_json only, so its test includes it on its own.

use serde_json::Value as Json;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Options that change the process rather than one run: such a request is declined.
pub const PROCESS_WIDE: &[&str] = &[
    "--plugin",
    "--load-dynlib",
    "--tstack",
    "-s",
    "--server",
    "--worker",
    "-W",
    "-S",
    "--run",
    "--stdin",
    // spec 044 FR12: the shell's exit on panic (`-e`, `--exitOnPanic`) is the process's, which a
    // panic of any session would then end
    "-e",
    "--exitOnPanic",
];

/// spec 043 FR8: the snapshot options, which the session server declines: a snapshot's closures
/// are relocated against the AOT library (spec 015 FR37) that the run saving it loaded, which the
/// session server does not load, so a served `--incr-load` failed to map the snapshot and
/// elaborated the whole file again, as if it had no cut-off. Lake runs them by themselves too
/// (its workers' sessions load snapshots without libraries: `xtask incr-check`'s sessions pass).
const SNAPSHOTS: &[&str] = &["--incr-load", "--incr-save"];

/// Why the command line `argv` (run in `cwd`) cannot run here, if it cannot: an option that
/// changes the process ([`PROCESS_WIDE`]), or a setup file (`--setup FILE`, as Lake passes a
/// module's plugins and dynamic libraries) that loads plugins or dynamic libraries, which would
/// stay in the worker for its later runs (a plugin's linter forbade options in other packages'
/// modules), or that cannot be read (the `lean` the build then runs says why).
pub fn declined(argv: &[String], cwd: &Path) -> Option<String> {
    if let Some(a) = argv.iter().find(|a| {
        PROCESS_WIDE
            .iter()
            .any(|o| *a == o || a.strip_prefix(o).is_some_and(|r| r.starts_with('=')))
    }) {
        return Some(format!("{a} changes the process"));
    }
    let path = setup_path(argv, cwd)?;
    let Some(json) = read_json(&path) else {
        return Some(format!("its setup file {} cannot be read", path.display()));
    };
    // (spec 015 FR77: those that a run loads in memory are its session's, and end with it)
    let in_memory = |lib: &Json| {
        let path = lib.get("path").unwrap_or(lib).as_str();
        path.is_some_and(|p| p.ends_with(".slean-load"))
    };
    ["plugins", "dynlibs"]
        .into_iter()
        .find(|k| {
            json.get(*k)
                .and_then(Json::as_array)
                .is_some_and(|a| !a.iter().all(in_memory))
        })
        .map(|k| format!("its setup file loads {k}"))
}

/// spec 044 FR23: why the session server cannot run the command line `argv` (run in `cwd`) as a
/// session, if it cannot: what a lake worker declines ([`declined`]), but `--worker`, a language
/// server's file worker, whose standard streams are its session's.
pub fn served(argv: &[String], cwd: &Path) -> Result<(), String> {
    if let Some(a) = argv.iter().find(|a| {
        SNAPSHOTS
            .iter()
            .any(|o| *a == o || a.strip_prefix(o).is_some_and(|r| r.starts_with('=')))
    }) {
        return Err(format!(
            "{a} needs the run's AOT library, which the server does not load"
        ));
    }
    let argv: Vec<String> = argv.iter().filter(|a| *a != "--worker").cloned().collect();
    declined(&argv, cwd).map_or(Ok(()), Err)
}

/// The setup file of the command line `argv` run in `cwd` (`--setup FILE` or `--setup=FILE`).
fn setup_path(argv: &[String], cwd: &Path) -> Option<PathBuf> {
    let setup = argv
        .iter()
        .position(|a| a == "--setup")
        .and_then(|i| argv.get(i + 1))
        .map(String::as_str)
        .or_else(|| argv.iter().find_map(|a| a.strip_prefix("--setup=")))?;
    Some(cwd.join(setup))
}

fn read_json(path: &Path) -> Option<Json> {
    serde_json::from_str(&std::fs::read_to_string(path).ok()?).ok()
}

/// The package modules the command line `argv` (run in `cwd`) imports: its setup file's
/// `importArts`, the artifacts of every module it imports, directly or not, outside the
/// toolchain's own; `None` when it has no setup file or the file cannot be read.
pub fn import_closure(argv: &[String], cwd: &Path) -> Option<BTreeSet<String>> {
    let json = read_json(&setup_path(argv, cwd)?)?;
    Some(
        json.get("importArts")?
            .as_object()?
            .keys()
            .cloned()
            .collect(),
    )
}

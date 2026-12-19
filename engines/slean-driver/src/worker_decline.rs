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
];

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
    ["plugins", "dynlibs"]
        .into_iter()
        .find(|k| {
            json.get(*k)
                .and_then(Json::as_array)
                .is_some_and(|a| !a.is_empty())
        })
        .map(|k| format!("its setup file loads {k}"))
}

/// The options that load native code into the process: a fork server's run (spec 042 FR4) that
/// has one is forked from its pristine zygote, which loads them before its import.
const NATIVE: &[&str] = &["--plugin", "--load-dynlib"];

/// spec 042 FR4: how the fork server serves the command line `argv` (run in `cwd`): `Err` with
/// why it cannot (an option that changes the process, as [`declined`] reads them, but `--plugin`
/// and `--load-dynlib`; a setup file that cannot be read); `Ok(true)` when the run loads plugins
/// or dynamic libraries (on its command line, or through its setup file as Lake passes them),
/// which a process forked from the pristine zygote loads before its import, as a process of its
/// own would (never an import parent's, whose import came first: a plugin's native code takes the
/// place of what the import would interpret, and a forked run ends with what it loaded); else
/// `Ok(false)`.
pub fn served(argv: &[String], cwd: &Path) -> Result<bool, String> {
    let is = |a: &str, o: &str| a == o || a.strip_prefix(o).is_some_and(|r| r.starts_with('='));
    if let Some(a) = argv.iter().find(|a| {
        PROCESS_WIDE
            .iter()
            .filter(|o| !NATIVE.contains(o))
            .any(|o| is(a, o))
    }) {
        return Err(format!("{a} changes the process"));
    }
    let native = argv.iter().any(|a| NATIVE.iter().any(|o| is(a, o)));
    let Some(path) = setup_path(argv, cwd) else {
        return Ok(native);
    };
    let Some(json) = read_json(&path) else {
        return Err(format!("its setup file {} cannot be read", path.display()));
    };
    Ok(native
        || ["plugins", "dynlibs"].into_iter().any(|k| {
            json.get(k)
                .and_then(Json::as_array)
                .is_some_and(|a| !a.is_empty())
        }))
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

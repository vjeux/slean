//! spec 031 FR66: which requests `lean --lake-worker` declines, and which it runs restarted
//! (lake_worker.rs), on std and serde_json only, so its test includes it on its own.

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

/// The package modules a worker's runs imported, whose initializers ran in its process (and stay:
/// an `initialize` of Aesop's records a rule set in a process-wide reference).
#[derive(Debug, Default)]
pub struct Imported {
    modules: BTreeSet<String>,
    /// A run whose imports are unknown (no setup file) ran.
    unknown: bool,
}

impl Imported {
    /// Whether a run importing `closure` may run in this process: every module an earlier run
    /// imported is among its imports, so the process holds the effects of its own imports'
    /// initializers only, as a fresh `lean` running it does. Another run restarts the worker (a
    /// module whose imports lack Mathlib.Tactic.SetLike saw Aesop's `SetLike` rule set, which an
    /// earlier run's import of that module declared, and failed on its simp extension).
    pub fn admits(&self, closure: Option<&BTreeSet<String>>) -> bool {
        if self.modules.is_empty() && !self.unknown {
            return true;
        }
        closure.is_some_and(|c| !self.unknown && self.modules.is_subset(c))
    }

    /// A run importing `closure` ran here.
    pub fn record(&mut self, closure: Option<BTreeSet<String>>) {
        match closure {
            Some(c) => self.modules.extend(c),
            None => self.unknown = true,
        }
    }
}

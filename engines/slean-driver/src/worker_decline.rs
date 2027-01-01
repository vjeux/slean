//! spec 031 FR66: which requests `lean --lake-worker` declines, on std and slean-base only, so its test includes it on its
//! own.

use slean_base::json::Tree;
use std::borrow::Cow;
use std::path::{Path, PathBuf};

/// Options that change the process rather than one run: such a request is declined. (A limit on the memory, `-M`, an exit on panic, `-e`, and
/// larger stacks than there are, `-s`, do so too. In whatever way `lean` was told, it leaves a process that it shares once it has read that:
/// spec 044 FR48.)
pub const PROCESS_WIDE: &[&str] = &[
    "--plugin",
    "--load-dynlib",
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
/// modules), or that cannot be read (the `lean` the build then runs says why). `setup`: what that file would say, where
/// Lake gives it in memory.
pub fn declined(argv: &[String], cwd: &Path, setup: Option<&str>) -> Option<String> {
    let is = |a: &str, o: &str| {
        a.strip_prefix(o)
            .is_some_and(|r| r.is_empty() || r.starts_with('='))
    };
    if let Some(a) = argv.iter().find(|a| PROCESS_WIDE.iter().any(|o| is(a, o))) {
        return Some(format!("{a} changes the process"));
    }
    let path = setup_path(argv, cwd)?;
    let text = match setup {
        Some(given) => Some(given.into()),
        None => std::fs::read_to_string(&path).ok().map(Cow::Owned),
    };
    let Some(json) = text.as_deref().and_then(|t| Tree::of(t).ok()) else {
        return Some(format!("its setup file {} cannot be read", path.display()));
    };
    // (spec 015 FR77: those that a run loads in memory are its session's, and end with it)
    let in_memory = |lib: &Tree<'_>| {
        let path = lib.get("path").unwrap_or(lib).as_str();
        path.is_some_and(slean_base::natives::is_load_list)
    };
    ["plugins", "dynlibs"]
        .into_iter()
        .find(|k| {
            json.get(*k)
                .and_then(Tree::as_array)
                .is_some_and(|a| !a.iter().all(in_memory))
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

//! spec 031 FR66: which requests `lean --lake-worker` declines, on std and slean-base only, so its test includes it on its
//! own.

use slean_base::json::Tree;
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

/// The option of the command line `argv` that changes the process ([`PROCESS_WIDE`]), if one does: such a command can't run here.
pub fn changes_the_process(argv: &[String]) -> Option<String> {
    let is = |a: &str, o: &str| {
        a.strip_prefix(o)
            .is_some_and(|r| r.is_empty() || r.starts_with('='))
    };
    let option = argv
        .iter()
        .find(|a| PROCESS_WIDE.iter().any(|o| is(a, o)))?;
    Some(format!("{option} changes the process"))
}

/// Why the command line `argv` (run in `cwd`) cannot run here, if it cannot: an option that
/// changes the process, or a setup file (`--setup FILE`, as Lake passes a
/// module's plugins and dynamic libraries) that loads plugins or dynamic libraries, which would
/// stay in the worker for its later runs (a plugin's linter forbade options in other packages'
/// modules), or that cannot be read (the `lean` the build then runs says why).
pub fn declined(argv: &[String], cwd: &Path) -> Option<String> {
    if let Some(why) = changes_the_process(argv) {
        return Some(why);
    }
    let path = setup_path(argv, cwd)?;
    let text = std::fs::read_to_string(&path).ok();
    let Some(json) = text.as_deref().and_then(|t| Tree::of(t).ok()) else {
        return Some(format!("its setup file {} cannot be read", path.display()));
    };
    let of = |key: &str| {
        let all = json.get(key).and_then(Tree::as_array).unwrap_or_default();
        let path = |lib| Tree::get(lib, "path").unwrap_or(lib).as_str();
        all.iter().map(move |lib| path(lib).unwrap_or_default())
    };
    loads(of("plugins"), of("dynlibs"))
}

/// Why a module whose setup has these `plugins` and `dynlibs`, each by its path, cannot run here: one of them would stay in the process. (spec 015 FR77: those that a run
/// loads in memory are its session's, and end with it.)
pub fn loads<P: AsRef<str>>(
    plugins: impl IntoIterator<Item = P>,
    dynlibs: impl IntoIterator<Item = P>,
) -> Option<String> {
    let stays = |path: P| !slean_base::natives::is_load_list(path.as_ref());
    let what = match plugins.into_iter().any(stays) {
        true => "plugins",
        false if dynlibs.into_iter().any(stays) => "dynlibs",
        false => return None,
    };
    Some(format!("its setup loads {what}"))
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

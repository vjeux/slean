//! spec 031 FR66: which requests `lean --lake-worker` declines (lake_worker.rs), on std and
//! serde_json only, so its test includes it on its own.

use serde_json::Value as Json;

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
pub fn declined(argv: &[String], cwd: &std::path::Path) -> Option<String> {
    if let Some(a) = argv.iter().find(|a| {
        PROCESS_WIDE
            .iter()
            .any(|o| *a == o || a.strip_prefix(o).is_some_and(|r| r.starts_with('=')))
    }) {
        return Some(format!("{a} changes the process"));
    }
    let setup = argv
        .iter()
        .position(|a| a == "--setup")
        .and_then(|i| argv.get(i + 1))
        .map(String::as_str)
        .or_else(|| argv.iter().find_map(|a| a.strip_prefix("--setup=")))?;
    let path = cwd.join(setup);
    let Some(json) = std::fs::read_to_string(&path)
        .ok()
        .and_then(|t| serde_json::from_str::<Json>(&t).ok())
    else {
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

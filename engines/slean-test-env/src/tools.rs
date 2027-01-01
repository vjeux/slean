//! How a check or a test starts a tool of a toolchain, slean's or stock Lean's (spec 004 FR53): as a user does, who has none of the
//! variables that point Lean's tools at another toolchain. This program's own `LEAN_SYSROOT` says where stock Lean is
//! ([`crate::STOCK_AT`]). Handed on to slean's `leanchecker`, `leanexport`, `repl`, `lake` or language server, it has those take
//! stock Lean's library, and what they say of it says nothing of slean's.

use std::ffi::{OsStr, OsString};
use std::path::Path;
use std::process::Command;

/// Variables of this process's environment that would change what a tool of Lean's does; they are
/// removed from every command that runs the reference or slean.
pub const LEAN_VARS: &[&str] = &[
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN",
    "LEAN_GITHASH",
    "LEAN_CC",
    "LEAN_AR",
    "LEAN_CXX",
    "LEAN_OPTS",
    "LEAN_NUM_THREADS",
    "LEAN_ABORT_ON_PANIC",
    "LEAN_BACKTRACE",
    "LEAN_STACK_SIZE_KB",
    "LAKE",
    "LAKE_HOME",
    "LAKE_OVERRIDE_LEAN",
    "LAKE_ARTIFACT_CACHE",
    "LAKE_NO_CACHE",
    "LAKE_PKG_URL_MAP",
    "ELAN_TOOLCHAIN",
];

/// Where slean's processes say that they crashed (spec 004 FR86), which changes nothing that they do: it reaches every
/// one that a check starts.
pub const CRASHES: &str = "SLEAN_INTERNAL_CRASHES";

/// Whether `var` of the caller's environment would change what a Lean tool does (a name of
/// [`LEAN_VARS`], any other `LEAN_*` or `LAKE_*`, a switch of slean's, or `CI`).
pub fn steers_lean(var: &str) -> bool {
    if var == CRASHES {
        return false;
    }
    LEAN_VARS.contains(&var)
        || var == "CI"
        || ["LEAN_", "LAKE_", "SLEAN_"]
            .iter()
            .any(|p| var.starts_with(p))
}

/// `program`, a tool of a toolchain, as a user starts it: with this process's environment but for
/// what steers Lean's tools ([`steers_lean`]), and with the toolchain's programs first in `PATH`, where elan
/// has them: `leanchecker`, `leanexport` and `findSysroot` ask the first `lean` there for its library.
pub fn users_command(program: impl AsRef<OsStr>) -> Command {
    let mut c = Command::new(&program);
    let mut switches = Vec::new();
    for (k, v) in std::env::vars_os() {
        if k.to_str().is_some_and(steers_lean) {
            // (slean's own, and none of the checks')
            let switch = slean_base::env::known(&k.to_string_lossy());
            if switch.is_some_and(|v| v.name.starts_with("SLEAN_")) {
                switches.push(format!("{}={}", k.display(), v.display()));
            }
            c.env_remove(k);
        }
    }
    // (once: who sets one by hand would take what is measured without it for what is measured with it)
    static SAID: slean_base::sync::Once = slean_base::sync::Once::new();
    if !switches.is_empty() {
        SAID.call_once(|| {
            eprintln!(
                "(not passed on to the tools that run here: {})",
                switches.join(" ")
            )
        });
    }
    if let Some(path) = path_with(Path::new(&program), std::env::var_os("PATH")) {
        c.env("PATH", path);
    }
    c
}

/// `program`, which the toolchain `toolchain` has linked, as its user starts it: as [`users_command`], with that toolchain's programs first in `PATH`. (On Windows the libraries that it shares with
/// `lean` lie beside these, and nowhere else.)
pub fn users_program(toolchain: &Path, program: &Path) -> Command {
    let mut c = users_command(program);
    let lean = toolchain.join("bin/lean");
    if let Some(path) = path_with(&lean, std::env::var_os("PATH")) {
        c.env("PATH", path);
    }
    c
}

/// `path` with the directory of `program` first, where that's a toolchain's: one with a `lean`.
fn path_with(program: &Path, path: Option<OsString>) -> Option<OsString> {
    let bin = std::path::absolute(program.parent()?).ok()?;
    let lean = format!("lean{}", std::env::consts::EXE_SUFFIX);
    if !bin.join(lean).is_file() {
        return None;
    }
    let others = path.iter().flat_map(std::env::split_paths);
    std::env::join_paths(std::iter::once(bin.clone()).chain(others)).ok()
}

#[cfg(test)]
mod tests {
    /// spec 004 FR53: a toolchain's tool finds the toolchain's programs first in `PATH`, as under elan; for a program elsewhere, or one
    /// that is looked up there itself, `PATH` stays as it is.
    #[test]
    fn a_toolchains_programs_come_first_in_path() {
        let dir = std::env::temp_dir().join(format!("slean-tools-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (bin, other) = (dir.join("bin"), dir.join("other"));
        std::fs::create_dir_all(&bin).unwrap();
        std::fs::create_dir_all(&other).unwrap();
        let lean = bin.join(format!("lean{}", std::env::consts::EXE_SUFFIX));
        std::fs::write(lean, "").unwrap();
        let path = std::env::join_paths([&other]).unwrap();
        let with = |program: &std::path::Path| super::path_with(program, Some(path.clone()));
        let both = std::env::join_paths([&bin, &other]).unwrap();
        assert_eq!(with(&bin.join("leanchecker")), Some(both));
        assert_eq!(super::path_with(&bin.join("lake"), None), Some(bin.into()));
        assert_eq!(with(&other.join("main")), None);
        assert_eq!(with("lake".as_ref()), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 004 FR53: every variable that points Lean's tools at another toolchain, or sets one of
    /// slean's switches, is kept from a tool run as a user's; the user's own are passed on
    /// (positive controls).
    #[test]
    fn what_steers_lean_is_not_passed_on() {
        for v in [
            "LEAN_SYSROOT",
            "LEAN_PATH",
            "LAKE_HOME",
            "LEAN_ANYTHING",
            "SLEAN_PACK",
            "CI",
            "ELAN_TOOLCHAIN",
        ] {
            assert!(super::steers_lean(v), "{v}");
        }
        for v in [
            "PATH",
            "HOME",
            "XDG_CACHE_HOME",
            "https_proxy",
            "ELAN_HOME",
            super::CRASHES,
        ] {
            assert!(!super::steers_lean(v), "{v}");
        }
        // Cargo gives a test what it asks of slean's build; whatever is set, no tool gets it.
        let kept = super::users_command("true");
        let passed = |k: &std::ffi::OsStr| !kept.get_envs().any(|(n, v)| n == k && v.is_none());
        for (k, _) in std::env::vars_os() {
            assert_eq!(
                passed(&k),
                !k.to_str().is_some_and(super::steers_lean),
                "{k:?}"
            );
        }
    }
}

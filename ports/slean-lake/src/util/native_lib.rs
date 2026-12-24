//! Port of `Lake.Util.NativeLib` (`src/lake/Lake/Util/NativeLib.lean`): native library file names
//! and search paths, by the rules of the platforms slean targets (Linux, macOS: spec 035 FR7;
//! Windows: spec 035 FR11). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::List;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `System.Platform.isWindows`.
const IS_WINDOWS: bool = cfg!(target_os = "windows");
/// `System.Platform.isOSX`.
const IS_OSX: bool = cfg!(target_os = "macos");

/// `Lake.sharedLibExt`: `dll` on Windows, `dylib` on macOS, `so` on Linux.
#[lean_obj::lean_export("Lake.sharedLibExt", module = "Lake.Util.NativeLib")]
pub fn shared_lib_ext() -> LString {
    LString::new(std::env::consts::DLL_EXTENSION)
}

/// `Lake.nameToStaticLib name libPrefixOnWindows`: `lib<name>.a` (or `<name>.a` on Windows when
/// `libPrefixOnWindows` is false).
#[lean_obj::lean_export("Lake.nameToStaticLib", boxed)]
pub fn name_to_static_lib(name: LString, lib_prefix_on_windows: bool) -> LString {
    let prefix = if lib_prefix_on_windows || !IS_WINDOWS {
        "lib"
    } else {
        ""
    };
    LString::new(&format!("{prefix}{}.a", name.as_str()))
}

/// `Lake.nameToSharedLib name libPrefixOnWindows`: `lib<name>.<sharedLibExt>` (or
/// `<name>.dll` on Windows when `libPrefixOnWindows` is false).
#[lean_obj::lean_export("Lake.nameToSharedLib", boxed)]
pub fn name_to_shared_lib(name: &LString, lib_prefix_on_windows: bool) -> LString {
    let prefix = if lib_prefix_on_windows || !IS_WINDOWS {
        "lib"
    } else {
        ""
    };
    LString::new(&format!(
        "{prefix}{}.{}",
        name.as_str(),
        shared_lib_ext().as_str()
    ))
}

/// `Lake.getSearchPath envVar`: the variable's value split at `SearchPath.separator` (`;` on
/// Windows, `:` on Unix), empty entries kept as `String.split` keeps them (`SearchPath.parse`), or
/// `[]` when it is unset.
#[lean_obj::lean_export("Lake.getSearchPath", world, boxed)]
pub fn get_search_path(env_var: &LString) -> List<FilePath> {
    let sep = if IS_WINDOWS { ';' } else { ':' };
    match lean_types::externs::init::system::io::get_env(env_var).get() {
        Some(path) => List::from_vec(
            path.as_str()
                .split(sep)
                .map(|p| FilePath::mk(LString::new(p)))
                .collect(),
        ),
        None => List::nil(),
    }
}

/// `SearchPath.toString`: the directories with `SearchPath.separator` between them, for the system that this runs on.
pub(crate) fn search_path_string(dirs: &List<FilePath>) -> String {
    search_path_string_for(dirs, IS_WINDOWS)
}

/// [`search_path_string`] for Windows, where a drive's name has a colon in it, or for another system.
fn search_path_string_for(dirs: &List<FilePath>, windows: bool) -> String {
    let dirs: Vec<String> = dirs
        .iter()
        .map(|d| d.to_string().as_str().to_string())
        .collect();
    dirs.join(if windows { ";" } else { ":" })
}

/// How `Env.vars` and `Workspace.augmentedEnvVars` end: `PATH`, and the variable that shared libraries are found by with its
/// directories. On Windows that is `PATH` too, whose value has those directories already ([`program_path`]), so it's set once.
pub(crate) fn path_vars(
    path: &List<FilePath>,
    shared_libs: &List<FilePath>,
) -> Vec<(String, String)> {
    path_vars_for(path, shared_libs, IS_WINDOWS)
}

fn path_vars_for(
    path: &List<FilePath>,
    shared_libs: &List<FilePath>,
    windows: bool,
) -> Vec<(String, String)> {
    let mut vars = vec![("PATH".to_string(), search_path_string_for(path, windows))];
    if !windows {
        let var = shared_lib_path_env_var().as_str().to_string();
        vars.push((var, search_path_string_for(shared_libs, windows)));
    }
    vars
}

/// `Workspace.augmentedPath` of its three parts: the workspace's programs, on Windows its shared libraries, and the
/// environment's `PATH`.
pub(crate) fn program_path(
    programs: List<FilePath>,
    shared_libs: impl FnOnce() -> List<FilePath>,
    env: List<FilePath>,
) -> List<FilePath> {
    program_path_for(programs, shared_libs, env, IS_WINDOWS)
}

fn program_path_for(
    programs: List<FilePath>,
    shared_libs: impl FnOnce() -> List<FilePath>,
    env: List<FilePath>,
    windows: bool,
) -> List<FilePath> {
    let shared_libs = if windows { shared_libs() } else { List::nil() };
    let all = [programs, shared_libs, env];
    List::from_vec(all.iter().flat_map(|l| l.iter().cloned()).collect())
}

/// `Lake.sharedLibPathEnvVar`: `PATH` on Windows, `DYLD_LIBRARY_PATH` on macOS, `LD_LIBRARY_PATH`
/// on Linux.
#[lean_obj::lean_export("Lake.sharedLibPathEnvVar", module = "Lake.Util.NativeLib")]
pub fn shared_lib_path_env_var() -> LString {
    LString::new(if IS_WINDOWS {
        "PATH"
    } else if IS_OSX {
        "DYLD_LIBRARY_PATH"
    } else {
        "LD_LIBRARY_PATH"
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dirs(of: &[&str]) -> List<FilePath> {
        List::from_vec(of.iter().map(|d| FilePath::mk(LString::new(d))).collect())
    }

    /// spec 035 FR11: a list of directories is written with `;` on Windows, where each of them has a colon, and with `:` elsewhere;
    /// and what this system writes, it reads as the same list. (The texts are those of `SearchPath.toString` in Lean v4.36.0's
    /// Init/System/FilePath.lean, worked out by hand.)
    #[test]
    fn a_list_of_directories_has_the_system_s_separator() {
        let two = dirs(&[r"C:\p\.lake\build\lib\lean", r"C:\lean\lib\lean"]);
        let windows = r"C:\p\.lake\build\lib\lean;C:\lean\lib\lean";
        assert_eq!(search_path_string_for(&two, true), windows);
        let two = dirs(&["/p/.lake/build/lib/lean", "/lean/lib/lean"]);
        assert_eq!(
            search_path_string_for(&two, false),
            "/p/.lake/build/lib/lean:/lean/lib/lean"
        );
        assert_eq!(search_path_string_for(&dirs(&[]), true), "");

        let read: Vec<_> = std::env::split_paths(&search_path_string(&two)).collect();
        assert_eq!(
            read,
            ["/p/.lake/build/lib/lean", "/lean/lib/lean"].map(std::path::PathBuf::from)
        );
    }

    /// spec 035 FR11: on Windows `PATH` is where programs and shared libraries are found, so it's set once, with both; elsewhere the
    /// libraries have a variable of their own (`Env.vars`, `Workspace.augmentedPath` and `augmentedEnvVars` of Lean v4.36.0's
    /// Lake/Config, worked out by hand).
    #[test]
    fn on_windows_path_is_set_once_with_the_programs_and_the_libraries() {
        let (programs, libs, env) = (["C:/p/bin"], ["C:/p/lib"], ["C:/lean/bin", "C:/W"]);
        let path = |windows| program_path_for(dirs(&programs), || dirs(&libs), dirs(&env), windows);
        let vars =
            |windows| path_vars_for(&path(windows), &dirs(&["C:/lean/lib", "C:/p/lib"]), windows);
        let of = |v: &[(&str, &str)]| -> Vec<(String, String)> {
            v.iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect()
        };
        assert_eq!(
            vars(true),
            of(&[("PATH", "C:/p/bin;C:/p/lib;C:/lean/bin;C:/W")])
        );
        let elsewhere = vars(false);
        assert_eq!(
            elsewhere[0],
            of(&[("PATH", "C:/p/bin:C:/lean/bin:C:/W")])[0]
        );
        assert_eq!(elsewhere[1].1, "C:/lean/lib:C:/p/lib");
        assert_eq!(elsewhere.len(), 2);
    }
}

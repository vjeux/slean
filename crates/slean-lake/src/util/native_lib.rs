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
    LString::new(if IS_WINDOWS {
        "dll"
    } else if IS_OSX {
        "dylib"
    } else {
        "so"
    })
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

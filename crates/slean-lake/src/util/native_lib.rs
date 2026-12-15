//! Port of `Lake.Util.NativeLib` (`src/lake/Lake/Util/NativeLib.lean`): native library file names
//! and search paths, by the rules of the platforms slean targets (Linux, macOS: spec 035 FR7). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::List;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

#[cfg(windows)]
compile_error!("Lake.Util.NativeLib's port implements the Linux and macOS rules only");

/// `System.Platform.isOSX`.
const IS_OSX: bool = cfg!(target_os = "macos");

/// `Lake.sharedLibExt`: `dylib` on macOS, `so` on Linux.
pub fn shared_lib_ext() -> LString {
    LString::new(if IS_OSX { "dylib" } else { "so" })
}

/// `Lake.nameToStaticLib name libPrefixOnWindows`: `lib<name>.a` (the prefix is dropped only on
/// Windows).
pub fn name_to_static_lib(name: LString, _lib_prefix_on_windows: bool) -> LString {
    LString::new(&format!("lib{}.a", name.as_str()))
}

/// `Lake.nameToSharedLib name libPrefixOnWindows`: `lib<name>.<sharedLibExt>` (the prefix is
/// dropped only on Windows).
pub fn name_to_shared_lib(name: &LString, _lib_prefix_on_windows: bool) -> LString {
    LString::new(&format!(
        "lib{}.{}",
        name.as_str(),
        shared_lib_ext().as_str()
    ))
}

/// `Lake.getSearchPath envVar`: the variable's value split at `SearchPath.separator` (`:`),
/// empty entries kept as `String.split` keeps them (`SearchPath.parse`), or `[]` when it is unset.
pub fn get_search_path(env_var: &LString) -> List<FilePath> {
    match lean_calls::init::system::io::get_env(env_var).get() {
        Some(path) => List::from_vec(
            path.as_str()
                .split(':')
                .map(|p| FilePath::mk(LString::new(p)))
                .collect(),
        ),
        None => List::nil(),
    }
}

/// `Lake.sharedLibPathEnvVar`: `DYLD_LIBRARY_PATH` on macOS, `LD_LIBRARY_PATH` on Linux.
pub fn shared_lib_path_env_var() -> LString {
    LString::new(if IS_OSX {
        "DYLD_LIBRARY_PATH"
    } else {
        "LD_LIBRARY_PATH"
    })
}

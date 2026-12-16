//! Port of Lake's `Lake.Config.Defaults` (`src/lake/Lake/Config/Defaults.lean`): the default
//! file and directory names. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::config::module::join;
use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `Lake.defaultLakeDir`.
pub fn default_lake_dir() -> FilePath {
    path(".lake")
}

/// `Lake.defaultPackagesDir`.
pub fn default_packages_dir() -> FilePath {
    path(&join(".lake", "packages"))
}

/// `Lake.defaultConfigFile`.
pub fn default_config_file() -> FilePath {
    path("lakefile")
}

/// `Lake.defaultLeanConfigFile`.
pub fn default_lean_config_file() -> FilePath {
    path("lakefile.lean")
}

/// `Lake.defaultTomlConfigFile`.
pub fn default_toml_config_file() -> FilePath {
    path("lakefile.toml")
}

/// `Lake.defaultManifestFile`.
pub fn default_manifest_file() -> FilePath {
    path("lake-manifest.json")
}

/// `Lake.defaultBuildDir`.
pub fn default_build_dir() -> FilePath {
    path(&join(".lake", "build"))
}

/// `Lake.defaultLeanLibDir`.
pub fn default_lean_lib_dir() -> FilePath {
    path(&join("lib", "lean"))
}

/// `Lake.defaultNativeLibDir`.
pub fn default_native_lib_dir() -> FilePath {
    path("lib")
}

/// `Lake.defaultBinDir`.
pub fn default_bin_dir() -> FilePath {
    path("bin")
}

/// `Lake.defaultIrDir`.
pub fn default_ir_dir() -> FilePath {
    path("ir")
}

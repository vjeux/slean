//! Port of Lake's `Lake.Config.Defaults` (`src/lake/Lake/Config/Defaults.lean`): the default
//! file and directory names. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::config::module::join;
use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `Lake.defaultMaxRevs`: `100`.
#[lean_obj::lean_export("Lake.defaultMaxRevs", module = "Lake.Config.Defaults")]
pub fn default_max_revs() -> lean_obj::Nat {
    lean_obj::Nat::small(100)
}

/// `Lake.defaultMaxTransfers`: `100`.
#[lean_obj::lean_export("Lake.defaultMaxTransfers", module = "Lake.Config.Defaults")]
pub fn default_max_transfers() -> lean_obj::Nat {
    lean_obj::Nat::small(100)
}

/// `Lake.defaultLakeDir`.
#[lean_obj::lean_export("Lake.defaultLakeDir", module = "Lake.Config.Defaults")]
pub fn default_lake_dir() -> FilePath {
    path(".lake")
}

/// `Lake.defaultPackagesDir`.
#[lean_obj::lean_export("Lake.defaultPackagesDir", module = "Lake.Config.Defaults")]
pub fn default_packages_dir() -> FilePath {
    path(&join(".lake", "packages"))
}

/// `Lake.defaultConfigFile`.
#[lean_obj::lean_export("Lake.defaultConfigFile", module = "Lake.Config.Defaults")]
pub fn default_config_file() -> FilePath {
    path("lakefile")
}

/// `Lake.defaultLeanConfigFile`.
#[lean_obj::lean_export("Lake.defaultLeanConfigFile", module = "Lake.Config.Defaults")]
pub fn default_lean_config_file() -> FilePath {
    path("lakefile.lean")
}

/// `Lake.defaultTomlConfigFile`.
#[lean_obj::lean_export("Lake.defaultTomlConfigFile", module = "Lake.Config.Defaults")]
pub fn default_toml_config_file() -> FilePath {
    path("lakefile.toml")
}

/// `Lake.defaultManifestFile`.
#[lean_obj::lean_export("Lake.defaultManifestFile", module = "Lake.Config.Defaults")]
pub fn default_manifest_file() -> FilePath {
    path("lake-manifest.json")
}

/// `Lake.defaultBuildDir`.
#[lean_obj::lean_export("Lake.defaultBuildDir", module = "Lake.Config.Defaults")]
pub fn default_build_dir() -> FilePath {
    path(&join(".lake", "build"))
}

/// `Lake.defaultLeanLibDir`.
#[lean_obj::lean_export("Lake.defaultLeanLibDir", module = "Lake.Config.Defaults")]
pub fn default_lean_lib_dir() -> FilePath {
    path(&join("lib", "lean"))
}

/// `Lake.defaultNativeLibDir`.
#[lean_obj::lean_export("Lake.defaultNativeLibDir", module = "Lake.Config.Defaults")]
pub fn default_native_lib_dir() -> FilePath {
    path("lib")
}

/// `Lake.defaultBinDir`.
#[lean_obj::lean_export("Lake.defaultBinDir", module = "Lake.Config.Defaults")]
pub fn default_bin_dir() -> FilePath {
    path("bin")
}

/// `Lake.defaultIrDir`.
#[lean_obj::lean_export("Lake.defaultIrDir", module = "Lake.Config.Defaults")]
pub fn default_ir_dir() -> FilePath {
    path("ir")
}

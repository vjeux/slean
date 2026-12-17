//! Port of Lake's `Lake.Load.Config` (`src/lake/Lake/Load/Config.lean`): the directories of a
//! `LoadConfig`. Its layout: `lakeEnv`, `lakeArgs?`, `wsDir` (2), `pkgIdx` (3), `pkgName`,
//! `relPkgDir`, `pkgDir` (6), … (16 objects; see [`super::resolve`]). Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use super::resolve::{field, join_rel, path, path_str};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::system::file_path::FilePath;

/// `Lake.defaultLakeDir`.
const DEFAULT_LAKE_DIR: &str = ".lake";

/// `Lake.LoadConfig.lakeDir`: `pkgDir / defaultLakeDir`.
#[lean_obj::lean_export("Lake.LoadConfig.lakeDir")]
pub fn lake_dir(cfg: Obj) -> FilePath {
    path(&join_rel(&path_str(field(&cfg, 6)), DEFAULT_LAKE_DIR))
}

/// `Lake.LoadConfig.configDir`: `wsDir / defaultLakeDir / "config" / toString pkgIdx`, where
/// compiled configurations are stored.
#[lean_obj::lean_export("Lake.LoadConfig.configDir")]
pub fn config_dir(cfg: Obj) -> FilePath {
    let ws = path_str(field(&cfg, 2));
    let idx = Nat::cast_ref(field(&cfg, 3)).to_string();
    path(&join_rel(
        &join_rel(&join_rel(&ws, DEFAULT_LAKE_DIR), "config"),
        &idx,
    ))
}

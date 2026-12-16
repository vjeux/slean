//! Port of Lake's `Lake.Config.WorkspaceConfig` (`src/lake/Lake/Config/WorkspaceConfig.lean`,
//! Copyright Mac Malone, Apache 2.0): the closures of `packagesDir._proj`, the `ConfigProj` the
//! `configuration` command makes for its one field (Lake/Config/Meta.lean). A `WorkspaceConfig`
//! has that one field, so it is represented as its `packagesDir`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `get cfg := cfg.packagesDir` (`packagesDir._proj._lam_0`).
pub fn packages_dir_get(cfg: &Obj) -> Obj {
    cfg.clone()
}

/// `set val cfg := {cfg with packagesDir := val}` (`packagesDir._proj._lam_1`).
pub fn packages_dir_set(val: &Obj, _cfg: &Obj) -> Obj {
    val.clone()
}

/// `modify f cfg := {cfg with packagesDir := f cfg.packagesDir}` (`packagesDir._proj._lam_2`).
pub fn packages_dir_modify(f: Obj, cfg: Obj) -> Obj {
    Closure::from_obj(f).apply1(cfg)
}

/// `mkDefault := fun {..} => defaultPackagesDir` (`packagesDir._proj._lam_3`).
pub fn packages_dir_default(_cfg: &Obj) -> Obj {
    crate::config::defaults::default_packages_dir().into_obj()
}

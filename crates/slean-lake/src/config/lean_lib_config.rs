//! Port of Lake's `Lake.Config.LeanLibConfig` (`src/lake/Lake/Config/LeanLibConfig.lean`): which
//! modules a library holds. The configuration's generated code and instances are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! A `LeanLibConfig` holds `srcDir` (field 1), `roots` (2) and `globs` (3), as the compiled code
//! reads them.

#![forbid(unsafe_code)]

use crate::config::glob::{is_prefix_of, matches};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;

fn roots(cfg: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig is a structure").field(2))
}

fn globs(cfg: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig is a structure").field(3))
}

fn any_glob(cfg: &Obj, m: &Name) -> bool {
    globs(cfg).iter().any(|g| matches(m, g))
}

/// `Lake.LeanLibConfig.isLocalModule mod self`: under a root, or matched by a glob.
pub fn is_local_module(_n: &Name, m: &Name, cfg: &Obj) -> bool {
    roots(cfg)
        .iter()
        .any(|r| is_prefix_of(Name::cast_ref(r), m))
        || any_glob(cfg, m)
}

/// `Lake.LeanLibConfig.isBuildableModule mod self`: matched by a glob, or under a root that a
/// glob matches.
pub fn is_buildable_module(_n: &Name, m: &Name, cfg: &Obj) -> bool {
    any_glob(cfg, m)
        || roots(cfg).iter().any(|r| {
            let r = Name::cast_ref(r);
            is_prefix_of(r, m) && any_glob(cfg, r)
        })
}

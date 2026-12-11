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

// ----- The module's closed terms, built in Rust (spec 002 FR16): what `configuration`
// generates for the structure (see `lean_config`).

/// `Lake.LeanLibConfig._fields`: its own fields, then those of its parent `LeanConfig`, then
/// the parent projection `toLeanConfig`.
pub fn lean_lib_config_fields() -> lean_obj::Obj {
    use crate::config::lean_config::{LEAN_CONFIG_FIELDS, canonical_fields, config_field_info};
    let own = [
        "srcDir",
        "roots",
        "globs",
        "libName",
        "libPrefixOnWindows",
        "needs",
        "extraDepTargets",
        "precompileLibrary",
        "precompileModules",
        "defaultFacets",
        "nativeFacets",
        "allowImportAll",
    ];
    let mut fields = canonical_fields(&own);
    fields.extend(canonical_fields(&LEAN_CONFIG_FIELDS));
    fields.push(config_field_info(
        "toLeanConfig",
        "toLeanConfig",
        false,
        true,
    ));
    lean_obj::Value::into_obj(lean_obj::LArray::from_vec(fields))
}

/// `Lake.LeanLibConfig.instConfigInfo`: the fields of the structure (of one parameter, the
/// library's name).
pub fn lean_lib_config_inst_config_info() -> lean_obj::Obj {
    crate::config::lean_config::config_info(lean_lib_config_fields(), 1)
}

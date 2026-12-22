//! Port of Lake's `Lake.Config.TargetConfig` (`src/lake/Lake/Config/TargetConfig.lean`): the
//! target configurations of `target` declarations.
//!
//! Layouts: `TargetConfig.mk fetchFn format`; an `NConfigDecl` holds the package (0), the name
//! (1), the kind (2) and the opaque target configuration (3).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};

lean_obj::import! {
    pap fn format_query_pap(erased: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_Lake_formatQuery___boxed" / 4;
}

/// `Lake.mkTargetJobConfig fetch`: `{fetchFn := fetch, format := formatQuery}`.
#[lean_obj::lean_export("Lake.mkTargetJobConfig", erased = [0, 4], boxed, red_arg(x3, x5))]
pub fn mk_target_job_config(
    _pkg_name: &lean_types::init::prelude::Name,
    _name: &lean_types::init::prelude::Name,
    format_inst: Obj,
    fetch: Obj,
) -> Obj {
    let format = format_query_pap(Obj::boxed(0), format_inst).into_obj();
    Obj::new_ctor(0, [fetch, format], 0).finish()
}

/// `Lake.NConfigDecl.targetConfig self h`: the target configuration (the opaque one's value).
#[lean_obj::lean_export("Lake.NConfigDecl.targetConfig", erased = [3], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn n_config_decl_target_config(
    _p: &lean_types::init::prelude::Name,
    _n: &lean_types::init::prelude::Name,
    decl: &Obj,
) -> Obj {
    decl.ctor().expect("an NConfigDecl").field(3).clone()
}

/// `Lake.NConfigDecl.targetConfig? self`: the target configuration if the declaration is a
/// target (an anonymous kind).
#[lean_obj::lean_export("Lake.NConfigDecl.targetConfig?", boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn n_config_decl_target_config_q(
    _p: &lean_types::init::prelude::Name,
    _n: &lean_types::init::prelude::Name,
    decl: &Obj,
) -> lean_types::Option<Obj> {
    let c = decl.ctor().expect("an NConfigDecl");
    let o = if c.field(2).unbox() == Some(0) {
        Obj::new_ctor(1, [c.field(3).clone()], 0).finish()
    } else {
        Obj::boxed(0)
    };
    lean_types::Option::from_obj(o)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "target_config/derived.rs"]
pub mod derived;

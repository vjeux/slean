//! Port of Lake's `Lake.Config.FacetConfig` (`src/lake/Lake/Config/FacetConfig.lean`): facet
//! configuration lookups. Inserting into the map (the tree map's balancing) and the facet job
//! builders are the original's. Lake code is not under a heartbeat budget.
//!
//! A `FacetConfigMap` is a `DNameMap`: a size-balanced tree whose inner nodes hold the size, key,
//! value and the two subtrees (constructor 0) and whose leaf is constructor 1, ordered by
//! `Name.quickCmp`. A `FacetConfig` holds its `kind` first; a `KFacetConfig` is its
//! `FacetConfig` (the kind equation is a proof).

#![forbid(unsafe_code)]

use crate::build::key::name_quick_cmp;
use crate::config::glob::name_eq;
use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use std::cmp::Ordering;

/// `Lake.FacetConfigMap.get? name self`: the tree's binary search.
#[lean_obj::lean_export("Lake.FacetConfigMap.get?", boxed)]
pub fn facet_config_map_get_q(name: &Name, map: &Obj) -> LOption<Obj> {
    let mut t = map;
    while let Some(c) = t.ctor().filter(|c| c.tag() == 0) {
        match name_quick_cmp(name, Name::cast_ref(c.field(1))) {
            Ordering::Less => t = c.field(3),
            Ordering::Greater => t = c.field(4),
            Ordering::Equal => return LOption::some(c.field(2).clone()),
        }
    }
    LOption::none()
}

/// `Lake.FacetConfig.toKind? kind self`: the configuration itself when its kind is `kind` (the
/// facet's name, an implicit argument, comes first).
#[lean_obj::lean_export("Lake.FacetConfig.toKind?", boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn to_kind_q(_name: &Name, kind: &Name, cfg: Obj) -> LOption<Obj> {
    let k = Name::cast_ref(cfg.ctor().expect("a FacetConfig is a structure").field(0));
    if name_eq(k, kind) {
        LOption::some(cfg.clone())
    } else {
        LOption::none()
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

/// `Lake.instTypeNameModuleFacetDecl` (and its `unsafe_1`): at run time the type's name.
#[lean_obj::lean_export(
    "Lake.instTypeNameModuleFacetDecl.unsafe_1",
    module = "Lake.Config.FacetConfig"
)]
#[lean_obj::lean_export("Lake.instTypeNameModuleFacetDecl", module = "Lake.Config.FacetConfig")]
pub fn inst_type_name_module_facet_decl() -> lean_obj::Obj {
    lean_obj::Value::into_obj(crate::util::insts::dotted("Lake.ModuleFacetDecl"))
}

/// `Lake.instTypeNamePackageFacetDecl` (and its `unsafe_1`).
#[lean_obj::lean_export(
    "Lake.instTypeNamePackageFacetDecl.unsafe_1",
    module = "Lake.Config.FacetConfig"
)]
#[lean_obj::lean_export(
    "Lake.instTypeNamePackageFacetDecl",
    module = "Lake.Config.FacetConfig"
)]
pub fn inst_type_name_package_facet_decl() -> lean_obj::Obj {
    lean_obj::Value::into_obj(crate::util::insts::dotted("Lake.PackageFacetDecl"))
}

/// `Lake.instTypeNameLibraryFacetDecl` (and its `unsafe_1`).
#[lean_obj::lean_export(
    "Lake.instTypeNameLibraryFacetDecl.unsafe_1",
    module = "Lake.Config.FacetConfig"
)]
#[lean_obj::lean_export(
    "Lake.instTypeNameLibraryFacetDecl",
    module = "Lake.Config.FacetConfig"
)]
pub fn inst_type_name_library_facet_decl() -> lean_obj::Obj {
    lean_obj::Value::into_obj(crate::util::insts::dotted("Lake.LibraryFacetDecl"))
}

/// `Lake.KFacetConfig.kind_eq._autoParam`: the `by rfl` of the field.
#[lean_obj::lean_export(
    "Lake.KFacetConfig.kind_eq._autoParam",
    module = "Lake.Config.FacetConfig"
)]
pub fn by_rfl_auto_param() -> lean_obj::Obj {
    crate::util::insts::by_rfl_syntax()
}

// ----- `FacetConfig.name` and `KFacetConfig.run`

/// `Lake.FacetConfig.name self`: the facet's name (the type index).
#[lean_obj::lean_export("Lake.FacetConfig.name", boxed, red_arg(x0 borrowed), red_arg_boxed)]
pub fn facet_config_name(
    name: &lean_types::init::prelude::Name,
    _cfg: &Obj,
) -> lean_types::init::prelude::Name {
    name.clone()
}

/// `Lake.KFacetConfig.run self info`: `self.fetchFn info` (in `FetchM`: its context arguments
/// and the world follow).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.KFacetConfig.run", erased = [1, 3, 4, 5], world, boxed, red_arg(x6, x7, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13, void), red_arg_boxed)]
pub fn k_facet_config_run(
    _kind: &lean_types::init::prelude::Name,
    _facet: &lean_types::init::prelude::Name,
    cfg: Obj,
    info: Obj,
    a1: Obj,
    a2: &lean_types::Option<Obj>,
    a3: &Obj,
    a4: &crate::build::job_m::Store,
    a5: &Obj,
    a6: Obj,
) -> Obj {
    let fetch = cfg.ctor().expect("a KFacetConfig").field(1).clone();
    lean_obj::closure::Closure::from_obj(fetch).into_apply(vec![
        info,
        a1,
        a2.as_obj().clone(),
        a3.clone(),
        a4.as_obj().clone(),
        a5.clone(),
        a6,
        Obj::boxed(0),
    ])
}

lean_obj::import! {
    pap fn mfjc_format_query_pap(erased: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_formatQuery___boxed" / 4;
}

/// `Lake.mkFacetJobConfig build buildable memoize`: `{buildable, memoize, outKind, fetchFn :=
/// build, format := formatQuery}` (the casts along `FamilyOut`'s equations are erased).
#[lean_obj::lean_export("Lake.mkFacetJobConfig", erased = [0, 2, 6, 7], boxed, red_arg(x1, x4, x5, x8, x9, x10), red_arg_boxed)]
pub fn mk_facet_job_config(
    kind: lean_types::init::prelude::Name,
    _facet: &lean_types::init::prelude::Name,
    format_inst: lean_obj::Obj,
    out_kind: lean_obj::Obj,
    build: lean_obj::Obj,
    buildable: bool,
    memoize: bool,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let format = mfjc_format_query_pap(lean_obj::Obj::boxed(0), format_inst).into_obj();
    lean_obj::Obj::new_ctor(0, [kind.into_obj(), build, out_kind, format], 2)
        .u8(0, buildable as u8)
        .u8(1, memoize as u8)
        .finish()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "facet_config/derived.rs"]
pub mod derived;

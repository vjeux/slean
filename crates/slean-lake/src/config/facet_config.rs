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
pub fn to_kind_q(_name: &Name, kind: &Name, cfg: Obj) -> LOption<Obj> {
    let k = Name::cast_ref(cfg.ctor().expect("a FacetConfig is a structure").field(0));
    if name_eq(k, kind) {
        LOption::some(cfg.clone())
    } else {
        LOption::none()
    }
}

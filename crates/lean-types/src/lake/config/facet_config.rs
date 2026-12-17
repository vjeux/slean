//! Lean module `Lake.Config.FacetConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.FacetConfig")]
pub struct FacetConfig {
    kind: crate::init::prelude::Name,
    fetch_fn: lean_obj::Obj,
    out_kind: crate::lake::build::data::OptDataKind<lean_obj::Obj>,
    buildable: bool,
    format: lean_obj::Obj,
    memoize: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FacetConfig;
}

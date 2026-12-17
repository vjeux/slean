//! Lean module `Lean.Compiler.LCNF.Irrelevant`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.TrivialStructureInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <TrivialStructureInfo as TrivialStructureInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct TrivialStructureInfo {
    ctor_name: crate::init::prelude::Name,
    num_params: lean_obj::Nat,
    field_idx: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TrivialStructureInfo;
}

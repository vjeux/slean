//! Lean module `Lean.ProjFns`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.AuxParentProjectionInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <AuxParentProjectionInfo as AuxParentProjectionInfoApi>::mk(lean_obj::Nat::from_u64(0), false))]
pub struct AuxParentProjectionInfo {
    num_params: lean_obj::Nat,
    from_class: bool,
}

#[lean_obj::lean_struct("Lean.ProjectionFunctionInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ProjectionFunctionInfo as ProjectionFunctionInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), false))]
pub struct ProjectionFunctionInfo {
    ctor_name: crate::init::prelude::Name,
    num_params: lean_obj::Nat,
    i: lean_obj::Nat,
    from_class: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AuxParentProjectionInfo;
    pub struct ProjectionFunctionInfo;
}

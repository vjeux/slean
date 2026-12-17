//! Lean module `Lean.Meta.Constructions.SparseCasesOn`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.SparseCasesOnInfo")]
#[derive(LeanInhabited)]
#[lean(default = <SparseCasesOnInfo as SparseCasesOnInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <lean_obj::LArray<crate::init::prelude::Name>>::new()))]
pub struct SparseCasesOnInfo {
    ind_name: crate::init::prelude::Name,
    major_pos: lean_obj::Nat,
    arity: lean_obj::Nat,
    insteresting_ctors: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.SparseCasesOnKey"
)]
#[derive(LeanBEq, LeanHashable)]
pub struct SparseCasesOnKey {
    ind_name: crate::init::prelude::Name,
    ctors: lean_obj::LArray<crate::init::prelude::Name>,
    is_private: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SparseCasesOnInfo;
    pub struct SparseCasesOnKey;
}

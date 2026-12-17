//! Lean module `Lean.Elab.PreDefinition.Structural.IndGroupInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Structural.IndGroupInfo")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <IndGroupInfo as IndGroupInfoApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), lean_obj::Nat::from_u64(0)))]
pub struct IndGroupInfo {
    all: lean_obj::LArray<crate::init::prelude::Name>,
    num_nested: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Structural.IndGroupInst")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <IndGroupInst as IndGroupInstApi>::mk(<IndGroupInfo as crate::derive::Inhabited>::default_value(), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil(), <lean_obj::LArray<crate::lean::expr::Expr>>::new()))]
pub struct IndGroupInst {
    to_ind_group_info: IndGroupInfo,
    levels: crate::List<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IndGroupInfo;
    pub struct IndGroupInst;
}

//! Lean module `Lean.Elab.PreDefinition.Structural.RecArgInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Structural.RecArgInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <RecArgInfo as RecArgInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::Option<lean_obj::Nat>>>::new(), lean_obj::Nat::from_u64(0), <lean_obj::LArray<lean_obj::Nat>>::new(), <crate::lean::elab::pre_definition::structural::ind_group_info::IndGroupInst as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0)))]
pub struct RecArgInfo {
    fn_name: crate::init::prelude::Name,
    fixed_param_perm: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    rec_arg_pos: lean_obj::Nat,
    indices_pos: lean_obj::LArray<lean_obj::Nat>,
    ind_group_inst: crate::lean::elab::pre_definition::structural::ind_group_info::IndGroupInst,
    ind_idx: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RecArgInfo;
}

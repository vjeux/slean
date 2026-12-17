//! Lean module `Lean.Elab.PreDefinition.Structural.FindRecArg`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Structural.RecArgCandidate")]
pub struct RecArgCandidate {
    group: crate::lean::elab::pre_definition::structural::ind_group_info::IndGroupInst,
    comb: lean_obj::LArray<crate::lean::elab::pre_definition::structural::rec_arg_info::RecArgInfo>,
}

#[lean_obj::lean_struct("Lean.Elab.Structural.RecArgCandidates")]
pub struct RecArgCandidates {
    candidates: lean_obj::LArray<RecArgCandidate>,
    report: crate::lean::message::MessageData,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RecArgCandidate;
    pub struct RecArgCandidates;
}

//! Lean module `Lean.Meta.Diagnostics`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.DiagSummary")]
#[derive(LeanInhabited)]
#[lean(default = <DiagSummary as DiagSummaryApi>::mk(lean_obj::LArray::from_vec(vec![]), lean_obj::Nat::from_u64(0)))]
pub struct DiagSummary {
    data: lean_obj::LArray<crate::lean::message::MessageData>,
    max: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiagSummary;
}

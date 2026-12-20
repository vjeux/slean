//! Lean module `Lean.Meta.Tactic.Grind.Formula`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Formula.0.Lean.Meta.Grind.Formula.Admission"
)]
#[derive(LeanInhabited)]
#[lean(default =<Admission as AdmissionApi>:: mk (false, crate::lean::data::l_bool::LBool::Undef))]
pub struct Admission {
    supported: bool,
    #[lean(scalar = u8)]
    conjunct: crate::lean::data::l_bool::LBool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Admission;
}

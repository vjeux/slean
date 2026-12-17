//! Lean module `Lean.Meta.Match.SimpH`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.State")]
pub struct State {
    mvar_id: crate::lean::expr::MVarId,
    xs: crate::List<crate::lean::expr::FVarId>,
    eqs: crate::List<crate::lean::expr::FVarId>,
    eqs_new: crate::List<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}

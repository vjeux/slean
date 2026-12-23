//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.Driver`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.Result", carries)]
pub struct Result {
    invariants: lean_obj::LArray<crate::lean::expr::MVarId>,
    vcs: lean_obj::LArray<crate::lean::meta::tactic::grind::types::Goal>,
    inline_handled_invariants: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    unmatched_frames: lean_obj::LArray<crate::init::prelude::Syntax>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Result;
}

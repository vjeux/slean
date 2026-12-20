//! Lean module `Lean.Elab.RawTerm.Subst`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.RawTerm.LiftKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct LiftKey {
    ptr: usize,
    cutoff: lean_obj::Nat,
    amount: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LiftKey;
}

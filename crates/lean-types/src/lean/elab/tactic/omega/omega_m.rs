//! Lean module `Lean.Elab.Tactic.Omega.OmegaM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.Context", trivial)]
pub struct Context {
    cfg: crate::init::meta::defs::OmegaConfig,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Omega.State", trivial)]
pub struct State {
    atoms: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

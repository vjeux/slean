//! Lean module `Lean.Meta.Tactic.BVDecide.Main`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Result", trivial)]
pub struct Result {
    cegar_cert: crate::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarCert,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Result;
}

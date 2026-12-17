//! Lean module `Lean.Elab.Tactic.BVDecide`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.BVDecide.BVTrace.TraceAction")]
pub enum TraceAction {
    Normalize,
    Check {
        path: crate::init::system::file_path::FilePath,
    },
    Decide,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.BVDecide.BVTrace.TraceResult")]
pub struct TraceResult {
    lemmas: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarHyp>,
    action: TraceAction,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TraceAction;
    pub struct TraceResult;
}

//! Lean module `Lean.Elab.Tactic.BVDecide`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Elab.Tactic.BVDecide.BVTrace.TraceAction")]
pub enum TraceAction {
    Normalize,
    Check {
        path: crate::init::system::file_path::FilePath,
    },
    Decide,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.BVDecide.BVTrace.TraceResult")]
pub enum TraceResult {
    Normalize,
    Check {
        path: crate::init::system::file_path::FilePath,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TraceAction;
    pub struct TraceResult;
}

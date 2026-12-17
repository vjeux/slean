//! Lean module `Lean.Meta.Tactic.BVDecide.TacticContext`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.TacticContext")]
pub struct TacticContext {
    expr_def: crate::init::prelude::Name,
    cert_def: crate::init::prelude::Name,
    reflection_def: crate::init::prelude::Name,
    solver: crate::init::system::file_path::FilePath,
    lrat_path: crate::init::system::file_path::FilePath,
    config: crate::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
    restricted_types: crate::Option<lean_obj::LArray<crate::init::prelude::Name>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TacticContext;
}

//! Lean module `Lean.Compiler.LCNF.StructProjCases`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.StructProjCases.State")]
pub struct State {
    proj_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        lean_obj::LArray<crate::lean::expr::FVarId>,
    >,
    fvar_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::lean::expr::FVarId,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}

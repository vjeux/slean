//! Lean module `Lean.Compiler.LCNF.ToImpure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.BuilderState")]
pub struct BuilderState {
    subst: lean_obj::Obj,
    jp_param_mask: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        lean_obj::LArray<crate::Boxed<bool>>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuilderState;
}

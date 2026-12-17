//! Lean module `Lean.Linter.UnusedVariables`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.UnusedVariables.FVarDefinition")]
pub struct FVarDefinition {
    user_name: crate::init::prelude::Name,
    stx: crate::init::prelude::Syntax,
    opts: crate::lean::data::options::Options,
    aliases: lean_obj::LArray<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Linter.UnusedVariables.References")]
pub struct References {
    const_decls: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::syntax::Range>,
    fvar_defs:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::syntax::Range, FVarDefinition>,
    fvar_uses: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    fvar_aliases: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::lean::expr::FVarId,
    >,
    assignments: lean_obj::LArray<
        crate::lean::data::persistent_hash_map::PersistentHashMap<
            crate::lean::expr::MVarId,
            crate::lean::expr::Expr,
        >,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FVarDefinition;
    pub struct References;
}

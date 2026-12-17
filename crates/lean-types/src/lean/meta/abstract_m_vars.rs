//! Lean module `Lean.Meta.AbstractMVars`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.AbstractMVars.State")]
pub struct State {
    ngen: crate::init::meta_types::NameGenerator,
    lctx: crate::lean::local_context::LocalContext,
    mctx: crate::lean::metavar_context::MetavarContext,
    next_param_idx: lean_obj::Nat,
    param_names: lean_obj::LArray<crate::init::prelude::Name>,
    fvars: lean_obj::LArray<crate::lean::expr::Expr>,
    mvars: lean_obj::LArray<crate::lean::expr::Expr>,
    lmap: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::level::LevelMVarId,
        crate::lean::level::Level,
    >,
    emap: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::MVarId,
        crate::lean::expr::Expr,
    >,
    abstract_levels: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}

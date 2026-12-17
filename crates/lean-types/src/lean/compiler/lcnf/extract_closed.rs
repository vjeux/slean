//! Lean module `Lean.Compiler.LCNF.ExtractClosed`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.ExtractClosed.Context")]
pub struct Context {
    base_name: crate::init::prelude::Name,
    scc_decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.ExtractClosed.State")]
pub struct State {
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    fvar_decision_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::Boxed<bool>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

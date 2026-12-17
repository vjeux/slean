//! Lean module `Lean.Compiler.LCNF.Closure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Closure.Context")]
pub struct Context {
    in_scope: lean_obj::Obj,
    r#abstract: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Closure.State")]
pub struct State {
    visited: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    params: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Param>,
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::CodeDecl>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

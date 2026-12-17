//! Lean module `Lean.Compiler.LCNF.PullLetDecls`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PullLetDecls.Context")]
pub struct Context {
    is_candidate_fn: lean_obj::Obj,
    included: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PullLetDecls.State", trivial)]
pub struct State {
    to_pull: lean_obj::LArray<crate::lean::compiler::lcnf::basic::LetDecl>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

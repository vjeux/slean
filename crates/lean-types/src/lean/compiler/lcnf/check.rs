//! Lean module `Lean.Compiler.LCNF.Check`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Check.Pure.Context")]
pub struct Context {
    jps: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    vars: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Check.Pure.State", trivial)]
pub struct State {
    all: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

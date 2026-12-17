//! Lean module `Lean.Compiler.LCNF.ReduceArity`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FindUsed.Context")]
pub struct FindUsedContext {
    decl: crate::lean::compiler::lcnf::basic::Decl,
    params: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FindUsed.State", trivial)]
pub struct State {
    used: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.ReduceArity.Context")]
pub struct ReduceArityContext {
    decl_name: crate::init::prelude::Name,
    aux_decl_name: crate::init::prelude::Name,
    param_mask: lean_obj::LArray<crate::Boxed<bool>>,
    all_unused: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FindUsedContext;
    pub struct State;
    pub struct ReduceArityContext;
}

//! Lean module `Lean.Compiler.LCNF.Simp.SimpM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.Context")]
pub struct Context {
    decl_name: crate::init::prelude::Name,
    config: crate::lean::compiler::lcnf::simp::config::Config,
    inline_stack: crate::List<crate::init::prelude::Name>,
    inline_stack_occs: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.State")]
pub struct State {
    subst: lean_obj::Obj,
    used: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    binder_renaming: lean_obj::Obj,
    fun_decl_info_map: crate::lean::compiler::lcnf::simp::fun_decl_info::FunDeclInfoMap,
    simplified: bool,
    visited: lean_obj::Nat,
    inline: lean_obj::Nat,
    inline_local: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

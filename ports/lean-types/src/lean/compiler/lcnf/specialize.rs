//! Lean module `Lean.Compiler.LCNF.Specialize`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.Context"
)]
pub struct Context {
    scope: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    ground: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    under_applied: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    decl_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct(
    "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.State"
)]
pub struct State {
    processed_decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    working_decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    local_spec_param_info: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::compiler::lcnf::spec_info::SpecParamInfo>,
    >,
    parent_masks: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::Boxed<bool>>,
    >,
    changed: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

//! Lean module `LeanExport.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("LeanExport.Context")]
pub struct Context {
    env: crate::lean::environment::LeanEnvironment,
    out: lean_obj::Obj,
}

#[lean_obj::lean_struct("LeanExport.State")]
pub struct State {
    visited_names:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Nat>,
    visited_levels:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::level::Level, lean_obj::Nat>,
    visited_exprs:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat>,
    visited_constants: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
    no_m_data_exprs: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::lean::expr::Expr,
    >,
    export_m_data: bool,
    export_unsafe: bool,
    ignore_missing: bool,
    recursor_map: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

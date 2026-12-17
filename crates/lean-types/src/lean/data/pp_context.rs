//! Lean module `Lean.Data.PPContext`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PPContext")]
pub struct PPContext {
    env: crate::lean::environment::LeanEnvironment,
    mctx: crate::lean::metavar_context::MetavarContext,
    lctx: crate::lean::local_context::LocalContext,
    opts: crate::lean::data::options::Options,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PPContext;
}

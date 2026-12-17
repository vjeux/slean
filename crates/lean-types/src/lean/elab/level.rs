//! Lean module `Lean.Elab.Level`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Level.Context")]
pub struct Context {
    options: crate::lean::data::options::Options,
    r#ref: crate::init::prelude::Syntax,
    auto_bound_implicit: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Level.State")]
pub struct State {
    ngen: crate::init::meta_types::NameGenerator,
    mctx: crate::lean::metavar_context::MetavarContext,
    level_names: crate::List<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}

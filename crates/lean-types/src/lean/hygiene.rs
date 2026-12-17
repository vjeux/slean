//! Lean module `Lean.Hygiene`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.NameSanitizerState")]
pub struct NameSanitizerState {
    options: crate::lean::data::options::Options,
    name_stem2_idx: lean_obj::Obj,
    user_name2_sanitized: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Unhygienic.Context")]
pub struct Context {
    r#ref: crate::init::prelude::Syntax,
    scope: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NameSanitizerState;
    pub struct Context;
}

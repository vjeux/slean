//! Lean module `Lean.Meta.FunInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Meta.FunInfo.0.Lean.Meta.FunInfoEnvCacheKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct FunInfoEnvCacheKey {
    c: crate::init::prelude::Name,
    ls: crate::List<crate::lean::level::Level>,
    #[lean("maxArgs?")]
    max_args_q: crate::Option<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FunInfoEnvCacheKey;
}

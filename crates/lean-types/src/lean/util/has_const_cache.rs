//! Lean module `Lean.Util.HasConstCache`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.HasConstCache", trivial)]
pub struct HasConstCache {
    cache: crate::lean_std::data::hash_map::raw::Raw<crate::lean::expr::Expr, crate::Boxed<bool>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HasConstCache;
}

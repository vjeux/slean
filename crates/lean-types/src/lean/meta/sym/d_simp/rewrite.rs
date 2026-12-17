//! Lean module `Lean.Meta.Sym.DSimp.Rewrite`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.Decls")]
pub struct Decls {
    thms: crate::lean::meta::sym::simp::theorems::Theorems,
    to_unfold: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Decls;
}

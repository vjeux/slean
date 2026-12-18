//! Lean module `Lean.Elab.Tactic.VCGen.RIntroAttr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.RIntroEntry")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <RIntroEntry as RIntroEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), <lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new(), lean_obj::Nat::from_u64(0)))]
pub struct RIntroEntry {
    decl_name: crate::init::prelude::Name,
    num_premises: lean_obj::Nat,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    prio: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RIntroEntry;
}

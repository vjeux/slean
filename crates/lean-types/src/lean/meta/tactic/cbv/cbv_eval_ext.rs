//! Lean module `Lean.Meta.Tactic.Cbv.CbvEvalExt`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvEvalEntry")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <CbvEvalEntry as CbvEvalEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::meta::sym::simp::theorems::Theorem as crate::derive::Inhabited>::default_value()))]
pub struct CbvEvalEntry {
    origin: crate::init::prelude::Name,
    app_fn: crate::init::prelude::Name,
    thm: crate::lean::meta::sym::simp::theorems::Theorem,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvEvalState")]
#[derive(LeanInhabited)]
#[lean(default = <CbvEvalState as CbvEvalStateApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct CbvEvalState {
    lemmas: lean_obj::Obj,
    entries: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CbvEvalEntry;
    pub struct CbvEvalState;
}

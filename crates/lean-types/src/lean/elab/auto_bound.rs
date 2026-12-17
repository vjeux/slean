//! Lean module `Lean.Elab.AutoBound`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.AutoBoundImplicitContext")]
#[derive(LeanInhabited)]
#[lean(default = <AutoBoundImplicitContext as AutoBoundImplicitContextApi>::mk(false, lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)))))]
pub struct AutoBoundImplicitContext {
    auto_implicit_enabled: bool,
    bound_variables: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AutoBoundImplicitContext;
}

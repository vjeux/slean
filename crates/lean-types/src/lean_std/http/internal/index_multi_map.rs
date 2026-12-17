//! Lean module `Std.Http.Internal.IndexMultiMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Internal.IndexMultiMap")]
#[derive(LeanRepr)]
#[lean(skip(Repr))]
#[lean(reprfield = "entries", get = entries)]
#[lean(reprfield = "indexes", get = indexes)]
#[lean(reprfield = "validity")]
pub struct IndexMultiMap<T0, T1> {
    entries: lean_obj::LArray<crate::Prod<T0, T1>>,
    indexes: crate::lean_std::data::hash_map::basic::HashMap<T0, lean_obj::LArray<lean_obj::Nat>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IndexMultiMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

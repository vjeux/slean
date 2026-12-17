//! Lean module `Lean.Data.PersistentHashSet`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PersistentHashSet", trivial)]
pub struct PersistentHashSet<T0> {
    set: crate::lean::data::persistent_hash_map::PersistentHashMap<T0, lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PersistentHashSet<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

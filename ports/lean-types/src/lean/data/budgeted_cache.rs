//! Lean module `Lean.Data.BudgetedCache`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.BudgetedCache",
    ctor = "_private.Lean.Data.BudgetedCache.0.Lean.BudgetedCache.mk",
    trivial
)]
pub struct BudgetedCache<T0, T1> {
    map: crate::lean::data::persistent_hash_map::PersistentHashMap<T0, T1>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BudgetedCache<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

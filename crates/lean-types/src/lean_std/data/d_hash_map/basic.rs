//! Lean module `Std.Data.DHashMap.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.DHashMap", trivial)]
pub struct DHashMap<T0, T1> {
    inner: crate::lean_std::data::d_hash_map::raw_def::Raw<T0, T1>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DHashMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

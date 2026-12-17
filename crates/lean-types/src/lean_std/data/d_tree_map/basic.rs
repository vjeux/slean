//! Lean module `Std.Data.DTreeMap.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.DTreeMap", trivial)]
pub struct DTreeMap<T0, T1> {
    inner: crate::lean_std::data::d_tree_map::internal::def::Impl<T0, T1>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DTreeMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

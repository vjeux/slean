//! Lean module `Std.Data.DTreeMap.Internal.Operations`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.DTreeMap.Internal.Impl.RawView")]
pub struct RawView<T0, T1> {
    k: T0,
    v: T1,
    tree: crate::lean_std::data::d_tree_map::internal::def::Impl<T0, T1>,
}

#[lean_obj::lean_struct("Std.DTreeMap.Internal.Impl.SizedBalancedTree", trivial)]
pub struct SizedBalancedTree<T0, T1> {
    r#impl: crate::lean_std::data::d_tree_map::internal::def::Impl<T0, T1>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RawView<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct SizedBalancedTree<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

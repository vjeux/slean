//! Lean module `Std.Data.TreeMap.Raw.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.TreeMap.Raw", trivial)]
pub struct Raw<T0, T1> {
    inner: crate::lean_std::data::d_tree_map::raw::basic::Raw<T0, lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Raw<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

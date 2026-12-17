//! Lean module `Std.Data.TreeMap.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.TreeMap", trivial)]
pub struct TreeMap<T0, T1> {
    inner: crate::lean_std::data::d_tree_map::basic::DTreeMap<T0, lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TreeMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

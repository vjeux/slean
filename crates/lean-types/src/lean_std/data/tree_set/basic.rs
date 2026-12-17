//! Lean module `Std.Data.TreeSet.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.TreeSet", trivial)]
pub struct TreeSet<T0> {
    inner: crate::lean_std::data::tree_map::basic::TreeMap<T0, lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TreeSet<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

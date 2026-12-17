//! Lean module `Lake.Toml.Data.Dict`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Toml.RBDict")]
pub struct RBDict<T0, T1> {
    items: lean_obj::LArray<crate::Prod<T0, T1>>,
    indices: crate::lean_std::data::tree_map::basic::TreeMap<T0, lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RBDict<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

//! Lean module `Lean.Data.Iterators.Producers.PersistentHashMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.PersistentHashMap.Zipper")]
pub enum Zipper<T0, T1> {
    Done,
    ConsEntries(lean_obj::Obj, Zipper<T0, T1>),
    ConsCollision {
        keys: lean_obj::Obj,
        vals: lean_obj::Obj,
        #[lean("a._@._internal._hyg.0")]
        a3: Zipper<T0, T1>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Zipper<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

//! Lean module `Init.Data.Repr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Repr", trivial)]
pub struct Repr<T0> {
    repr_prec: lean_obj::Obj,
}

#[lean_obj::lean_struct("ReprTuple", trivial)]
pub struct ReprTuple<T0> {
    repr_tuple: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Repr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ReprTuple<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

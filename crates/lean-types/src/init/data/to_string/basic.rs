//! Lean module `Init.Data.ToString.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("ToString", trivial)]
pub struct ToString<T0> {
    to_string: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ToString<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

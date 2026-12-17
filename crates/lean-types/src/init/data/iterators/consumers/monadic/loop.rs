//! Lean module `Init.Data.Iterators.Consumers.Monadic.Loop`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.IteratorLoop", trivial)]
pub struct IteratorLoop<T0, T1, T2, T4> {
    for_in: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IteratorLoop<T0, T1, T2, T4>(core::marker::PhantomData<fn() -> (T0, T1, T2, T4)>);
}

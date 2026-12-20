//! Lean module `Std.Internal.Sat.CNF.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Internal.Sat.CNF", trivial)]
pub struct CNF<T0> {
    clauses: lean_obj::LArray<Clause<T0>>,
}

#[lean_obj::lean_struct("Std.Internal.Sat.CNF.Clause")]
pub struct Clause<T0> {
    atoms: lean_obj::LArray<T0>,
    polarities: crate::ByteArray,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CNF<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Clause<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

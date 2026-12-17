//! Lean module `Std.Sat.AIG.CNF`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Sat.AIG.toCNF.Cache", trivial)]
pub struct Cache<T0> {
    marks: lean_obj::LArray<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Std.Sat.AIG.toCNF.State")]
pub struct State<T0> {
    cnf: crate::lean_std::sat::cnf::basic::CNF<lean_obj::Nat>,
    cache: Cache<T0>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct State<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

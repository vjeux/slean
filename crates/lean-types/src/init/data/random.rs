//! Lean module `Init.Data.Random`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("RandomGen")]
pub struct RandomGen<T0> {
    range: lean_obj::Obj,
    next: lean_obj::Obj,
    split: lean_obj::Obj,
}

#[lean_obj::lean_struct("StdGen")]
pub struct StdGen {
    s1: lean_obj::Nat,
    s2: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RandomGen<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct StdGen;
}

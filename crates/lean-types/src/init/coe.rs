//! Lean module `Init.Coe`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Coe", trivial)]
pub struct Coe<T1> {
    coe: lean_obj::Obj,
}

#[lean_obj::lean_struct("CoeHTC", trivial)]
pub struct CoeHTC<T0, T1> {
    coe: lean_obj::Obj,
}

#[lean_obj::lean_struct("CoeHTCT", trivial)]
pub struct CoeHTCT<T0, T1> {
    coe: lean_obj::Obj,
}

#[lean_obj::lean_struct("CoeOTC", trivial)]
pub struct CoeOTC<T0, T1> {
    coe: lean_obj::Obj,
}

#[lean_obj::lean_struct("CoeOut", trivial)]
pub struct CoeOut<T0> {
    coe: lean_obj::Obj,
}

#[lean_obj::lean_struct("CoeTC", trivial)]
pub struct CoeTC<T0, T1> {
    coe: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Coe<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct CoeHTC<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct CoeHTCT<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct CoeOTC<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct CoeOut<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct CoeTC<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}

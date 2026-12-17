//! Lean module `Init.Control.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Alternative")]
pub struct Alternative<T0> {
    to_applicative: crate::init::prelude::Applicative<T0>,
    failure: lean_obj::Obj,
    or_else: lean_obj::Obj,
}

#[lean_obj::lean_struct("ForM", trivial)]
pub struct ForM<T0, T1> {
    for_m: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadControl")]
pub struct MonadControl<T1> {
    lift_with: lean_obj::Obj,
    restore_m: lean_obj::Obj,
}

#[lean_obj::lean_struct("MonadControlT")]
pub struct MonadControlT<T0, T1> {
    lift_with: lean_obj::Obj,
    restore_m: lean_obj::Obj,
}

#[lean_obj::lean_struct("ToBool", trivial)]
pub struct ToBool<T0> {
    to_bool: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alternative<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ForM<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct MonadControl<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadControlT<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct ToBool<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

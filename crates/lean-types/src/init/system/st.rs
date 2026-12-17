//! Lean module `Init.System.ST`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("ST.Ref", trivial)]
pub struct Ref<T0, T1> {
    r#ref: lean_obj::Obj,
}

#[lean_obj::lean_enum("STWorld", inductive)]
pub enum STWorld<T1> {
    #[lean(fn = mk_)]
    Mk,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Ref<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct STWorld<T1>(core::marker::PhantomData<fn() -> (T1,)>);
}

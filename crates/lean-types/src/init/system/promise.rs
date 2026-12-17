//! Lean module `Init.System.Promise`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "IO.Promise",
    ctor = "_private.Init.System.Promise.0.IO.Promise.mk",
    trivial
)]
pub struct Promise<T0> {
    prom: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Promise<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

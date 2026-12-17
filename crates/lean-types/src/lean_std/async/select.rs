//! Lean module `Std.Async.Select`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Async.Waiter",
    ctor = "_private.Std.Async.Select.0.Std.Async.Waiter.mk"
)]
pub struct Waiter<T0> {
    finished: lean_obj::Obj,
    promise: crate::init::system::promise::Promise<
        crate::init::prelude::Except<crate::init::system::io_error::Error, T0>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Waiter<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

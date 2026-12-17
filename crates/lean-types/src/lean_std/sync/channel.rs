//! Lean module `Std.Sync.Channel`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Channel",
    ctor = "_private.Std.Sync.Channel.0.Std.Channel.mk",
    trivial
)]
pub struct Channel<T0> {
    inner: lean_obj::Obj,
}

#[lean_obj::lean_enum("Std.CloseableChannel.Error")]
#[derive(LeanHashable, LeanRepr)]
#[lean(skip(Elim))]
pub enum Error {
    Closed,
    AlreadyClosed,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Channel<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

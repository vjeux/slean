//! Lean module `Std.Sync.Broadcast`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Broadcast.Error")]
#[derive(LeanHashable, LeanRepr)]
#[lean(skip(Elim))]
pub enum Error {
    Closed,
    AlreadyClosed,
    NotSubscribed,
}

#[lean_obj::lean_struct("_private.Std.Sync.Broadcast.0.Std.Slot")]
#[derive(LeanRepr)]
#[lean(skip(Repr))]
pub struct Slot<T0> {
    value: crate::Option<T0>,
    pos: lean_obj::Nat,
    remaining: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Slot<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

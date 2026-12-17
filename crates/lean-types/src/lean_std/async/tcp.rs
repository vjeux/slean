//! Lean module `Std.Async.TCP`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Async.TCP.Socket.Client",
    ctor = "_private.Std.Async.TCP.0.Std.Async.TCP.Socket.Client.ofNative",
    trivial
)]
pub struct Client {
    native: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Client;
}

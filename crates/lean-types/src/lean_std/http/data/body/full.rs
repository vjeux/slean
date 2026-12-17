//! Lean module `Std.Http.Data.Body.Full`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Std.Http.Data.Body.Full.0.Std.Http.Body.Full.State")]
#[derive(LeanBEq)]
#[lean(skip(BEq), skip(Elim))]
pub enum State {
    Ready,
    Sent,
    Closed,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

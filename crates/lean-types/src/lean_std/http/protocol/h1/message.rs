//! Lean module `Std.Http.Protocol.H1.Message`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Direction")]
#[derive(LeanBEq)]
#[lean(skip(BEq), skip(Elim))]
pub enum Direction {
    Receiving,
    Sending,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

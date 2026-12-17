//! Lean module `Std.Http.Data.Body.Length`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Body.Length")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq), skip(Repr), skip(Elim))]
pub enum Length {
    Chunked,
    Fixed { n: lean_obj::Nat },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Length;
}

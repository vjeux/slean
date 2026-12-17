//! Lean module `Std.Http.Protocol.H1.Writer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Writer.State")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(BEq), skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default = <State as StateApi>::pending())]
pub enum State {
    Pending,
    WaitingHeaders,
    WaitingForFlush,
    WritingBodyFixed { n: lean_obj::Nat },
    WritingBodyChunked,
    WritingBodyClosingFrame,
    Complete,
    Closed,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}

//! Lean module `Std.Http.Protocol.H1.Writer`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Writer.State")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(BEq), skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default =<State as StateApi>:: pending ())]
pub enum State {
    Pending,
    WaitingHeaders,
    WaitingForFlush,
    WritingBody { body: BodyState },
    Complete,
    Closed,
}

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Writer.BodyState")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default =<BodyState as BodyStateApi>:: fixed (lean_obj::Nat::from_u64 (0)))]
pub enum BodyState {
    Fixed { remaining: lean_obj::Nat },
    Chunked,
    CloseDelimited,
}

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Writer.Framing")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default =<Framing as FramingApi>:: unset ())]
pub enum Framing {
    Unset,
    Known {
        length: crate::lean_std::http::data::body::length::Length,
    },
    Omitted {
        length: crate::Option<crate::lean_std::http::data::body::length::Length>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
    pub struct BodyState;
    pub struct Framing;
}

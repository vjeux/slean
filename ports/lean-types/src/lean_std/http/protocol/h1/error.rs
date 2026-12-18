//! Lean module `Std.Http.Protocol.H1.Error`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Error")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq), skip(Repr), skip(Elim))]
pub enum Error {
    InvalidStatusLine,
    InvalidHeader,
    Timeout,
    EntityTooLarge,
    UriTooLong,
    UnsupportedVersion,
    UnsupportedTransferCoding,
    UnsupportedMethod,
    InvalidChunk,
    ConnectionClosed,
    BadMessage,
    TooManyHeaders,
    HeadersTooLarge,
    Other { message: lean_obj::LString },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Error;
}

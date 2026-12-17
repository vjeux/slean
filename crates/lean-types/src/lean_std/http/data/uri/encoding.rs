//! Lean module `Std.Http.Data.URI.Encoding`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Std.Http.URI.EncodedQueryString",
    ctor = "_private.Std.Http.Data.URI.Encoding.0.Std.Http.URI.EncodedQueryString.mk",
    trivial
)]
pub struct EncodedQueryString {
    to_byte_array: crate::ByteArray,
}

#[lean_obj::lean_struct(
    "Std.Http.URI.EncodedString",
    ctor = "_private.Std.Http.Data.URI.Encoding.0.Std.Http.URI.EncodedString.mk",
    trivial
)]
pub struct EncodedString {
    to_byte_array: crate::ByteArray,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EncodedQueryString;
    pub struct EncodedString;
}

//! Lean module `Std.Http.Data.Chunk`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Http.Chunk")]
pub struct Chunk {
    data: crate::ByteArray,
    extensions: lean_obj::LArray<crate::Prod<ExtensionName, crate::Option<ExtensionValue>>>,
}

#[lean_obj::lean_struct("Std.Http.Chunk.ExtensionName", trivial)]
pub struct ExtensionName {
    value: lean_obj::LString,
}

#[lean_obj::lean_struct("Std.Http.Chunk.ExtensionValue", trivial)]
pub struct ExtensionValue {
    value: lean_obj::LString,
}

#[lean_obj::lean_struct("Std.Http.Trailer", trivial)]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Trailer as TrailerApi>::mk(<crate::lean_std::http::data::headers::Headers as crate::derive::Inhabited>::default_value()))]
pub struct Trailer {
    headers: crate::lean_std::http::data::headers::Headers,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Chunk;
    pub struct ExtensionName;
    pub struct ExtensionValue;
    pub struct Trailer;
}

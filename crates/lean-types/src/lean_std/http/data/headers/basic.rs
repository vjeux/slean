//! Lean module `Std.Http.Data.Headers.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Http.Header.Connection", trivial)]
pub struct Connection {
    tokens: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Std.Http.Header.ContentLength", trivial)]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq, Repr))]
pub struct ContentLength {
    length: lean_obj::Nat,
}

#[lean_obj::lean_enum("Std.Http.Header.Expect", structure)]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(BEq), skip(Repr))]
pub enum Expect {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Std.Http.Header.Host")]
pub struct Host {
    host: crate::lean_std::http::data::uri::basic::Host,
    port: crate::lean_std::http::data::uri::basic::Port,
}

#[lean_obj::lean_struct("Std.Http.Header.TransferEncoding", trivial)]
pub struct TransferEncoding {
    codings: lean_obj::LArray<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Connection;
    pub struct ContentLength;
    pub struct Expect;
    pub struct Host;
    pub struct TransferEncoding;
}

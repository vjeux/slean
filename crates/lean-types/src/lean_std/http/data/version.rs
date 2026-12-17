//! Lean module `Std.Http.Data.Version`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Version")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(BEq), skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean_std::http::data::version::Version::V10)]
pub enum Version {
    V10,
    V11,
    V20,
    V30,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

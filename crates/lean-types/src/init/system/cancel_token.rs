//! Lean module `Init.System.CancelToken`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "IO.CancelToken",
    ctor = "_private.Init.System.CancelToken.0.IO.CancelToken.mk"
)]
pub struct CancelToken {
    promise: crate::init::system::promise::Promise<lean_obj::Obj>,
    set_ref: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CancelToken;
}

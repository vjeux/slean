//! Lean module `Lake.Config.Script`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Script")]
pub struct Script {
    name: lean_obj::LString,
    r#fn: lean_obj::Obj,
    #[lean("doc?")]
    doc_q: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Script;
}

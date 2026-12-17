//! Lean module `Lean.Meta.MonadSimp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.MonadSimp.Result")]
#[derive(LeanInhabited)]
#[lean(default = <Result as ResultApi>::rfl())]
pub enum Result {
    Rfl,
    Step {
        e: crate::lean::expr::Expr,
        h: crate::lean::expr::Expr,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Result;
}

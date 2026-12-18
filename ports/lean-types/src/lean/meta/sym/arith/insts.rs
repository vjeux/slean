//! Lean module `Lean.Meta.Sym.Arith.Insts`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.CharInfo")]
pub struct CharInfo {
    #[lean("inst?")]
    inst_q: crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>>,
    symbolic: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CharInfo;
}

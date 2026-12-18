//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.SupportedTermKind"
)]
#[derive(LeanBEq, LeanRepr)]
pub enum SupportedTermKind {
    Add,
    Mul,
    Num,
    Div,
    Mod,
    Sub,
    Pow,
    NatAbs,
    ToNat,
    NatCast,
    Neg,
    ToInt,
    FinVal,
    FinMk,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

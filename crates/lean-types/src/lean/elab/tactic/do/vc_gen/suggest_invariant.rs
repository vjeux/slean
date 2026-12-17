//! Lean module `Lean.Elab.Tactic.Do.VCGen.SuggestInvariant`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum(
    "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.ClassifyInvariantUseResult"
)]
pub enum ClassifyInvariantUseResult {
    Success { invariant_use: InvariantUse },
    NotAnInvariantUse,
    UnknownInvariantUse,
}

#[lean_obj::lean_enum(
    "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.ExceptCondsDefault"
)]
pub enum ExceptCondsDefault {
    Punit,
    False,
    True,
    Other { e: crate::lean::expr::Expr },
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.FailureCondHints"
)]
pub struct FailureCondHints {
    points: lean_obj::LArray<crate::lean::expr::Expr>,
    default: ExceptCondsDefault,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.InvariantUse"
)]
pub struct InvariantUse {
    condition_idx: lean_obj::Nat,
    cursor_prefix: crate::lean::expr::Expr,
    cursor_suffix: crate::lean::expr::Expr,
    let_muts: lean_obj::LArray<crate::lean::expr::Expr>,
    let_muts_tuple: crate::lean::expr::Expr,
    state_args: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.SuccessPoint"
)]
pub struct SuccessPoint {
    lvl: crate::lean::level::Level,
    cursor_pred: crate::lean::expr::Expr,
    let_muts_pred: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ClassifyInvariantUseResult;
    pub struct ExceptCondsDefault;
    pub struct FailureCondHints;
    pub struct InvariantUse;
    pub struct SuccessPoint;
}

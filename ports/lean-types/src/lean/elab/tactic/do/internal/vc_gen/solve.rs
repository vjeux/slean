//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.Solve`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Internal.VCGen.SolveResult")]
pub enum SolveResult {
    Goals {
        scope: crate::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
        subgoals: crate::List<crate::lean::expr::MVarId>,
    },
    Stop {
        reason: StopReason,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Internal.VCGen.SolveResult.StopReason")]
pub enum StopReason {
    OutOfFuel,
    UntilPatternMatched {
        m: crate::lean::expr::Expr,
    },
    NoEntailment {
        target: crate::lean::expr::Expr,
    },
    NoProgress {
        pre: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
    },
    NoSpecFound {
        e: crate::lean::expr::Expr,
        monad: crate::lean::expr::Expr,
        thms: lean_obj::LArray<crate::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SolveResult;
    pub struct StopReason;
}

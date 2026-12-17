//! Lean module `Lean.Elab.Tactic.VCGen.Solve`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.VCGen.SolveResult")]
pub enum SolveResult {
    Goals {
        scope: crate::lean::elab::tactic::vc_gen::context::Scope,
        subgoals: crate::List<crate::lean::expr::MVarId>,
    },
    Stop {
        reason: StopReason,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.VCGen.SolveResult.StopReason")]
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
        thms: lean_obj::LArray<crate::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SolveResult;
    pub struct StopReason;
}

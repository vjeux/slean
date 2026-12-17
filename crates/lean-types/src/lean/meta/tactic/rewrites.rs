//! Lean module `Lean.Meta.Tactic.Rewrites`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Rewrites.RewriteResult")]
pub struct RewriteResult {
    expr: crate::lean::expr::Expr,
    symm: bool,
    weight: lean_obj::Nat,
    result: crate::lean::meta::tactic::rewrite::RewriteResult,
    mctx: crate::lean::metavar_context::MetavarContext,
    #[lean("rfl?")]
    rfl_q: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Rewrites.RewriteResultConfig")]
pub struct RewriteResultConfig {
    stop_at_rfl: bool,
    max: lean_obj::Nat,
    min_heartbeats: lean_obj::Nat,
    goal: crate::lean::expr::MVarId,
    target: crate::lean::expr::Expr,
    #[lean(scalar = u8)]
    side: SideConditions,
    mctx: crate::lean::metavar_context::MetavarContext,
}

#[lean_obj::lean_enum("Lean.Meta.Rewrites.RwDirection")]
pub enum RwDirection {
    Forward,
    Backward,
}

#[lean_obj::lean_enum("Lean.Meta.Rewrites.SideConditions")]
pub enum SideConditions {
    None,
    Assumption,
    SolveByElim,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RewriteResult;
    pub struct RewriteResultConfig;
}

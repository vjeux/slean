//! Lean module `Lean.Meta.ExprDefEq`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.CheckAssignment.Context")]
pub struct Context {
    mvar_id: crate::lean::expr::MVarId,
    mvar_decl: crate::lean::metavar_context::MetavarDecl,
    fvars: lean_obj::LArray<crate::lean::expr::Expr>,
    has_ctx_locals: bool,
    rhs: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.CheckAssignment.State", trivial)]
pub struct State {
    cache: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.DefEqArgsFirstPassResult")]
pub enum DefEqArgsFirstPassResult {
    Failed,
    Ok {
        postponed_implicit: lean_obj::LArray<lean_obj::Nat>,
        #[lean("postponedHO")]
        postponed_ho: lean_obj::LArray<lean_obj::Nat>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.DefEqCacheKind")]
pub enum DefEqCacheKind {
    Transient,
    Permanent,
}

#[lean_obj::lean_enum("Lean.Meta.DeltaStepResult")]
pub enum DeltaStepResult {
    Eq,
    Unknown,
    Cont {
        t: crate::lean::expr::Expr,
        s: crate::lean::expr::Expr,
    },
    Diff {
        t: crate::lean::expr::Expr,
        s: crate::lean::expr::Expr,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
    pub struct DefEqArgsFirstPassResult;
    pub struct DeltaStepResult;
}

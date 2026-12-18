//! Lean module `Lean.Meta.Tactic.Grind.Arith.CommRing.Proof`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.ProofM.Context")]
pub struct Context {
    ctx: crate::lean::expr::Expr,
    #[lean("sctx?")]
    sctx_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.ProofM.State")]
pub struct State {
    cache:
        crate::lean_std::data::hash_map::basic::HashMap<crate::Boxed<u64>, crate::lean::expr::Expr>,
    poly_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Poly,
        crate::lean::expr::Expr,
    >,
    mon_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Mon,
        crate::lean::expr::Expr,
    >,
    expr_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Expr,
        crate::lean::expr::Expr,
    >,
    sexpr_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Expr,
        crate::lean::expr::Expr,
    >,
    ppoly_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::init::grind::ring::comm_solver::Poly, lean_obj::Nat>,
        crate::lean::expr::Expr,
    >,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.NormResult"
)]
pub struct NormResult {
    lhs: crate::init::grind::ring::comm_solver::Expr,
    rhs: crate::init::grind::ring::comm_solver::Expr,
    #[lean("lhs'")]
    lhs_prime: crate::init::grind::ring::comm_solver::Expr,
    #[lean("rhs'")]
    rhs_prime: crate::init::grind::ring::comm_solver::Expr,
    vars: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
    pub struct NormResult;
}

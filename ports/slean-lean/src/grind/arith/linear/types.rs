//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.Arith.Linear.Types`
//! (Lean/Meta/Tactic/Grind/Arith/Linear/Types.lean): its hand-written `Inhabited` instances (the
//! rest of the module is types and derived instances).

use lean_obj::LeanLazy;
use lean_types::init::grind::ordered::linarith::{
    Expr as LinExpr, ExprApi as LinExprApi, Poly, PolyApi,
};
use lean_types::init::prelude::Inhabited;
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, DiseqCnstrApi, DiseqCnstrProof, DiseqCnstrProofApi, EqCnstr, EqCnstrApi,
    EqCnstrProof, EqCnstrProofApi,
};
use lean_types::prelude::*;

/// `(default : Expr)`: `.const `_inhabitedExprDummy []`, shared as compiled Lean shares it.
static DEFAULT_EXPR: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        crate::sym::names::make("_inhabitedExprDummy"),
        lean_types::List::nil(),
    )
});

/// `instance : Inhabited DiseqCnstr := ⟨{ p := .nil, h := .core default default .zero .zero }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instInhabitedDiseqCnstr",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.Types"
)]
pub fn inst_inhabited_diseq_cnstr() -> Inhabited<DiseqCnstr> {
    let e = DEFAULT_EXPR.get().clone();
    let h = DiseqCnstrProof::core(e.clone(), e, LinExpr::zero(), LinExpr::zero());
    Inhabited::from_obj(DiseqCnstr::mk(Poly::nil(), h).into_obj())
}

/// `instance : Inhabited EqCnstr := ⟨{ p := .nil, h := .core default default .zero .zero }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instInhabitedEqCnstr",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.Types"
)]
pub fn inst_inhabited_eq_cnstr() -> Inhabited<EqCnstr> {
    let e = DEFAULT_EXPR.get().clone();
    let h = EqCnstrProof::core(e.clone(), e, LinExpr::zero(), LinExpr::zero());
    Inhabited::from_obj(EqCnstr::mk(Poly::nil(), h).into_obj())
}

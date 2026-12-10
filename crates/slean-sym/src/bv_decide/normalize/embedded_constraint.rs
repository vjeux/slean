//! Port of `embeddedConstraintProc` from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/EmbeddedConstraint.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): occurrences of a hypothesis `x = true` (or `!x = true`) replaced by
//! `true` (`false`). `embeddedConstraintPass` stays compiled.

use lean_containers::phash_map::PersistentHashMapExt;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::embedded_constraint::{
    HypInfo, HypInfoApi,
};
use lean_types::monad::{SimprocM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ_FALSE_OF_NOT_EQ_TRUE = "Std.Tactic.BVDecide.Normalize.Bool.eq_false_of_not_eq_true",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
}

fn sym<'b, 'a>(d: &'b mut SimprocM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut().inner_mut()
}

/// `embeddedConstraintProc minDepth hypMap e`.
pub fn embedded_constraint_proc(
    d: &mut SimprocM<'_>,
    min_depth: u32,
    hyp_map: &PersistentHashMap<ExprPtr, HypInfo>,
    e: &Expr,
) -> Res<R> {
    if lean_calls::lean::expr::expr_approx_depth(e) < min_depth {
        return Ok(R::rfl(true, false));
    }
    let Some(info) = hyp_map.find(&ExprPtr::mk(e.clone())) else {
        return Ok(R::rfl(false, false));
    };
    let (proof, negated) = (info.proof().clone(), info.negated());
    let cst =
        |n: &lean_types::init::prelude::Name| Expr::r#const(n.clone(), lean_types::List::nil());
    if negated {
        let proof = Expr::app(
            Expr::app(cst(EQ_FALSE_OF_NOT_EQ_TRUE.get()), e.clone()),
            proof,
        );
        let f = crate::sym_m::share(sym(d), cst(BOOL_FALSE.get()))?;
        Ok(R::step(f, proof, true, false))
    } else {
        let t = crate::sym_m::share(sym(d), cst(BOOL_TRUE.get()))?;
        Ok(R::step(t, proof, true, false))
    }
}

/// `embeddedConstraintProc minDepth hypMap e`.
pub fn entry_embedded_constraint_proc(
    d: &mut SimprocM<'_>,
    min_depth: u32,
    hyp_map: PersistentHashMap<ExprPtr, HypInfo>,
    e: Expr,
) -> Res<R> {
    embedded_constraint_proc(d, min_depth, &hyp_map, &e)
}

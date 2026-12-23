//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/Grind/Arith/IsRelevant.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0).
//!
//! Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

names! {
    NOT = "Not";
    AND = "And";
    OR = "Or";
    pub(crate) LE = "LE.le";
    pub(crate) LT = "LT.lt";
    EQ = "Eq";
    DVD = "Dvd.dvd";
}

/// `isSupportedType α`: `Nat`, `Int`, a type with a `ToInt` instance, or a linarith structure.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isSupportedType", boxed)]
pub fn is_supported_type(g: &mut GoalM<'_>, a: Expr) -> Res<bool> {
    use crate::grind::arith::util::{is_int_type, is_nat_type};
    if is_nat_type(&a) || is_int_type(&a) {
        return Ok(true);
    }
    if crate::grind::arith::cutsat::to_int::get_to_int_id_q(g, &a)?.is_some() {
        return Ok(true);
    }
    Ok(
        crate::grind::arith::linear::struct_id::get_struct_id_q(g, a)?
            .get()
            .is_some(),
    )
}

/// `isRelevantPred e`: whether `e` is built with `¬`, `∧` and `∨` from (in)equalities and
/// divisibility over supported types.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isRelevantPred", boxed)]
pub fn is_relevant_pred(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    let (head, args) = spine(&e);
    if let Some([p]) = app_of(&head, &args, NOT.get(), 1) {
        return is_relevant_pred(g, p.clone());
    }
    for c in [AND.get(), OR.get()] {
        if let Some([p, q]) = app_of(&head, &args, c, 2) {
            return Ok(is_relevant_pred(g, p.clone())? || is_relevant_pred(g, q.clone())?);
        }
    }
    for (c, n) in [(LE.get(), 4), (LT.get(), 4), (EQ.get(), 3), (DVD.get(), 4)] {
        if let Some(args) = app_of(&head, &args, c, n) {
            return is_supported_type(g, args[0].clone());
        }
    }
    Ok(false)
}

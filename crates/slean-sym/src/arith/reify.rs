//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Reify.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), its instance checks (`isNegInst`, `isPowInst`, `isIntCastInst`,
//! `isNatCastInst`), generic over the monad's classes as Lean's are. `reifyRing?` and
//! `reifySemiring?` are still compiled, specialized at their callers.

use crate::arith::functions::{get_int_cast_fn, get_nat_cast_fn, get_neg_fn, get_pow_fn};
use crate::arith::monad::ArithM;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};

type Res<T> = Result<T, Exception>;

/// `f.appArg!` (Lean's, with its panic) of a canonical function.
fn app_arg(f: &Expr) -> Expr {
    match f.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => lean_calls::lean::expr::app_arg_bang(f),
    }
}

/// `isNegInst inst`: `inst` is the instance argument of the structure's `Neg.neg`.
pub fn is_neg_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_neg_fn(d)?).ptr_eq(inst))
}

/// `isPowInst inst`.
pub fn is_pow_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_pow_fn(d)?).ptr_eq(inst))
}

/// `isIntCastInst inst`.
pub fn is_int_cast_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_int_cast_fn(d)?).ptr_eq(inst))
}

/// `isNatCastInst inst`.
pub fn is_nat_cast_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_nat_cast_fn(d)?).ptr_eq(inst))
}

//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `Fin n` literals (arithmetic modulo `n`, bitwise
//! operations, `npow`, comparisons, the casts and `Fin.mk`/`Fin.ofNat`/`Fin.pred`).

use super::nat::{nat_land, nat_lor, nat_shift_left, nat_shift_right, nat_xor};
use super::util::eval_prop_step;
use super::*;
use lean_obj::closure::Closure;
use lean_types::lean::to_expr::ToExprApi as _;

slean_core::static_name! {
    N_SUCC = "Fin.succ";
    N_REV = "Fin.rev";
    N_LAST = "Fin.last";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HPOW = "HPow.hPow";
    N_HAND = "HAnd.hAnd";
    N_HOR = "HOr.hOr";
    N_HXOR = "HXor.hXor";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_FIN_MK = "Fin.mk";
    N_FIN_OF_NAT = "Fin.ofNat";
    N_CAST_SUCC = "Fin.castSucc";
    N_CAST_ADD = "Fin.castAdd";
    N_ADD_NAT = "Fin.addNat";
    N_NAT_ADD = "Fin.natAdd";
    N_CAST_LT = "Fin.castLT";
    N_CAST_LE = "Fin.castLE";
    N_SUB_NAT = "Fin.subNat";
    N_PRED = "Fin.pred";
}

/// `Fin.fromExpr? e` (`getFinValue?`): the bound and the value.
fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Nat, Nat)>> {
    slean_meta::lit_values::get_fin_value_q(m.meta_m(), e)
}

fn nat_value(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    slean_meta::lit_values::get_nat_value_q(m.meta_m(), e)
}

/// `toExpr (v : Fin n)` through the compiled `ToExpr (Fin n)`.
fn to_expr(n: &Nat, v: Nat) -> Expr {
    let inst = lean_calls::lean::to_expr::inst_to_expr_fin(n.clone());
    let f = inst.to_expr().clone();
    Expr::from_obj(Closure::from_obj(f).apply1(v.into_obj()))
}

fn one() -> Nat {
    Nat::small(1)
}

/// `reduceOp declName arity f op e`: `op` on the value, `f` on the bound.
fn reduce_op(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    f: impl Fn(&Nat) -> Nat,
    op: impl Fn(&Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&f(&n), op(&n, &v))))
}

/// `reduceBin declName arity op e`: both bounds equal.
fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 6) {
        return Ok(dcontinue());
    }
    let Some((n1, v1)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some((n2, v2)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    if n1 != n2 {
        return Ok(dcontinue());
    }
    Ok(TransformStep::done(to_expr(&n1, op(&n1, &v1, &v2))))
}

fn bin_values(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Nat, Nat)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some((_, v1)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some((_, v2)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((v1, v2)))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<Step> {
    match bin_values(m, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(&a, &b)),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<TransformStep> {
    Ok(match bin_values(m, e, decl, 4)? {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(&a, &b))),
        None => dcontinue(),
    })
}

/// `reduceNatOp declName arity f op e` (private): `op v : Fin (f v)` for a numeral argument `v`
/// (`op` gives the bound and the value).
fn reduce_nat_op(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl FnOnce(Nat) -> (Nat, Nat),
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(v) = nat_value(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let (n, val) = op(v);
    Ok(TransformStep::done(to_expr(&n, val)))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn reduce_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_op(
            m,
            e,
            N_SUCC.get(),
            2,
            |n| n.add(&one()),
            |_, v| v.add(&one()),
        )
    }
    pub fn reduce_rev(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_op(m, e, N_REV.get(), 2, Nat::clone, |n, v| {
            n.sub(&v.add(&one()))
        })
    }
    pub fn reduce_last(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_op(m, e, N_LAST.get(), 1, |v| (v.add(&one()), v))
    }
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HADD.get(), |n, a, b| a.add(b).modulo(n))
    }
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMUL.get(), |n, a, b| a.mul(b).modulo(n))
    }
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSUB.get(), |n, a, b| n.sub(b).add(a).modulo(n))
    }
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HDIV.get(), |_, a, b| a.div(b))
    }
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMOD.get(), |_, a, b| a.modulo(b))
    }
    pub fn reduce_pow(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        // `let_expr HPow.hPow _ _ _ _ a k := e`.
        let Some(args) = match_expr(&e, N_HPOW.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = nat_value(m, &args[5])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(
            &n,
            super::super::nat::pow_mod(&v, &k, &n),
        )))
    }
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HAND.get(), |n, a, b| nat_land(a, b).modulo(n))
    }
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HOR.get(), |n, a, b| nat_lor(a, b).modulo(n))
    }
    pub fn reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HXOR.get(), |n, a, b| nat_xor(a, b).modulo(n))
    }
    pub fn reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSHL.get(), |n, a, b| nat_shift_left(a, b).modulo(n))
    }
    pub fn reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSHR.get(), |n, a, b| {
            nat_shift_right(a, b).modulo(n)
        })
    }
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_EQ.get(), 3, |a, b| a == b)
    }
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_NE.get(), 3, |a, b| a != b)
    }
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BEQ.get(), |a, b| a == b)
    }
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BNE.get(), |a, b| a != b)
    }
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &e)? else {
            return Ok(dcontinue());
        };
        let Some(lit) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if lit < n {
            return Ok(TransformStep::done(e));
        }
        Ok(TransformStep::done(to_expr(&n, v)))
    }
    pub fn reduce_fin_mk(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_FIN_MK.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(n) = slean_meta::offset::eval_nat(m.meta_m(), &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(v) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if n.is_zero() {
            return Ok(dcontinue());
        }
        let r = v.modulo(&n);
        Ok(TransformStep::done(to_expr(&n, r)))
    }
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_FIN_OF_NAT.get(), 3) {
            return Ok(dcontinue());
        }
        let first = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&lc::expr::app_fn_bang(e)));
        let Some(n) = nat_value(m, &first)? else {
            return Ok(dcontinue());
        };
        if n.is_zero() {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        let r = k.modulo(&n);
        Ok(TransformStep::done(to_expr(&n, r)))
    }
    pub fn reduce_cast_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_op(
            m,
            e,
            N_CAST_SUCC.get(),
            2,
            |n| n.add(&one()),
            |_, v| v.clone(),
        )
    }
    pub fn reduce_cast_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_ADD.get(), 3) {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&n.add(&k), v)))
    }
    pub fn reduce_add_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_ADD_NAT.get(), 3) {
            return Ok(dcontinue());
        }
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some(k) = nat_value(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&n.add(&k), v.add(&k))))
    }
    pub fn reduce_nat_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_NAT_ADD.get(), 3) {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&k.add(&n), k.add(&v))))
    }
    pub fn reduce_cast_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_LT.get(), 4) {
            return Ok(dcontinue());
        }
        let ffa = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&lc::expr::app_fn_bang(
            &lc::expr::app_fn_bang(e),
        )));
        let Some(n) = nat_value(m, &ffa)? else {
            return Ok(dcontinue());
        };
        let Some((_, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if v < n {
            return Ok(TransformStep::done(to_expr(&n, v)));
        }
        Ok(dcontinue())
    }
    pub fn reduce_cast_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_LE.get(), 4) {
            return Ok(dcontinue());
        }
        let fa = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&lc::expr::app_fn_bang(e)));
        let Some(k) = nat_value(m, &fa)? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        if n <= k {
            return Ok(TransformStep::done(to_expr(&k, v)));
        }
        Ok(dcontinue())
    }
    pub fn reduce_sub_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_SUB_NAT.get(), 4) {
            return Ok(dcontinue());
        }
        let fa = lc::expr::app_arg_bang(&lc::expr::app_fn_bang(&lc::expr::app_fn_bang(e)));
        let Some(k) = nat_value(m, &fa)? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if k <= v {
            return Ok(TransformStep::done(to_expr(&n.sub(&k), v.sub(&k))));
        }
        Ok(dcontinue())
    }
    pub fn reduce_pred(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_PRED.get(), 3) {
            return Ok(dcontinue());
        }
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if v.is_zero() {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(&n.sub(&one()), v.sub(&one()))))
    }
}

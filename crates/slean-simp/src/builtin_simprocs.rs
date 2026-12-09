//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Util.lean` and the literal
//! folding part of `BuiltinSimprocs/Nat.lean` (Copyright Microsoft Corporation, Apache 2.0) on
//! SAFETY.md's safe API: `evalPropStep` and the `Nat` simprocs that fold arithmetic, comparisons and
//! `==`/`!=` on numerals (`Nat.reduceAdd`, `Nat.reduceLT`, …). The bitwise, shift, `log2` and
//! offset (`reduceEqDiff`, `reduceLeDiff`, `reduceSubDiff`) simprocs stay compiled.

use crate::runtime::*;
use crate::types::{R, mk_result};
use lean_calls::lean as lc;
use lean_obj::Nat;
use lean_types::lean::meta::tactic::simp::types::{ContextApi as _, Step, StepApi as _};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
use slean_core::rt::views::*;

slean_core::static_name! {
    N_TRUE = "True";
    N_FALSE = "False";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_NAT_SUCC = "Nat.succ";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HPOW = "HPow.hPow";
    N_GCD = "Nat.gcd";
    N_LT = "LT.lt";
    N_GT = "GT.gt";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_OF_NAT = "OfNat.ofNat";
}

fn mk_const(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn to_expr_bool(b: bool) -> Expr {
    mk_const(if b {
        N_BOOL_TRUE.get()
    } else {
        N_BOOL_FALSE.get()
    })
}

fn dcontinue() -> TransformStep {
    TransformStep::r#continue(lean_types::Option::from_option(None))
}

fn scontinue() -> Step {
    Step::r#continue(lean_types::Option::from_option(None))
}

/// `evalPropStep p result`.
pub fn eval_prop_step(m: &mut SimpM<'_>, p: &Expr, result: bool) -> R<Step> {
    let d = slean_meta::app_builder::mk_decide(m.meta_m(), p.clone())?;
    let d_arg = lc::expr::app_arg_bang(&d);
    let (c, lemma, b) = if result {
        (N_TRUE.get(), N_EQ_TRUE_OF_DECIDE.get(), N_BOOL_TRUE.get())
    } else {
        (
            N_FALSE.get(),
            N_EQ_FALSE_OF_DECIDE.get(),
            N_BOOL_FALSE.get(),
        )
    };
    let refl = slean_meta::app_builder::mk_eq_refl(m.meta_m(), mk_const(b))?;
    let proof = Expr::app(
        Expr::app(Expr::app(mk_const(lemma), p.clone()), d_arg),
        refl,
    );
    Ok(Step::done(mk_result(mk_const(c), Some(proof), true)))
}

/// `Nat.fromExpr? e` (`getNatValue?`).
fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    slean_meta::lit_values::get_nat_value_q(m.meta_m(), e)
}

fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    lc::expr::is_app_of_arity(e, n, Nat::small(k))
}

fn app_fn_arg(e: &Expr) -> Expr {
    lc::expr::app_arg_bang(&lc::expr::app_fn_bang(e))
}

/// `reduceUnary declName arity op e`.
fn reduce_unary(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(n) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(lc::expr::mk_nat_lit(op(&n))))
}

fn bin_args(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Nat, Nat)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(n) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(k) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((n, k)))
}

/// `reduceBin declName arity op e`.
fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((n, k)) => TransformStep::done(lc::expr::mk_nat_lit(op(&n, &k))),
        None => dcontinue(),
    })
}

/// `reduceBinPred declName arity op e`.
fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<Step> {
    match bin_args(m, e, decl, arity)? {
        Some((n, k)) => eval_prop_step(m, e, op(&n, &k)),
        None => Ok(scontinue()),
    }
}

/// `reduceBoolPred declName arity op e`.
fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((n, k)) => TransformStep::done(to_expr_bool(op(&n, &k))),
        None => dcontinue(),
    })
}

/// `n ^ k` by squaring (`k` passed `checkExponent`).
fn nat_pow(b: &Nat, n: &Nat) -> Nat {
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    let mut base = b.clone();
    let mut acc = Nat::small(1);
    while n > 0 {
        if n & 1 == 1 {
            acc = acc.mul(&base);
        }
        n >>= 1;
        if n > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

/// The compiled entries: each simproc as the IR has it (`Expr → SimpM Step` / `SimpM DStep`).
pub mod exports {
    use super::*;

    pub fn reduce_succ(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_unary(m, &e, N_NAT_SUCC.get(), 1, |n| n.add(&Nat::small(1)))
    }
    pub fn reduce_add(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HADD.get(), 6, |a, b| a.add(b))
    }
    pub fn reduce_mul(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMUL.get(), 6, |a, b| a.mul(b))
    }
    pub fn reduce_sub(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HSUB.get(), 6, |a, b| a.sub(b))
    }
    pub fn reduce_div(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HDIV.get(), 6, |a, b| a.div(b))
    }
    pub fn reduce_mod(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMOD.get(), 6, |a, b| a.modulo(b))
    }
    pub fn reduce_gcd(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_GCD.get(), 2, |a, b| a.gcd(b))
    }
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    pub fn reduce_beq(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BEQ.get(), 4, |a, b| a == b)
    }
    pub fn reduce_bne(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BNE.get(), 4, |a, b| a != b)
    }
    /// `Nat.isValue`: `let_expr OfNat.ofNat _ _ _ ← e | continue; done e`.
    pub fn is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let c = lc::expr::cleanup_annotations(e.clone());
        if is_app_of_arity(&c, N_OF_NAT.get(), 3) {
            Ok(TransformStep::done(e))
        } else {
            Ok(dcontinue())
        }
    }
    /// `Nat.reducePow`.
    pub fn reduce_pow(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let c = lc::expr::cleanup_annotations(e.clone());
        if !is_app_of_arity(&c, N_HPOW.get(), 6) {
            return Ok(dcontinue());
        }
        let args = c.get_app_args();
        let Some(n) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        let warning = {
            use lean_types::init::meta_types::SimpConfigApi as _;
            m.simp_ctx().config().warn_exponents()
        };
        if !lc::util::safe_exponentiation::check_exponent(
            m.meta_m().inner_mut(),
            k.clone(),
            warning,
        )? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(lc::expr::mk_nat_lit(nat_pow(&n, &k))))
    }
}

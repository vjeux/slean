//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Reify.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the instance checks (`isAddInst`, …), the
//! reification of ring terms (`reifyCore?`, `reify?`, `ncreify?`) and of semiring terms
//! (`sreifyCore?`, `sreify?`, `ncsreify?`), generic over the monad's classes as Lean's are
//! ([`RingOps`]). A term that becomes a variable is internalized first when it is not yet (at
//! the given generation for rings, `0` for semirings).

use super::arith_insts::{
    NcRingArith, NcSemiringArith, RingArith, RingOps, SemiringArith, goal_of, mk_s_var_core,
    mk_var_core,
};
use super::functions::{
    get_add_fn, get_add_fn_p, get_int_cast_fn, get_mul_fn, get_mul_fn_p, get_nat_cast_fn,
    get_nat_cast_fn_p, get_neg_fn, get_pow_fn, get_pow_fn_p, get_sub_fn,
};
use crate::grind::handles::Res;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprApi as _};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;

crate::name! {
    HADD_HADD = "HAdd.hAdd",
    HMUL_HMUL = "HMul.hMul",
    HSUB_HSUB = "HSub.hSub",
    HPOW_HPOW = "HPow.hPow",
    NEG_NEG = "Neg.neg",
    INT_CAST_INT_CAST = "IntCast.intCast",
    NAT_CAST_NAT_CAST = "NatCast.natCast",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    BIT_VEC_OF_NAT = "BitVec.ofNat",
}

/// `f.appArg!` (Lean's, with its panic) of a canonical function.
fn app_arg(f: &Expr) -> Expr {
    match f.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => crate::data::vocab::expr::app_arg_bang(f),
    }
}

/// `isAddInst inst`: `inst` is (pointer-equal to) the instance argument of the ring's `+`.
pub fn is_add_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_add_fn(d)?).ptr_eq(inst))
}

/// `isMulInst inst`.
pub fn is_mul_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_mul_fn(d)?).ptr_eq(inst))
}

/// `isSubInst inst`.
pub fn is_sub_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_sub_fn(d)?).ptr_eq(inst))
}

/// `isNegInst inst`.
pub fn is_neg_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_neg_fn(d)?).ptr_eq(inst))
}

/// `isPowInst inst`.
pub fn is_pow_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_pow_fn(d)?).ptr_eq(inst))
}

/// `isIntCastInst inst`.
pub fn is_int_cast_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_int_cast_fn(d)?).ptr_eq(inst))
}

/// `isNatCastInst inst`.
pub fn is_nat_cast_inst<'a, A: RingOps<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_nat_cast_fn(d)?).ptr_eq(inst))
}

/// Whether `head args` applies the constant `n` to exactly `arity` arguments.
fn app_of(head: &Expr, args: &[Expr], n: &lean_types::init::prelude::Name, arity: usize) -> bool {
    matches!(head.view(), ExprView::Const { decl_name, .. } if decl_name == n)
        && args.len() == arity
}

/// The operator applications the reifiers recognize, matched as `match_expr` does.
enum Op {
    Add(Expr, Expr, Expr),
    Mul(Expr, Expr, Expr),
    Sub(Expr, Expr, Expr),
    Pow(Expr, Expr, Expr),
    Neg(Expr, Expr),
    IntCast(Expr, Expr),
    NatCast(Expr, Expr),
    OfNat(Expr),
    BitVecOfNat(Expr),
    Other,
}

fn classify<'a, A: RingOps<'a>>(d: &mut A, e: &Expr, bitvec: bool) -> Op {
    // `match_expr`'s discriminant: instantiated (when its head is a metavariable) and cleaned of
    // annotations.
    let e = crate::data::vocab::expr2::cleanup_annotations(
        crate::meta::offset::instantiate_mvars_if_mvar_app(d.meta(), e),
    );
    let (head, args) = crate::meta::expr_match::safe::spine(&e);
    let a = |i: usize| args[i].clone();
    if app_of(&head, &args, HADD_HADD.get(), 6) {
        Op::Add(a(3), a(4), a(5))
    } else if app_of(&head, &args, HMUL_HMUL.get(), 6) {
        Op::Mul(a(3), a(4), a(5))
    } else if app_of(&head, &args, HSUB_HSUB.get(), 6) {
        Op::Sub(a(3), a(4), a(5))
    } else if app_of(&head, &args, HPOW_HPOW.get(), 6) {
        Op::Pow(a(3), a(4), a(5))
    } else if app_of(&head, &args, NEG_NEG.get(), 3) {
        Op::Neg(a(1), a(2))
    } else if app_of(&head, &args, INT_CAST_INT_CAST.get(), 3) {
        Op::IntCast(a(1), a(2))
    } else if app_of(&head, &args, NAT_CAST_NAT_CAST.get(), 3) {
        Op::NatCast(a(1), a(2))
    } else if app_of(&head, &args, OF_NAT_OF_NAT.get(), 3) {
        Op::OfNat(a(1))
    } else if bitvec && app_of(&head, &args, BIT_VEC_OF_NAT.get(), 2) {
        Op::BitVecOfNat(a(1))
    } else {
        Op::Other
    }
}

/// `getNatValue? e` (`Meta.getNatValue?`).
fn nat_value<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<Option<Nat>> {
    crate::meta::lit_values::get_nat_value_q(d.meta(), e)
}

/// `getIntValue? e` (`Meta.getIntValue?`).
fn int_value<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<Option<lean_obj::Int>> {
    crate::meta::lit_values::get_int_value_q(d.meta(), e)
}

/// `reportAppIssue e` (private).
fn report_app_issue<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<()> {
    let msg = crate::m!(
        "ring term with unexpected instance",
        crate::core::rt::message::indent_expr(e)
    );
    crate::grind::handles::report_issue(goal_of(d)?, msg)
}

/// `reifyCore? e skipVar gen`'s `mkVar`: `e` internalized at generation `gen` unless it already
/// is, then its variable.
fn reify_mk_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr, gen_: &Nat) -> Res<Nat> {
    if !crate::grind::goal_types::already_internalized(goal_of(d)?, e)? {
        crate::grind::internalize::internalize_impl(
            goal_of(d)?,
            e.clone(),
            gen_.clone(),
            LOption::none(),
        )?;
    }
    mk_var_core(d, e)
}

/// `reifyCore? e skipVar gen`: `e` as a ring expression; `none` when `skipVar` and `e` is not an
/// interpreted ring term.
pub fn reify_core_q<'a, A: RingOps<'a>>(
    d: &mut A,
    e: &Expr,
    skip_var: bool,
    gen_: &Nat,
) -> Res<Option<RingExpr>> {
    fn to_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr, gen_: &Nat) -> Res<RingExpr> {
        Ok(RingExpr::var(reify_mk_var(d, e, gen_)?))
    }
    fn as_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr, gen_: &Nat) -> Res<RingExpr> {
        report_app_issue(d, e)?;
        Ok(RingExpr::var(reify_mk_var(d, e, gen_)?))
    }
    fn go<'a, A: RingOps<'a>>(d: &mut A, e: &Expr, gen_: &Nat) -> Res<RingExpr> {
        match classify(d, e, true) {
            Op::Add(i, a, b) => {
                if is_add_inst(d, &i)? {
                    let a = go(d, &a, gen_)?;
                    let b = go(d, &b, gen_)?;
                    Ok(RingExpr::add(a, b))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::Mul(i, a, b) => {
                if is_mul_inst(d, &i)? {
                    let a = go(d, &a, gen_)?;
                    let b = go(d, &b, gen_)?;
                    Ok(RingExpr::mul(a, b))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::Sub(i, a, b) => {
                if is_sub_inst(d, &i)? {
                    let a = go(d, &a, gen_)?;
                    let b = go(d, &b, gen_)?;
                    Ok(RingExpr::sub(a, b))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::Pow(i, a, b) => {
                let Some(k) = nat_value(d, &b)? else {
                    return to_var(d, e, gen_);
                };
                if is_pow_inst(d, &i)? {
                    Ok(RingExpr::pow(go(d, &a, gen_)?, k))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::Neg(i, a) => {
                if is_neg_inst(d, &i)? {
                    Ok(RingExpr::neg(go(d, &a, gen_)?))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::IntCast(i, a) => {
                if is_int_cast_inst(d, &i)? {
                    let Some(k) = int_value(d, &a)? else {
                        return to_var(d, e, gen_);
                    };
                    Ok(RingExpr::int_cast(k))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::NatCast(i, a) => {
                if is_nat_cast_inst(d, &i)? {
                    let Some(k) = nat_value(d, &a)? else {
                        return to_var(d, e, gen_);
                    };
                    Ok(RingExpr::nat_cast(k))
                } else {
                    as_var(d, e, gen_)
                }
            }
            Op::OfNat(n) | Op::BitVecOfNat(n) => match nat_value(d, &n)? {
                Some(k) => Ok(RingExpr::num(k.to_int())),
                None => to_var(d, e, gen_),
            },
            Op::Other => to_var(d, e, gen_),
        }
    }
    fn to_top_var<'a, A: RingOps<'a>>(
        d: &mut A,
        e: &Expr,
        skip_var: bool,
        gen_: &Nat,
    ) -> Res<Option<RingExpr>> {
        if skip_var {
            Ok(None)
        } else {
            Ok(Some(to_var(d, e, gen_)?))
        }
    }
    fn as_top_var<'a, A: RingOps<'a>>(
        d: &mut A,
        e: &Expr,
        skip_var: bool,
        gen_: &Nat,
    ) -> Res<Option<RingExpr>> {
        report_app_issue(d, e)?;
        to_top_var(d, e, skip_var, gen_)
    }
    match classify(d, e, false) {
        Op::Add(i, a, b) => {
            if is_add_inst(d, &i)? {
                let a = go(d, &a, gen_)?;
                let b = go(d, &b, gen_)?;
                Ok(Some(RingExpr::add(a, b)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::Mul(i, a, b) => {
            if is_mul_inst(d, &i)? {
                let a = go(d, &a, gen_)?;
                let b = go(d, &b, gen_)?;
                Ok(Some(RingExpr::mul(a, b)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::Sub(i, a, b) => {
            if is_sub_inst(d, &i)? {
                let a = go(d, &a, gen_)?;
                let b = go(d, &b, gen_)?;
                Ok(Some(RingExpr::sub(a, b)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::Pow(i, a, b) => {
            let Some(k) = nat_value(d, &b)? else {
                return as_top_var(d, e, skip_var, gen_);
            };
            if is_pow_inst(d, &i)? {
                Ok(Some(RingExpr::pow(go(d, &a, gen_)?, k)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::Neg(i, a) => {
            if is_neg_inst(d, &i)? {
                Ok(Some(RingExpr::neg(go(d, &a, gen_)?)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::IntCast(i, a) => {
            if is_int_cast_inst(d, &i)? {
                let Some(k) = int_value(d, &a)? else {
                    return to_top_var(d, e, skip_var, gen_);
                };
                Ok(Some(RingExpr::int_cast(k)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::NatCast(i, a) => {
            if is_nat_cast_inst(d, &i)? {
                let Some(k) = nat_value(d, &a)? else {
                    return to_top_var(d, e, skip_var, gen_);
                };
                Ok(Some(RingExpr::nat_cast(k)))
            } else {
                as_top_var(d, e, skip_var, gen_)
            }
        }
        Op::OfNat(n) => match nat_value(d, &n)? {
            Some(k) => Ok(Some(RingExpr::num(k.to_int()))),
            None => as_top_var(d, e, skip_var, gen_),
        },
        Op::BitVecOfNat(_) | Op::Other => to_top_var(d, e, skip_var, gen_),
    }
}

/// `reify? e skipVar gen`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.reify?", boxed)]
pub fn reify_q(m: &mut RingM<'_>, e: Expr, skip_var: bool, gen_: Nat) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_core_q(
        &mut RingArith(m),
        &e,
        skip_var,
        &gen_,
    )?))
}

/// `ncreify? e skipVar gen`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.ncreify?", boxed)]
pub fn ncreify_q(
    m: &mut NonCommRingM<'_>,
    e: Expr,
    skip_var: bool,
    gen_: Nat,
) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(reify_core_q(
        &mut NcRingArith(m),
        &e,
        skip_var,
        &gen_,
    )?))
}

/// `reportSAppIssue e` (private).
fn report_s_app_issue<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<()> {
    let msg = crate::m!(
        "semiring term with unexpected instance",
        crate::core::rt::message::indent_expr(e)
    );
    crate::grind::handles::report_issue(goal_of(d)?, msg)
}

/// `sreifyCore? e`'s `mkVar`: `e` internalized at generation `0` unless it already is, then its
/// semiring variable.
fn sreify_mk_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<Nat> {
    if !crate::grind::goal_types::already_internalized(goal_of(d)?, e)? {
        crate::grind::internalize::internalize_impl(
            goal_of(d)?,
            e.clone(),
            Nat::small(0),
            LOption::none(),
        )?;
    }
    mk_s_var_core(d, e)
}

/// `sreifyCore? e`: `e` as a semiring expression (`add`, `mul`, `pow`, `natCast` and
/// numerals).
pub fn sreify_core_q<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<Option<RingExpr>> {
    fn to_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        Ok(RingExpr::var(sreify_mk_var(d, e)?))
    }
    fn as_var<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        report_s_app_issue(d, e)?;
        Ok(RingExpr::var(sreify_mk_var(d, e)?))
    }
    fn same(f: &Expr, i: &Expr) -> bool {
        app_arg(f).ptr_eq(i)
    }
    fn go<'a, A: RingOps<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        match classify(d, e, false) {
            Op::Add(i, a, b) => {
                if same(&get_add_fn_p(d)?, &i) {
                    let a = go(d, &a)?;
                    let b = go(d, &b)?;
                    Ok(RingExpr::add(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Mul(i, a, b) => {
                if same(&get_mul_fn_p(d)?, &i) {
                    let a = go(d, &a)?;
                    let b = go(d, &b)?;
                    Ok(RingExpr::mul(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Pow(i, a, b) => {
                let Some(k) = nat_value(d, &b)? else {
                    return to_var(d, e);
                };
                if same(&get_pow_fn_p(d)?, &i) {
                    Ok(RingExpr::pow(go(d, &a)?, k))
                } else {
                    as_var(d, e)
                }
            }
            Op::NatCast(i, a) => {
                if same(&get_nat_cast_fn_p(d)?, &i) {
                    let Some(k) = nat_value(d, &a)? else {
                        return to_var(d, e);
                    };
                    Ok(RingExpr::num(k.to_int()))
                } else {
                    as_var(d, e)
                }
            }
            Op::OfNat(n) => match nat_value(d, &n)? {
                Some(k) => Ok(RingExpr::num(k.to_int())),
                None => to_var(d, e),
            },
            _ => to_var(d, e),
        }
    }
    match classify(d, e, false) {
        Op::Add(i, a, b) => {
            if same(&get_add_fn_p(d)?, &i) {
                let a = go(d, &a)?;
                let b = go(d, &b)?;
                Ok(Some(RingExpr::add(a, b)))
            } else {
                report_s_app_issue(d, e)?;
                Ok(Some(to_var(d, e)?))
            }
        }
        Op::Mul(i, a, b) => {
            if same(&get_mul_fn_p(d)?, &i) {
                let a = go(d, &a)?;
                let b = go(d, &b)?;
                Ok(Some(RingExpr::mul(a, b)))
            } else {
                report_s_app_issue(d, e)?;
                Ok(Some(to_var(d, e)?))
            }
        }
        Op::Pow(i, a, b) => {
            let Some(k) = nat_value(d, &b)? else {
                return Ok(None);
            };
            if same(&get_pow_fn_p(d)?, &i) {
                Ok(Some(RingExpr::pow(go(d, &a)?, k)))
            } else {
                report_s_app_issue(d, e)?;
                Ok(Some(to_var(d, e)?))
            }
        }
        Op::NatCast(i, a) => {
            if same(&get_nat_cast_fn_p(d)?, &i) {
                let Some(k) = nat_value(d, &a)? else {
                    return Ok(Some(to_var(d, e)?));
                };
                Ok(Some(RingExpr::num(k.to_int())))
            } else {
                report_s_app_issue(d, e)?;
                Ok(Some(to_var(d, e)?))
            }
        }
        Op::OfNat(n) => match nat_value(d, &n)? {
            Some(k) => Ok(Some(RingExpr::num(k.to_int()))),
            None => {
                report_s_app_issue(d, e)?;
                Ok(Some(to_var(d, e)?))
            }
        },
        _ => Ok(Some(to_var(d, e)?)),
    }
}

/// `sreify? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.sreify?", boxed)]
pub fn sreify_q(m: &mut SemiringM<'_>, e: Expr) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(sreify_core_q(
        &mut SemiringArith(m),
        &e,
    )?))
}

/// `ncsreify? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.ncsreify?", boxed)]
pub fn ncsreify_q(m: &mut NonCommSemiringM<'_>, e: Expr) -> Res<LOption<RingExpr>> {
    Ok(LOption::from_option(sreify_core_q(
        &mut NcSemiringArith(m),
        &e,
    )?))
}

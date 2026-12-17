//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Reify.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), its instance checks (`isNegInst`, `isPowInst`, `isIntCastInst`,
//! `isNatCastInst`), generic over the monad's classes as Lean's are. `reifyRing?` and
//! `reifySemiring?` are still compiled, specialized at their callers.

use crate::sym::arith::functions::{get_int_cast_fn, get_nat_cast_fn, get_neg_fn, get_pow_fn};
use crate::sym::arith::monad::ArithM;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};

type Res<T> = Result<T, Exception>;

/// `f.appArg!` (Lean's, with its panic) of a canonical function.
fn app_arg(f: &Expr) -> Expr {
    match f.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => crate::data::vocab::expr::app_arg_bang(f),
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

use crate::sym::arith::functions::{
    get_add_fn, get_add_fn_p, get_mul_fn, get_mul_fn_p, get_nat_cast_fn_p, get_pow_fn_p, get_sub_fn,
};
use lean_obj::Nat;
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprApi as _};
use lean_types::lean::expr::LiteralView;

/// `isAddInst inst`.
pub fn is_add_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_add_fn(d)?).ptr_eq(inst))
}

/// `isMulInst inst`.
pub fn is_mul_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_mul_fn(d)?).ptr_eq(inst))
}

/// `isSubInst inst`.
pub fn is_sub_inst<'a, A: ArithM<'a>>(d: &mut A, inst: &Expr) -> Res<bool> {
    Ok(app_arg(&get_sub_fn(d)?).ptr_eq(inst))
}

/// The arguments of `e` when it applies the constant `n` to exactly `arity` arguments, after
/// `match_expr`'s `instantiateMVarsIfMVarApp`.
fn app_of(head: &Expr, args: &[Expr], n: &lean_types::init::prelude::Name, arity: usize) -> bool {
    matches!(head.view(), ExprView::Const { decl_name, .. } if decl_name == n)
        && args.len() == arity
}

/// `.lit (.natVal k)`'s `k`.
fn raw_nat_lit(e: &Expr) -> Option<Nat> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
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

fn classify<'a, A: ArithM<'a>>(d: &mut A, e: &Expr, bitvec: bool) -> Op {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(d.meta(), e);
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

/// `reportRingAppIssue e` (private).
fn report_ring_app_issue<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<()> {
    d.report_issue_if_verbose(crate::m!(
        "ring term with unexpected instance",
        crate::core::rt::message::indent_expr(e)
    ))
}

/// `reifyRing? e skipVar`: `e` as a ring expression; `none` when `skipVar` and `e` is not an
/// interpreted ring term.
pub fn reify_ring_q<'a, A: ArithM<'a>>(
    d: &mut A,
    e: &Expr,
    skip_var: bool,
) -> Res<Option<RingExpr>> {
    fn to_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        Ok(RingExpr::var(d.mk_var(e)?))
    }
    fn as_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        report_ring_app_issue(d, e)?;
        Ok(RingExpr::var(d.mk_var(e)?))
    }
    fn go<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        match classify(d, e, true) {
            Op::Add(i, a, b) => {
                if is_add_inst(d, &i)? {
                    let (a, b) = (go(d, &a)?, go(d, &b)?);
                    Ok(RingExpr::add(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Mul(i, a, b) => {
                if is_mul_inst(d, &i)? {
                    let (a, b) = (go(d, &a)?, go(d, &b)?);
                    Ok(RingExpr::mul(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Sub(i, a, b) => {
                if is_sub_inst(d, &i)? {
                    let (a, b) = (go(d, &a)?, go(d, &b)?);
                    Ok(RingExpr::sub(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Pow(i, a, b) => {
                let Some(k) = crate::sym::lit_values::get_nat_value(&b) else {
                    return to_var(d, e);
                };
                if is_pow_inst(d, &i)? {
                    Ok(RingExpr::pow(go(d, &a)?, k))
                } else {
                    as_var(d, e)
                }
            }
            Op::Neg(i, a) => {
                if is_neg_inst(d, &i)? {
                    Ok(RingExpr::neg(go(d, &a)?))
                } else {
                    as_var(d, e)
                }
            }
            Op::IntCast(i, a) => {
                if is_int_cast_inst(d, &i)? {
                    let Some(k) = crate::sym::lit_values::get_int_value(&a) else {
                        return to_var(d, e);
                    };
                    Ok(RingExpr::int_cast(k))
                } else {
                    as_var(d, e)
                }
            }
            Op::NatCast(i, a) => {
                if is_nat_cast_inst(d, &i)? {
                    let Some(k) = crate::sym::lit_values::get_nat_value(&a) else {
                        return to_var(d, e);
                    };
                    Ok(RingExpr::nat_cast(k))
                } else {
                    as_var(d, e)
                }
            }
            Op::OfNat(n) | Op::BitVecOfNat(n) => match raw_nat_lit(&n) {
                Some(k) => Ok(RingExpr::num(k.to_int())),
                None => to_var(d, e),
            },
            Op::Other => to_var(d, e),
        }
    }
    let to_top_var = |d: &mut A, e: &Expr| -> Res<Option<RingExpr>> {
        if skip_var {
            Ok(None)
        } else {
            Ok(Some(to_var(d, e)?))
        }
    };
    let as_top_var = |d: &mut A, e: &Expr| -> Res<Option<RingExpr>> {
        report_ring_app_issue(d, e)?;
        to_top_var(d, e)
    };
    match classify(d, e, false) {
        Op::Add(i, a, b) => {
            if is_add_inst(d, &i)? {
                let (a, b) = (go(d, &a)?, go(d, &b)?);
                Ok(Some(RingExpr::add(a, b)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Mul(i, a, b) => {
            if is_mul_inst(d, &i)? {
                let (a, b) = (go(d, &a)?, go(d, &b)?);
                Ok(Some(RingExpr::mul(a, b)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Sub(i, a, b) => {
            if is_sub_inst(d, &i)? {
                let (a, b) = (go(d, &a)?, go(d, &b)?);
                Ok(Some(RingExpr::sub(a, b)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Pow(i, a, b) => {
            let Some(k) = crate::sym::lit_values::get_nat_value(&b) else {
                return as_top_var(d, e);
            };
            if is_pow_inst(d, &i)? {
                Ok(Some(RingExpr::pow(go(d, &a)?, k)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Neg(i, a) => {
            if is_neg_inst(d, &i)? {
                Ok(Some(RingExpr::neg(go(d, &a)?)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::IntCast(i, a) => {
            if is_int_cast_inst(d, &i)? {
                let Some(k) = crate::sym::lit_values::get_int_value(&a) else {
                    return to_top_var(d, e);
                };
                Ok(Some(RingExpr::int_cast(k)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::NatCast(i, a) => {
            if is_nat_cast_inst(d, &i)? {
                let Some(k) = crate::sym::lit_values::get_nat_value(&a) else {
                    return to_top_var(d, e);
                };
                Ok(Some(RingExpr::nat_cast(k)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::OfNat(n) => match raw_nat_lit(&n) {
            Some(k) => Ok(Some(RingExpr::num(k.to_int()))),
            None => as_top_var(d, e),
        },
        Op::BitVecOfNat(_) | Op::Other => to_top_var(d, e),
    }
}

/// `reportSemiringAppIssue e` (private).
fn report_semiring_app_issue<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<()> {
    d.report_issue_if_verbose(crate::m!(
        "semiring term with unexpected instance",
        crate::core::rt::message::indent_expr(e)
    ))
}

/// `reifySemiring? e`: `e` as a semiring expression (`add`, `mul`, `pow`, `natCast` and
/// numerals).
pub fn reify_semiring_q<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<Option<RingExpr>> {
    fn to_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        Ok(RingExpr::var(d.mk_var(e)?))
    }
    fn as_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        report_semiring_app_issue(d, e)?;
        Ok(RingExpr::var(d.mk_var(e)?))
    }
    fn same(f: &Expr, i: &Expr) -> bool {
        app_arg(f).ptr_eq(i)
    }
    fn go<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<RingExpr> {
        match classify(d, e, false) {
            Op::Add(i, a, b) => {
                if same(&get_add_fn_p(d)?, &i) {
                    let (a, b) = (go(d, &a)?, go(d, &b)?);
                    Ok(RingExpr::add(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Mul(i, a, b) => {
                if same(&get_mul_fn_p(d)?, &i) {
                    let (a, b) = (go(d, &a)?, go(d, &b)?);
                    Ok(RingExpr::mul(a, b))
                } else {
                    as_var(d, e)
                }
            }
            Op::Pow(i, a, b) => {
                let Some(k) = crate::sym::lit_values::get_nat_value(&b) else {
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
                    let Some(k) = crate::sym::lit_values::get_nat_value(&a) else {
                        return to_var(d, e);
                    };
                    Ok(RingExpr::num(k.to_int()))
                } else {
                    as_var(d, e)
                }
            }
            Op::OfNat(n) => match raw_nat_lit(&n) {
                Some(k) => Ok(RingExpr::num(k.to_int())),
                None => to_var(d, e),
            },
            _ => to_var(d, e),
        }
    }
    fn to_top_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<Option<RingExpr>> {
        Ok(Some(to_var(d, e)?))
    }
    fn as_top_var<'a, A: ArithM<'a>>(d: &mut A, e: &Expr) -> Res<Option<RingExpr>> {
        report_semiring_app_issue(d, e)?;
        to_top_var(d, e)
    }
    match classify(d, e, false) {
        Op::Add(i, a, b) => {
            if same(&get_add_fn_p(d)?, &i) {
                let (a, b) = (go(d, &a)?, go(d, &b)?);
                Ok(Some(RingExpr::add(a, b)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Mul(i, a, b) => {
            if same(&get_mul_fn_p(d)?, &i) {
                let (a, b) = (go(d, &a)?, go(d, &b)?);
                Ok(Some(RingExpr::mul(a, b)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::Pow(i, a, b) => {
            let Some(k) = crate::sym::lit_values::get_nat_value(&b) else {
                return Ok(None);
            };
            if same(&get_pow_fn_p(d)?, &i) {
                Ok(Some(RingExpr::pow(go(d, &a)?, k)))
            } else {
                as_top_var(d, e)
            }
        }
        Op::NatCast(i, a) => {
            if same(&get_nat_cast_fn_p(d)?, &i) {
                let Some(k) = crate::sym::lit_values::get_nat_value(&a) else {
                    return to_top_var(d, e);
                };
                Ok(Some(RingExpr::num(k.to_int())))
            } else {
                as_top_var(d, e)
            }
        }
        Op::OfNat(n) => match raw_nat_lit(&n) {
            Some(k) => Ok(Some(RingExpr::num(k.to_int()))),
            None => as_top_var(d, e),
        },
        _ => to_top_var(d, e),
    }
}

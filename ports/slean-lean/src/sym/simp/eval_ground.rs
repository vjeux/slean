//! Port of Lean v4.33.1's `src/Lean/Meta/Sym/Simp/EvalGround.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `Sym.simp`'s evaluation of ground terms of the builtin
//! types, with `Eq.refl` proofs and the `Lean.Sym.*_eq_true/false` lemmas for predicates.
//!
//! The values, their operations and their `ToExpr` forms are `DSimp/EvalGround.lean`'s port
//! (`d_simp::eval_ground`); `EvalStepConfig`'s `maxExponent` is a plain argument. Safe code over
//! lean-types handles; its C entry (`evalGround`) is generated (by its `#[lean_export]` attributes).

use crate::name;
use crate::sym::d_simp::eval_ground::{
    BinOp, Ty, Val, beq, bin_op, complement, get_val, neg, pow_nat, to_expr, ty_of, type_expr,
};
use crate::sym::expr_match::safe::{SpineRef, spine};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::lit_values::{
    get_bitvec_value, get_char_value, get_int_value, get_nat_value, get_rat_value, get_string_value,
};
use crate::sym::simp::simp_m::{Res, meta, mk_rfl_result_cd, sym};
use crate::sym::sym_m::{get_false_expr, get_true_expr, share};
use lean_obj::{Int, Nat};
use lean_types::init::prelude::{BitVec, Name};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::eval_ground::EvalStepConfig;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_init::arith::init::data::bit_vec::basic as bv;

name! {
    EQ_REFL = "Eq.refl",
    EQ = "Eq",
    EQ_SELF = "eq_self",
    EQ_FALSE = "eq_false",
    STRING = "String",
    CHAR = "Char",
    BITVEC = "BitVec",
    NOT_TRUE_EQ = "Lean.Sym.not_true_eq",
    NOT_FALSE_EQ = "Lean.Sym.not_false_eq",
    TRUE = "True",
    FALSE = "False",
}

fn c0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn lvls(us: &[Level]) -> lean_types::List<Level> {
    us.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons(u.clone(), l)
    })
}

/// `mkApp2 (mkConst ``Eq.refl [1]) ty e`.
fn refl(ty: Expr, e: &Expr) -> Expr {
    let one = Level::succ(Level::zero());
    Expr::app(
        Expr::app(Expr::r#const(EQ_REFL.get().clone(), lvls(&[one])), ty),
        e.clone(),
    )
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

fn done(e: Expr, h: Expr) -> SResult {
    SResult::step(e, h, true, false)
}

/// The step to the literal of `v`, proved by `Eq.refl`.
fn step_val(d: &mut SimpM<'_>, v: &Val) -> Res<SResult> {
    let e = share(sym(d), to_expr(v))?;
    let ty = type_expr(v);
    Ok(done(e.clone(), refl(ty, &e)))
}

/// `skipIfUnchanged e result`.
pub fn skip_if_unchanged(e: &Expr, result: SResult) -> SResult {
    match result.view() {
        ResultView::Step {
            e_prime,
            context_dependent,
            ..
        } if is_same_expr(e, e_prime) => mk_rfl_result_cd(context_dependent),
        _ => result,
    }
}

/// The `BitVec` literal `toExpr (a : BitVec n)` (`BitVec.ofNat n a`), shared.
fn mk_bitvec_lit(d: &mut SimpM<'_>, n: &Nat, a: &Nat) -> Res<Expr> {
    share(sym(d), to_expr(&Val::BitVec(n.clone(), a.clone())))
}

/// A `BitVec` step: the literal and `Eq.refl (BitVec n)` (`mkRflBitVec`).
fn step_bv(d: &mut SimpM<'_>, n: &Nat, a: &Nat) -> Res<SResult> {
    let e = mk_bitvec_lit(d, n, a)?;
    let ty = Expr::app(
        c0(BITVEC.get()),
        crate::data::vocab::expr::mk_nat_lit(n.clone()),
    );
    Ok(done(e.clone(), refl(ty, &e)))
}

/// A `BitVec` step proved by `Eq.refl αExpr`.
fn step_bv_alpha(d: &mut SimpM<'_>, alpha: &Expr, n: &Nat, a: &Nat) -> Res<SResult> {
    let e = mk_bitvec_lit(d, n, a)?;
    Ok(done(e.clone(), refl(alpha.clone(), &e)))
}

fn bvn(b: BitVec) -> Nat {
    b.to_fin().val().clone()
}

use Ty::*;
const ARITH: &[Ty] = &[
    Nat, Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64,
];
const MODT: &[Ty] = &[Nat, Int, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
const BITW: &[Ty] = &[Nat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];

/// `evalBin`: `op a b` on literals of `α`; `Fin` proved with `αExpr`, `BitVec` through
/// `mkBitVecLit`. Its instances, one per literal type: `evalBinNat`, `evalBinInt`, `evalBinRat`,
/// `evalBinUInt8`, `evalBinUInt16`, `evalBinUInt32`, `evalBinUInt64`, `evalBinInt8`,
/// `evalBinInt16`, `evalBinInt32`, `evalBinInt64` and `evalBinFin'` (through [`finish`]).
fn eval_bin(
    d: &mut SimpM<'_>,
    tys: &[Ty],
    alpha: &Expr,
    op: BinOp,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    let (Some(va), Some(vb)) = (get_val(ty, a), get_val(ty, b)) else {
        return Ok(rfl());
    };
    let Some(r) = bin_op(op, &va, &vb) else {
        return Ok(rfl());
    };
    finish(d, alpha, r)
}

/// The step to `r`: `BitVec` values through `mkBitVecLit` and `Fin`/`BitVec` proved with
/// `αExpr`, the others with their `toTypeExpr`.
fn finish(d: &mut SimpM<'_>, alpha: &Expr, r: Val) -> Res<SResult> {
    match &r {
        Val::BitVec(n, a) => step_bv_alpha(d, alpha, n, a),
        Val::Fin(..) => {
            let e = share(sym(d), to_expr(&r))?;
            Ok(done(e.clone(), refl(alpha.clone(), &e)))
        }
        _ => step_val(d, &r),
    }
}

/// `evalUnary`: `op a` on a literal of `α`. Its instances, one per literal type: `evalUnaryNat`,
/// `evalUnaryInt`, `evalUnaryRat`, `evalUnaryUInt8`, `evalUnaryUInt16`, `evalUnaryUInt32`,
/// `evalUnaryUInt64`, `evalUnaryInt8`, `evalUnaryInt16`, `evalUnaryInt32`, `evalUnaryInt64` and
/// `evalUnaryFin'` (through [`finish`]); `evalUnaryBool` is [`eval_unary_bool`].
fn eval_unary(
    d: &mut SimpM<'_>,
    tys: &[Ty],
    alpha: &Expr,
    a: &Expr,
    op: fn(&Val) -> Option<Val>,
) -> Res<SResult> {
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    let Some(va) = get_val(ty, a) else {
        return Ok(rfl());
    };
    match op(&va) {
        Some(r) => finish(d, alpha, r),
        None => Ok(rfl()),
    }
}

/// `evalAdd α a b`.
fn eval_add(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, ARITH, alpha, BinOp::Add, a, b)
}

/// `evalSub α a b`.
fn eval_sub(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, ARITH, alpha, BinOp::Sub, a, b)
}

/// `evalMul α a b`.
fn eval_mul(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, ARITH, alpha, BinOp::Mul, a, b)
}

/// `evalDiv e α a b`: a `Rat` quotient kept only when it changes `e` (`skipIfUnchanged`).
fn eval_div(d: &mut SimpM<'_>, e: &Expr, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    if ty_of(alpha) == Some(Rat) {
        let res = eval_bin(d, &[Rat], alpha, BinOp::Div, a, b)?;
        return Ok(skip_if_unchanged(e, res));
    }
    eval_bin(d, ARITH, alpha, BinOp::Div, a, b)
}

/// `evalMod α a b`.
fn eval_mod(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, MODT, alpha, BinOp::Mod, a, b)
}

/// `evalAnd α a b` (`declare_eval_bin_bitwise`).
fn eval_and(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, BITW, alpha, BinOp::And, a, b)
}

/// `evalOr α a b` (`declare_eval_bin_bitwise`).
fn eval_or(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, BITW, alpha, BinOp::Or, a, b)
}

/// `evalXOr α a b` (`declare_eval_bin_bitwise`).
fn eval_xor(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, BITW, alpha, BinOp::Xor, a, b)
}

/// `evalInv α a`: `Rat` only.
fn eval_inv(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr) -> Res<SResult> {
    eval_unary(d, &[Rat], alpha, a, |v| match v {
        Val::Rat(q) => Some(Val::Rat(slean_init::arith::init::data::rat::basic::inv(
            q.clone(),
        ))),
        _ => None,
    })
}

/// `evalNeg α a`.
fn eval_neg(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr) -> Res<SResult> {
    let tys = [Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
    eval_unary(d, &tys, alpha, a, neg)
}

/// `evalComplement α a`.
fn eval_complement(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr) -> Res<SResult> {
    let tys = [Int, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
    eval_unary(d, &tys, alpha, a, complement)
}

/// `evalIntGcd a b`.
fn eval_int_gcd(d: &mut SimpM<'_>, a: &Expr, b: &Expr) -> Res<SResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_int_value(b)) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Nat(a.gcd(&b)))
}

/// `evalIntBDiv a b`.
fn eval_int_bdiv(d: &mut SimpM<'_>, a: &Expr, b: &Expr) -> Res<SResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_nat_value(b)) else {
        return Ok(rfl());
    };
    step_val(
        d,
        &Val::Int(slean_init::arith::init::data::int::div_mod::basic::bdiv(
            &a, b,
        )),
    )
}

/// `evalIntBMod a b`.
fn eval_int_bmod(d: &mut SimpM<'_>, a: &Expr, b: &Expr) -> Res<SResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_nat_value(b)) else {
        return Ok(rfl());
    };
    step_val(
        d,
        &Val::Int(slean_init::arith::init::data::int::div_mod::basic::bmod(
            &a, b,
        )),
    )
}

/// `evalPow maxExponent α β a b`: `evalPowNat` for a `Nat` exponent (any literal base),
/// `evalPowInt` for an `Int` one (a `Rat` base), both only up to `maxExponent`.
fn eval_pow(
    d: &mut SimpM<'_>,
    max_exponent: &Nat,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    let mx = max_exponent.clone();
    // `match_expr β with`, `match_expr α with`
    let mut value = |ty| crate::meta::offset::instantiate_mvars_if_mvar_app(meta(d), ty);
    let (alpha, beta) = (&value(alpha), &value(beta));
    match ty_of(beta) {
        Some(Nat) => {
            let tys = [Nat, Int, Rat, U8, U16, U32, U64, I8, I16, I32, I64];
            let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
                return Ok(rfl());
            };
            let Some(va) = get_val(ty, a) else {
                return Ok(rfl());
            };
            let Some(k) = get_nat_value(b) else {
                return Ok(rfl());
            };
            if k > mx {
                return Ok(rfl());
            }
            match pow_nat(&va, &k) {
                Some(r) => step_val(d, &r),
                None => Ok(rfl()),
            }
        }
        Some(Int) => {
            if ty_of(alpha) != Some(Rat) {
                return Ok(rfl());
            }
            let (Some(q), Some(k)) = (get_rat_value(a), get_int_value(b)) else {
                return Ok(rfl());
            };
            if k.nat_abs() > mx {
                return Ok(rfl());
            }
            step_val(
                d,
                &Val::Rat(slean_init::arith::init::data::rat::basic::zpow(q, &k)),
            )
        }
        _ => Ok(rfl()),
    }
}

/// `evalShift left α β a b`, its operation `shift left` (`<<<` or `>>>`).
fn eval_shift(
    d: &mut SimpM<'_>,
    left: bool,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    let op = if left {
        BinOp::ShiftLeft
    } else {
        BinOp::ShiftRight
    };
    if is_same_expr(alpha, beta) {
        return eval_bin(d, BITW, alpha, op, a, b);
    }
    let sh = |n: &Nat, x: &BitVec, s: &Nat| {
        if left {
            bv::shift_left(n, x, s)
        } else {
            bv::ushift_right(n, x, s)
        }
    };
    match ty_of(beta) {
        Some(Nat) => match ty_of(alpha) {
            Some(Int) => {
                let (Some(va), Some(vb)) = (get_int_value(a), get_nat_value(b)) else {
                    return Ok(rfl());
                };
                let r = if left {
                    slean_init::arith::init::data::int::bitwise::basic::shift_left(&va, &vb)
                } else {
                    slean_init::arith::init::data::int::bitwise::basic::shift_right(&va, &vb)
                };
                let e = share(sym(d), to_expr(&Val::Int(r)))?;
                Ok(done(e.clone(), refl(alpha.clone(), &e)))
            }
            Some(BitVec) => {
                let (Some(va), Some(vb)) = (get_bitvec_value(a), get_nat_value(b)) else {
                    return Ok(rfl());
                };
                let n = va.n().clone();
                let r = bvn(sh(&n, va.val(), &vb));
                step_bv_alpha(d, alpha, &n, &r)
            }
            _ => Ok(rfl()),
        },
        Some(BitVec) => {
            if ty_of(alpha) != Some(BitVec) {
                return Ok(rfl());
            }
            let (Some(va), Some(vb)) = (get_bitvec_value(a), get_bitvec_value(b)) else {
                return Ok(rfl());
            };
            let n = va.n().clone();
            let r = bvn(sh(&n, va.val(), vb.val().to_fin().val()));
            step_bv_alpha(d, alpha, &n, &r)
        }
        _ => Ok(rfl()),
    }
}

// ----- Predicates

/// A comparison value: an ordering of two literals of a predicate's type.
fn cmp_vals(ty: Ty, a: &Expr, b: &Expr) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;
    Some(match ty {
        Nat => get_nat_value(a)?.cmp(&get_nat_value(b)?),
        Int => get_int_value(a)?.cmp(&get_int_value(b)?),
        Rat => {
            let (x, y) = (get_rat_value(a)?, get_rat_value(b)?);
            let l = x.num().mul(&Int::of_nat(y.den()));
            let r = y.num().mul(&Int::of_nat(x.den()));
            l.cmp(&r)
        }
        _ => match (get_val(ty, a)?, get_val(ty, b)?) {
            (Val::U8(x), Val::U8(y)) => x.cmp(&y),
            (Val::U16(x), Val::U16(y)) => x.cmp(&y),
            (Val::U32(x), Val::U32(y)) => x.cmp(&y),
            (Val::U64(x), Val::U64(y)) => x.cmp(&y),
            (Val::I8(x), Val::I8(y)) => x.cmp(&y),
            (Val::I16(x), Val::I16(y)) => x.cmp(&y),
            (Val::I32(x), Val::I32(y)) => x.cmp(&y),
            (Val::I64(x), Val::I64(y)) => x.cmp(&y),
            _ => return None::<Ordering>,
        },
    })
}

/// The predicate step: `True` with `trueThm a b eagerReflBoolTrue`, or `False`
/// (`extra`: the leading width argument of the `Fin`/`BitVec` lemmas).
fn pred_step(
    d: &mut SimpM<'_>,
    thm: &str,
    extra: Option<&Expr>,
    a: &Expr,
    b: &Expr,
    r: bool,
) -> Res<SResult> {
    let name = crate::sym::names::make(&format!("{thm}_eq_{}", if r { "true" } else { "false" }));
    let mut h = c0(&name);
    if let Some(n) = extra {
        h = Expr::app(h, n.clone());
    }
    let refl_b = if r {
        crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
            .get()
            .clone()
    } else {
        crate::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
            .get()
            .clone()
    };
    let h = Expr::app(Expr::app(Expr::app(h, a.clone()), b.clone()), refl_b);
    let e = if r {
        get_true_expr(sym(d))?
    } else {
        get_false_expr(sym(d))?
    };
    Ok(done(e, h))
}

/// The lemma prefix `Lean.Sym.<Type>` of a predicate type.
fn ty_prefix(ty: Ty) -> &'static str {
    match ty {
        Nat => "Lean.Sym.Nat",
        Int => "Lean.Sym.Int",
        Rat => "Lean.Sym.Rat",
        Fin => "Lean.Sym.Fin",
        BitVec => "Lean.Sym.BitVec",
        U8 => "Lean.Sym.UInt8",
        U16 => "Lean.Sym.UInt16",
        U32 => "Lean.Sym.UInt32",
        U64 => "Lean.Sym.UInt64",
        I8 => "Lean.Sym.Int8",
        I16 => "Lean.Sym.Int16",
        I32 => "Lean.Sym.Int32",
        I64 => "Lean.Sym.Int64",
    }
}

/// `String` or `Char` predicate types (`None` for the others).
fn str_char_kind(alpha: &Expr) -> Option<bool> {
    let ExprView::Const { decl_name, us } = alpha.view() else {
        return None;
    };
    if us.iter().next().is_some() {
        return None;
    }
    if decl_name == STRING.get() {
        Some(true)
    } else if decl_name == CHAR.get() {
        Some(false)
    } else {
        None
    }
}

/// `evalLT α a b` (`strict`) or `evalLE α a b`.
fn eval_order(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr, strict: bool) -> Res<SResult> {
    let op = if strict { "lt" } else { "le" };
    let holds = |o: std::cmp::Ordering| if strict { o.is_lt() } else { o.is_le() };
    if let Some(is_str) = str_char_kind(&spine(alpha).0).filter(|_| spine(alpha).1.is_empty()) {
        let o = if is_str {
            let (Some(x), Some(y)) = (get_string_value(a), get_string_value(b)) else {
                return Ok(rfl());
            };
            x.as_str().as_bytes().cmp(y.as_str().as_bytes())
        } else {
            let (Some(x), Some(y)) = (get_char_value(a), get_char_value(b)) else {
                return Ok(rfl());
            };
            x.cmp(&y)
        };
        let p = if is_str {
            "Lean.Sym.String"
        } else {
            "Lean.Sym.Char"
        };
        return pred_step(d, &format!("{p}.{op}"), None, a, b, holds(o));
    }
    let tys = [
        Nat, Int, Rat, I8, I16, I32, I64, U8, U16, U32, U64, Fin, BitVec,
    ];
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    fin_bv_or(d, ty, alpha, a, b, op, |o| holds(o))
}

/// The predicates on literals: `evalFinPred` and `evalBitVecPred` for `Fin n`/`BitVec n` (same
/// sizes, the width as the lemmas' first argument), `evalBinPred` for the others (by `cmp_vals`).
fn fin_bv_or(
    d: &mut SimpM<'_>,
    ty: Ty,
    alpha: &Expr,
    a: &Expr,
    b: &Expr,
    op: &str,
    holds: impl Fn(std::cmp::Ordering) -> bool,
) -> Res<SResult> {
    let thm = format!("{}.{op}", ty_prefix(ty));
    match ty {
        Fin | BitVec => {
            let n = spine(alpha).1[0].clone();
            let (Some(va), Some(vb)) = (get_val(ty, a), get_val(ty, b)) else {
                return Ok(rfl());
            };
            let (x, y) = match (&va, &vb) {
                (Val::Fin(n1, x), Val::Fin(n2, y)) | (Val::BitVec(n1, x), Val::BitVec(n2, y)) => {
                    if n1 != n2 {
                        return Ok(rfl());
                    }
                    (x.clone(), y.clone())
                }
                _ => return Ok(rfl()),
            };
            pred_step(d, &thm, Some(&n), a, b, holds(x.cmp(&y)))
        }
        _ => {
            let Some(o) = cmp_vals(ty, a, b) else {
                return Ok(rfl());
            };
            pred_step(d, &thm, None, a, b, holds(o))
        }
    }
}

/// `evalStringEq a b`.
fn eval_string_eq(d: &mut SimpM<'_>, a: &Expr, b: &Expr) -> Res<SResult> {
    let (Some(x), Some(y)) = (get_string_value(a), get_string_value(b)) else {
        return Ok(rfl());
    };
    let one = Level::succ(Level::zero());
    if x.as_str() == y.as_str() {
        let e = get_true_expr(sym(d))?;
        let h = Expr::app(
            Expr::app(
                Expr::r#const(EQ_SELF.get().clone(), lvls(&[one])),
                c0(STRING.get()),
            ),
            a.clone(),
        );
        return Ok(done(e, h));
    }
    let ne = crate::meta::string_lit_proof::exports::mk_string_lit_ne_proof(meta(d), x, y)?;
    let eq = Expr::app(
        Expr::app(
            Expr::app(
                Expr::r#const(EQ.get().clone(), lvls(&[one])),
                c0(STRING.get()),
            ),
            a.clone(),
        ),
        b.clone(),
    );
    let h = Expr::app(Expr::app(c0(EQ_FALSE.get()), eq), ne);
    let e = get_false_expr(sym(d))?;
    Ok(done(e, h))
}

/// `evalEq α a b`.
fn eval_eq(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    if is_same_expr(a, b) {
        let e = get_true_expr(sym(d))?;
        let u = crate::meta::infer_type::get_level(meta(d), alpha)?;
        let h = Expr::app(
            Expr::app(
                Expr::r#const(EQ_SELF.get().clone(), lvls(&[u])),
                alpha.clone(),
            ),
            a.clone(),
        );
        return Ok(done(e, h));
    }
    let (f, args) = spine(alpha);
    if args.is_empty()
        && let Some(is_str) = str_char_kind(&f)
    {
        if is_str {
            return eval_string_eq(d, a, b);
        }
        let (Some(x), Some(y)) = (get_char_value(a), get_char_value(b)) else {
            return Ok(rfl());
        };
        return pred_step(d, "Lean.Sym.Char.eq", None, a, b, x == y);
    }
    let tys = [
        Nat, Int, Rat, I8, I16, I32, I64, U8, U16, U32, U64, Fin, BitVec,
    ];
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    fin_bv_or(d, ty, alpha, a, b, "eq", |o| o.is_eq())
}

/// `evalDvd α a b`.
fn eval_dvd(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    match ty_of(alpha) {
        Some(Nat) => {
            let (Some(x), Some(y)) = (get_nat_value(a), get_nat_value(b)) else {
                return Ok(rfl());
            };
            pred_step(d, "Lean.Sym.Nat.dvd", None, a, b, y.modulo(&x).is_zero())
        }
        Some(Int) => {
            let (Some(x), Some(y)) = (get_int_value(a), get_int_value(b)) else {
                return Ok(rfl());
            };
            pred_step(
                d,
                "Lean.Sym.Int.dvd",
                None,
                a,
                b,
                y.emod(&x) == Int::from_i64(0),
            )
        }
        _ => Ok(rfl()),
    }
}

/// `evalBEq`/`evalBNe` (the Boolean predicates, proved by `eagerReflBool…`), through
/// `evalBinBoolPred` and its instances: `evalBinBoolPredNat`,
/// `evalBinBoolPredInt`, `evalBinBoolPredRat`, `evalBinBoolPredUInt8`, `evalBinBoolPredUInt16`,
/// `evalBinBoolPredUInt32`, `evalBinBoolPredUInt64`, `evalBinBoolPredInt8`,
/// `evalBinBoolPredInt16`, `evalBinBoolPredInt32`, `evalBinBoolPredInt64` and
/// `evalBinBoolPredFin` (same sizes only).
fn eval_beq(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr, ne: bool) -> Res<SResult> {
    let Some(ty) = ty_of(alpha) else {
        return Ok(rfl());
    };
    let (Some(va), Some(vb)) = (get_val(ty, a), get_val(ty, b)) else {
        return Ok(rfl());
    };
    let Some(r) = beq(&va, &vb) else {
        return Ok(rfl());
    };
    bool_step(d, r != ne)
}

/// The step to a Boolean literal proved by `eagerReflBool…`.
fn bool_step(d: &mut SimpM<'_>, r: bool) -> Res<SResult> {
    let e = share(sym(d), to_expr(&Val::Bool(r)))?;
    let h = if r {
        crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
            .get()
            .clone()
    } else {
        crate::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
            .get()
            .clone()
    };
    Ok(done(e, h))
}

// ----- `BitVec`, `Fin`, `Char` and `String` operations

/// A `BitVec` literal's width and value.
fn bvlit(e: &Expr) -> Option<(Nat, BitVec)> {
    let v = get_bitvec_value(e)?;
    Some((v.n().clone(), v.val().clone()))
}

/// `evalNat e`, `none` on failure.
fn eval_nat(d: &mut SimpM<'_>, e: &Expr) -> Res<Option<Nat>> {
    Ok(crate::meta::offset::exports::eval_nat(meta(d), e.clone())?
        .get()
        .cloned())
}

/// `evalFixedToBitVec`: `UIntN.toBitVec`/`IntN.toBitVec` of a literal.
fn eval_to_bitvec(d: &mut SimpM<'_>, ty: Ty, a: &Expr) -> Res<SResult> {
    let Some(v) = get_val(ty, a) else {
        return Ok(rfl());
    };
    let (bits, x) = match v {
        Val::U8(a) => (8, a as u64),
        Val::U16(a) => (16, a as u64),
        Val::U32(a) => (32, a as u64),
        Val::U64(a) => (64, a),
        Val::I8(a) => (8, a as u8 as u64),
        Val::I16(a) => (16, a as u16 as u64),
        Val::I32(a) => (32, a as u32 as u64),
        Val::I64(a) => (64, a as u64),
        _ => return Ok(rfl()),
    };
    step_bv(d, &Nat::from_u64(bits), &Nat::from_u64(x))
}

/// `evalSetWidth v x`: `BitVec.setWidth` with a literal width.
fn eval_set_width(d: &mut SimpM<'_>, v: &Expr, x: &Expr) -> Res<SResult> {
    let Some(v) = get_nat_value(v) else {
        return Ok(rfl());
    };
    let Some((n, x)) = bvlit(x) else {
        return Ok(rfl());
    };
    let r = bvn(bv::set_width(&n, &v, &x));
    step_bv(d, &v, &r)
}

/// `evalBitVecToNat a`.
fn eval_bit_vec_to_nat(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some((_, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Nat(bvn(a)))
}

/// `evalInt8ToBitVec a`.
fn eval_int8_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, I8, a)
}

/// `evalInt16ToBitVec a`.
fn eval_int16_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, I16, a)
}

/// `evalInt32ToBitVec a`.
fn eval_int32_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, I32, a)
}

/// `evalInt64ToBitVec a`.
fn eval_int64_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, I64, a)
}

/// `evalUInt8ToBitVec a`.
fn eval_uint8_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, U8, a)
}

/// `evalUInt16ToBitVec a`.
fn eval_uint16_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, U16, a)
}

/// `evalUInt32ToBitVec a`.
fn eval_uint32_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, U32, a)
}

/// `evalUInt64ToBitVec a`.
fn eval_uint64_to_bit_vec(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, U64, a)
}

/// `evalNot a`: `¬True` and `¬False`.
fn eval_not(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let (g, gargs) = spine(a);
    if let ExprView::Const { decl_name, .. } = g.view()
        && gargs.is_empty()
    {
        if decl_name == TRUE.get() {
            let fl = get_false_expr(sym(d))?;
            return Ok(done(fl, c0(NOT_TRUE_EQ.get())));
        } else if decl_name == FALSE.get() {
            let t = get_true_expr(sym(d))?;
            return Ok(done(t, c0(NOT_FALSE_EQ.get())));
        }
    }
    Ok(rfl())
}

/// `evalGround config e`'s match (its `match_expr`: the term's spine without metadata,
/// [`SpineRef`]): one operation on literal arguments evaluated, by the number of arguments and the
/// function's name in one match.
pub fn eval_ground(d: &mut SimpM<'_>, max_exponent: &Nat, e: Expr) -> Res<SResult> {
    let spine = SpineRef::of(&e);
    let Some((name, x)) = spine.const_app() else {
        return Ok(rfl());
    };
    let mut buf = [0; 32];
    let Some(head) = dotted(name, &mut buf) else {
        return Ok(rfl());
    };
    macro_rules! r {
        ($e:expr) => {
            return $e
        };
    }
    match (x.len(), head) {
        (6, "HAdd.hAdd") => r!(eval_add(d, &x[0], &x[4], &x[5])),
        (6, "HSub.hSub") => r!(eval_sub(d, &x[0], &x[4], &x[5])),
        (6, "HMul.hMul") => r!(eval_mul(d, &x[0], &x[4], &x[5])),
        (6, "HDiv.hDiv") => r!(eval_div(d, &e, &x[0], &x[4], &x[5])),
        (6, "HMod.hMod") => r!(eval_mod(d, &x[0], &x[4], &x[5])),
        (6, "HPow.hPow") => r!(eval_pow(d, max_exponent, &x[0], &x[1], &x[4], &x[5])),
        (6, "HAnd.hAnd") => r!(eval_and(d, &x[0], &x[4], &x[5])),
        (6, "HXor.hXor") => r!(eval_xor(d, &x[0], &x[4], &x[5])),
        (6, "HOr.hOr") => r!(eval_or(d, &x[0], &x[4], &x[5])),
        (6, "HShiftLeft.hShiftLeft") => r!(eval_shift(d, true, &x[0], &x[1], &x[4], &x[5])),
        (6, "HShiftRight.hShiftRight") => r!(eval_shift(d, false, &x[0], &x[1], &x[4], &x[5])),
        (3, "Inv.inv") => r!(eval_inv(d, &x[0], &x[2])),
        (3, "Neg.neg") => {
            let res = eval_neg(d, &x[0], &x[2])?;
            r!(Ok(skip_if_unchanged(&e, res)))
        }
        (3, "Complement.complement") => r!(eval_complement(d, &x[0], &x[2])),
        (2, "Nat.gcd") => {
            let (Some(a), Some(b)) = (get_nat_value(&x[0]), get_nat_value(&x[1])) else {
                r!(Ok(rfl()))
            };
            r!(step_val(d, &Val::Nat(a.gcd(&b))))
        }
        (1, "Nat.succ") => {
            let Some(a) = get_nat_value(&x[0]) else {
                r!(Ok(rfl()))
            };
            r!(step_val(d, &Val::Nat(a.add(&Nat::small(1)))))
        }
        (2, "Int.gcd") => r!(eval_int_gcd(d, &x[0], &x[1])),
        (2, "Int.tdiv" | "Int.fdiv" | "Int.tmod" | "Int.fmod") => {
            let (Some(a), Some(b)) = (get_int_value(&x[0]), get_int_value(&x[1])) else {
                r!(Ok(rfl()))
            };
            let v = match head {
                "Int.tdiv" => a.div(&b),
                "Int.fdiv" => slean_init::arith::init::data::int::div_mod::basic::fdiv(&a, &b),
                "Int.tmod" => a.modulo(&b),
                _ => slean_init::arith::init::data::int::div_mod::basic::fmod(&a, &b),
            };
            r!(step_val(d, &Val::Int(v)))
        }
        (2, "Int.bdiv") => r!(eval_int_bdiv(d, &x[0], &x[1])),
        (2, "Int.bmod") => r!(eval_int_bmod(d, &x[0], &x[1])),
        (4, "LE.le") => r!(eval_order(d, &x[0], &x[2], &x[3], false)),
        (4, "LT.lt") => r!(eval_order(d, &x[0], &x[2], &x[3], true)),
        (4, "Dvd.dvd") => r!(eval_dvd(d, &x[0], &x[2], &x[3])),
        (3, "Eq") => r!(eval_eq(d, &x[0], &x[1], &x[2])),
        (4, "BEq.beq") => r!(eval_beq(d, &x[0], &x[2], &x[3], false)),
        (4, "bne") => r!(eval_beq(d, &x[0], &x[2], &x[3], true)),
        (1, "Not") => r!(eval_not(d, &x[0])),
        (3, "BitVec.setWidth") => r!(eval_set_width(d, &x[1], &x[2])),
        (2, "BitVec.toNat") => r!(eval_bit_vec_to_nat(d, &x[1])),
        (2, "BitVec.ofNat") => r!(eval_bv_of_nat(d, &x[0], &x[1])),
        (1, "Int8.toBitVec") => r!(eval_int8_to_bit_vec(d, &x[0])),
        (1, "Int16.toBitVec") => r!(eval_int16_to_bit_vec(d, &x[0])),
        (1, "Int32.toBitVec") => r!(eval_int32_to_bit_vec(d, &x[0])),
        (1, "Int64.toBitVec") => r!(eval_int64_to_bit_vec(d, &x[0])),
        (1, "UInt8.toBitVec") => r!(eval_uint8_to_bit_vec(d, &x[0])),
        (1, "UInt16.toBitVec") => r!(eval_uint16_to_bit_vec(d, &x[0])),
        (1, "UInt32.toBitVec") => r!(eval_uint32_to_bit_vec(d, &x[0])),
        (1, "UInt64.toBitVec") => r!(eval_uint64_to_bit_vec(d, &x[0])),
        _ => {}
    }
    Ok(rfl())
}

/// `evalBitVecOfNat n a`: a `BitVec.ofNat` with a literal width is already in normal form; one
/// with a ground width evaluated (`evalNat`).
fn eval_bv_of_nat(d: &mut SimpM<'_>, n: &Expr, a: &Expr) -> Res<SResult> {
    let Some(av) = get_nat_value(a) else {
        return Ok(rfl());
    };
    if get_nat_value(n).is_some() {
        return Ok(rfl());
    }
    let Some(nv) = eval_nat(d, n)? else {
        return Ok(rfl());
    };
    let v = bvn(slean_init::core_data::init::prelude::bit_vec_of_nat(
        &nv, &av,
    ));
    step_bv(d, &nv, &v)
}

/// `evalGround config e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.evalGround", boxed, red_arg(x0 borrowed, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_eval_ground(d: &mut SimpM<'_>, config: &EvalStepConfig, e: Expr) -> Res<SResult> {
    eval_ground(d, config.max_exponent(), e)
}

/// `n` written with its dot, where it is one or two strings, neither with a dot of its own, short enough
/// to be a function `evalGroundCore` knows.
fn dotted<'b>(n: &Name, buf: &'b mut [u8; 32]) -> Option<&'b str> {
    use lean_types::init::prelude::NameView;
    let NameView::Str { pre, str: last } = n.view() else {
        return None;
    };
    let first = match pre.view() {
        NameView::Anonymous => None,
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => Some(str),
        _ => return None,
    };
    let mut len = 0;
    let mut push = |part: &str| {
        buf.get_mut(len..len + part.len())?
            .copy_from_slice(part.as_bytes());
        len += part.len();
        Some(())
    };
    if let Some(first) = first {
        push(first.as_str())?;
        push(".")?;
    }
    push(last.as_str())?;
    let s = std::str::from_utf8(&buf[..len]).ok()?;
    (s.matches('.').count() == usize::from(first.is_some())).then_some(s)
}

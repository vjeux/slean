//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/EvalGround.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `Sym.simp`'s evaluation of ground terms of the builtin
//! types, with `Eq.refl` proofs and the `Lean.Sym.*_eq_true/false` lemmas for predicates.
//!
//! The values, their operations and their `ToExpr` forms are `DSimp/EvalGround.lean`'s port
//! (`d_simp::eval_ground`); `EvalM`'s `EvalStepConfig` is a plain argument. Safe code over
//! lean-types handles; its C entry (`evalGround`) is generated (by its `#[lean_export]` attributes).

use crate::name;
use crate::sym::d_simp::eval_ground::{
    BinOp, Ty, Val, beq, bin_op, complement, get_val, neg, pow_nat, to_expr, ty_of, type_expr,
};
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::lit_values::{
    get_bitvec_value, get_bool_value, get_char_value, get_fin_value, get_int_value, get_nat_value,
    get_rat_value, get_string_value,
};
use crate::sym::simp::simp_m::{Res, meta, mk_rfl_result_cd, sym};
use crate::sym::sym_m::{get_false_expr, get_true_expr, share};
use lean_obj::{Int, LString, Nat};
use lean_types::init::prelude::{BitVec, Name};
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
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
    NAT = "Nat",
    INT = "Int",
    BITVEC = "BitVec",
    FIN = "Fin",
    OF_NAT = "OfNat.ofNat",
    BITVEC_INST_OF_NAT = "BitVec.instOfNat",
    CHAR_OF_NAT = "Char.ofNat",
    NOT_TRUE_EQ = "Lean.Sym.not_true_eq",
    NOT_FALSE_EQ = "Lean.Sym.not_false_eq",
    TRUE = "True",
    FALSE = "False",
}

type Cfg = EvalStepConfig;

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

/// `mkBitVecLit a`: `BitVec.ofNat n a`, or `OfNat.ofNat (BitVec n) a` when
/// `bitVecOfNat` is off.
fn mk_bitvec_lit(d: &mut SimpM<'_>, cfg: &Cfg, n: &Nat, a: &Nat) -> Res<Expr> {
    let bv_of_nat = cfg.bit_vec_of_nat();
    if bv_of_nat {
        return share(sym(d), to_expr(&Val::BitVec(n.clone(), a.clone())));
    }
    let n_e = crate::data::vocab::expr::mk_nat_lit(n.clone());
    let v = crate::data::vocab::expr::mk_raw_nat_lit(a.clone());
    let ty = Expr::app(c0(BITVEC.get()), n_e.clone());
    let inst = Expr::app(Expr::app(c0(BITVEC_INST_OF_NAT.get()), n_e), v.clone());
    let z = Expr::r#const(OF_NAT.get().clone(), lvls(&[Level::zero()]));
    share(sym(d), Expr::app(Expr::app(Expr::app(z, ty), v), inst))
}

/// A `BitVec` step: the literal and `Eq.refl (BitVec n)` (`mkRflBitVec`).
fn step_bv(d: &mut SimpM<'_>, cfg: &Cfg, n: &Nat, a: &Nat) -> Res<SResult> {
    let e = mk_bitvec_lit(d, cfg, n, a)?;
    let ty = Expr::app(
        c0(BITVEC.get()),
        crate::data::vocab::expr::mk_nat_lit(n.clone()),
    );
    Ok(done(e.clone(), refl(ty, &e)))
}

/// A `BitVec` step proved by `Eq.refl αExpr`.
fn step_bv_alpha(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, n: &Nat, a: &Nat) -> Res<SResult> {
    let e = mk_bitvec_lit(d, cfg, n, a)?;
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
    cfg: &Cfg,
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
    finish(d, cfg, alpha, r)
}

/// The step to `r`: `BitVec` values through `mkBitVecLit` and `Fin`/`BitVec` proved with
/// `αExpr`, the others with their `toTypeExpr`.
fn finish(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, r: Val) -> Res<SResult> {
    match &r {
        Val::BitVec(n, a) => step_bv_alpha(d, cfg, alpha, n, a),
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
    cfg: &Cfg,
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
        Some(r) => finish(d, cfg, alpha, r),
        None => Ok(rfl()),
    }
}

/// `evalAdd α a b`.
fn eval_add(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, ARITH, alpha, BinOp::Add, a, b)
}

/// `evalSub α a b`.
fn eval_sub(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, ARITH, alpha, BinOp::Sub, a, b)
}

/// `evalMul α a b`.
fn eval_mul(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, ARITH, alpha, BinOp::Mul, a, b)
}

/// `evalDiv e α a b`: a `Rat` quotient kept only when it changes `e` (`skipIfUnchanged`).
fn eval_div(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    e: &Expr,
    alpha: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    if ty_of(alpha) == Some(Rat) {
        let res = eval_bin(d, cfg, &[Rat], alpha, BinOp::Div, a, b)?;
        return Ok(skip_if_unchanged(e, res));
    }
    eval_bin(d, cfg, ARITH, alpha, BinOp::Div, a, b)
}

/// `evalMod α a b`.
fn eval_mod(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, MODT, alpha, BinOp::Mod, a, b)
}

/// `evalAnd α a b` (`declare_eval_bin_bitwise`).
fn eval_and(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, BITW, alpha, BinOp::And, a, b)
}

/// `evalOr α a b` (`declare_eval_bin_bitwise`).
fn eval_or(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, BITW, alpha, BinOp::Or, a, b)
}

/// `evalXOr α a b` (`declare_eval_bin_bitwise`).
fn eval_xor(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr, b: &Expr) -> Res<SResult> {
    eval_bin(d, cfg, BITW, alpha, BinOp::Xor, a, b)
}

/// `evalInv α a`: `Rat` only.
fn eval_inv(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr) -> Res<SResult> {
    eval_unary(d, cfg, &[Rat], alpha, a, |v| match v {
        Val::Rat(q) => Some(Val::Rat(slean_init::arith::init::data::rat::basic::inv(
            q.clone(),
        ))),
        _ => None,
    })
}

/// `evalNeg α a`.
fn eval_neg(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr) -> Res<SResult> {
    let tys = [Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
    eval_unary(d, cfg, &tys, alpha, a, neg)
}

/// `evalComplement α a`.
fn eval_complement(d: &mut SimpM<'_>, cfg: &Cfg, alpha: &Expr, a: &Expr) -> Res<SResult> {
    let tys = [Int, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
    eval_unary(d, cfg, &tys, alpha, a, complement)
}

/// `evalLog2 a`: only below `2 ^ maxExponent`.
fn eval_log2(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(a) else {
        return Ok(rfl());
    };
    if n > slean_rt::nat::pow(&Nat::small(2), cfg.max_exponent()) {
        return Ok(rfl());
    }
    step_val(
        d,
        &Val::Nat(slean_init::arith::init::data::nat::log2::log2(&n)),
    )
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

/// `evalPow α β a b`: `evalPowNat` for a `Nat` exponent (any literal base), `evalPowInt` for an
/// `Int` one (a `Rat` base), both only up to `maxExponent`.
fn eval_pow(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    let mx = cfg.max_exponent().clone();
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
    cfg: &Cfg,
    left: bool,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    // v4.37: a left shift of literals that is not safe to evaluate is left as written.
    if left
        && !crate::sym::d_simp::eval_ground::safe_shift_left_lits(
            cfg.max_shift_left(),
            alpha,
            beta,
            a,
            b,
        )
    {
        return Ok(rfl());
    }
    let op = if left {
        BinOp::ShiftLeft
    } else {
        BinOp::ShiftRight
    };
    if is_same_expr(alpha, beta) {
        return eval_bin(d, cfg, BITW, alpha, op, a, b);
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
                step_bv_alpha(d, cfg, alpha, &n, &r)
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
            step_bv_alpha(d, cfg, alpha, &n, &r)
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
        Bool => get_bool_value(a)?.cmp(&get_bool_value(b)?),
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
        Bool => "Lean.Sym.Bool",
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
        Bool, Nat, Int, Rat, I8, I16, I32, I64, U8, U16, U32, U64, Fin, BitVec,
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
/// `evalBinBoolPred` and its instances: `evalBinBoolPredBool`, `evalBinBoolPredNat`,
/// `evalBinBoolPredInt`, `evalBinBoolPredRat`, `evalBinBoolPredUInt8`, `evalBinBoolPredUInt16`,
/// `evalBinBoolPredUInt32`, `evalBinBoolPredUInt64`, `evalBinBoolPredInt8`,
/// `evalBinBoolPredInt16`, `evalBinBoolPredInt32`, `evalBinBoolPredInt64`, `evalBinBoolPredChar`
/// and `evalBinBoolPredFin` (same sizes only).
fn eval_beq(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr, ne: bool) -> Res<SResult> {
    let r = if ty_of(alpha).is_none() && str_char_kind(alpha) == Some(false) {
        let (Some(x), Some(y)) = (get_char_value(a), get_char_value(b)) else {
            return Ok(rfl());
        };
        x == y
    } else {
        let Some(ty) = ty_of(alpha) else {
            return Ok(rfl());
        };
        let (Some(va), Some(vb)) = (get_val(ty, a), get_val(ty, b)) else {
            return Ok(rfl());
        };
        let Some(r) = beq(&va, &vb) else {
            return Ok(rfl());
        };
        r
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
fn eval_to_bitvec(d: &mut SimpM<'_>, cfg: &Cfg, ty: Ty, a: &Expr) -> Res<SResult> {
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
    step_bv(d, cfg, &Nat::from_u64(bits), &Nat::from_u64(x))
}

/// `evalBinBitVec' op αExpr a b`.
fn bv_bin(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    alpha: &Expr,
    a: &Expr,
    b: &Expr,
    op: fn(&Nat, &BitVec, &BitVec) -> BitVec,
) -> Res<SResult> {
    let (Some((n, x)), Some((m, y))) = (bvlit(a), bvlit(b)) else {
        return Ok(rfl());
    };
    if n != m {
        return Ok(rfl());
    }
    let r = bvn(op(&n, &x, &y));
    step_bv_alpha(d, cfg, alpha, &n, &r)
}

/// `evalBitVecNatBitVec αExpr op a i`.
fn bv_nat_bv(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    alpha: &Expr,
    a: &Expr,
    i: &Expr,
    op: fn(&Nat, &BitVec, &Nat) -> BitVec,
) -> Res<SResult> {
    let Some((n, x)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    let r = bvn(op(&n, &x, &i));
    step_bv_alpha(d, cfg, alpha, &n, &r)
}

/// `evalBitVecNatBool op a i` / `evalBinBoolPredBitVec op a b`.
fn bv_bool(
    d: &mut SimpM<'_>,
    a: &Expr,
    i: &Expr,
    op: fn(&Nat, &BitVec, &Nat) -> bool,
) -> Res<SResult> {
    let Some((n, x)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    bool_step(d, op(&n, &x, &i))
}

fn bv_pred(
    d: &mut SimpM<'_>,
    a: &Expr,
    b: &Expr,
    op: fn(&Nat, &BitVec, &BitVec) -> bool,
) -> Res<SResult> {
    let (Some((n, x)), Some((m, y))) = (bvlit(a), bvlit(b)) else {
        return Ok(rfl());
    };
    if n != m {
        return Ok(rfl());
    }
    bool_step(d, op(&n, &x, &y))
}

/// `evalUnaryBitVec' op αExpr a`.
fn bv_unary(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    alpha: &Expr,
    a: &Expr,
    op: fn(&Nat, &BitVec) -> BitVec,
) -> Res<SResult> {
    let Some((n, x)) = bvlit(a) else {
        return Ok(rfl());
    };
    let r = bvn(op(&n, &x));
    step_bv_alpha(d, cfg, alpha, &n, &r)
}

/// `evalBitVecExtend op v a` (`v` evaluated).
fn bv_extend(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    v: &Expr,
    a: &Expr,
    op: fn(&Nat, &Nat, &BitVec) -> BitVec,
) -> Res<SResult> {
    let Some((n, x)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(v) = eval_nat(d, v)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&v) {
        return Ok(rfl());
    }
    let r = bvn(op(&n, &v, &x));
    step_bv(d, cfg, &v, &r)
}

/// A `Fin` result proved by `Eq.refl (Fin m)` (`mkFinResult`).
fn fin_result(d: &mut SimpM<'_>, m: Nat, v: Nat) -> Res<SResult> {
    step_val(d, &Val::Fin(m, v))
}

/// `toExpr` of a character.
fn char_expr(c: u32) -> Expr {
    Expr::app(
        c0(CHAR_OF_NAT.get()),
        crate::data::vocab::expr::mk_raw_nat_lit(Nat::from_u64(c as u64)),
    )
}

/// A step to a character or string literal (`evalCharUnary`).
fn step_expr(d: &mut SimpM<'_>, e: Expr, ty: Expr) -> Res<SResult> {
    let e = share(sym(d), e)?;
    Ok(done(e.clone(), refl(ty, &e)))
}

/// `Char.toLower`/`toUpper` and the classifiers.
fn char_lower(c: u32) -> u32 {
    if (65..=90).contains(&c) { c + 32 } else { c }
}
fn char_upper(c: u32) -> u32 {
    if (97..=122).contains(&c) { c - 32 } else { c }
}

/// `Char.ofNat n`: the character, `'\0'` for an invalid code point.
fn char_of_nat(n: &Nat) -> u32 {
    match n.to_u64() {
        Some(v) if v < 0xd800 || (0xdfff < v && v < 0x110000) => v as u32,
        _ => 0,
    }
}

/// The string of a character (`String.singleton`).
fn char_string(c: u32) -> String {
    char::from_u32(c).map(|c| c.to_string()).unwrap_or_default()
}

/// `Char.isUpper`.
fn char_is_upper(c: u32) -> bool {
    (65..=90).contains(&c)
}

/// `Char.isLower`.
fn char_is_lower(c: u32) -> bool {
    (97..=122).contains(&c)
}

/// `Char.isDigit`.
fn char_is_digit(c: u32) -> bool {
    (48..=57).contains(&c)
}

/// `evalBinBool op a b`: `op` on two `Bool` literals.
fn eval_bin_bool(
    d: &mut SimpM<'_>,
    op: fn(bool, bool) -> bool,
    a: &Expr,
    b: &Expr,
) -> Res<SResult> {
    let (Some(a), Some(b)) = (get_bool_value(a), get_bool_value(b)) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Bool(op(a, b)))
}

/// `evalUnaryBool op a`: `op` on a `Bool` literal.
fn eval_unary_bool(d: &mut SimpM<'_>, op: fn(bool) -> bool, a: &Expr) -> Res<SResult> {
    let Some(a) = get_bool_value(a) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Bool(op(a)))
}

/// `evalFinUnary op a` (`Fin.succ`, `Fin.castSucc`, `Fin.rev`): `op` on a `Fin n` literal's size
/// and value, through `mkFinResult`.
fn eval_fin_unary(
    d: &mut SimpM<'_>,
    op: impl FnOnce(&Nat, &Nat) -> (Nat, Nat),
    a: &Expr,
) -> Res<SResult> {
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    let (m, w) = op(a.n(), a.val().val());
    fin_result(d, m, w)
}

/// `evalFinOfNat n v` (`Fin.mk`, `Fin.ofNat`): `Fin.ofNat n v` for numerals `n ≠ 0` and `v`.
fn eval_fin_of_nat(d: &mut SimpM<'_>, n: &Expr, v: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(v) = get_nat_value(v) else {
        return Ok(rfl());
    };
    if n.is_zero() {
        return Ok(rfl());
    }
    let w = v.modulo(&n);
    fin_result(d, n, w)
}

/// `evalCharOfNat n`: `Char.ofNat n` as a character literal when `n` is a numeral.
fn eval_char_of_nat(d: &mut SimpM<'_>, n: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    step_expr(d, char_expr(char_of_nat(&n)), c0(CHAR.get()))
}

/// `evalCharPred op a`: `op` on a character literal, proved by `eagerReflBool…`.
fn eval_char_pred(d: &mut SimpM<'_>, op: fn(u32) -> bool, a: &Expr) -> Res<SResult> {
    let Some(c) = get_char_value(a) else {
        return Ok(rfl());
    };
    bool_step(d, op(c))
}

/// `evalToString α a`: `toString` of a character literal (`evalCharUnary`); other types stay.
fn eval_to_string(d: &mut SimpM<'_>, alpha: &Expr, a: &Expr) -> Res<SResult> {
    if str_char_kind(alpha) != Some(false) {
        return Ok(rfl());
    }
    let Some(c) = get_char_value(a) else {
        return Ok(rfl());
    };
    let s = crate::data::vocab::expr::mk_str_lit(LString::new(&char_string(c)));
    step_expr(d, s, c0(STRING.get()))
}

/// `evalStringPush s c`: `String.push` on a string literal and a character literal.
fn eval_string_push(d: &mut SimpM<'_>, s: &Expr, c: &Expr) -> Res<SResult> {
    let Some(s) = get_string_value(s) else {
        return Ok(rfl());
    };
    let Some(c) = get_char_value(c) else {
        return Ok(rfl());
    };
    let s = LString::new(&format!("{}{}", s.as_str(), char_string(c)));
    step_expr(d, crate::data::vocab::expr::mk_str_lit(s), c0(STRING.get()))
}

/// `mkBitVecType w`: the type `BitVec w` of a width expression.
fn mk_bit_vec_type(w: &Expr) -> Expr {
    Expr::app(c0(BITVEC.get()), w.clone())
}

/// `evalFinLit e α v`.
fn eval_fin_lit(d: &mut SimpM<'_>, e: &Expr, alpha: &Expr, v: &Expr) -> Res<SResult> {
    let (f, args) = spine(alpha);
    let Some([n_expr]) = app_of(&f, &args, FIN.get(), 1) else {
        return Ok(rfl());
    };
    let n_expr = n_expr.clone();
    let is_raw =
        matches!(v.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. }));
    let is_canonical = is_raw && get_nat_value(&n_expr).is_some();
    let vv = match v.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => get_nat_value(v),
    };
    let Some(vv) = vv else {
        return Ok(rfl());
    };
    let Some(n) = eval_nat(d, &n_expr)? else {
        return Ok(rfl());
    };
    if is_canonical && vv < n {
        return Ok(rfl());
    }
    if n.is_zero() {
        return Ok(rfl());
    }
    let val = Val::Fin(n.clone(), vv.modulo(&n));
    let e2 = share(sym(d), to_expr(&val))?;
    if is_same_expr(e, &e2) {
        return Ok(rfl());
    }
    Ok(done(e2.clone(), refl(type_expr(&val), &e2)))
}

/// `evalGroundCore e`: one operation of a builtin type on literals, evaluated.
/// `evalBitVecCast m a` (`BitVec.cast`): `a` at width `m`.
fn eval_bit_vec_cast(d: &mut SimpM<'_>, cfg: &Cfg, m: &Expr, a: &Expr) -> Res<SResult> {
    let Some((_, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(m) = eval_nat(d, m)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&m) {
        return Ok(rfl());
    }
    let v = bvn(slean_init::core_data::init::prelude::bit_vec_of_nat(
        &m,
        a.to_fin().val(),
    ));
    step_bv(d, cfg, &m, &v)
}

/// `evalBitVecShiftLeftZeroExtend a m`.
fn eval_bit_vec_shift_left_zero_extend(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    a: &Expr,
    m: &Expr,
) -> Res<SResult> {
    let Some((n, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(m) = eval_nat(d, m)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_shift_left(a.to_fin().val(), &m, cfg.max_shift_left())
        || !crate::sym::d_simp::eval_ground::safe_width(&n.add(&m))
    {
        return Ok(rfl());
    }
    let v = bvn(bv::shift_left_zero_extend(&n, &a, &m));
    step_bv(d, cfg, &n.add(&m), &v)
}

/// `evalBitVecExtractLsb' start len a`.
fn eval_bit_vec_extract_lsb_prime(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    start: &Expr,
    len: &Expr,
    a: &Expr,
) -> Res<SResult> {
    let Some((n, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(start) = eval_nat(d, start)? else {
        return Ok(rfl());
    };
    let Some(len) = eval_nat(d, len)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&len) {
        return Ok(rfl());
    }
    let v = bvn(bv::extract_lsb_prime(&n, &start, &len, &a));
    step_bv(d, cfg, &len, &v)
}

/// `evalBitVecReplicate i a`.
fn eval_bit_vec_replicate(d: &mut SimpM<'_>, cfg: &Cfg, i: &Expr, a: &Expr) -> Res<SResult> {
    let Some((n, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(i) = eval_nat(d, i)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n.mul(&i)) {
        return Ok(rfl());
    }
    let v = bvn(bv::replicate(&n, &i, &a));
    step_bv(d, cfg, &n.mul(&i), &v)
}

/// `evalBitVecAllOnes n`.
fn eval_bit_vec_all_ones(d: &mut SimpM<'_>, cfg: &Cfg, n: &Expr) -> Res<SResult> {
    let Some(n) = eval_nat(d, n)? else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n) {
        return Ok(rfl());
    }
    let v = bvn(bv::all_ones(&n));
    step_bv(d, cfg, &n, &v)
}

/// `evalBitVecToNat a`.
fn eval_bit_vec_to_nat(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some((_, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Nat(bvn(a)))
}

/// `evalBitVecOfNatClamp n a`.
fn eval_bit_vec_of_nat_clamp(d: &mut SimpM<'_>, cfg: &Cfg, n: &Expr, a: &Expr) -> Res<SResult> {
    let (Some(n), Some(a)) = (get_nat_value(n), get_nat_value(a)) else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n) {
        return Ok(rfl());
    }
    let v = bvn(slean_init::arith::init::data::bit_vec::basic_aux::of_nat_clamp(&n, &a));
    step_bv(d, cfg, &n, &v)
}

/// `evalBitVecToInt a`.
fn eval_bit_vec_to_int(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some((n, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let e2 = share(sym(d), to_expr(&Val::Int(bv::to_int(&n, a))))?;
    Ok(done(e2.clone(), refl(c0(INT.get()), &e2)))
}

/// `evalBitVecOfInt n i`.
fn eval_bit_vec_of_int(d: &mut SimpM<'_>, cfg: &Cfg, n: &Expr, i: &Expr) -> Res<SResult> {
    let Some(n) = eval_nat(d, n)? else {
        return Ok(rfl());
    };
    let Some(i) = get_int_value(i) else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n) {
        return Ok(rfl());
    }
    let v = bvn(bv::of_int(&n, &i));
    step_bv(d, cfg, &n, &v)
}

/// `evalBitVecToFin a`.
fn eval_bit_vec_to_fin(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some((n, a)) = bvlit(a) else {
        return Ok(rfl());
    };
    let size = slean_rt::nat::pow(&Nat::small(2), &n);
    fin_result(d, size, bvn(a))
}

/// `evalBitVecOfFin n a`.
fn eval_bit_vec_of_fin(d: &mut SimpM<'_>, cfg: &Cfg, n: &Expr, a: &Expr) -> Res<SResult> {
    let Some(n) = eval_nat(d, n)? else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n) {
        return Ok(rfl());
    }
    let v = bvn(slean_init::core_data::init::prelude::bit_vec_of_nat(
        &n,
        a.val().val(),
    ));
    step_bv(d, cfg, &n, &v)
}

/// `evalInt8ToBitVec a`.
fn eval_int8_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, I8, a)
}

/// `evalInt16ToBitVec a`.
fn eval_int16_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, I16, a)
}

/// `evalInt32ToBitVec a`.
fn eval_int32_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, I32, a)
}

/// `evalInt64ToBitVec a`.
fn eval_int64_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, I64, a)
}

/// `evalUInt8ToBitVec a`.
fn eval_uint8_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, U8, a)
}

/// `evalUInt16ToBitVec a`.
fn eval_uint16_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, U16, a)
}

/// `evalUInt32ToBitVec a`.
fn eval_uint32_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, U32, a)
}

/// `evalUInt64ToBitVec a`.
fn eval_uint64_to_bit_vec(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr) -> Res<SResult> {
    eval_to_bitvec(d, cfg, U64, a)
}

/// `evalFinLast n`.
fn eval_fin_last(d: &mut SimpM<'_>, n: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    fin_result(d, n.add(&Nat::small(1)), n)
}

/// `evalFinVal a`.
fn eval_fin_val(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    step_val(d, &Val::Nat(a.val().val().clone()))
}

/// `evalFinPredecessor a` (`Fin.pred`): only for a nonzero value.
fn eval_fin_predecessor(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    let (n, v) = (a.n().clone(), a.val().val().clone());
    if n.is_zero() || v.is_zero() {
        return Ok(rfl());
    }
    let one = Nat::small(1);
    fin_result(d, n.sub(&one), v.sub(&one))
}

/// `evalFinCastAdd m a`.
fn eval_fin_cast_add(d: &mut SimpM<'_>, m: &Expr, a: &Expr) -> Res<SResult> {
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    fin_result(d, a.n().add(&m), a.val().val().clone())
}

/// `evalFinAddNat a m`.
fn eval_fin_add_nat(d: &mut SimpM<'_>, a: &Expr, m: &Expr) -> Res<SResult> {
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    fin_result(d, a.n().add(&m), a.val().val().add(&m))
}

/// `evalFinNatAdd n a`.
fn eval_fin_nat_add(d: &mut SimpM<'_>, n: &Expr, a: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    fin_result(d, n.add(a.n()), n.add(a.val().val()))
}

/// `evalFinCastLT n a`: only when the value is below `n`.
fn eval_fin_cast_lt(d: &mut SimpM<'_>, n: &Expr, a: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    if a.val().val() < &n {
        return fin_result(d, n, a.val().val().clone());
    }
    Ok(rfl())
}

/// `evalFinCastLE m a`: only when the bound is at most `m`.
fn eval_fin_cast_le(d: &mut SimpM<'_>, m: &Expr, a: &Expr) -> Res<SResult> {
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    if a.n() <= &m {
        return fin_result(d, m, a.val().val().clone());
    }
    Ok(rfl())
}

/// `evalFinSubNat m a`: only when `m` is at most the value.
fn eval_fin_sub_nat(d: &mut SimpM<'_>, m: &Expr, a: &Expr) -> Res<SResult> {
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    if &m <= a.val().val() {
        return fin_result(d, a.n().sub(&m), a.val().val().sub(&m));
    }
    Ok(rfl())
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

/// Zero-allocation fast pre-filter for [`eval_ground_core`]: returns `true` iff `e` is an
/// application whose head constant and arity match one of `eval_ground_core`'s supported arms.
#[inline]
pub(crate) fn is_eval_ground_candidate(e: &Expr) -> bool {
    use lean_types::init::prelude::NameView;
    if !matches!(e.view(), ExprView::App { .. }) {
        return false;
    }
    let mut f = e;
    let mut k = 0usize;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    let NameView::Str { pre, str: leaf } = decl_name.view() else {
        return false;
    };
    match pre.view() {
        NameView::Anonymous => is_ground_op("", leaf.as_str(), k),
        NameView::Str {
            pre: p2,
            str: parent,
        } if matches!(p2.view(), NameView::Anonymous) => {
            is_ground_op(parent.as_str(), leaf.as_str(), k)
        }
        _ => false,
    }
}

/// Whether [`eval_ground_core`] has an arm for `parent.leaf` (`leaf` alone with `parent` empty) of
/// `k` arguments.
fn is_ground_op(parent: &str, leaf: &str, k: usize) -> bool {
    matches!(
        (parent, leaf, k),
        ("", "Eq", 3)
            | ("", "Not", 1)
            | ("", "bne", 4)
            | ("HAdd", "hAdd", 6)
            | ("HSub", "hSub", 6)
            | ("HMul", "hMul", 6)
            | ("HDiv", "hDiv", 6)
            | ("HMod", "hMod", 6)
            | ("HPow", "hPow", 6)
            | ("HAnd", "hAnd", 6)
            | ("HXor", "hXor", 6)
            | ("HOr", "hOr", 6)
            | ("HShiftLeft", "hShiftLeft", 6)
            | ("HShiftRight", "hShiftRight", 6)
            | ("HAppend", "hAppend", 6)
            | ("Inv", "inv", 3)
            | ("Neg", "neg", 3)
            | ("Complement", "complement", 3)
            | ("LE", "le", 4)
            | ("LT", "lt", 4)
            | ("Dvd", "dvd", 4)
            | ("BEq", "beq", 4)
            | ("GetElem", "getElem", 8)
            | ("OfNat", "ofNat", 3)
            | ("ToString", "toString", 3)
            | ("Nat", "gcd", 2)
            | ("Nat", "succ" | "log2", 1)
            | (
                "Int",
                "gcd" | "tdiv" | "fdiv" | "tmod" | "fmod" | "bdiv" | "bmod",
                2
            )
            | ("Int", "toNat" | "natAbs", 1)
            | ("Bool", "and" | "or", 2)
            | ("Bool", "not", 1)
            | (
                "BitVec",
                "append" | "sshiftRight'" | "setWidth'" | "cast" | "extractLsb'",
                4
            )
            | (
                "BitVec",
                "shiftLeft"
                    | "ushiftRight"
                    | "sshiftRight"
                    | "rotateLeft"
                    | "rotateRight"
                    | "udiv"
                    | "umod"
                    | "sdiv"
                    | "smod"
                    | "srem"
                    | "smtUDiv"
                    | "smtSDiv"
                    | "ult"
                    | "ule"
                    | "slt"
                    | "sle"
                    | "getLsbD"
                    | "getMsbD"
                    | "setWidth"
                    | "zeroExtend"
                    | "signExtend"
                    | "shiftLeftZeroExtend"
                    | "replicate",
                3
            )
            | (
                "BitVec",
                "abs"
                    | "clz"
                    | "cpop"
                    | "toNat"
                    | "ofNat"
                    | "ofNatClamp"
                    | "toInt"
                    | "ofInt"
                    | "toFin"
                    | "ofFin",
                2
            )
            | ("BitVec", "allOnes", 1)
            | (
                "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64",
                "toBitVec",
                1
            )
            | (
                "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize",
                "toNat",
                1
            )
            | ("Fin", "last", 1)
            | ("Fin", "succ" | "castSucc" | "rev" | "val", 2)
            | (
                "Fin",
                "pred" | "castAdd" | "addNat" | "natAdd" | "mk" | "ofNat",
                3
            )
            | ("Fin", "castLT" | "castLE" | "subNat", 4)
            | (
                "Char",
                "ofNat"
                    | "toNat"
                    | "val"
                    | "toLower"
                    | "toUpper"
                    | "isWhitespace"
                    | "isUpper"
                    | "isLower"
                    | "isAlpha"
                    | "isDigit"
                    | "isAlphanum",
                1
            )
            | ("String", "push", 2)
            | ("String", "singleton", 1)
    )
}

pub fn eval_ground_core(d: &mut SimpM<'_>, cfg: &Cfg, e: Expr) -> Res<SResult> {
    if !is_eval_ground_candidate(&e) {
        return Ok(rfl());
    }
    let (f, args) = spine(&e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(rfl());
    };
    let Some(head) = name_string(decl_name) else {
        return Ok(rfl());
    };
    let k = args.len();
    let x = &args;
    let bvt = mk_bit_vec_type;
    let nat_ty = c0(NAT.get());
    macro_rules! r {
        ($e:expr) => {
            return $e
        };
    }
    match (head.as_str(), k) {
        ("HAdd.hAdd", 6) => r!(eval_add(d, cfg, &x[0], &x[4], &x[5])),
        ("HSub.hSub", 6) => r!(eval_sub(d, cfg, &x[0], &x[4], &x[5])),
        ("HMul.hMul", 6) => r!(eval_mul(d, cfg, &x[0], &x[4], &x[5])),
        ("HDiv.hDiv", 6) => r!(eval_div(d, cfg, &e, &x[0], &x[4], &x[5])),
        ("HMod.hMod", 6) => r!(eval_mod(d, cfg, &x[0], &x[4], &x[5])),
        ("HPow.hPow", 6) => r!(eval_pow(d, cfg, &x[0], &x[1], &x[4], &x[5])),
        ("HAnd.hAnd", 6) => r!(eval_and(d, cfg, &x[0], &x[4], &x[5])),
        ("HXor.hXor", 6) => r!(eval_xor(d, cfg, &x[0], &x[4], &x[5])),
        ("HOr.hOr", 6) => r!(eval_or(d, cfg, &x[0], &x[4], &x[5])),
        ("HShiftLeft.hShiftLeft", 6) => r!(eval_shift(d, cfg, true, &x[0], &x[1], &x[4], &x[5])),
        ("HShiftRight.hShiftRight", 6) => r!(eval_shift(d, cfg, false, &x[0], &x[1], &x[4], &x[5])),
        ("Inv.inv", 3) => r!(eval_inv(d, cfg, &x[0], &x[2])),
        ("Neg.neg", 3) => {
            let res = eval_neg(d, cfg, &x[0], &x[2])?;
            r!(Ok(skip_if_unchanged(&e, res)))
        }
        ("Complement.complement", 3) => r!(eval_complement(d, cfg, &x[0], &x[2])),
        ("Nat.gcd", 2) => {
            let (Some(a), Some(b)) = (get_nat_value(&x[0]), get_nat_value(&x[1])) else {
                r!(Ok(rfl()))
            };
            r!(step_val(d, &Val::Nat(a.gcd(&b))))
        }
        ("Nat.succ", 1) => {
            let Some(a) = get_nat_value(&x[0]) else {
                r!(Ok(rfl()))
            };
            r!(step_val(d, &Val::Nat(a.add(&Nat::small(1)))))
        }
        ("Nat.log2", 1) => r!(eval_log2(d, cfg, &x[0])),
        ("Int.gcd", 2) => r!(eval_int_gcd(d, &x[0], &x[1])),
        ("Int.tdiv" | "Int.fdiv" | "Int.tmod" | "Int.fmod", 2) => {
            let (Some(a), Some(b)) = (get_int_value(&x[0]), get_int_value(&x[1])) else {
                r!(Ok(rfl()))
            };
            let v = match head.as_str() {
                "Int.tdiv" => a.div(&b),
                "Int.fdiv" => slean_init::arith::init::data::int::div_mod::basic::fdiv(&a, &b),
                "Int.tmod" => a.modulo(&b),
                _ => slean_init::arith::init::data::int::div_mod::basic::fmod(&a, &b),
            };
            r!(step_val(d, &Val::Int(v)))
        }
        ("Int.bdiv", 2) => r!(eval_int_bdiv(d, &x[0], &x[1])),
        ("Int.bmod", 2) => r!(eval_int_bmod(d, &x[0], &x[1])),
        ("LE.le", 4) => r!(eval_order(d, &x[0], &x[2], &x[3], false)),
        ("LT.lt", 4) => r!(eval_order(d, &x[0], &x[2], &x[3], true)),
        ("Dvd.dvd", 4) => r!(eval_dvd(d, &x[0], &x[2], &x[3])),
        ("Eq", 3) => r!(eval_eq(d, &x[0], &x[1], &x[2])),
        ("BEq.beq", 4) => r!(eval_beq(d, &x[0], &x[2], &x[3], false)),
        ("bne", 4) => r!(eval_beq(d, &x[0], &x[2], &x[3], true)),
        ("Not", 1) => r!(eval_not(d, &x[0])),
        ("Bool.and", 2) => r!(eval_bin_bool(d, |a, b| a && b, &x[0], &x[1])),
        ("Bool.or", 2) => r!(eval_bin_bool(d, |a, b| a || b, &x[0], &x[1])),
        ("Bool.not", 1) => r!(eval_unary_bool(d, |a| !a, &x[0])),
        ("HAppend.hAppend", 6) => {
            if ty_of(&x[0]) == Some(BitVec) {
                r!(eval_bv_append(d, cfg, &x[4], &x[5]));
            }
            if str_char_kind(&x[0]) == Some(true) {
                let (Some(a), Some(b)) = (get_string_value(&x[4]), get_string_value(&x[5])) else {
                    r!(Ok(rfl()))
                };
                let s = LString::new(&format!("{}{}", a.as_str(), b.as_str()));
                r!(step_expr(
                    d,
                    crate::data::vocab::expr::mk_str_lit(s),
                    c0(STRING.get())
                ));
            }
            r!(Ok(rfl()))
        }
        ("GetElem.getElem", 8) => {
            if ty_of(&x[0]) == Some(BitVec) {
                r!(bv_bool(d, &x[5], &x[6], bv::get_lsb_d));
            }
            r!(Ok(rfl()))
        }
        ("BitVec.append", 4) => r!(eval_bv_append(d, cfg, &x[2], &x[3])),
        ("BitVec.shiftLeft", 3) => r!(eval_bv_shift_left(d, cfg, &bvt(&x[0]), &x[1], &x[2])),
        ("BitVec.ushiftRight", 3) => r!(bv_nat_bv(
            d,
            cfg,
            &bvt(&x[0]),
            &x[1],
            &x[2],
            bv::ushift_right
        )),
        ("BitVec.sshiftRight", 3) => r!(bv_nat_bv(d, cfg, &bvt(&x[0]), &x[1], &x[2], |n, a, i| {
            bv::sshift_right(n, a.clone(), i)
        })),
        ("BitVec.sshiftRight'", 4) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[2], &x[3], |n, a, b| {
            bv::sshift_right_prime(n, n, a.clone(), b)
        })),
        ("BitVec.rotateLeft", 3) => r!(bv_nat_bv(
            d,
            cfg,
            &bvt(&x[0]),
            &x[1],
            &x[2],
            bv::rotate_left
        )),
        ("BitVec.rotateRight", 3) => r!(bv_nat_bv(
            d,
            cfg,
            &bvt(&x[0]),
            &x[1],
            &x[2],
            bv::rotate_right
        )),
        ("BitVec.udiv", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::udiv)),
        ("BitVec.umod", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::umod)),
        ("BitVec.sdiv", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::sdiv)),
        ("BitVec.smod", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::smod)),
        ("BitVec.srem", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::srem)),
        ("BitVec.smtUDiv", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::smt_u_div)),
        ("BitVec.smtSDiv", 3) => r!(bv_bin(d, cfg, &bvt(&x[0]), &x[1], &x[2], bv::smt_s_div)),
        ("BitVec.abs", 2) => r!(bv_unary(d, cfg, &bvt(&x[0]), &x[1], bv::abs)),
        ("BitVec.clz", 2) => r!(bv_unary(
            d,
            cfg,
            &bvt(&x[0]),
            &x[1],
            crate::sym::d_simp::eval_ground::bv_clz
        )),
        ("BitVec.cpop", 2) => r!(bv_unary(d, cfg, &bvt(&x[0]), &x[1], |n, a| bv::cpop(
            n.clone(),
            a
        ))),
        ("BitVec.ult", 3) => r!(bv_pred(d, &x[1], &x[2], bv::ult)),
        ("BitVec.ule", 3) => r!(bv_pred(d, &x[1], &x[2], bv::ule)),
        ("BitVec.slt", 3) => r!(bv_pred(d, &x[1], &x[2], |n, a, b| bv::slt(
            n,
            a.clone(),
            b.clone()
        ))),
        ("BitVec.sle", 3) => r!(bv_pred(d, &x[1], &x[2], |n, a, b| bv::sle(
            n,
            a.clone(),
            b.clone()
        ))),
        ("BitVec.getLsbD", 3) => r!(bv_bool(d, &x[1], &x[2], bv::get_lsb_d)),
        ("BitVec.getMsbD", 3) => r!(bv_bool(d, &x[1], &x[2], bv::get_msb_d)),
        ("BitVec.setWidth", 3) => r!(bv_extend(d, cfg, &x[1], &x[2], bv::set_width)),
        ("BitVec.zeroExtend", 3) => r!(bv_extend(d, cfg, &x[1], &x[2], bv::zero_extend)),
        ("BitVec.signExtend", 3) => r!(bv_extend(d, cfg, &x[1], &x[2], |w, v, a| bv::sign_extend(
            w,
            v,
            a.clone()
        ))),
        ("BitVec.setWidth'", 4) => r!(bv_extend(d, cfg, &x[1], &x[3], bv::set_width)),
        ("BitVec.cast", 4) => r!(eval_bit_vec_cast(d, cfg, &x[1], &x[3])),
        ("BitVec.shiftLeftZeroExtend", 3) => {
            r!(eval_bit_vec_shift_left_zero_extend(d, cfg, &x[1], &x[2]))
        }
        ("BitVec.extractLsb'", 4) => {
            r!(eval_bit_vec_extract_lsb_prime(d, cfg, &x[1], &x[2], &x[3]))
        }
        ("BitVec.replicate", 3) => r!(eval_bit_vec_replicate(d, cfg, &x[1], &x[2])),
        ("BitVec.allOnes", 1) => r!(eval_bit_vec_all_ones(d, cfg, &x[0])),
        ("BitVec.toNat", 2) => r!(eval_bit_vec_to_nat(d, &x[1])),
        ("BitVec.ofNat", 2) => r!(eval_bv_of_nat(d, cfg, &x[0], &x[1])),
        ("BitVec.ofNatClamp", 2) => r!(eval_bit_vec_of_nat_clamp(d, cfg, &x[0], &x[1])),
        ("BitVec.toInt", 2) => r!(eval_bit_vec_to_int(d, &x[1])),
        ("BitVec.ofInt", 2) => r!(eval_bit_vec_of_int(d, cfg, &x[0], &x[1])),
        ("BitVec.toFin", 2) => r!(eval_bit_vec_to_fin(d, &x[1])),
        ("BitVec.ofFin", 2) => r!(eval_bit_vec_of_fin(d, cfg, &x[0], &x[1])),
        ("Int8.toBitVec", 1) => r!(eval_int8_to_bit_vec(d, cfg, &x[0])),
        ("Int16.toBitVec", 1) => r!(eval_int16_to_bit_vec(d, cfg, &x[0])),
        ("Int32.toBitVec", 1) => r!(eval_int32_to_bit_vec(d, cfg, &x[0])),
        ("Int64.toBitVec", 1) => r!(eval_int64_to_bit_vec(d, cfg, &x[0])),
        ("UInt8.toBitVec", 1) => r!(eval_uint8_to_bit_vec(d, cfg, &x[0])),
        ("UInt16.toBitVec", 1) => r!(eval_uint16_to_bit_vec(d, cfg, &x[0])),
        ("UInt32.toBitVec", 1) => r!(eval_uint32_to_bit_vec(d, cfg, &x[0])),
        ("UInt64.toBitVec", 1) => r!(eval_uint64_to_bit_vec(d, cfg, &x[0])),
        ("Fin.succ", 2) => r!(eval_fin_unary(
            d,
            |n, v| (n.add(&Nat::small(1)), v.add(&Nat::small(1))),
            &x[1]
        )),
        ("Fin.castSucc", 2) => r!(eval_fin_unary(
            d,
            |n, v| (n.add(&Nat::small(1)), v.clone()),
            &x[1]
        )),
        ("Fin.rev", 2) => r!(eval_fin_unary(
            d,
            |n, v| (n.clone(), n.sub(&v.add(&Nat::small(1)))),
            &x[1]
        )),
        ("Fin.last", 1) => r!(eval_fin_last(d, &x[0])),
        ("Fin.val", 2) => r!(eval_fin_val(d, &x[1])),
        ("Fin.pred", 3) => r!(eval_fin_predecessor(d, &x[1])),
        ("Fin.castAdd", 3) => r!(eval_fin_cast_add(d, &x[1], &x[2])),
        ("Fin.addNat", 3) => r!(eval_fin_add_nat(d, &x[1], &x[2])),
        ("Fin.natAdd", 3) => r!(eval_fin_nat_add(d, &x[1], &x[2])),
        ("Fin.castLT", 4) => r!(eval_fin_cast_lt(d, &x[0], &x[2])),
        ("Fin.castLE", 4) => r!(eval_fin_cast_le(d, &x[1], &x[3])),
        ("Fin.subNat", 4) => r!(eval_fin_sub_nat(d, &x[1], &x[2])),
        ("Fin.mk", 3) => r!(eval_fin_of_nat(d, &x[0], &x[1])),
        ("Fin.ofNat", 3) => r!(eval_fin_of_nat(d, &x[0], &x[2])),
        ("OfNat.ofNat", 3) => r!(eval_fin_lit(d, &e, &x[0], &x[1])),
        ("Char.ofNat", 1) => r!(eval_char_of_nat(d, &x[0])),
        ("Char.toNat" | "Char.val" | "Char.toLower" | "Char.toUpper", 1) => {
            let Some(c) = get_char_value(&x[0]) else {
                r!(Ok(rfl()))
            };
            r!(match head.as_str() {
                "Char.toNat" => step_val(d, &Val::Nat(Nat::from_u64(c as u64))),
                "Char.val" => step_val(d, &Val::U32(c)),
                "Char.toLower" => step_expr(d, char_expr(char_lower(c)), c0(CHAR.get())),
                _ => step_expr(d, char_expr(char_upper(c)), c0(CHAR.get())),
            })
        }
        ("Char.isWhitespace", 1) => r!(eval_char_pred(
            d,
            |c| c == 32 || c == 9 || c == 13 || c == 10,
            &x[0]
        )),
        ("Char.isUpper", 1) => r!(eval_char_pred(d, char_is_upper, &x[0])),
        ("Char.isLower", 1) => r!(eval_char_pred(d, char_is_lower, &x[0])),
        ("Char.isAlpha", 1) => r!(eval_char_pred(
            d,
            |c| char_is_upper(c) || char_is_lower(c),
            &x[0]
        )),
        ("Char.isDigit", 1) => r!(eval_char_pred(d, char_is_digit, &x[0])),
        ("Char.isAlphanum", 1) => r!(eval_char_pred(
            d,
            |c| char_is_upper(c) || char_is_lower(c) || char_is_digit(c),
            &x[0]
        )),
        ("ToString.toString", 3) => r!(eval_to_string(d, &x[0], &x[2])),
        ("String.push", 2) => r!(eval_string_push(d, &x[0], &x[1])),
        ("String.singleton", 1) => {
            let Some(c) = get_char_value(&x[0]) else {
                r!(Ok(rfl()))
            };
            let s = crate::data::vocab::expr::mk_str_lit(LString::new(&char_string(c)));
            r!(step_expr(d, s, c0(STRING.get())))
        }
        ("Int.toNat" | "Int.natAbs", 1) => {
            let Some(i) = get_int_value(&x[0]) else {
                r!(Ok(rfl()))
            };
            let v = if head == "Int.toNat" {
                i.to_nat()
            } else {
                i.nat_abs()
            };
            r!(step_val(d, &Val::Nat(v)))
        }
        ("USize.toNat", 1) => r!(eval_usize_to_nat(d, &x[0])),
        ("UInt8.toNat" | "UInt16.toNat" | "UInt32.toNat" | "UInt64.toNat", 1) => {
            let ty = match head.as_str() {
                "UInt8.toNat" => U8,
                "UInt16.toNat" => U16,
                "UInt32.toNat" => U32,
                _ => U64,
            };
            let Some(v) = get_val(ty, &x[0]) else {
                r!(Ok(rfl()))
            };
            let n = match v {
                Val::U8(a) => a as u64,
                Val::U16(a) => a as u64,
                Val::U32(a) => a as u64,
                Val::U64(a) => a,
                _ => 0,
            };
            r!(step_val(d, &Val::Nat(Nat::from_u64(n))))
        }
        _ => {}
    }
    let _ = (nat_ty,);
    Ok(rfl())
}

/// `evalBitVecShiftLeft αExpr a i` (v4.37): the shift evaluated only when `isSafeShiftLeft`.
fn eval_bv_shift_left(
    d: &mut SimpM<'_>,
    cfg: &Cfg,
    alpha: &Expr,
    a: &Expr,
    i: &Expr,
) -> Res<SResult> {
    let Some((n, x)) = bvlit(a) else {
        return Ok(rfl());
    };
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_shift_left(x.to_fin().val(), &i, cfg.max_shift_left())
    {
        return Ok(rfl());
    }
    let r = bvn(bv::shift_left(&n, &x, &i));
    step_bv_alpha(d, cfg, alpha, &n, &r)
}

/// `evalUSizeToNat a` (new in v4.37): `USize.toNat n` for a numeral `n < 2^32`, justified by
/// `USize.toNat_ofNat_of_lt_32` (the kernel cannot evaluate `USize` operations).
fn eval_usize_to_nat(d: &mut SimpM<'_>, a: &Expr) -> Res<SResult> {
    let Some(n) = get_nat_value(a) else {
        return Ok(rfl());
    };
    let size = Nat::from_u64(1u64 << 32);
    if n >= size {
        return Ok(rfl());
    }
    let e = share(sym(d), crate::data::vocab::expr::mk_nat_lit(n))?;
    let bound = crate::data::vocab::expr::mk_nat_lit(size);
    let nm = |s: &str| crate::sym::names::make(s);
    let nat = Expr::r#const(nm("Nat"), lvls(&[]));
    let lt = crate::data::vocab::expr::mk_app4(
        Expr::r#const(nm("LT.lt"), lvls(&[Level::zero()])),
        nat.clone(),
        Expr::r#const(nm("instLTNat"), lvls(&[])),
        e.clone(),
        bound.clone(),
    );
    let refl_true = crate::data::vocab::expr::mk_app2(
        Expr::r#const(nm("Eq.refl"), lvls(&[Level::succ(Level::zero())])),
        Expr::r#const(nm("Bool"), lvls(&[])),
        Expr::r#const(nm("Bool.true"), lvls(&[])),
    );
    let h = crate::data::vocab::expr::mk_app3(
        Expr::r#const(nm("of_decide_eq_true"), lvls(&[])),
        lt,
        crate::data::vocab::expr::mk_app2(
            Expr::r#const(nm("Nat.decLt"), lvls(&[])),
            e.clone(),
            bound,
        ),
        refl_true,
    );
    let proof = crate::data::vocab::expr::mk_app2(
        Expr::r#const(nm("USize.toNat_ofNat_of_lt_32"), lvls(&[])),
        e.clone(),
        h,
    );
    Ok(done(e, proof))
}

/// `evalBitVecAppend a b`.
fn eval_bv_append(d: &mut SimpM<'_>, cfg: &Cfg, a: &Expr, b: &Expr) -> Res<SResult> {
    let (Some((n, x)), Some((m, y))) = (bvlit(a), bvlit(b)) else {
        return Ok(rfl());
    };
    if !crate::sym::d_simp::eval_ground::safe_width(&n.add(&m)) {
        return Ok(rfl());
    }
    let v = bvn(bv::append(&n, &m, &x, &y));
    step_bv(d, cfg, &n.add(&m), &v)
}

/// `evalBitVecOfNat n a`.
fn eval_bv_of_nat(d: &mut SimpM<'_>, cfg: &Cfg, n: &Expr, a: &Expr) -> Res<SResult> {
    let Some(av) = get_nat_value(a) else {
        return Ok(rfl());
    };
    let bv_of_nat = cfg.bit_vec_of_nat();
    if get_nat_value(n).is_some() && bv_of_nat {
        return Ok(rfl());
    }
    if let Some(nv) = eval_nat(d, n)? {
        if !crate::sym::d_simp::eval_ground::safe_width(&nv) {
            return Ok(rfl());
        }
        let v = bvn(slean_init::core_data::init::prelude::bit_vec_of_nat(
            &nv, &av,
        ));
        return step_bv(d, cfg, &nv, &v);
    }
    if bv_of_nat {
        return Ok(rfl());
    }
    let v = crate::data::vocab::expr::mk_raw_nat_lit(av);
    let ty = mk_bit_vec_type(n);
    let inst = Expr::app(
        Expr::app(c0(BITVEC_INST_OF_NAT.get()), n.clone()),
        v.clone(),
    );
    let z = Expr::r#const(OF_NAT.get().clone(), lvls(&[Level::zero()]));
    let r = share(
        sym(d),
        Expr::app(Expr::app(Expr::app(z, ty.clone()), v), inst),
    )?;
    Ok(done(r.clone(), refl(ty, &r)))
}

/// `evalGround config e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.evalGround", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_eval_ground(d: &mut SimpM<'_>, config: &EvalStepConfig, e: &Expr) -> Res<SResult> {
    eval_ground_core(d, config, e.clone())
}

/// `evalGroundCore._redArg e config` (private; the simproc `evalGround config` that compiled or
/// interpreted code builds inline calls it, as in `post := Sym.Simp.evalGround >> rewrite`). The
/// compiled form keeps only Sym's, Meta's and Core's slots: `evalGroundCore` reads no Simp
/// methods, context or state, so [`eval_ground_core`] runs over Simp layers built empty.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.EvalGround.0.Lean.Meta.Sym.Simp.evalGroundCore._redArg",
    via = "Lean.Meta.Sym.SymM",
    boxed
)]
pub fn entry_eval_ground_core_red(
    s: &mut lean_types::monad::SymM<'_>,
    e: &lean_obj::Obj,
    config: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_types::lean::meta::sym::simp::simp_m::{Config, Methods};
    let config = <EvalStepConfig as lean_obj::Value>::cast_ref(config);
    let methods = Methods::from_obj(
        crate::sym::simp::simp_m::lean_consts::c_l_lean_meta_sym_simp_instinhabitedmethods(),
    );
    let simp_config = Config::mk(Nat::from_u64(100_000), Nat::from_u64(2));
    crate::sym::simp::simp_m::simp_m_run_prime(s, &methods, simp_config, |d| {
        eval_ground_core(d, config, <Expr as lean_obj::Value>::cast_ref(e).clone())
    })
    .map(lean_obj::Value::into_obj)
}

/// The dotted string of a name of string components (`None` with a numeric one).
fn name_string(n: &Name) -> Option<String> {
    use lean_types::init::prelude::NameView;
    let mut parts = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Num { .. } => return None,
        };
        cur = next;
    }
    parts.reverse();
    Some(parts.join("."))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Simp.commandDeclare_eval_bin__", module = "Lean.Meta.Sym.Simp.EvalGround")] pub c_l_lean_meta_sym_simp_commanddeclare_eval_bin "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_18();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_0 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_1 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_1" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_10 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_10" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_11 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_11" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_10();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_12 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_12" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_11();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_13 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_13" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_9();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_14 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_14" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_15 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_15" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_14();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_16 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_16" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_15();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_17 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_17" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_13();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_18 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_18" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_17();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_5();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_2 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_2" = {
        let x_1 = s("Sym");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_3 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_3" = {
        let x_1 = s("Simp");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_4 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_4" = {
        let x_1 = s("commandDeclare_eval_bin__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_5 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_4();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_6 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_6" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_7" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_8 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_8" = {
        let x_1 = s("declare_eval_bin");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_9 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin__._closed_9" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_8();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__", module = "Lean.Meta.Sym.Simp.EvalGround")] pub c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_0 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_0" = {
        let x_1 = s("commandDeclare_eval_bin_bitwise__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_1 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_0();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_2 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_2" = {
        let x_1 = s("declare_eval_bin_bitwise");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_3 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_4 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_4" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_3();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_5 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_4();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_6 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bitwise__._closed_6" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_5();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bitwise_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__", module = "Lean.Meta.Sym.Simp.EvalGround")] pub c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_0 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_0" = {
        let x_1 = s("commandDeclare_eval_bin_bool_pred__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_1 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_0();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_2 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_2" = {
        let x_1 = s("declare_eval_bin_bool_pred");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_3 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_4 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_4" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_3();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_5 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_4();
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_6 "Lean.Meta.Sym.Simp.commandDeclare_eval_bin_bool_pred__._closed_6" = {
        let x_1 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_5();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_simp_commanddeclare_eval_bin_bool_pred_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}

#[cfg(test)]
mod tests {
    use super::is_ground_op;

    /// spec 036 FR4: the filter in front of the evaluator lets through every operation the
    /// evaluator has an arm for. (`USize.toNat`, new in Lean v4.37, had the arm alone.)
    #[test]
    fn the_filter_knows_every_ground_operation() {
        let src = include_str!("eval_ground.rs");
        let from = src.find("\npub fn eval_ground_core(").unwrap();
        let body = &src[from..from + src[from..].find("\n}\n").unwrap()];
        let mut arms = 0;
        for arm in body.split("\n        (\"").skip(1) {
            let pattern = &arm[..arm.find(") =>").unwrap()];
            let (names, k) = pattern.rsplit_once(", ").unwrap();
            let k = k.trim().parse().unwrap();
            for name in names.split('|') {
                let name = name.trim().trim_matches('"');
                let (parent, leaf) = name.rsplit_once('.').unwrap_or(("", name));
                assert!(is_ground_op(parent, leaf, k), "{name} of {k} arguments");
                arms += 1;
            }
        }
        assert!(arms > 100, "{arms} arms read");
        assert!(!is_ground_op("Nat", "add", 2));
    }
}

//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): what `declare_sint_simprocs` generates for `Int8`,
//! `Int16`, `Int32` and `Int64` (literal folding with two's-complement wrapping), and
//! `ISize.reduceToNatClampNeg`. Values are kept sign-extended in an `i64`. `reduceNeg`, `reduceEq`,
//! `reduceNe`, `reduceBEq`, `reduceBNe` and `isValue` stay compiled: the macro declares them with
//! hygienic names.

use super::util::eval_prop_step;
use super::*;
use lean_obj::Int;
use lean_obj::closure::Closure;
use lean_types::lean::to_expr::ToExprApi as _;

crate::static_name! {
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HAND = "HAnd.hAnd";
    N_HOR = "HOr.hOr";
    N_HXOR = "HXor.hXor";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_COMPLEMENT = "Complement.complement";
    N_NEG = "Neg.neg";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    T_INT8 = "Int8";
    T_INT8_OF_NAT = "Int8.ofNat";
    T_INT8_OF_INT = "Int8.ofInt";
    T_INT8_OF_INT_LE = "Int8.ofIntLE";
    T_INT8_TO_INT = "Int8.toInt";
    T_INT8_TO_NAT_CLAMP_NEG = "Int8.toNatClampNeg";
    T_INT16 = "Int16";
    T_INT16_OF_NAT = "Int16.ofNat";
    T_INT16_OF_INT = "Int16.ofInt";
    T_INT16_OF_INT_LE = "Int16.ofIntLE";
    T_INT16_TO_INT = "Int16.toInt";
    T_INT16_TO_NAT_CLAMP_NEG = "Int16.toNatClampNeg";
    T_INT32 = "Int32";
    T_INT32_OF_NAT = "Int32.ofNat";
    T_INT32_OF_INT = "Int32.ofInt";
    T_INT32_OF_INT_LE = "Int32.ofIntLE";
    T_INT32_TO_INT = "Int32.toInt";
    T_INT32_TO_NAT_CLAMP_NEG = "Int32.toNatClampNeg";
    T_INT64 = "Int64";
    T_INT64_OF_NAT = "Int64.ofNat";
    T_INT64_OF_INT = "Int64.ofInt";
    T_INT64_OF_INT_LE = "Int64.ofIntLE";
    T_INT64_TO_INT = "Int64.toInt";
    T_INT64_TO_NAT_CLAMP_NEG = "Int64.toNatClampNeg";
    N_ISIZE = "ISize";
    N_ISIZE_TO_NAT_CLAMP_NEG = "ISize.toNatClampNeg";
    N_ISIZE_OF_NAT_OF_LT = "ISize.toNatClampNeg_ofNat_of_lt";
    N_ISIZE_NEG_OF_NAT_OF_LE = "ISize.toNatClampNeg_neg_ofNat_of_le";
    N_ISIZE_TO_INT = "ISize.toInt";
    N_ISIZE_TO_INT_OF_NAT_OF_LT = "ISize.toInt_ofNat_of_lt";
    N_ISIZE_TO_INT_NEG_OF_NAT_OF_LE = "ISize.toInt_neg_ofNat_of_le";
}

/// One of the fixed-width signed types.
#[derive(Clone, Copy)]
pub(super) struct Ty {
    bits: u32,
    type_name: &'static lean_obj::LeanLazy<Name>,
    of_nat: &'static lean_obj::LeanLazy<Name>,
    of_int: &'static lean_obj::LeanLazy<Name>,
    of_int_le: &'static lean_obj::LeanLazy<Name>,
    to_int: &'static lean_obj::LeanLazy<Name>,
    to_nat_clamp_neg: &'static lean_obj::LeanLazy<Name>,
}

pub(super) static INT8: Ty = Ty {
    bits: 8,
    type_name: &T_INT8,
    of_nat: &T_INT8_OF_NAT,
    of_int: &T_INT8_OF_INT,
    of_int_le: &T_INT8_OF_INT_LE,
    to_int: &T_INT8_TO_INT,
    to_nat_clamp_neg: &T_INT8_TO_NAT_CLAMP_NEG,
};
pub(super) static INT16: Ty = Ty {
    bits: 16,
    type_name: &T_INT16,
    of_nat: &T_INT16_OF_NAT,
    of_int: &T_INT16_OF_INT,
    of_int_le: &T_INT16_OF_INT_LE,
    to_int: &T_INT16_TO_INT,
    to_nat_clamp_neg: &T_INT16_TO_NAT_CLAMP_NEG,
};
pub(super) static INT32: Ty = Ty {
    bits: 32,
    type_name: &T_INT32,
    of_nat: &T_INT32_OF_NAT,
    of_int: &T_INT32_OF_INT,
    of_int_le: &T_INT32_OF_INT_LE,
    to_int: &T_INT32_TO_INT,
    to_nat_clamp_neg: &T_INT32_TO_NAT_CLAMP_NEG,
};
pub(super) static INT64: Ty = Ty {
    bits: 64,
    type_name: &T_INT64,
    of_nat: &T_INT64_OF_NAT,
    of_int: &T_INT64_OF_INT,
    of_int_le: &T_INT64_OF_INT_LE,
    to_int: &T_INT64_TO_INT,
    to_nat_clamp_neg: &T_INT64_TO_NAT_CLAMP_NEG,
};

/// The low 64 bits of `i` in two's complement.
fn int_low_u64(i: &Int) -> u64 {
    if let Some(v) = i.to_i64() {
        return v as u64;
    }
    match i.parts() {
        Some((neg, mag)) => {
            let l = mag.first().copied().unwrap_or(0);
            if neg { (!l).wrapping_add(1) } else { l }
        }
        None => 0,
    }
}

impl Ty {
    /// The low `bits` bits of `v`, sign-extended.
    fn trunc(self, v: i64) -> i64 {
        let s = 64 - self.bits;
        (v << s) >> s
    }
    fn of_nat_val(self, n: &Nat) -> i64 {
        self.trunc(super::uint::nat_low_u64(n) as i64)
    }
    fn of_int_val(self, i: &Int) -> i64 {
        self.trunc(int_low_u64(i) as i64)
    }
    /// `toExpr v` through the compiled `ToExpr` instance of the type.
    fn to_expr(self, v: i64) -> Expr {
        let (inst, arg) = match self.bits {
            8 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT8
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u8).into_obj(),
            ),
            16 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT16
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u16).into_obj(),
            ),
            32 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT32
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u32).into_obj(),
            ),
            _ => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT64
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u64).into_obj(),
            ),
        };
        Expr::from_obj(Closure::from_obj(inst).apply1(arg))
    }
}

/// `fromExpr e`: a literal `OfNat.ofNat n` (as `T.ofNat n`) or its negation (as `T.ofInt (-n)`).
fn from_expr(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Option<i64>> {
    if let Some((n, _)) =
        crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), e, ty.type_name.get())?
    {
        return Ok(Some(ty.of_nat_val(&n)));
    }
    let Some(args) = let_expr_m(m, e, N_NEG.get(), 3) else {
        return Ok(None);
    };
    let Some((n, _)) =
        crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &args[2], ty.type_name.get())?
    else {
        return Ok(None);
    };
    Ok(Some(ty.of_int_val(&Int::of_nat(&n).neg())))
}

fn bin_args(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    arity: usize,
) -> R<Option<(i64, i64)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(a) = from_expr(m, ty, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(b) = from_expr(m, ty, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((a, b)))
}

fn reduce_bin(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    op: impl Fn(i64, i64) -> i64,
) -> R<TransformStep> {
    Ok(match bin_args(m, ty, e, decl, 6)? {
        Some((a, b)) => TransformStep::done(ty.to_expr(ty.trunc(op(a, b)))),
        None => dcontinue(),
    })
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(i64, i64) -> bool,
) -> R<Step> {
    match bin_args(m, ty, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(a, b)),
        None => Ok(scontinue()),
    }
}

/// `BitVec.sdiv`: truncating, zero when dividing by zero (`MIN / -1` wraps to `MIN`).
fn sdiv(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { a.wrapping_div(b) }
}

/// `BitVec.srem`: the sign of the dividend, the dividend when dividing by zero.
fn srem(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { a.wrapping_rem(b) }
}

pub(super) fn reduce_add(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HADD.get(), |a, b| a.wrapping_add(b))
}
pub(super) fn reduce_mul(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HMUL.get(), |a, b| a.wrapping_mul(b))
}
pub(super) fn reduce_sub(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HSUB.get(), |a, b| a.wrapping_sub(b))
}
pub(super) fn reduce_div(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HDIV.get(), sdiv)
}
pub(super) fn reduce_mod(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HMOD.get(), srem)
}

pub(super) fn reduce_and(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HAND.get(), |a, b| a & b)
}
pub(super) fn reduce_or(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HOR.get(), |a, b| a | b)
}
pub(super) fn reduce_xor(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(m, ty, e, N_HXOR.get(), |a, b| a ^ b)
}
pub(super) fn reduce_shift_left(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    // `a <<< (b.toBitVec.smod bits)`: the shift is `b mod bits`, non-negative.
    let bits = i64::from(ty.bits);
    reduce_bin(m, ty, e, N_HSHL.get(), move |a, b| {
        ((a as u64) << b.rem_euclid(bits)) as i64
    })
}
pub(super) fn reduce_shift_right(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    // `sshiftRight' a (b.toBitVec.smod bits)`: arithmetic.
    let bits = i64::from(ty.bits);
    reduce_bin(m, ty, e, N_HSHR.get(), move |a, b| a >> b.rem_euclid(bits))
}
pub(super) fn reduce_not(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    let Some(args) = let_expr_m(m, e, N_COMPLEMENT.get(), 3) else {
        return Ok(dcontinue());
    };
    let Some(n) = from_expr(m, ty, &args[2])? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.trunc(!n))))
}

pub(super) fn reduce_lt(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_LT.get(), 4, |a, b| a < b)
}
pub(super) fn reduce_le(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_LE.get(), 4, |a, b| a <= b)
}
pub(super) fn reduce_gt(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_GT.get(), 4, |a, b| a > b)
}
pub(super) fn reduce_ge(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_GE.get(), 4, |a, b| a >= b)
}
pub(super) fn reduce_of_int_le(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.of_int_le.get(), 3) {
        return Ok(dcontinue());
    }
    let first = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
        &crate::data::vocab::expr::app_fn_bang(e),
    ));
    let Some(v) = crate::meta::lit_values::get_int_value_q(m.meta_m(), &first)? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_int_val(&v))))
}
pub(super) fn reduce_of_nat(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.of_nat.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = super::nat::from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_nat_val(&v))))
}
pub(super) fn reduce_of_int(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.of_int.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = crate::meta::lit_values::get_int_value_q(
        m.meta_m(),
        &crate::data::vocab::expr::app_arg_bang(e),
    )?
    else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_int_val(&v))))
}
pub(super) fn reduce_to_int(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.to_int.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = from_expr(m, ty, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(super::int::to_expr(&Int::from_i64(v))))
}
pub(super) fn reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.to_nat_clamp_neg.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = from_expr(m, ty, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
        Nat::from_u64(v.max(0) as u64),
    )))
}

/// The compiled entries: `T.reduce…` for each width, as the macro generates them.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HAdd.hAdd:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HMul.hMul:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HSub.hSub:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HDiv.hDiv:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HMod.hMod:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, INT8, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, SInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HAnd.hAnd:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HOr.hOr:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HXor.hXor:6 c:Int8:0 c:Int8:0 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:Complement.complement:3 c:Int8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, INT8, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:LT.lt:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, INT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:LE.le:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, INT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:LT.lt:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, INT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:LE.le:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, INT8, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceOfIntLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:Int8.ofIntLE:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceOfIntLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_of_int_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int_le(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:Int8.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceOfInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:130",
        keys = "c:Int8.ofInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceOfInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_of_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:163",
        keys = "c:Int8.toInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_to_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_int(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceToNatClampNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:145",
        keys = "c:Int8.toNatClampNeg:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceToNatClampNeg", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int8_reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat_clamp_neg(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HAdd.hAdd:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HMul.hMul:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HSub.hSub:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HDiv.hDiv:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HMod.hMod:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, INT16, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, SInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HAnd.hAnd:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HOr.hOr:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HXor.hXor:6 c:Int16:0 c:Int16:0 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:Complement.complement:3 c:Int16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, INT16, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:LT.lt:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, INT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:LE.le:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, INT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:LT.lt:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, INT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:LE.le:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, INT16, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceOfIntLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:Int16.ofIntLE:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceOfIntLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_of_int_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int_le(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:Int16.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceOfInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:132",
        keys = "c:Int16.ofInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceOfInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_of_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:163",
        keys = "c:Int16.toInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_to_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_int(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceToNatClampNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:145",
        keys = "c:Int16.toNatClampNeg:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceToNatClampNeg", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int16_reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat_clamp_neg(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HAdd.hAdd:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HMul.hMul:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HSub.hSub:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HDiv.hDiv:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HMod.hMod:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, INT32, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, SInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HAnd.hAnd:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HOr.hOr:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HXor.hXor:6 c:Int32:0 c:Int32:0 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:Complement.complement:3 c:Int32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, INT32, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:LT.lt:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, INT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:LE.le:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, INT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:LT.lt:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, INT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:LE.le:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, INT32, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceOfIntLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:Int32.ofIntLE:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceOfIntLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_of_int_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int_le(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:Int32.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceOfInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:134",
        keys = "c:Int32.ofInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceOfInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_of_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:163",
        keys = "c:Int32.toInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_to_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_int(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceToNatClampNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:145",
        keys = "c:Int32.toNatClampNeg:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceToNatClampNeg", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int32_reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat_clamp_neg(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HAdd.hAdd:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HMul.hMul:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HSub.hSub:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HDiv.hDiv:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HMod.hMod:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, INT64, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, SInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HAnd.hAnd:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HOr.hOr:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HXor.hXor:6 c:Int64:0 c:Int64:0 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:Complement.complement:3 c:Int64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, INT64, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:LT.lt:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, INT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:LE.le:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, INT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:LT.lt:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, INT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:LE.le:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, INT64, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceOfIntLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:Int64.ofIntLE:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceOfIntLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_of_int_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int_le(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:Int64.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceOfInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:136",
        keys = "c:Int64.ofInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceOfInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_of_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_int(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:163",
        keys = "c:Int64.toInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_to_int(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_int(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceToNatClampNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:145",
        keys = "c:Int64.toNatClampNeg:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceToNatClampNeg", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn int64_reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat_clamp_neg(m, INT64, e)
    }

    /// `ISize.reduceToNatClampNeg`.
    #[lean_obj::builtin_simproc(
        decl = "ISize.reduceToNatClampNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:145",
        keys = "c:ISize.toNatClampNeg:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("ISize.reduceToNatClampNeg", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn isize_reduce_to_nat_clamp_neg(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = let_expr_m(m, &e, N_ISIZE_TO_NAT_CLAMP_NEG.get(), 1) else {
            return Ok(scontinue());
        };
        let x = args[0].clone();
        let bound = Nat::from_u64(1u64 << 31);
        if let Some((n, _)) =
            crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &x, N_ISIZE.get())?
        {
            if n >= bound {
                return Ok(scontinue());
            }
            let e = crate::data::vocab::expr::mk_nat_lit(n);
            let lt = crate::meta::app_builder::mk_lt_rel(
                m.meta_m(),
                e.clone(),
                crate::data::vocab::expr::mk_nat_lit(bound),
            )?;
            let p = crate::meta::app_builder::mk_decide_proof(m.meta_m(), lt)?;
            let p = Expr::app(
                Expr::app(mk_const(N_ISIZE_OF_NAT_OF_LT.get()), e.clone()),
                p,
            );
            return Ok(Step::done(mk_result(e, Some(p), true)));
        }
        let Some(nargs) = let_expr_m(m, &x, N_NEG.get(), 3) else {
            return Ok(scontinue());
        };
        let Some((n, _)) =
            crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &nargs[2], N_ISIZE.get())?
        else {
            return Ok(scontinue());
        };
        if n > bound {
            return Ok(scontinue());
        }
        let e = crate::data::vocab::expr::mk_nat_lit(n);
        let le = crate::meta::app_builder::mk_le_rel(
            m.meta_m(),
            e.clone(),
            crate::data::vocab::expr::mk_nat_lit(bound),
        )?;
        let p = crate::meta::app_builder::mk_decide_proof(m.meta_m(), le)?;
        let p = Expr::app(Expr::app(mk_const(N_ISIZE_NEG_OF_NAT_OF_LE.get()), e), p);
        Ok(Step::done(mk_result(
            crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
            Some(p),
            true,
        )))
    }
    /// `ISize.reduceToInt` (the simproc with proofs, `BuiltinSimprocs/SInt.lean`): a literal
    /// below `2 ^ 31`, or the negation of one at most `2 ^ 31`, by `decide`.
    #[lean_obj::builtin_simproc(
        decl = "ISize.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:163",
        keys = "c:ISize.toInt:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("ISize.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn isize_reduce_to_int(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = let_expr_m(m, &e, N_ISIZE_TO_INT.get(), 1) else {
            return Ok(scontinue());
        };
        let x = args[0].clone();
        let bound = Nat::from_u64(1u64 << 31);
        if let Some((n, _)) =
            crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &x, N_ISIZE.get())?
        {
            if n >= bound {
                return Ok(scontinue());
            }
            let e = crate::data::vocab::expr::mk_nat_lit(n.clone());
            let lt = crate::meta::app_builder::mk_lt_rel(
                m.meta_m(),
                e.clone(),
                crate::data::vocab::expr::mk_nat_lit(bound),
            )?;
            let p = crate::meta::app_builder::mk_decide_proof(m.meta_m(), lt)?;
            let p = Expr::app(Expr::app(mk_const(N_ISIZE_TO_INT_OF_NAT_OF_LT.get()), e), p);
            let v = super::super::int::to_expr(&lean_obj::Int::of_nat(&n));
            return Ok(Step::done(mk_result(v, Some(p), true)));
        }
        let Some(nargs) = let_expr_m(m, &x, N_NEG.get(), 3) else {
            return Ok(scontinue());
        };
        let Some((n, _)) =
            crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &nargs[2], N_ISIZE.get())?
        else {
            return Ok(scontinue());
        };
        if n > bound {
            return Ok(scontinue());
        }
        let e = crate::data::vocab::expr::mk_nat_lit(n.clone());
        let le = crate::meta::app_builder::mk_le_rel(
            m.meta_m(),
            e.clone(),
            crate::data::vocab::expr::mk_nat_lit(bound),
        )?;
        let p = crate::meta::app_builder::mk_decide_proof(m.meta_m(), le)?;
        let p = Expr::app(
            Expr::app(mk_const(N_ISIZE_TO_INT_NEG_OF_NAT_OF_LE.get()), e),
            p,
        );
        let v = super::super::int::to_expr(&lean_obj::Int::of_nat(&n).neg());
        Ok(Step::done(mk_result(v, Some(p), true)))
    }
}

/// `Lean.commandDeclare_sint_simprocs_`: the syntax of `declare_sint_simprocs typeName`.
#[lean_obj::lean_export(
    "Lean.commandDeclare_sint_simprocs_",
    module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt"
)]
pub fn command_declare_sint_simprocs() -> lean_types::init::prelude::ParserDescr {
    // The simprocs v4.36 added to the macro (`reduceAnd` … `reduceNot`) are registered under
    // `slean_version::if_ge_4_36!` (spec 036 FR5); the syntax is the same on every version.
    static S: lean_obj::LeanLazy<lean_types::init::prelude::ParserDescr> =
        lean_obj::LeanLazy::new(|| {
            super::declare_simprocs_syntax("commandDeclare_sint_simprocs_", "declare_sint_simprocs")
        });
    S.get().clone()
}

// --- the simprocs `declare_sint_simprocs` declares under hygienic names -----------------------

crate::static_name! {
    N_OF_NAT_OF_NAT = "OfNat.ofNat";
}

/// `reduceBoolPred declName arity op e` (the macro's private helper).
fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(i64, i64) -> bool,
) -> R<TransformStep> {
    Ok(match bin_args(m, ty, e, decl, arity)? {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(a, b))),
        None => dcontinue(),
    })
}

/// `reduceEq` (`(_ : T) = _`): `reduceBinPred ``Eq 3 (. = .)`.
fn reduce_eq(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_EQ.get(), 3, |a, b| a == b)
}

/// `reduceNe` (`(_ : T) ≠ _`): `reduceBinPred ``Ne 3 (. ≠ .)`.
fn reduce_ne(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Step> {
    reduce_bin_pred(m, ty, e, N_NE.get(), 3, |a, b| a != b)
}

/// `reduceBEq` (`(_ : T) == _`): `reduceBoolPred ``BEq.beq 4 (. == .)`.
fn reduce_beq(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bool_pred(m, ty, e, N_BEQ.get(), 4, |a, b| a == b)
}

/// `reduceBNe` (`(_ : T) != _`): `reduceBoolPred ``bne 4 (. != .)`.
fn reduce_bne(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bool_pred(m, ty, e, N_BNE.get(), 4, |a, b| a != b)
}

/// `reduceNeg` (`(- _ : T)`): a negated literal stays (`.done`, so `ground := true` does not unfold
/// `Neg.neg`); otherwise the negation (two's complement) of a value `fromExpr` reads.
fn reduce_neg(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    let Some(args) = let_expr_m(m, e, N_NEG.get(), 3) else {
        return Ok(dcontinue());
    };
    let arg = &args[2];
    if is_app_of_arity(arg, N_OF_NAT_OF_NAT.get(), 3) {
        return Ok(TransformStep::done(e.clone()));
    }
    let Some(v) = from_expr(m, ty, arg)? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.trunc(v.wrapping_neg()))))
}

/// `isValue` (`[seval]`): `.done` for a literal `OfNat.ofNat _ _ _`, so the symbolic evaluator does
/// not unfold it.
fn is_value(e: Expr) -> TransformStep {
    if is_app_of_arity(&e, N_OF_NAT_OF_NAT.get(), 3) {
        TransformStep::done(e)
    } else {
        dcontinue()
    }
}

/// Entries of the hygienic simprocs (`Int8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.…`).
pub mod hyg_exports {
    use super::*;

    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:82",
        keys = "c:Eq:3 c:Int8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, INT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int8.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:83",
        keys = "c:Not:1 c:Eq:3 c:Int8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, INT8, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:84",
        keys = "c:BEq.beq:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:85",
        keys = "c:bne:4 c:Int8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, INT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:53",
        keys = "c:Neg.neg:3 c:Int8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int8.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_neg(m, INT8, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int8.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:118",
        keys = "c:OfNat.ofNat:3 c:Int8:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int8.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.2990342300._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int8_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:82",
        keys = "c:Eq:3 c:Int16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, INT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int16.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:83",
        keys = "c:Not:1 c:Eq:3 c:Int16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, INT16, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:84",
        keys = "c:BEq.beq:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:85",
        keys = "c:bne:4 c:Int16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, INT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:53",
        keys = "c:Neg.neg:3 c:Int16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int16.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_neg(m, INT16, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int16.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:118",
        keys = "c:OfNat.ofNat:3 c:Int16:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int16.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.1259268813._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int16_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:82",
        keys = "c:Eq:3 c:Int32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, INT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int32.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:83",
        keys = "c:Not:1 c:Eq:3 c:Int32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, INT32, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:84",
        keys = "c:BEq.beq:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:85",
        keys = "c:bne:4 c:Int32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, INT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:53",
        keys = "c:Neg.neg:3 c:Int32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int32.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_neg(m, INT32, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int32.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:118",
        keys = "c:OfNat.ofNat:3 c:Int32:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int32.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.3685453738._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int32_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:82",
        keys = "c:Eq:3 c:Int64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, INT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int64.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:83",
        keys = "c:Not:1 c:Eq:3 c:Int64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, INT64, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:84",
        keys = "c:BEq.beq:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:85",
        keys = "c:bne:4 c:Int64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, INT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:53",
        keys = "c:Neg.neg:3 c:Int64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int64.reduceNeg._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_neg(m, INT64, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int64.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/SInt.lean:118",
        keys = "c:OfNat.ofNat:3 c:Int64:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int64.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.SInt.922157756._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn int64_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }
}

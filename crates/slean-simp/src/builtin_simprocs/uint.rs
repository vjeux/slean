//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): what `declare_uint_simprocs` generates for `UInt8`,
//! `UInt16`, `UInt32` and `UInt64` (literal folding of arithmetic, bitwise operations, comparisons
//! and conversions), and `USize.reduceToNat`. Values are kept in a `u64` masked to the width.
//! `reduceEq`, `reduceNe`, `reduceBEq`, `reduceBNe` and `isValue` stay compiled: the macro
//! declares them with hygienic names.

use super::util::eval_prop_step;
use super::*;
use lean_obj::closure::Closure;
use lean_types::lean::to_expr::ToExprApi as _;

slean_core::static_name! {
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
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_USIZE = "USize";
    N_USIZE_TO_NAT = "USize.toNat";
    N_USIZE_TO_NAT_OF_NAT_OF_LT_32 = "USize.toNat_ofNat_of_lt_32";
}

/// The low 64 bits of `n`.
pub(super) fn nat_low_u64(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// One of the fixed-width unsigned types.
#[derive(Clone, Copy)]
pub(super) struct Ty {
    bits: u32,
    type_name: &'static lean_obj::LeanLazy<Name>,
    of_nat: &'static lean_obj::LeanLazy<Name>,
    of_nat_lt: &'static lean_obj::LeanLazy<Name>,
    to_nat: &'static lean_obj::LeanLazy<Name>,
}

impl Ty {
    fn mask(self) -> u64 {
        if self.bits == 64 {
            u64::MAX
        } else {
            (1u64 << self.bits) - 1
        }
    }
    fn of_nat_val(self, n: &Nat) -> u64 {
        nat_low_u64(n) & self.mask()
    }
    /// `toExpr v` through the compiled `ToExpr` instance of the type.
    fn to_expr(self, v: u64) -> Expr {
        use lean_calls::lean::to_expr as te;
        let (inst, arg) = match self.bits {
            8 => (
                te::INST_TO_EXPR_U_INT8.get().to_expr().clone(),
                lean_types::Boxed::new(v as u8).into_obj(),
            ),
            16 => (
                te::INST_TO_EXPR_U_INT16.get().to_expr().clone(),
                lean_types::Boxed::new(v as u16).into_obj(),
            ),
            32 => (
                te::INST_TO_EXPR_U_INT32.get().to_expr().clone(),
                lean_types::Boxed::new(v as u32).into_obj(),
            ),
            _ => (
                te::INST_TO_EXPR_U_INT64.get().to_expr().clone(),
                lean_types::Boxed::new(v).into_obj(),
            ),
        };
        Expr::from_obj(Closure::from_obj(inst).apply1(arg))
    }
}

slean_core::static_name! {
    T_UINT8 = "UInt8";
    T_UINT8_OF_NAT = "UInt8.ofNat";
    T_UINT8_OF_NAT_LT = "UInt8.ofNatLT";
    T_UINT8_TO_NAT = "UInt8.toNat";
    T_UINT16 = "UInt16";
    T_UINT16_OF_NAT = "UInt16.ofNat";
    T_UINT16_OF_NAT_LT = "UInt16.ofNatLT";
    T_UINT16_TO_NAT = "UInt16.toNat";
    T_UINT32 = "UInt32";
    T_UINT32_OF_NAT = "UInt32.ofNat";
    T_UINT32_OF_NAT_LT = "UInt32.ofNatLT";
    T_UINT32_TO_NAT = "UInt32.toNat";
    T_UINT64 = "UInt64";
    T_UINT64_OF_NAT = "UInt64.ofNat";
    T_UINT64_OF_NAT_LT = "UInt64.ofNatLT";
    T_UINT64_TO_NAT = "UInt64.toNat";
}

pub(super) static UINT8: Ty = Ty {
    bits: 8,
    type_name: &T_UINT8,
    of_nat: &T_UINT8_OF_NAT,
    of_nat_lt: &T_UINT8_OF_NAT_LT,
    to_nat: &T_UINT8_TO_NAT,
};
pub(super) static UINT16: Ty = Ty {
    bits: 16,
    type_name: &T_UINT16,
    of_nat: &T_UINT16_OF_NAT,
    of_nat_lt: &T_UINT16_OF_NAT_LT,
    to_nat: &T_UINT16_TO_NAT,
};
pub(super) static UINT32: Ty = Ty {
    bits: 32,
    type_name: &T_UINT32,
    of_nat: &T_UINT32_OF_NAT,
    of_nat_lt: &T_UINT32_OF_NAT_LT,
    to_nat: &T_UINT32_TO_NAT,
};
pub(super) static UINT64: Ty = Ty {
    bits: 64,
    type_name: &T_UINT64,
    of_nat: &T_UINT64_OF_NAT,
    of_nat_lt: &T_UINT64_OF_NAT_LT,
    to_nat: &T_UINT64_TO_NAT,
};

/// `fromExpr e`: `getOfNatValue? e T`, as `T.ofNat n`.
fn from_expr(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<Option<u64>> {
    Ok(
        slean_meta::lit_values::get_of_nat_value_q(m.meta_m(), e, ty.type_name.get())?
            .map(|(n, _)| ty.of_nat_val(&n)),
    )
}

fn bin_args(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    arity: usize,
) -> R<Option<(u64, u64)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(a) = from_expr(m, ty, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(b) = from_expr(m, ty, &lc::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((a, b)))
}

/// `reduceBin declName arity op e`.
fn reduce_bin(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    op: impl Fn(u64, u64) -> u64,
) -> R<TransformStep> {
    Ok(match bin_args(m, ty, e, decl, 6)? {
        Some((a, b)) => TransformStep::done(ty.to_expr(op(a, b) & ty.mask())),
        None => dcontinue(),
    })
}

/// `reduceBinPred declName arity op e`.
fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    ty: Ty,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(u64, u64) -> bool,
) -> R<Step> {
    match bin_args(m, ty, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(a, b)),
        None => Ok(scontinue()),
    }
}

/// `reduceBoolPred declName arity op e`.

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
    reduce_bin(
        m,
        ty,
        e,
        N_HDIV.get(),
        |a, b| if b == 0 { 0 } else { a / b },
    )
}
pub(super) fn reduce_mod(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    reduce_bin(
        m,
        ty,
        e,
        N_HMOD.get(),
        |a, b| if b == 0 { a } else { a % b },
    )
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
    let bits = u64::from(ty.bits);
    reduce_bin(m, ty, e, N_HSHL.get(), move |a, b| a << (b % bits))
}
pub(super) fn reduce_shift_right(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    let bits = u64::from(ty.bits);
    reduce_bin(m, ty, e, N_HSHR.get(), move |a, b| a >> (b % bits))
}
pub(super) fn reduce_not(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    let Some(args) = let_expr_m(m, e, N_COMPLEMENT.get(), 3) else {
        return Ok(dcontinue());
    };
    let Some(n) = from_expr(m, ty, &args[2])? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(!n & ty.mask())))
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
pub(super) fn reduce_of_nat_lt(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.of_nat_lt.get(), 2) {
        return Ok(dcontinue());
    }
    let Some(v) = super::nat::from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_nat_val(&v))))
}
pub(super) fn reduce_of_nat(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.of_nat.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = super::nat::from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_nat_val(&v))))
}
pub(super) fn reduce_to_nat(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.to_nat.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = from_expr(m, ty, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(lc::expr::mk_nat_lit(Nat::from_u64(v))))
}

/// The compiled entries: `T.reduce…` for each width, as the macro generates them.
pub mod exports {
    use super::*;

    pub fn uint8_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT8, e)
    }
    pub fn uint8_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT8, e)
    }
    pub fn uint8_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT8, e)
    }
    pub fn uint8_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT8, e)
    }
    pub fn uint8_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT8, e)
    }
    pub fn uint8_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT8, e)
    }
    pub fn uint8_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT8, e)
    }
    pub fn uint8_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT8, e)
    }
    pub fn uint8_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT8, e)
    }
    pub fn uint8_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT8, e)
    }
    pub fn uint8_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT8, &e)
    }
    pub fn uint8_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT8, &e)
    }
    pub fn uint8_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT8, &e)
    }
    pub fn uint8_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT8, &e)
    }
    pub fn uint8_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT8, &e)
    }
    pub fn uint8_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT8, e)
    }
    pub fn uint8_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT8, e)
    }
    pub fn uint8_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT8, e)
    }
    pub fn uint16_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT16, e)
    }
    pub fn uint16_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT16, e)
    }
    pub fn uint16_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT16, e)
    }
    pub fn uint16_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT16, e)
    }
    pub fn uint16_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT16, e)
    }
    pub fn uint16_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT16, e)
    }
    pub fn uint16_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT16, e)
    }
    pub fn uint16_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT16, e)
    }
    pub fn uint16_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT16, e)
    }
    pub fn uint16_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT16, e)
    }
    pub fn uint16_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT16, &e)
    }
    pub fn uint16_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT16, &e)
    }
    pub fn uint16_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT16, &e)
    }
    pub fn uint16_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT16, &e)
    }
    pub fn uint16_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT16, &e)
    }
    pub fn uint16_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT16, e)
    }
    pub fn uint16_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT16, e)
    }
    pub fn uint16_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT16, e)
    }
    pub fn uint32_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT32, e)
    }
    pub fn uint32_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT32, e)
    }
    pub fn uint32_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT32, e)
    }
    pub fn uint32_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT32, e)
    }
    pub fn uint32_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT32, e)
    }
    pub fn uint32_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT32, e)
    }
    pub fn uint32_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT32, e)
    }
    pub fn uint32_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT32, e)
    }
    pub fn uint32_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT32, e)
    }
    pub fn uint32_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT32, e)
    }
    pub fn uint32_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT32, &e)
    }
    pub fn uint32_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT32, &e)
    }
    pub fn uint32_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT32, &e)
    }
    pub fn uint32_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT32, &e)
    }
    pub fn uint32_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT32, &e)
    }
    pub fn uint32_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT32, e)
    }
    pub fn uint32_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT32, e)
    }
    pub fn uint32_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT32, e)
    }
    pub fn uint64_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT64, e)
    }
    pub fn uint64_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT64, e)
    }
    pub fn uint64_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT64, e)
    }
    pub fn uint64_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT64, e)
    }
    pub fn uint64_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT64, e)
    }
    pub fn uint64_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT64, e)
    }
    pub fn uint64_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT64, e)
    }
    pub fn uint64_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT64, e)
    }
    pub fn uint64_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT64, e)
    }
    pub fn uint64_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT64, e)
    }
    pub fn uint64_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT64, &e)
    }
    pub fn uint64_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT64, &e)
    }
    pub fn uint64_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT64, &e)
    }
    pub fn uint64_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT64, &e)
    }
    pub fn uint64_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT64, &e)
    }
    pub fn uint64_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT64, e)
    }
    pub fn uint64_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT64, e)
    }
    pub fn uint64_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT64, e)
    }

    /// `USize.reduceToNat`.
    pub fn usize_reduce_to_nat(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = let_expr_m(m, &e, N_USIZE_TO_NAT.get(), 1) else {
            return Ok(scontinue());
        };
        let Some((n, _)) =
            slean_meta::lit_values::get_of_nat_value_q(m.meta_m(), &args[0], N_USIZE.get())?
        else {
            return Ok(scontinue());
        };
        let size = Nat::from_u64(1u64 << 32);
        if n >= size {
            return Ok(scontinue());
        }
        let e = lc::expr::mk_nat_lit(n);
        let lt = slean_meta::app_builder::mk_lt(m.meta_m(), e.clone(), lc::expr::mk_nat_lit(size))?;
        let p = slean_meta::app_builder::mk_decide_proof(m.meta_m(), lt)?;
        let p = Expr::app(
            Expr::app(mk_const(N_USIZE_TO_NAT_OF_NAT_OF_LT_32.get()), e.clone()),
            p,
        );
        Ok(Step::done(mk_result(e, Some(p), true)))
    }
}

/// `Lean.commandDeclare_uint_simprocs_`: the syntax of `declare_uint_simprocs typeName`.
pub fn command_declare_uint_simprocs() -> lean_types::init::prelude::ParserDescr {
    static S: lean_obj::LeanLazy<lean_types::init::prelude::ParserDescr> =
        lean_obj::LeanLazy::new(|| {
            super::declare_simprocs_syntax("commandDeclare_uint_simprocs_", "declare_uint_simprocs")
        });
    S.get().clone()
}

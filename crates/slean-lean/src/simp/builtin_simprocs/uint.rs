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
        let (inst, arg) = match self.bits {
            8 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT8
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u8).into_obj(),
            ),
            16 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT16
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u16).into_obj(),
            ),
            32 => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT32
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v as u32).into_obj(),
            ),
            _ => (
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT64
                    .get()
                    .to_expr()
                    .clone(),
                lean_types::Boxed::new(v).into_obj(),
            ),
        };
        Expr::from_obj(Closure::from_obj(inst).apply1(arg))
    }
}

crate::static_name! {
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
        crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), e, ty.type_name.get())?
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
    let Some(b) = from_expr(m, ty, &crate::data::vocab::expr::app_arg_bang(e))? else {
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
    let Some(v) = super::nat::from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(ty.to_expr(ty.of_nat_val(&v))))
}
pub(super) fn reduce_to_nat(m: &mut SimpM<'_>, ty: Ty, e: &Expr) -> R<TransformStep> {
    if !is_app_of_arity(e, ty.to_nat.get(), 1) {
        return Ok(dcontinue());
    }
    let Some(v) = from_expr(m, ty, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
        Nat::from_u64(v),
    )))
}

/// The compiled entries: `T.reduce…` for each width, as the macro generates them.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HAdd.hAdd:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HMul.hMul:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HSub.hSub:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HDiv.hDiv:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HMod.hMod:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT8, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, UInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HAnd.hAnd:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HOr.hOr:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HXor.hXor:6 c:UInt8:0 c:UInt8:0 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:HShiftRight.hShiftRight:6 * * c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:Complement.complement:3 c:UInt8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT8, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:LT.lt:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:LE.le:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:LT.lt:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:LE.le:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT8, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceOfNatLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:UInt8.ofNatLT:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceOfNatLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:104",
        keys = "c:UInt8.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:123",
        keys = "c:UInt8.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint8_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HAdd.hAdd:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HMul.hMul:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HSub.hSub:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HDiv.hDiv:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HMod.hMod:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT16, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, UInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HAnd.hAnd:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HOr.hOr:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HXor.hXor:6 c:UInt16:0 c:UInt16:0 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:HShiftRight.hShiftRight:6 * * c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:Complement.complement:3 c:UInt16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT16, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:LT.lt:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:LE.le:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:LT.lt:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:LE.le:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT16, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceOfNatLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:UInt16.ofNatLT:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceOfNatLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:106",
        keys = "c:UInt16.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:123",
        keys = "c:UInt16.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint16_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HAdd.hAdd:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HMul.hMul:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HSub.hSub:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HDiv.hDiv:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HMod.hMod:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT32, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, UInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HAnd.hAnd:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HOr.hOr:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HXor.hXor:6 c:UInt32:0 c:UInt32:0 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:HShiftRight.hShiftRight:6 * * c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:Complement.complement:3 c:UInt32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT32, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:LT.lt:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:LE.le:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:LT.lt:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:LE.le:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT32, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceOfNatLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:UInt32.ofNatLT:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceOfNatLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:108",
        keys = "c:UInt32.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:123",
        keys = "c:UInt32.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint32_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HAdd.hAdd:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_add(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HMul.hMul:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mul(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HSub.hSub:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_sub(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HDiv.hDiv:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_div(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HMod.hMod:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_mod(m, UINT64, e)
    }
    // v4.36 added the bitwise and shift simprocs (`reduceAnd` … `reduceNot`, UInt.lean): none
    // before it (spec 036 FR5).

    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HAnd.hAnd:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_and(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HOr.hOr:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_or(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HXor.hXor:6 c:UInt64:0 c:UInt64:0 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_xor(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_left(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:HShiftRight.hShiftRight:6 * * c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_shift_right(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:Complement.complement:3 c:UInt64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceNot", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_not(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::reduce_not(m, UINT64, &e)
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:LT.lt:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_lt(m, UINT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:LE.le:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_le(m, UINT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:LT.lt:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_gt(m, UINT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:LE.le:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ge(m, UINT64, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceOfNatLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:UInt64.ofNatLT:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceOfNatLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_of_nat_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat_lt(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:110",
        keys = "c:UInt64.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_of_nat(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:123",
        keys = "c:UInt64.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn uint64_reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_to_nat(m, UINT64, e)
    }

    /// `USize.reduceToNat`.
    #[lean_obj::builtin_simproc(
        decl = "USize.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:123",
        keys = "c:USize.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("USize.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn usize_reduce_to_nat(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = let_expr_m(m, &e, N_USIZE_TO_NAT.get(), 1) else {
            return Ok(scontinue());
        };
        let Some((n, _)) =
            crate::meta::lit_values::get_of_nat_value_q(m.meta_m(), &args[0], N_USIZE.get())?
        else {
            return Ok(scontinue());
        };
        let size = Nat::from_u64(1u64 << 32);
        if n >= size {
            return Ok(scontinue());
        }
        let e = crate::data::vocab::expr::mk_nat_lit(n);
        // `mkLT` (`mkBinaryRel`: the instance synthesized), not `mkLt` (`mkAppM`, whose
        // metavariables draw names): the name generator must advance as Lean's does.
        let lt = crate::meta::app_builder::mk_lt_rel(
            m.meta_m(),
            e.clone(),
            crate::data::vocab::expr::mk_nat_lit(size),
        )?;
        let p = crate::meta::app_builder::mk_decide_proof(m.meta_m(), lt)?;
        let p = Expr::app(
            Expr::app(mk_const(N_USIZE_TO_NAT_OF_NAT_OF_LT_32.get()), e.clone()),
            p,
        );
        Ok(Step::done(mk_result(e, Some(p), true)))
    }
}

/// `Lean.commandDeclare_uint_simprocs_`: the syntax of `declare_uint_simprocs typeName`.
#[lean_obj::lean_export(
    "Lean.commandDeclare_uint_simprocs_",
    module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt"
)]
pub fn command_declare_uint_simprocs() -> lean_types::init::prelude::ParserDescr {
    // The simprocs v4.36 added to the macro (`reduceAnd` … `reduceNot`) are registered under
    // `slean_version::if_ge_4_36!` (spec 036 FR5); the syntax is the same on every version.
    static S: lean_obj::LeanLazy<lean_types::init::prelude::ParserDescr> =
        lean_obj::LeanLazy::new(|| {
            super::declare_simprocs_syntax("commandDeclare_uint_simprocs_", "declare_uint_simprocs")
        });
    S.get().clone()
}

// --- the simprocs `declare_uint_simprocs` declares under hygienic names -----------------------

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
    op: impl Fn(u64, u64) -> bool,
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

/// `isValue` (`[seval]`): `.done` for a literal `OfNat.ofNat _ _ _`, so the symbolic evaluator does
/// not unfold it.
fn is_value(e: Expr) -> TransformStep {
    if is_app_of_arity(&e, N_OF_NAT_OF_NAT.get(), 3) {
        TransformStep::done(e)
    } else {
        dcontinue()
    }
}

/// Entries of the hygienic simprocs (`UInt8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.…`).
pub mod hyg_exports {
    use super::*;

    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:68",
        keys = "c:Eq:3 c:UInt8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint8_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, UINT8, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt8.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:69",
        keys = "c:Not:1 c:Eq:3 c:UInt8:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint8_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, UINT8, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:70",
        keys = "c:BEq.beq:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint8_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:71",
        keys = "c:bne:4 c:UInt8:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt8.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint8_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, UINT8, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt8.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:92",
        keys = "c:OfNat.ofNat:3 c:UInt8:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("UInt8.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2231631932._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint8_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:68",
        keys = "c:Eq:3 c:UInt16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint16_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, UINT16, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt16.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:69",
        keys = "c:Not:1 c:Eq:3 c:UInt16:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint16_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, UINT16, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:70",
        keys = "c:BEq.beq:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint16_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:71",
        keys = "c:bne:4 c:UInt16:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt16.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint16_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, UINT16, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt16.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:92",
        keys = "c:OfNat.ofNat:3 c:UInt16:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("UInt16.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.3273093604._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint16_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:68",
        keys = "c:Eq:3 c:UInt32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint32_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, UINT32, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt32.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:69",
        keys = "c:Not:1 c:Eq:3 c:UInt32:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint32_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, UINT32, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:70",
        keys = "c:BEq.beq:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint32_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:71",
        keys = "c:bne:4 c:UInt32:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt32.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint32_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, UINT32, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt32.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:92",
        keys = "c:OfNat.ofNat:3 c:UInt32:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("UInt32.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.2393314560._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint32_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }

    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:68",
        keys = "c:Eq:3 c:UInt64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint64_reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_eq(m, UINT64, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "UInt64.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:69",
        keys = "c:Not:1 c:Eq:3 c:UInt64:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint64_reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ne(m, UINT64, &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:70",
        keys = "c:BEq.beq:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceBEq._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint64_reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_beq(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:71",
        keys = "c:bne:4 c:UInt64:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("UInt64.reduceBNe._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint64_reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::reduce_bne(m, UINT64, e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "UInt64.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:92",
        keys = "c:OfNat.ofNat:3 c:UInt64:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("UInt64.isValue._@.Lean.Meta.Tactic.Simp.BuiltinSimprocs.UInt.869070958._hygCtx._hyg.9", monad = MetaSimpM, boxed)]
    pub fn uint64_is_value(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::is_value(e))
    }
}

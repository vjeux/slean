//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `BitVec n` literals. The operations
//! themselves are Init's compiled `BitVec` functions, so their semantics are exactly Lean's. A
//! result whose width is past `isSafeBitVecWidth` is not evaluated, nor is a left shift that
//! `checkShiftLeft` rejects.

use super::util::eval_prop_step;
use super::*;
use crate::env::safe_exponentiation::is_safe_bit_vec_width;
use lean_obj::closure::Closure;
use lean_types::init::prelude::BitVec;
use slean_init::arith::init::data::bit_vec::{basic as bv, basic_aux as bva};

names! {
    N_BITVEC = "BitVec";
    N_NEG = "Neg.neg";
    N_COMPLEMENT = "Complement.complement";
    N_ABS = "BitVec.abs";
    N_HAND = "HAnd.hAnd";
    N_HOR = "HOr.hOr";
    N_HXOR = "HXor.hXor";
    pub(crate) N_HADD = "HAdd.hAdd";
    pub(crate) N_HMUL = "HMul.hMul";
    pub(crate) N_HSUB = "HSub.hSub";
    pub(crate) N_HDIV = "HDiv.hDiv";
    pub(crate) N_HMOD = "HMod.hMod";
    N_UMOD = "BitVec.umod";
    N_UDIV = "BitVec.udiv";
    N_SMT_UDIV = "BitVec.smtUDiv";
    N_SMOD = "BitVec.smod";
    N_SREM = "BitVec.srem";
    N_SDIV = "BitVec.sdiv";
    N_SMT_SDIV = "BitVec.smtSDiv";
    N_GET_LSB = "BitVec.getLsbD";
    N_GET_MSB = "BitVec.getMsbD";
    N_CLZ = "BitVec.clz";
    N_CPOP = "BitVec.cpop";
    N_GET_ELEM = "GetElem.getElem";
    N_SHIFT_LEFT = "BitVec.shiftLeft";
    N_USHIFT_RIGHT = "BitVec.ushiftRight";
    N_SSHIFT_RIGHT = "BitVec.sshiftRight";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_ROTATE_LEFT = "BitVec.rotateLeft";
    N_ROTATE_RIGHT = "BitVec.rotateRight";
    N_HAPPEND = "HAppend.hAppend";
    N_CAST = "BitVec.cast";
    N_TO_NAT = "BitVec.toNat";
    N_TO_INT = "BitVec.toInt";
    N_OF_INT = "BitVec.ofInt";
    N_OF_NAT_CLAMP = "BitVec.ofNatClamp";
    N_OF_NAT_BV = "BitVec.ofNat";
    N_EQ = "Eq";
    N_NE = "Ne";
    pub(crate) N_BEQ = "BEq.beq";
    pub(crate) N_BNE = "bne";
    pub(crate) N_LT = "LT.lt";
    N_LE = "LE.le";
    pub(crate) N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_ULT = "BitVec.ult";
    N_ULE = "BitVec.ule";
    N_SLT = "BitVec.slt";
    N_SLE = "BitVec.sle";
    N_SET_WIDTH_PRIME = "BitVec.setWidth'";
    N_SHIFT_LEFT_ZERO_EXTEND = "BitVec.shiftLeftZeroExtend";
    N_EXTRACT_LSB_PRIME = "BitVec.extractLsb'";
    N_EXTRACT_LSB = "BitVec.extractLsb";
    N_REPLICATE = "BitVec.replicate";
    N_SET_WIDTH = "BitVec.setWidth";
    N_ZERO_EXTEND = "BitVec.zeroExtend";
    N_SIGN_EXTEND = "BitVec.signExtend";
    N_ALL_ONES = "BitVec.allOnes";
    N_OF_FIN = "BitVec.ofFin";
    N_TO_FIN = "BitVec.toFin";
    N_SHIFT_LEFT_ADD = "BitVec.shiftLeft_add";
    N_SHIFT_RIGHT_ADD = "BitVec.shiftRight_add";
}

fn to_nat(v: &BitVec) -> Nat {
    Nat::from_obj(v.clone().into_obj())
}

fn of_nat_val(v: Nat) -> BitVec {
    BitVec::from_obj(v.into_obj())
}

/// `fromExpr? e` (`getBitVecValue?`): the width and the value.
fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Nat, BitVec)>> {
    Ok(crate::meta::lit_values::get_bit_vec_value_q(m.meta_m(), e)?
        .map(|(n, v)| (n, of_nat_val(v))))
}

fn nat_value(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    super::nat::from_expr(m, e)
}

fn bit_vec_of_nat_config(m: &mut SimpM<'_>) -> bool {
    use lean_types::init::meta_types::SimpConfigApi as _;
    m.simp_ctx().config().bit_vec_of_nat()
}

/// `toExpr' a`: `toExpr a` (`BitVec.ofNat`) when `bitVecOfNat`, else an `OfNat` numeral.
fn to_expr_prime(m: &mut SimpM<'_>, n: &Nat, a: &BitVec) -> R<Expr> {
    if bit_vec_of_nat_config(m) {
        let inst = crate::data::vocab::to_expr::instances::inst_to_expr_bit_vec(n.clone());
        let f = inst.to_expr().clone();
        Ok(Expr::from_obj(
            Closure::from_obj(f).into_apply1(a.clone().into_obj()),
        ))
    } else {
        let ty = Expr::app(
            mk_const(N_BITVEC.get()),
            crate::data::vocab::expr::mk_nat_lit(n.clone()),
        );
        Ok(crate::meta::app_builder::mk_numeral(
            m.meta_m(),
            ty,
            to_nat(a),
        )?)
    }
}

/// `BitVec.clzFast x`, the compiled `BitVec.clz` of v4.37 (`clz` is noncomputable there and
/// `@[csimp] clz_eq_clzFast` replaces it, Init/Data/BitVec/Basic.lean): `w` on zero, else
/// `w - (x.toNat.log2 + 1)`, where `x.toNat.log2 + 1` is the bit length of `x.toNat`.
fn clz_fast(w: &Nat, x: &BitVec) -> BitVec {
    let v: Nat = lean_obj::Value::from_obj(lean_obj::Value::as_obj(x).clone());
    let bits = match v.limbs() {
        Some(l) => {
            let top = *l.last().expect("a big number has limbs");
            64 * (l.len() as u64 - 1) + u64::from(64 - top.leading_zeros())
        }
        None => u64::from(64 - v.to_u64().expect("a small number").leading_zeros()),
    };
    let r = if bits == 0 {
        w.clone()
    } else {
        w.sub(&Nat::from_u64(bits))
    };
    lean_obj::Value::from_obj(lean_obj::Value::into_obj(r))
}

fn reduce_unary(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &BitVec) -> BitVec,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let r = op(&n, &v);
    Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
}

fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &BitVec, &BitVec) -> BitVec,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n1, v1)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some((n2, v2)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    if n1 != n2 {
        return Ok(dcontinue());
    }
    let r = op(&n1, &v1, &v2);
    Ok(TransformStep::done(to_expr_prime(m, &n1, &r)?))
}

fn reduce_extend(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &Nat, &BitVec) -> BitVec,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 3) {
        return Ok(dcontinue());
    }
    let Some((w, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let Some(n) = nat_value(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    if !is_safe_bit_vec_width(&n) {
        return Ok(dcontinue());
    }
    let r = op(&w, &n, &v);
    Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
}

fn reduce_get_bit(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &BitVec, &Nat) -> bool,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 3) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some(i) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr_bool(op(&n, &v, &i))))
}

fn reduce_shift(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &BitVec, &Nat) -> BitVec,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some(i) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let r = op(&n, &v, &i);
    Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
}

/// `reduceShiftLeftCore declName arity e`: the left shift of a literal by a natural number
/// literal, unless `checkShiftLeft` rejects it.
fn reduce_shift_left_core(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some(i) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    if !check_shift_left(m, &to_nat(&v), &i)? {
        return Ok(dcontinue());
    }
    let r = bv::shift_left(&n, &v, &i);
    Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
}

/// `reduceShiftWithBitVecLit declName e`.
fn reduce_shift_with_bit_vec_lit(m: &mut SimpM<'_>, e: &Expr, decl: &Name) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 6) {
        return Ok(dcontinue());
    }
    let v = app_fn_arg(e);
    let Some((_, i)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let r = crate::meta::app_builder::mk_app_m(
        m.meta_m(),
        decl,
        &[v, crate::data::vocab::expr::mk_nat_lit(to_nat(&i))],
    )?;
    Ok(TransformStep::visit(r))
}

fn bin_values(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
) -> R<Option<(Nat, BitVec, BitVec)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some((n1, v1)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some((n2, v2)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    if n1 != n2 {
        return Ok(None);
    }
    Ok(Some((n1, v1, v2)))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &BitVec, &BitVec) -> bool,
) -> R<Step> {
    match bin_values(m, e, decl, arity)? {
        Some((n, a, b)) => eval_prop_step(m, e, op(&n, &a, &b)),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &BitVec, &BitVec) -> bool,
) -> R<TransformStep> {
    Ok(match bin_values(m, e, decl, arity)? {
        Some((n, a, b)) => TransformStep::done(to_expr_bool(op(&n, &a, &b))),
        None => dcontinue(),
    })
}

/// `reduceShiftShift declName thmName e`.
fn reduce_shift_shift(m: &mut SimpM<'_>, e: &Expr, decl: &Name, thm: &Name) -> R<Step> {
    if !is_app_of_arity(e, decl, 6) {
        return Ok(scontinue());
    }
    let aux = app_fn_arg(e);
    let Some(i) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(scontinue());
    };
    if !is_app_of_arity(&aux, decl, 6) {
        return Ok(scontinue());
    }
    let x = app_fn_arg(&aux);
    let Some(j) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(&aux))? else {
        return Ok(scontinue());
    };
    let i_add_j = crate::data::vocab::expr::mk_nat_lit(i.add(&j));
    let expr = crate::meta::app_builder::mk_app_m(m.meta_m(), decl, &[x.clone(), i_add_j])?;
    let proof = crate::meta::app_builder::mk_app_m(
        m.meta_m(),
        thm,
        &[
            x,
            crate::data::vocab::expr::app_arg_bang(&aux),
            crate::data::vocab::expr::app_arg_bang(e),
        ],
    )?;
    let proof = crate::meta::app_builder::mk_eq_symm(m.meta_m(), proof)?;
    Ok(Step::visit(mk_result(expr, Some(proof), true)))
}

fn lt_nat(a: &BitVec, b: &BitVec) -> bool {
    to_nat(a) < to_nat(b)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:128",
        keys = "c:Neg.neg:3 c:BitVec:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceNeg", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_neg(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_NEG.get(), 3, bv::neg)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceNot",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:131",
        keys = "c:Complement.complement:3 c:BitVec:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceNot", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_not(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_COMPLEMENT.get(), 3, bv::not)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceAbs",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:135",
        keys = "c:BitVec.abs:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceAbs", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_abs(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_ABS.get(), 2, bv::abs)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:138",
        keys = "c:HAnd.hAnd:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HAND.get(), 6, bv::and)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:141",
        keys = "c:HOr.hOr:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HOR.get(), 6, bv::or)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceXOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:144",
        keys = "c:HXor.hXor:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceXOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_x_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HXOR.get(), 6, bv::xor)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:147",
        keys = "c:HAdd.hAdd:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HADD.get(), 6, bva::add)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:150",
        keys = "c:HMul.hMul:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMUL.get(), 6, bv::mul)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:153",
        keys = "c:HSub.hSub:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSUB.get(), 6, bva::sub)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:156",
        keys = "c:HDiv.hDiv:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HDIV.get(), 6, bv::udiv)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:159",
        keys = "c:HMod.hMod:6 c:BitVec:1 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMOD.get(), 6, bv::umod)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceUMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:162",
        keys = "c:BitVec.umod:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceUMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_u_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_UMOD.get(), 3, bv::umod)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceUDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:165",
        keys = "c:BitVec.udiv:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceUDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_u_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_UDIV.get(), 3, bv::udiv)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSMTUDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:168",
        keys = "c:BitVec.smtUDiv:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSMTUDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_smt_u_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_SMT_UDIV.get(), 3, bv::smt_u_div)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:171",
        keys = "c:BitVec.smod:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_s_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_SMOD.get(), 3, bv::smod)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSRem",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:174",
        keys = "c:BitVec.srem:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSRem", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_s_rem(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_SREM.get(), 3, bv::srem)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:177",
        keys = "c:BitVec.sdiv:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_s_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_SDIV.get(), 3, bv::sdiv)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSMTSDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:180",
        keys = "c:BitVec.smtSDiv:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSMTSDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_smt_s_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_SMT_SDIV.get(), 3, bv::smt_s_div)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceGetLsb",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:183",
        keys = "c:BitVec.getLsbD:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceGetLsb", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_lsb(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_get_bit(m, e, N_GET_LSB.get(), bv::get_lsb_d)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceGetMsb",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:186",
        keys = "c:BitVec.getMsbD:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceGetMsb", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_msb(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_get_bit(m, e, N_GET_MSB.get(), bv::get_msb_d)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceClz",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:189",
        keys = "c:BitVec.clz:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceClz", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_clz(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_CLZ.get(), 2, super::clz_fast)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceCpop",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:192",
        keys = "c:BitVec.cpop:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceCpop", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cpop(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_CPOP.get(), 2, |n, x| bv::cpop(n.clone(), x))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceGetElem",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:209",
        keys = "c:GetElem.getElem:8 c:BitVec:1 * * * * * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceGetElem", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_elem(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        // `let_expr getElem _coll _idx _elem _valid _inst v i _h := e`.
        let Some(args) = match_expr(e, N_GET_ELEM.get(), 8) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        let Some(i) = nat_value(m, &args[6])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr_bool(bv::get_lsb_d(&n, &v, &i))))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:218",
        keys = "c:BitVec.shiftLeft:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift_left_core(m, e, N_SHIFT_LEFT.get(), 3)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceUShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:209",
        keys = "c:BitVec.ushiftRight:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceUShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_u_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift(m, e, N_USHIFT_RIGHT.get(), 3, bv::ushift_right)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:213",
        keys = "c:BitVec.sshiftRight:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_s_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift(m, e, N_SSHIFT_RIGHT.get(), 3, |n, x, s| {
            bv::sshift_right(n, x.clone(), s)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceHShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:230",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceHShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_h_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift_left_core(m, e, N_HSHL.get(), 6)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceHShiftLeft'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:221",
        keys = "c:HShiftLeft.hShiftLeft:6 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceHShiftLeft'", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_h_shift_left_prime(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift_with_bit_vec_lit(m, e, N_HSHL.get())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceHShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:225",
        keys = "c:HShiftRight.hShiftRight:6 * * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceHShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_h_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift(m, e, N_HSHR.get(), 6, bv::ushift_right)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceHShiftRight'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:229",
        keys = "c:HShiftRight.hShiftRight:6 * c:BitVec:1 * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceHShiftRight'", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_h_shift_right_prime(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift_with_bit_vec_lit(m, e, N_HSHR.get())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceRotateLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:233",
        keys = "c:BitVec.rotateLeft:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceRotateLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_rotate_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift(m, e, N_ROTATE_LEFT.get(), 3, bv::rotate_left)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceRotateRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:237",
        keys = "c:BitVec.rotateRight:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceRotateRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_rotate_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_shift(m, e, N_ROTATE_RIGHT.get(), 3, bv::rotate_right)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceAppend",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:255",
        keys = "c:HAppend.hAppend:6 * * c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceAppend", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_append(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_HAPPEND.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some((n1, v1)) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some((n2, v2)) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        let w = n1.add(&n2);
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bv::append(&n1, &n2, &v1, &v2);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceCast",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:264",
        keys = "c:cast:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceCast", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_CAST.get(), 4) else {
            return Ok(dcontinue());
        };
        let Some((_, v)) = from_expr(m, &args[3])? else {
            return Ok(dcontinue());
        };
        let Some(w) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = of_nat_val(crate::meta::lit_values::bit_vec_of_nat(&w, &to_nat(&v)));
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:258",
        keys = "c:BitVec.toNat:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_nat(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_TO_NAT.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some((_, v)) = from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            to_nat(&v),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceToInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:265",
        keys = "c:BitVec.toInt:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceToInt", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_int(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_TO_INT.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(super::super::int::to_expr(
            &bv::to_int(&n, v),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceOfInt",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:287",
        keys = "c:BitVec.ofInt:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceOfInt", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_int(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_INT.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some(n) = nat_value(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(i) = crate::meta::lit_values::get_int_value_q(m.meta_m(), &args[1])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&n) {
            return Ok(dcontinue());
        }
        let r = bv::of_int(&n, &i);
        Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceOfNatClamp",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:296",
        keys = "c:BitVec.ofNatClamp:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceOfNatClamp", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat_clamp(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT_CLAMP.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some(w) = nat_value(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(n) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bva::of_nat_clamp(&w, &n);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:305",
        keys = "c:BitVec.ofNat:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT_BV.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some(v) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if let Some(n) = nat_value(m, &args[0])? {
            if !is_safe_bit_vec_width(&n) {
                return Ok(dcontinue());
            }
            let bvv = crate::meta::lit_values::bit_vec_of_nat(&n, &v);
            if bvv == v && bit_vec_of_nat_config(m) {
                return Ok(dcontinue());
            }
            return Ok(TransformStep::done(to_expr_prime(m, &n, &of_nat_val(bvv))?));
        }
        if bit_vec_of_nat_config(m) {
            return Ok(dcontinue());
        }
        let ty = Expr::app(mk_const(N_BITVEC.get()), args[0].clone());
        Ok(TransformStep::done(crate::meta::app_builder::mk_numeral(
            m.meta_m(),
            ty,
            v,
        )?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:313",
        keys = "c:OfNat.ofNat:3 c:BitVec:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.isValue", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(lit) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &e)? else {
            return Ok(dcontinue());
        };
        if to_nat(&v) == lit && !bit_vec_of_nat_config(m) {
            return Ok(TransformStep::done(e));
        }
        Ok(TransformStep::done(to_expr_prime(m, &n, &v)?))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:323",
        keys = "c:Eq:3 c:BitVec:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_EQ.get(), 3, |_, a, b| to_nat(a) == to_nat(b))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:326",
        keys = "c:Not:1 c:Eq:3 c:BitVec:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_NE.get(), 3, |_, a, b| to_nat(a) != to_nat(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:329",
        keys = "c:BEq.beq:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BEQ.get(), 4, |_, a, b| to_nat(a) == to_nat(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:333",
        keys = "c:bne:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BNE.get(), 4, |_, a, b| to_nat(a) != to_nat(b))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:338",
        keys = "c:LT.lt:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |_, a, b| lt_nat(a, b))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:341",
        keys = "c:LE.le:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |_, a, b| !lt_nat(b, a))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:344",
        keys = "c:LT.lt:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |_, a, b| lt_nat(b, a))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:347",
        keys = "c:LE.le:4 c:BitVec:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |_, a, b| !lt_nat(a, b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceULT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:351",
        keys = "c:BitVec.ult:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceULT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ult(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_ULT.get(), 3, bv::ult)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceULE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:355",
        keys = "c:BitVec.ule:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceULE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ule(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_ULE.get(), 3, |n, a, b| bv::ule(n, a, b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:359",
        keys = "c:BitVec.slt:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_slt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_SLT.get(), 3, |n, a, b| {
            bv::slt(n, a.clone(), b.clone())
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:363",
        keys = "c:BitVec.sle:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sle(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_SLE.get(), 3, |n, a, b| {
            bv::sle(n, a.clone(), b.clone())
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSetWidth'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:386",
        keys = "c:BitVec.setWidth':4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSetWidth'", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_set_width_prime(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_SET_WIDTH_PRIME.get(), 4) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[3])? else {
            return Ok(dcontinue());
        };
        let Some(w) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if n > w || !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bv::set_width_prime(&n, &w, &v);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceShiftLeftZeroExtend",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:398",
        keys = "c:BitVec.shiftLeftZeroExtend:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceShiftLeftZeroExtend", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left_zero_extend(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_SHIFT_LEFT_ZERO_EXTEND.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some(k) = nat_value(m, &args[2])? else {
            return Ok(dcontinue());
        };
        if !check_shift_left(m, &to_nat(&v), &k)? {
            return Ok(dcontinue());
        }
        let w = n.add(&k);
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bv::shift_left_zero_extend(&n, &v, &k);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceExtractLsb'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:409",
        keys = "c:BitVec.extractLsb':4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceExtractLsb'", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_extract_lsb_prime(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_EXTRACT_LSB_PRIME.get(), 4) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[3])? else {
            return Ok(dcontinue());
        };
        let Some(start) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some(len) = nat_value(m, &args[2])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&len) {
            return Ok(dcontinue());
        }
        let r = bv::extract_lsb_prime(&n, &start, &len, &v);
        Ok(TransformStep::done(to_expr_prime(m, &len, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceExtractLsb",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:419",
        keys = "c:BitVec.extractLsb:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceExtractLsb", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_extract_lsb(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_EXTRACT_LSB.get(), 4) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[3])? else {
            return Ok(dcontinue());
        };
        let Some(hi) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some(lo) = nat_value(m, &args[2])? else {
            return Ok(dcontinue());
        };
        let w = hi.sub(&lo).add(&Nat::small(1));
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bv::extract_lsb(&n, &hi, &lo, &v);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceReplicate",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:429",
        keys = "c:BitVec.replicate:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceReplicate", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_replicate(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_REPLICATE.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[2])? else {
            return Ok(dcontinue());
        };
        let Some(i) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let w = n.mul(&i);
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = bv::replicate(&n, &i, &v);
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSetWidth",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:438",
        keys = "c:BitVec.setWidth:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSetWidth", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_set_width(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_extend(m, e, N_SET_WIDTH.get(), bv::set_width)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceZeroExtend",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:442",
        keys = "c:BitVec.setWidth:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceZeroExtend", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_zero_extend(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_extend(m, e, N_ZERO_EXTEND.get(), bv::zero_extend)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceSignExtend",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:446",
        keys = "c:BitVec.signExtend:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceSignExtend", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sign_extend(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_extend(m, e, N_SIGN_EXTEND.get(), |w, n, x| {
            bv::sign_extend(w, n, x.clone())
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceAllOnes",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:450",
        keys = "c:BitVec.allOnes:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceAllOnes", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_all_ones(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_ALL_ONES.get(), 1) else {
            return Ok(dcontinue());
        };
        let Some(n) = nat_value(m, &args[0])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&n) {
            return Ok(dcontinue());
        }
        let r = bv::all_ones(&n);
        Ok(TransformStep::done(to_expr_prime(m, &n, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceBitVecOfFin",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:457",
        keys = "c:BitVec.ofFin:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceBitVecOfFin", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bit_vec_of_fin(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_FIN.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some(w) = crate::meta::offset::eval_nat(m.meta_m(), &args[0])? else {
            return Ok(dcontinue());
        };
        let Some((_, v)) = crate::meta::lit_values::get_fin_value_q(m.meta_m(), &args[1])? else {
            return Ok(dcontinue());
        };
        if !is_safe_bit_vec_width(&w) {
            return Ok(dcontinue());
        }
        let r = of_nat_val(crate::meta::lit_values::bit_vec_of_nat(&w, &v));
        Ok(TransformStep::done(to_expr_prime(m, &w, &r)?))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "BitVec.reduceBitVecToFin",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:438",
        keys = "p:BitVec:0:0 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("BitVec.reduceBitVecToFin", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bit_vec_to_fin(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_TO_FIN.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = crate::meta::lit_values::get_bit_vec_value_q(m.meta_m(), &args[1])?
        else {
            return Ok(dcontinue());
        };
        let size = slean_rt::nat::pow(&Nat::small(2), &n);
        let inst = crate::data::vocab::to_expr::instances::inst_to_expr_fin(size);
        let f = inst.to_expr().clone();
        Ok(TransformStep::done(Expr::from_obj(
            Closure::from_obj(f).into_apply1(v.into_obj()),
        )))
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceShiftLeftShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:461",
        keys = "c:HShiftLeft.hShiftLeft:6 c:BitVec:1 * * c:BitVec:1 * * c:HShiftLeft.hShiftLeft:6 * * c:BitVec:1 * * * * *"
    )]
    #[lean_obj::lean_export("BitVec.reduceShiftLeftShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        reduce_shift_shift(m, e, N_HSHL.get(), N_SHIFT_LEFT_ADD.get())
    }
    #[lean_obj::builtin_simproc(
        decl = "BitVec.reduceShiftRightShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/BitVec.lean:464",
        keys = "c:HShiftRight.hShiftRight:6 c:BitVec:1 * * c:BitVec:1 * * c:HShiftRight.hShiftRight:6 * * c:BitVec:1 * * * * *"
    )]
    #[lean_obj::lean_export("BitVec.reduceShiftRightShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_right_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        reduce_shift_shift(m, e, N_HSHR.get(), N_SHIFT_RIGHT_ADD.get())
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "bitvec/derived.rs"]
pub mod derived;

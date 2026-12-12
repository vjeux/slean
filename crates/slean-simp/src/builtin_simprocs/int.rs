//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): the `Int` simprocs (literal folding).
use super::util::eval_prop_step;
use super::*;
use lean_obj::Int;

slean_core::static_name! {
    N_INT = "Int";
    N_NEG_NEG = "Neg.neg";
    N_INT_INST_NEG = "Int.instNegInt";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HPOW = "HPow.hPow";
    N_TDIV = "Int.tdiv";
    N_TMOD = "Int.tmod";
    N_FDIV = "Int.fdiv";
    N_FMOD = "Int.fmod";
    N_BDIV = "Int.bdiv";
    N_BMOD = "Int.bmod";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_NAT_ABS = "Int.natAbs";
    N_TO_NAT = "Int.toNat";
    N_NEG_SUCC = "Int.negSucc";
    N_OF_NAT_CTOR = "Int.ofNat";
    N_OF_NAT = "OfNat.ofNat";
    N_NAT_CAST = "NatCast.natCast";
    N_NAT_CAST_FN = "Nat.cast";
    N_INST_NAT_CAST_INT = "instNatCastInt";
    N_DVD = "Dvd.dvd";
    N_INT_INST_DVD = "Int.instDvd";
    N_DVD_TRUE = "Int.dvd_eq_true_of_mod_eq_zero";
    N_DVD_FALSE = "Int.dvd_eq_false_of_mod_ne_zero";
    N_TRUE_C = "True";
    N_FALSE_C = "False";
}

/// `toExpr (i : Int)`.
pub fn to_expr(i: &Int) -> Expr {
    if *i >= Int::from_i64(0) {
        lc::to_expr::inst_to_expr_int_mk_nat(i.to_nat())
    } else {
        let n = lc::to_expr::inst_to_expr_int_mk_nat(i.neg().to_nat());
        let int = Expr::r#const(N_INT.get().clone(), List::nil());
        let neg = Expr::r#const(
            N_NEG_NEG.get().clone(),
            List::cons(Level::zero(), List::nil()),
        );
        let inst = Expr::r#const(N_INT_INST_NEG.get().clone(), List::nil());
        Expr::app(Expr::app(Expr::app(neg, int), inst), n)
    }
}

fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Int>> {
    slean_meta::lit_values::get_int_value_q(m.meta_m(), e)
}

fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Int, &Int) -> Int,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(a) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some(b) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&op(&a, &b))))
}

/// `reduceBinIntNatOp name op e` (private): `op` on an `Int` and a `Nat` numeral.
fn reduce_bin_int_nat_op(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Int, Nat) -> Int,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 2) {
        return Ok(dcontinue());
    }
    let Some(a) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(dcontinue());
    };
    let Some(b) = super::nat::from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&op(&a, b))))
}

fn bin_args(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Int, Int)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(a) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(b) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((a, b)))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Int, &Int) -> bool,
) -> R<Step> {
    match bin_args(m, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(&a, &b)),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Int, &Int) -> bool,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(&a, &b))),
        None => dcontinue(),
    })
}

fn reduce_nat_core(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Int) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 1) {
        return Ok(dcontinue());
    }
    let Some(v) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(lc::expr::mk_nat_lit(op(&v))))
}

/// `Int.pow b n`: `Int.ofNat (m ^ n)` on `m ≥ 0`, else the signed power of `natAbs`.
fn int_pow(b: &Int, n: &Nat) -> Int {
    let p = super::nat::nat_pow(&b.nat_abs(), n);
    if *b >= Int::from_i64(0) {
        Int::of_nat(&p)
    } else if n.modulo(&Nat::small(2)).is_zero() {
        Int::of_nat(&p)
    } else {
        Int::of_nat(&p).neg()
    }
}

/// `reduceNatCastCore inst a`.
fn reduce_nat_cast_core(m: &mut SimpM<'_>, inst: &Expr, a: &Expr) -> R<TransformStep> {
    let Some(a) = super::nat::from_expr(m, a)? else {
        return Ok(dcontinue());
    };
    if super::let_expr_m(m, inst, N_INST_NAT_CAST_INT.get(), 0).is_none() {
        return Ok(dcontinue());
    }
    Ok(TransformStep::done(to_expr(&Int::of_nat(&a))))
}

/// The compiled entries (`Int.reduce…`).
pub mod exports {
    use super::*;

    /// `Lean.Int.fromExpr? e`: `getIntValue? e`.
    pub fn from_expr_q(m: &mut SimpM<'_>, e: Expr) -> R<lean_types::Option<Int>> {
        use lean_types::containers::OptionApi as _;
        Ok(lean_types::Option::from_option(super::from_expr(m, &e)?))
    }

    pub fn reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NEG_NEG.get(), 3) else {
            return Ok(dcontinue());
        };
        let arg = args[2].clone();
        // `match_expr arg with` as a `do` element: matched after `instantiateMVarsIfMVarApp arg`.
        let arg_i = super::super::inst_if_mvar_app(m, &arg);
        if let Some(oargs) = super::super::match_expr(&arg_i, N_OF_NAT.get(), 3) {
            if let ExprView::Lit { a0 } = oargs[1].view() {
                if let lean_types::lean::expr::LiteralView::NatVal { val } = a0.view() {
                    if val.is_zero() {
                        return Ok(TransformStep::done(arg));
                    }
                }
            }
            return Ok(TransformStep::done(e));
        }
        let Some(v) = from_expr(m, &arg)? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&v.neg())))
    }
    pub fn is_pos_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if super::super::let_expr_m(m, &e, N_OF_NAT.get(), 3).is_some() {
            Ok(TransformStep::done(e))
        } else {
            Ok(dcontinue())
        }
    }
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HADD.get(), 6, |a, b| a.add(b))
    }
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMUL.get(), 6, |a, b| a.mul(b))
    }
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HSUB.get(), 6, |a, b| a.sub(b))
    }
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HDIV.get(), 6, |a, b| a.ediv(b))
    }
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMOD.get(), 6, |a, b| a.emod(b))
    }
    pub fn reduce_tdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_TDIV.get(), 2, |a, b| a.div(b))
    }
    pub fn reduce_tmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_TMOD.get(), 2, |a, b| a.modulo(b))
    }
    pub fn reduce_fdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_FDIV.get(), 2, |a, b| {
            lean_calls::init::data::int::div_mod::basic::fdiv(a, b)
        })
    }
    pub fn reduce_fmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_FMOD.get(), 2, |a, b| {
            lean_calls::init::data::int::div_mod::basic::fmod(a, b)
        })
    }
    pub fn reduce_bdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin_int_nat_op(m, &e, N_BDIV.get(), |a, b| {
            lean_calls::init::data::int::div_mod::basic::bdiv(a, b)
        })
    }
    pub fn reduce_bmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin_int_nat_op(m, &e, N_BMOD.get(), |a, b| {
            lean_calls::init::data::int::div_mod::basic::bmod(a, b)
        })
    }
    pub fn reduce_pow(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_HPOW.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some(a) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(b) = super::super::nat::from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        let warning = {
            use lean_types::init::meta_types::SimpConfigApi as _;
            m.simp_ctx().config().warn_exponents()
        };
        if !lc::util::safe_exponentiation::check_exponent(
            m.meta_m().inner_mut(),
            b.clone(),
            warning,
        )? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(&int_pow(&a, &b))))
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
        reduce_bool_pred(m, &e, N_BEQ.get(), 4, |a, b| a == b)
    }
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BNE.get(), 4, |a, b| a != b)
    }
    pub fn reduce_abs(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_core(m, &e, N_NAT_ABS.get(), |a| a.nat_abs())
    }
    pub fn reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_core(m, &e, N_TO_NAT.get(), |a| a.to_nat())
    }
    pub fn reduce_neg_succ(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NEG_SUCC.get(), 1) else {
            return Ok(dcontinue());
        };
        let Some(a) = super::super::nat::from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let v = Int::of_nat(&a).add(&Int::from_i64(1)).neg();
        Ok(TransformStep::done(to_expr(&v)))
    }
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_OF_NAT_CTOR.get(), 1) else {
            return Ok(dcontinue());
        };
        let Some(a) = super::super::nat::from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&Int::of_nat(&a))))
    }
    pub fn reduce_nat_cast(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NAT_CAST.get(), 3) else {
            return Ok(dcontinue());
        };
        reduce_nat_cast_core(m, &args[1], &args[2])
    }
    pub fn reduce_nat_cast_prime(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NAT_CAST_FN.get(), 3) else {
            return Ok(dcontinue());
        };
        reduce_nat_cast_core(m, &args[1], &args[2])
    }

    /// `Int.reduceDvd`.
    pub fn reduce_dvd(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = super::super::let_expr_m(m, &e, N_DVD.get(), 4) else {
            return Ok(scontinue());
        };
        if !slean_meta::offset::matches_instance(
            m.meta_m(),
            &args[1],
            &mk_const(N_INT_INST_DVD.get()),
        )? {
            return Ok(scontinue());
        }
        let (a, b) = (args[2].clone(), args[3].clone());
        let Some(va) = from_expr(m, &a)? else {
            return Ok(scontinue());
        };
        let Some(vb) = from_expr(m, &b)? else {
            return Ok(scontinue());
        };
        let refl = lc::expr::EAGER_REFL_BOOL_TRUE.get().clone();
        let p3 = |c: &Name| {
            Expr::app(
                Expr::app(Expr::app(mk_const(c), a.clone()), b.clone()),
                refl.clone(),
            )
        };
        if vb.emod(&va) == Int::from_i64(0) {
            Ok(Step::done(mk_result(
                mk_const(N_TRUE_C.get()),
                Some(p3(N_DVD_TRUE.get())),
                true,
            )))
        } else {
            Ok(Step::done(mk_result(
                mk_const(N_FALSE_C.get()),
                Some(p3(N_DVD_FALSE.get())),
                true,
            )))
        }
    }
}

/// `reduceUnary declName arity op e` (private, inline): `op` on the literal argument of an
/// application of `declName` to `arity` arguments.
fn reduce_unary(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Int) -> Int,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(n) = from_expr(m, &lc::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&op(&n))))
}

/// The export of `reduceUnary` (its compiled symbol's arguments: `op` a closure).
pub fn entry_reduce_unary(
    m: &mut SimpM<'_>,
    decl: &Name,
    arity: lean_obj::Nat,
    op: lean_obj::Obj,
    e: &Expr,
) -> R<TransformStep> {
    let arity = arity.to_u64().map_or(usize::MAX, |a| a as usize);
    reduce_unary(m, e, decl, arity, |n| {
        Int::from_obj(lean_obj::closure::Closure::cast_ref(&op).apply1(n.clone().into_obj()))
    })
}

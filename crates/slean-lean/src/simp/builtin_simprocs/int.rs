//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): the `Int` simprocs (literal folding).
use super::util::eval_prop_step;
use super::*;
use lean_obj::Int;

crate::static_name! {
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
        crate::data::vocab::to_expr::inst_to_expr_int_mk_nat(i.to_nat())
    } else {
        let n = crate::data::vocab::to_expr::inst_to_expr_int_mk_nat(i.neg().to_nat());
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
    crate::meta::lit_values::get_int_value_q(m.meta_m(), e)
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
    let Some(b) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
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
    let Some(b) = super::nat::from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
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
    let Some(b) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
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
    let Some(v) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
        op(&v),
    )))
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
    #[lean_obj::lean_export("Lean.Int.fromExpr?", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn from_expr_q(m: &mut SimpM<'_>, e: Expr) -> R<lean_types::Option<Int>> {
        use lean_types::containers::OptionApi as _;
        Ok(lean_types::Option::from_option(super::from_expr(m, &e)?))
    }

    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:58",
        keys = "c:Neg.neg:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNeg", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NEG_NEG.get(), 3) else {
            return Ok(dcontinue());
        };
        let arg = args[2].clone();
        // v4.36: `match_expr arg with` as a `do` element, matched after
        // `instantiateMVarsIfMVarApp arg` and `cleanupAnnotations`, with `-0` reduced to `0`.
        // v4.35 (BuiltinSimprocs/Int.lean:61): `if arg.isAppOfArity ``OfNat.ofNat 3` on `arg` itself,
        // so an annotated literal (`no_index (OfNat.ofNat 2)`) goes on to `fromExpr?` and loses its
        // annotation, which counts as progress (tests/elab/6467.lean; spec 036 FR4).
        let literal = {
            let arg_i = super::super::inst_if_mvar_app(m, &arg);
            if let Some(oargs) = super::super::match_expr(&arg_i, N_OF_NAT.get(), 3) {
                if let ExprView::Lit { a0 } = oargs[1].view() {
                    if let lean_types::lean::expr::LiteralView::NatVal { val } = a0.view() {
                        if val.is_zero() {
                            return Ok(TransformStep::done(arg));
                        }
                    }
                }
                true
            } else {
                false
            }
        };
        if literal {
            return Ok(TransformStep::done(e));
        }
        let Some(v) = from_expr(m, &arg)? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&v.neg())))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.isPosValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:75",
        keys = "c:OfNat.ofNat:3 c:Int:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int.isPosValue", monad = MetaSimpM, boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn is_pos_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if super::super::let_expr_m(m, &e, N_OF_NAT.get(), 3).is_some() {
            Ok(TransformStep::done(e))
        } else {
            Ok(dcontinue())
        }
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:80",
        keys = "c:HAdd.hAdd:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HADD.get(), 6, |a, b| a.add(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:82",
        keys = "c:HMul.hMul:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMUL.get(), 6, |a, b| a.mul(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:84",
        keys = "c:HSub.hSub:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HSUB.get(), 6, |a, b| a.sub(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:86",
        keys = "c:HDiv.hDiv:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HDIV.get(), 6, |a, b| a.ediv(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:88",
        keys = "c:HMod.hMod:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMOD.get(), 6, |a, b| a.emod(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceTDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:90",
        keys = "c:Int.tdiv:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceTDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_tdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_TDIV.get(), 2, |a, b| a.div(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceTMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:92",
        keys = "c:Int.tmod:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceTMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_tmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_TMOD.get(), 2, |a, b| a.modulo(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceFDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:94",
        keys = "c:Int.fdiv:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceFDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_fdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_FDIV.get(), 2, |a, b| {
            slean_init::arith::init::data::int::div_mod::basic::fdiv(a, b)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceFMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:96",
        keys = "c:Int.fmod:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceFMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_fmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_FMOD.get(), 2, |a, b| {
            slean_init::arith::init::data::int::div_mod::basic::fmod(a, b)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBdiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:98",
        keys = "c:Int.bdiv:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBdiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bdiv(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin_int_nat_op(m, &e, N_BDIV.get(), |a, b| {
            slean_init::arith::init::data::int::div_mod::basic::bdiv(a, b)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBmod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:100",
        keys = "c:Int.bmod:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBmod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bmod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin_int_nat_op(m, &e, N_BMOD.get(), |a, b| {
            slean_init::arith::init::data::int::div_mod::basic::bmod(a, b)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reducePow",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:103",
        keys = "c:HPow.hPow:6 c:Int:0 c:Nat:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reducePow", monad = MetaSimpM, boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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
        if !crate::env::safe_exponentiation::check_exponent(
            m.meta_m().inner_mut(),
            b.clone(),
            warning,
        )? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(&int_pow(&a, &b))))
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:112",
        keys = "c:LT.lt:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:114",
        keys = "c:LE.le:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:116",
        keys = "c:LT.lt:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:118",
        keys = "c:LE.le:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:120",
        keys = "c:Eq:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_EQ.get(), 3, |a, b| a == b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:122",
        keys = "c:Not:1 c:Eq:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_NE.get(), 3, |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:124",
        keys = "c:BEq.beq:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BEQ.get(), 4, |a, b| a == b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:126",
        keys = "c:bne:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BNE.get(), 4, |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceAbs",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:134",
        keys = "c:Int.natAbs:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceAbs", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_abs(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_core(m, &e, N_NAT_ABS.get(), |a| a.nat_abs())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:136",
        keys = "c:Int.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_core(m, &e, N_TO_NAT.get(), |a| a.to_nat())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNegSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:139",
        keys = "c:Int.negSucc:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNegSucc", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:145",
        keys = "c:Int.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_OF_NAT_CTOR.get(), 1) else {
            return Ok(dcontinue());
        };
        let Some(a) = super::super::nat::from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&Int::of_nat(&a))))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNatCast",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:167",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNatCast", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_cast(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NAT_CAST.get(), 3) else {
            return Ok(dcontinue());
        };
        reduce_nat_cast_core(m, &args[1], &args[2])
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNatCast'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:172",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNatCast'", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_cast_prime(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = super::super::let_expr_m(m, &e, N_NAT_CAST_FN.get(), 3) else {
            return Ok(dcontinue());
        };
        reduce_nat_cast_core(m, &args[1], &args[2])
    }

    /// `Int.reduceDvd`.
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceDvd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:151",
        keys = "c:Dvd.dvd:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceDvd", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_dvd(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = super::super::let_expr_m(m, &e, N_DVD.get(), 4) else {
            return Ok(scontinue());
        };
        if !crate::meta::offset::matches_instance(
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
        let refl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
            .get()
            .clone();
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
    let Some(n) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&op(&n))))
}

/// The export of `reduceUnary` (its compiled symbol's arguments: `op` a closure).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int.0.Int.reduceUnary", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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

//! The simprocs of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) by their names: the other two divisions with their remainders, `bdiv` and `bmod`, and the
//! entries of the rest, which the engine has ([`own`]).

use super::*;
use lean_obj::Int;

names! {
    N_INT = "Int";
    N_NEG_NEG = "Neg.neg";
    N_INT_INST_NEG = "Int.instNegInt";
    N_TDIV = "Int.tdiv";
    N_TMOD = "Int.tmod";
    N_FDIV = "Int.fdiv";
    N_FMOD = "Int.fmod";
    N_BDIV = "Int.bdiv";
    N_BMOD = "Int.bmod";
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

/// The compiled entries (`Int.reduce…`).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNeg",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:58",
        keys = "c:Neg.neg:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNeg", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_neg(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceNeg", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.isPosValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:75",
        keys = "c:OfNat.ofNat:3 c:Int:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Int.isPosValue", monad = MetaSimpM, boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn is_pos_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::own::value(m.meta_m(), e))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:80",
        keys = "c:HAdd.hAdd:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceAdd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:82",
        keys = "c:HMul.hMul:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceMul", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:84",
        keys = "c:HSub.hSub:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceSub", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:86",
        keys = "c:HDiv.hDiv:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceDiv", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:88",
        keys = "c:HMod.hMod:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceMod", e)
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
        let ctx = m.simp_ctx();
        super::own::dsimproc_in(m.meta_m(), ctx, "Int.reducePow", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:112",
        keys = "c:LT.lt:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceLT", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:114",
        keys = "c:LE.le:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceLE", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:116",
        keys = "c:LT.lt:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceGT", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:118",
        keys = "c:LE.le:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceGE", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:120",
        keys = "c:Eq:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceEq", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Int.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:122",
        keys = "c:Not:1 c:Eq:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Int.reduceNe", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:124",
        keys = "c:BEq.beq:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceBEq", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:126",
        keys = "c:bne:4 c:Int:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceBNe", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceAbs",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:134",
        keys = "c:Int.natAbs:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceAbs", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_abs(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceAbs", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:136",
        keys = "c:Int.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceToNat", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNegSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:139",
        keys = "c:Int.negSucc:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNegSucc", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_neg_succ(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceNegSucc", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:145",
        keys = "c:Int.ofNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceOfNat", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNatCast",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:167",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNatCast", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_cast(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceNatCast", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Int.reduceNatCast'",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean:172",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Int.reduceNatCast'", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_cast_prime(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Int.reduceNatCast'", &e)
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
        super::own::meta_simproc(m.meta_m(), "Int.reduceDvd", &e)
    }
}

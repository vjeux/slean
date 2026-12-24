//! The simprocs of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) by their names: the two shifts, and the entries of the others, which the engine has ([`own`]).

use super::*;
use lean_obj::closure::Closure;

names! {
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
}

/// `Fin.fromExpr? e` (`getFinValue?`): the bound and the value.
fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Nat, Nat)>> {
    crate::meta::lit_values::get_fin_value_q(m.meta_m(), e)
}

/// `toExpr (v : Fin n)` through the compiled `ToExpr (Fin n)`.
fn to_expr(n: &Nat, v: Nat) -> Expr {
    let inst = crate::data::vocab::to_expr::instances::inst_to_expr_fin(n.clone());
    let f = inst.to_expr().clone();
    Expr::from_obj(Closure::from_obj(f).into_apply1(v.into_obj()))
}

/// `reduceBin declName arity op e`: both bounds equal.
fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, 6) {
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
    Ok(TransformStep::done(to_expr(&n1, op(&n1, &v1, &v2))))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:66",
        keys = "c:Fin.succ:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceSucc", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceSucc", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceRev",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:68",
        keys = "c:Fin.rev:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceRev", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_rev(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceRev", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceLast",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:70",
        keys = "c:Fin.last:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLast", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_last(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceLast", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:73",
        keys = "c:HAdd.hAdd:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceAdd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:75",
        keys = "c:HMul.hMul:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceMul", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:77",
        keys = "c:HSub.hSub:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceSub", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:79",
        keys = "c:HDiv.hDiv:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceDiv", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:81",
        keys = "c:HMod.hMod:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceMod", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reducePow",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:84",
        keys = "c:HPow.hPow:6 c:Fin:1 * * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reducePow", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reducePow", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:90",
        keys = "c:HAnd.hAnd:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceAnd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:92",
        keys = "c:HOr.hOr:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceOr", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:94",
        keys = "c:HXor.hXor:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceXor", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:98",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_HSHL.get(), 6) {
            return Ok(dcontinue());
        }
        let Some((n1, v1)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some((n2, v2)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        if n1 != n2 || !check_shift_left(m, &v1, &v2)? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(
            &n1,
            v1.shiftl(&v2).modulo(&n1),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:99",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSHR.get(), |n, a, b| a.shiftr(b).modulo(n))
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:102",
        keys = "c:LT.lt:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceLT", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:104",
        keys = "c:LE.le:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceLE", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:106",
        keys = "c:LT.lt:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceGT", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:108",
        keys = "c:LE.le:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceGE", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:110",
        keys = "c:Eq:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceEq", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:112",
        keys = "c:Not:1 c:Eq:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Fin.reduceNe", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:114",
        keys = "c:BEq.beq:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceBEq", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:116",
        keys = "c:bne:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceBNe", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:120",
        keys = "c:OfNat.ofNat:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.isValue", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.isValue", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceFinMk",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:131",
        keys = "c:Fin.mk:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceFinMk", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_fin_mk(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceFinMk", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:142",
        keys = "c:Fin.ofNat:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceOfNat", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:149",
        keys = "c:Fin.castSucc:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastSucc", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceCastSucc", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:155",
        keys = "c:Fin.castAdd:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceCastAdd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAddNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:162",
        keys = "c:Fin.addNat:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAddNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceAddNat", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceNatAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:169",
        keys = "c:Fin.natAdd:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceNatAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceNatAdd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:176",
        keys = "c:Fin.castLT:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceCastLT", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:186",
        keys = "c:Fin.castLE:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceCastLE", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceSubNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:198",
        keys = "c:Fin.subNat:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceSubNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reduceSubNat", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reducePred",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:208",
        keys = "c:Fin.pred:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reducePred", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pred(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Fin.reducePred", e)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fin/derived.rs"]
pub mod derived;

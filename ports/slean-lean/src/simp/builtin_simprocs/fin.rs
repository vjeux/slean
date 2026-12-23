//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `Fin n` literals (arithmetic modulo `n`, bitwise
//! operations, `npow`, comparisons, the casts and `Fin.mk`/`Fin.ofNat`/`Fin.pred`).

use super::nat::{nat_land, nat_lor, nat_shift_left, nat_shift_right, nat_xor};
use super::util::eval_prop_step;
use super::*;
use lean_obj::closure::Closure;

crate::static_name! {
    N_SUCC = "Fin.succ";
    N_REV = "Fin.rev";
    N_LAST = "Fin.last";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HPOW = "HPow.hPow";
    N_HAND = "HAnd.hAnd";
    N_HOR = "HOr.hOr";
    N_HXOR = "HXor.hXor";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_FIN_MK = "Fin.mk";
    N_FIN_OF_NAT = "Fin.ofNat";
    N_CAST_SUCC = "Fin.castSucc";
    N_CAST_ADD = "Fin.castAdd";
    N_ADD_NAT = "Fin.addNat";
    N_NAT_ADD = "Fin.natAdd";
    N_CAST_LT = "Fin.castLT";
    N_CAST_LE = "Fin.castLE";
    N_SUB_NAT = "Fin.subNat";
    N_PRED = "Fin.pred";
}

/// `Fin.fromExpr? e` (`getFinValue?`): the bound and the value.
fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Nat, Nat)>> {
    crate::meta::lit_values::get_fin_value_q(m.meta_m(), e)
}

fn nat_value(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    crate::meta::lit_values::get_nat_value_q(m.meta_m(), e)
}

/// `toExpr (v : Fin n)` through the compiled `ToExpr (Fin n)`.
fn to_expr(n: &Nat, v: Nat) -> Expr {
    let inst = crate::data::vocab::to_expr::instances::inst_to_expr_fin(n.clone());
    let f = inst.to_expr().clone();
    Expr::from_obj(Closure::from_obj(f).into_apply1(v.into_obj()))
}

fn one() -> Nat {
    Nat::small(1)
}

/// `reduceOp declName arity f op e`: `op` on the value, `f` on the bound.
fn reduce_op(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    f: impl Fn(&Nat) -> Nat,
    op: impl Fn(&Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some((n, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(to_expr(&f(&n), op(&n, &v))))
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

fn bin_values(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Nat, Nat)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some((_, v1)) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some((_, v2)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((v1, v2)))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<Step> {
    match bin_values(m, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(&a, &b)),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<TransformStep> {
    Ok(match bin_values(m, e, decl, 4)? {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(&a, &b))),
        None => dcontinue(),
    })
}

/// `reduceNatOp declName arity f op e` (private): `op v : Fin (f v)` for a numeral argument `v`
/// (`op` gives the bound and the value).
fn reduce_nat_op(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl FnOnce(Nat) -> (Nat, Nat),
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(v) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    let (n, val) = op(v);
    Ok(TransformStep::done(to_expr(&n, val)))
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
        reduce_op(
            m,
            e,
            N_SUCC.get(),
            2,
            |n| n.add(&one()),
            |_, v| v.add(&one()),
        )
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceRev",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:68",
        keys = "c:Fin.rev:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceRev", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_rev(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_op(m, e, N_REV.get(), 2, Nat::clone, |n, v| {
            n.sub(&v.add(&one()))
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceLast",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:70",
        keys = "c:Fin.last:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLast", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_last(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_nat_op(m, e, N_LAST.get(), 1, |v| (v.add(&one()), v))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:73",
        keys = "c:HAdd.hAdd:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HADD.get(), |n, a, b| a.add(b).modulo(n))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:75",
        keys = "c:HMul.hMul:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMUL.get(), |n, a, b| a.mul(b).modulo(n))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:77",
        keys = "c:HSub.hSub:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSUB.get(), |n, a, b| n.sub(b).add(a).modulo(n))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:79",
        keys = "c:HDiv.hDiv:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HDIV.get(), |_, a, b| a.div(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:81",
        keys = "c:HMod.hMod:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HMOD.get(), |_, a, b| a.modulo(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reducePow",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:84",
        keys = "c:HPow.hPow:6 c:Fin:1 * * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reducePow", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        // `let_expr HPow.hPow _ _ _ _ a k := e`.
        let Some(args) = match_expr(e, N_HPOW.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = nat_value(m, &args[5])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(
            &n,
            super::super::nat::pow_mod(&v, &k, &n),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:90",
        keys = "c:HAnd.hAnd:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HAND.get(), |n, a, b| nat_land(a, b).modulo(n))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:92",
        keys = "c:HOr.hOr:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HOR.get(), |n, a, b| nat_lor(a, b).modulo(n))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:94",
        keys = "c:HXor.hXor:6 c:Fin:1 * c:Fin:1 * c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HXOR.get(), |n, a, b| nat_xor(a, b).modulo(n))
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
            nat_shift_left(&v1, &v2).modulo(&n1),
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
        reduce_bin(m, e, N_HSHR.get(), |n, a, b| {
            nat_shift_right(a, b).modulo(n)
        })
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:102",
        keys = "c:LT.lt:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:104",
        keys = "c:LE.le:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:106",
        keys = "c:LT.lt:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:108",
        keys = "c:LE.le:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:110",
        keys = "c:Eq:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_EQ.get(), 3, |a, b| a == b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Fin.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:112",
        keys = "c:Not:1 c:Eq:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_NE.get(), 3, |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:114",
        keys = "c:BEq.beq:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BEQ.get(), |a, b| a == b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:116",
        keys = "c:bne:4 c:Fin:1 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BNE.get(), |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:120",
        keys = "c:OfNat.ofNat:3 c:Fin:1 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.isValue", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &e)? else {
            return Ok(dcontinue());
        };
        let Some(lit) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if lit < n {
            return Ok(TransformStep::done(e));
        }
        Ok(TransformStep::done(to_expr(&n, v)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceFinMk",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:131",
        keys = "c:Fin.mk:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceFinMk", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_fin_mk(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_FIN_MK.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(n) = crate::meta::offset::eval_nat(m.meta_m(), &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(v) = nat_value(m, &args[1])? else {
            return Ok(dcontinue());
        };
        if n.is_zero() {
            return Ok(dcontinue());
        }
        let r = v.modulo(&n);
        Ok(TransformStep::done(to_expr(&n, r)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceOfNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:142",
        keys = "c:Fin.ofNat:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceOfNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_FIN_OF_NAT.get(), 3) {
            return Ok(dcontinue());
        }
        let first = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(e),
        ));
        let Some(n) = nat_value(m, &first)? else {
            return Ok(dcontinue());
        };
        if n.is_zero() {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        let r = k.modulo(&n);
        Ok(TransformStep::done(to_expr(&n, r)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:149",
        keys = "c:Fin.castSucc:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastSucc", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_op(
            m,
            e,
            N_CAST_SUCC.get(),
            2,
            |n| n.add(&one()),
            |_, v| v.clone(),
        )
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:155",
        keys = "c:Fin.castAdd:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_ADD.get(), 3) {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&n.add(&k), v)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceAddNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:162",
        keys = "c:Fin.addNat:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceAddNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_ADD_NAT.get(), 3) {
            return Ok(dcontinue());
        }
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some(k) = nat_value(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&n.add(&k), v.add(&k))))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceNatAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:169",
        keys = "c:Fin.natAdd:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceNatAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_nat_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_NAT_ADD.get(), 3) {
            return Ok(dcontinue());
        }
        let Some(k) = nat_value(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr(&k.add(&n), k.add(&v))))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:176",
        keys = "c:Fin.castLT:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastLT", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_lt(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_LT.get(), 4) {
            return Ok(dcontinue());
        }
        let ffa = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(&crate::data::vocab::expr::app_fn_bang(e)),
        ));
        let Some(n) = nat_value(m, &ffa)? else {
            return Ok(dcontinue());
        };
        let Some((_, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if v < n {
            return Ok(TransformStep::done(to_expr(&n, v)));
        }
        Ok(dcontinue())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceCastLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:186",
        keys = "c:Fin.castLE:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceCastLE", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_cast_le(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_CAST_LE.get(), 4) {
            return Ok(dcontinue());
        }
        let fa = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(e),
        ));
        let Some(k) = nat_value(m, &fa)? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        if n <= k {
            return Ok(TransformStep::done(to_expr(&k, v)));
        }
        Ok(dcontinue())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reduceSubNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:198",
        keys = "c:Fin.subNat:4 * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reduceSubNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_SUB_NAT.get(), 4) {
            return Ok(dcontinue());
        }
        let fa = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(e),
        ));
        let Some(k) = nat_value(m, &fa)? else {
            return Ok(dcontinue());
        };
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if k <= v {
            return Ok(TransformStep::done(to_expr(&n.sub(&k), v.sub(&k))));
        }
        Ok(dcontinue())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Fin.reducePred",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean:208",
        keys = "c:Fin.pred:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Fin.reducePred", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pred(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_PRED.get(), 3) {
            return Ok(dcontinue());
        }
        let Some((n, v)) = from_expr(m, &app_fn_arg(e))? else {
            return Ok(dcontinue());
        };
        if v.is_zero() {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(&n.sub(&one()), v.sub(&one()))))
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fin/derived.rs"]
pub mod derived;

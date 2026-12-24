//! The simprocs of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0) by their names: `reducePowMod` and the two shifts, and the entries of the
//! others, which the engine has ([`own`]).

use super::*;

/// `Nat.fromExpr? e` (`getNatValue?`).
pub(super) fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    crate::meta::lit_values::get_nat_value_q(m.meta_m(), e)
}

fn bin_args(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Nat, Nat)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(n) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(k) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((n, k)))
}

/// `reduceBin declName arity op e`.
fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((n, k)) => TransformStep::done(crate::data::vocab::expr::mk_nat_lit(op(&n, &k))),
        None => dcontinue(),
    })
}

/// `Nat.powMod b e m` (the runtime's `lean_nat_powmod`).
pub(super) fn pow_mod(b: &Nat, e: &Nat, m: &Nat) -> Nat {
    slean_rt::nat::powmod(b, e, m)
}

names! {
    N_POW_MOD = "Nat.powMod";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_NAT = "Nat";
    N_INST_BEQ_OF_DEC_EQ = "instBEqOfDecidableEq";
    N_INST_DEC_EQ_NAT = "instDecidableEqNat";
}

fn nat_ty() -> Expr {
    mk_const(N_NAT.get())
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn zero_us(k: usize) -> List<Level> {
    (0..k).fold(List::nil(), |l, _| List::cons(Level::zero(), l))
}

/// `mkBEqNatInstance`, a closed term built once per process (spec 002 FR16).
static MK_BEQ_NAT_INSTANCE: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    app_n(
        Expr::r#const(N_INST_BEQ_OF_DEC_EQ.get().clone(), zero_us(1)),
        &[nat_ty(), mk_const(N_INST_DEC_EQ_NAT.get())],
    )
});

/// `mkBEqNatInstance`: `mkAppN (mkConst ``instBEqOfDecidableEq [0]) #[Nat, instDecidableEqNat]`,
/// the shared closed term (also the module's global, `exports::mk_beq_nat_instance`).
pub fn mk_beq_nat_instance() -> Expr {
    MK_BEQ_NAT_INSTANCE.get().clone()
}

/// The compiled entries: each simproc as the IR has it (`Expr → SimpM Step` / `SimpM DStep`).
pub mod exports {

    /// `Nat.mkBEqNatInstance` (private), the module's global.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0.Nat.mkBEqNatInstance",
        module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat"
    )]
    pub fn mk_beq_nat_instance() -> Expr {
        super::mk_beq_nat_instance()
    }
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:52",
        keys = "c:Nat.succ:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSucc", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceSucc", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:63",
        keys = "c:HAdd.hAdd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceAdd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:65",
        keys = "c:HMul.hMul:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceMul", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:67",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceSub", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:69",
        keys = "c:HDiv.hDiv:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceDiv", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:71",
        keys = "c:HMod.hMod:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceMod", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceGcd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:110",
        keys = "c:Nat.gcd:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceGcd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gcd(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceGcd", e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:113",
        keys = "c:LT.lt:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceLT", &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:115",
        keys = "c:LT.lt:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceGT", &e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:117",
        keys = "c:BEq.beq:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceBEq", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:119",
        keys = "c:bne:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceBNe", e)
    }
    /// `Nat.isValue`: `let_expr OfNat.ofNat _ _ _ ← e | continue; done e`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:123",
        keys = "c:OfNat.ofNat:3 c:Nat:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Nat.isValue", monad = MetaSimpM, boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        Ok(super::own::value(m.meta_m(), e))
    }
    /// `Nat.reducePow`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reducePow",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:74",
        keys = "c:HPow.hPow:6 c:Nat:0 * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reducePow", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        let ctx = m.simp_ctx();
        super::own::dsimproc_in(m.meta_m(), ctx, "Nat.reducePow", e)
    }

    /// `Nat.reduceLog2`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceLog2",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:54",
        keys = "c:Nat.log2:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLog2", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_log2(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceLog2", e)
    }
    /// `Nat.reducePowMod`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reducePowMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:83",
        keys = "c:Nat.powMod:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reducePowMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        let Some(args) = match_expr(e, N_POW_MOD.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(b) = from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some(md) = from_expr(m, &args[2])? else {
            return Ok(dcontinue());
        };
        if md.is_zero() {
            let warning = {
                use lean_types::init::meta_types::SimpConfigApi as _;
                m.simp_ctx().config().warn_exponents()
            };
            if !crate::env::safe_exponentiation::check_exponent(
                m.meta_m().inner_mut(),
                k.clone(),
                warning,
            )? {
                return Ok(dcontinue());
            }
        }
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            pow_mod(&b, &k, &md),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:95",
        keys = "c:HAnd.hAnd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceAnd", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:97",
        keys = "c:HXor.hXor:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceXor", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:99",
        keys = "c:HOr.hOr:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "Nat.reduceOr", e)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:102",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        // `let_expr HShiftLeft.hShiftLeft _ _ _ _ n m := e`.
        let Some(args) = match_expr(e, N_HSHL.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some(n) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        if !check_shift_left(m, &n, &k)? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            n.shiftl(&k),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:106",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSHR.get(), 6, Nat::shiftr)
    }
    /// `Nat.reduceEqDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceEqDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:277",
        keys = "c:Eq:3 c:Nat:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceEqDiff", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq_diff(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceEqDiff", &e)
    }
    /// `Nat.reduceBeqDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceBeqDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:299",
        keys = "c:BEq.beq:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBeqDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceBeqDiff", e)
    }
    /// `Nat.reduceBneDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceBneDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:317",
        keys = "c:bne:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBneDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceBneDiff", e)
    }
    /// `Nat.reduceLeDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceLeDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:374",
        keys = "c:LE.le:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLeDiff", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le_diff(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceLeDiff", &e)
    }
    /// `Nat.reduceSubDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceSubDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:377",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSubDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceSubDiff", e)
    }
    /// `Nat.reduceDvd`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceDvd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:401",
        keys = "c:Dvd.dvd:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceDvd", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_dvd(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::meta_simproc(m.meta_m(), "Nat.reduceDvd", &e)
    }
}

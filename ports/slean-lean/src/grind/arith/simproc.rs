//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Simproc.lean`: grind's arithmetic
//! simprocs: `mkSemiringThm`, `expandPow01`, `expandDiv` (with `isNotFieldQuick`), `normInst`
//! and the `Nat`/`Int` instance normalizers built on it, `normNatOfNatInst`,
//! `normIntOfNatInst` (with `isNormNatNum`, `isNormIntNum`), `normNatCastNum` and
//! `normIntCastNum`. `normFieldInv` and `normPowRatInt` stay Lean's.
//!
//! Safe code over lean-types handles (`Meta.Simp`'s `SimpM`); entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use lean_obj::{Int, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::simp::types::{Result as SResult, ResultApi, Step, StepApi};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    NAT = "Nat",
    INT = "Int",
    BIT_VEC = "BitVec",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    INT64 = "Int64",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    SEMIRING = "Lean.Grind.Semiring",
    RING = "Lean.Grind.Ring",
    FIELD = "Lean.Grind.Field",
    POW_ZERO = "Lean.Grind.Semiring.pow_zero",
    POW_ONE = "Lean.Grind.Semiring.pow_one",
    HPOW = "HPow.hPow",
    HDIV = "HDiv.hDiv",
    HMUL = "HMul.hMul",
    HMUL_CLASS = "HMul",
    INV = "Inv",
    INV_INV = "Inv.inv",
    DIV_EQ_MUL_INV = "Lean.Grind.Field.div_eq_mul_inv",
    OF_NAT = "OfNat.ofNat",
    INST_OF_NAT_NAT = "instOfNatNat",
    INST_OF_NAT = "instOfNat",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
    NATCAST_EQ_OFNAT = "Lean.Grind.Semiring.natCast_eq_ofNat",
    NEG = "Neg",
    NEG_NEG = "Neg.neg",
    INTCAST_NONPOS = "Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos",
    INTCAST_NONNEG = "Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg",
}

fn meta<'b, 'a>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut()
}

fn c(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn const_levels(f: &Expr) -> List<Level> {
    match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn step_continue() -> Step {
    Step::r#continue(LOption::none())
}

fn step_done(expr: Expr, proof: Option<Expr>) -> Step {
    Step::done(SResult::mk(expr, LOption::from_option(proof), true))
}

fn step_visit(expr: Expr, proof: Option<Expr>) -> Step {
    Step::visit(SResult::mk(expr, LOption::from_option(proof), true))
}

/// `mkSemiringThm declName α`: `declName α inst` for `α`'s `Grind.Semiring` instance.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.mkSemiringThm", boxed)]
pub fn mk_semiring_thm(m: &mut MetaM<'_>, decl_name: Name, alpha: Expr) -> Res<LOption<Expr>> {
    let Some(u) = crate::meta::dec_level::exports::get_dec_level_q(m, alpha.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let semiring = Expr::app(
        c(SEMIRING.get(), List::from_vec(vec![u.clone()])),
        alpha.clone(),
    );
    let Some(inst) = crate::sym::synth_instance::synth_instance_meta_q(m, semiring)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    Ok(LOption::some(app_n(
        c(&decl_name, List::from_vec(vec![u])),
        &[alpha, inst],
    )))
}

/// `expandPow01 e`: `a ^ 0` and `a ^ 1` in a semiring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.expandPow01",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:44",
    keys = "c:HPow.hPow:6 * * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.expandPow01", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_pow01(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let (h, a) = spine(e);
    let Some([alpha, nat, alpha2, _, x, k]) = app_of(&h, &a, HPOW.get(), 6) else {
        return Ok(step_continue());
    };
    let (alpha, alpha2, x, k) = (alpha.clone(), alpha2.clone(), x.clone(), k.clone());
    let nat = meta(m).instantiate_mvars(nat.clone());
    let (nh, na) = spine(&nat);
    if app_of(&nh, &na, NAT.get(), 0).is_none() {
        return Ok(step_continue());
    }
    let Some(kv) = crate::meta::lit_values::exports::get_nat_value_q(meta(m), &k)?
        .get()
        .cloned()
    else {
        return Ok(step_continue());
    };
    if kv == Nat::small(0) {
        if !crate::grind::meta_calls::is_def_eq(meta(m), alpha.clone(), alpha2)? {
            return Ok(step_continue());
        }
        let Some(hp) = mk_semiring_thm(meta(m), POW_ZERO.get().clone(), alpha.clone())?
            .get()
            .cloned()
        else {
            return Ok(step_continue());
        };
        let r = crate::meta::app_builder::exports::mk_numeral(meta(m), alpha, Nat::small(1))?;
        return Ok(step_done(r, Some(Expr::app(hp, x))));
    }
    if kv == Nat::small(1) {
        if !crate::grind::meta_calls::is_def_eq(meta(m), alpha.clone(), alpha2)? {
            return Ok(step_continue());
        }
        let Some(hp) = mk_semiring_thm(meta(m), POW_ONE.get().clone(), alpha)?
            .get()
            .cloned()
        else {
            return Ok(step_continue());
        };
        return Ok(step_done(x.clone(), Some(Expr::app(hp, x))));
    }
    Ok(step_continue())
}

/// `isNotFieldQuick type` (private; `notField` names `Int64` twice and not `UInt64`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Simproc.0.Lean.Meta.Grind.Arith.isNotFieldQuick",
    boxed
)]
pub fn is_not_field_quick(ty: &Expr) -> bool {
    let mut f = ty;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    [
        NAT.get(),
        INT.get(),
        BIT_VEC.get(),
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        INT64.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
    ]
    .contains(&decl_name)
}

fn synth(m: &mut MetaM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_meta_q(m, ty)?
        .get()
        .cloned())
}

/// `expandDiv e`: `a / b` as `a * b⁻¹` in a field.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.expandDiv",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:68",
    keys = "c:HDiv.hDiv:6 * * * * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.expandDiv", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_div(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let e = meta(m).instantiate_mvars(e);
    let (f, a) = spine(&e);
    let Some([alpha, beta, gamma, _, x, y]) = app_of(&f, &a, HDIV.get(), 6) else {
        return Ok(step_continue());
    };
    let (alpha, beta, gamma, x, y) = (
        alpha.clone(),
        beta.clone(),
        gamma.clone(),
        x.clone(),
        y.clone(),
    );
    if is_not_field_quick(&alpha) {
        return Ok(step_continue());
    }
    if !crate::grind::meta_calls::is_def_eq(meta(m), alpha.clone(), beta)? {
        return Ok(step_continue());
    }
    if !crate::grind::meta_calls::is_def_eq(meta(m), alpha.clone(), gamma)? {
        return Ok(step_continue());
    }
    let us = const_levels(&f);
    let lv: Vec<Level> = us.iter().cloned().collect();
    let [u, _, _] = lv.as_slice() else {
        return Ok(step_continue());
    };
    let u1 = List::from_vec(vec![u.clone()]);
    let field = Expr::app(c(FIELD.get(), u1.clone()), alpha.clone());
    let Some(field_inst) = synth(meta(m), field)? else {
        return Ok(step_continue());
    };
    let Some(mul_inst) = synth(
        meta(m),
        app_n(
            c(HMUL_CLASS.get(), us.clone()),
            &[alpha.clone(), alpha.clone(), alpha.clone()],
        ),
    )?
    else {
        return Ok(step_continue());
    };
    let Some(inv_inst) = synth(meta(m), Expr::app(c(INV.get(), u1.clone()), alpha.clone()))? else {
        return Ok(step_continue());
    };
    let inv = app_n(
        c(INV_INV.get(), u1.clone()),
        &[alpha.clone(), inv_inst, y.clone()],
    );
    let expr = app_n(
        c(HMUL.get(), us),
        &[
            alpha.clone(),
            alpha.clone(),
            alpha.clone(),
            mul_inst,
            x.clone(),
            inv,
        ],
    );
    let proof = app_n(c(DIV_EQ_MUL_INV.get(), u1), &[alpha, field_inst, x, y]);
    Ok(step_visit(expr, Some(proof)))
}

/// `normInst instPos inst e`: the instance argument at `instPos` replaced by the canonical
/// `inst` when they are definitionally equal (instances transparency).
pub fn norm_inst(
    m: &mut MetaSimpM<'_>,
    inst_pos: usize,
    inst: &Expr,
    e: Expr,
) -> Res<TransformStep> {
    let mut args = Vec::new();
    let mut f = &e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    if inst_pos >= args.len() {
        return Ok(TransformStep::r#continue(LOption::none()));
    }
    let inst_curr = args[inst_pos].clone();
    if lean_glue::instances::lean_expr_eqv(inst.obj(), inst_curr.obj()) {
        return Ok(TransformStep::r#continue(LOption::none()));
    }
    let ok = meta(m).with_transparency(
        lean_types::init::meta_types::TransparencyMode::Instances,
        |mm| crate::grind::meta_calls::is_def_eq(mm, inst.clone(), inst_curr.clone()),
    )?;
    if !ok {
        return Ok(TransformStep::r#continue(LOption::none()));
    }
    let f = f.clone();
    args[inst_pos] = inst.clone();
    Ok(TransformStep::visit(args.into_iter().fold(f, Expr::app)))
}

macro_rules! norm_insts {
    ($($(#[$a:meta])* $name:ident = $pos:expr, $inst:expr;)*) => {$(
        /// One of the `normInst` dsimprocs.
        $(#[$a])*
        pub fn $name(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
            norm_inst(m, $pos, $inst.get(), e)
        }
    )*};
}

norm_insts! {
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatAddInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:114",
        keys = "c:HAdd.hAdd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatAddInst", boxed)] norm_nat_add_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_H_ADD;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatMulInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:115",
        keys = "c:HMul.hMul:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatMulInst", boxed)] norm_nat_mul_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_H_MUL;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatSubInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:116",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatSubInst", boxed)] norm_nat_sub_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_H_SUB;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatDivInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:117",
        keys = "c:HDiv.hDiv:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatDivInst", boxed)] norm_nat_div_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_H_DIV;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatModInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:118",
        keys = "c:HMod.hMod:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatModInst", boxed)] norm_nat_mod_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_MOD;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatPowInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:119",
        keys = "c:HPow.hPow:6 c:Nat:0 * c:Nat:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatPowInst", boxed)] norm_nat_pow_inst = 3, crate::lean_globals::lean::expr::NAT_MK_INST_H_POW;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntNegInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:137",
        keys = "c:Neg.neg:3 c:Int:0 * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntNegInst", boxed)] norm_int_neg_inst = 1, crate::lean_globals::lean::expr::MK_INST_NEG;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntAddInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:138",
        keys = "c:HAdd.hAdd:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntAddInst", boxed)] norm_int_add_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_H_ADD;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntMulInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:139",
        keys = "c:HMul.hMul:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntMulInst", boxed)] norm_int_mul_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_H_MUL;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntSubInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:140",
        keys = "c:HSub.hSub:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntSubInst", boxed)] norm_int_sub_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_H_SUB;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntDivInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:141",
        keys = "c:HDiv.hDiv:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntDivInst", boxed)] norm_int_div_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_H_DIV;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntModInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:142",
        keys = "c:HMod.hMod:6 c:Int:0 c:Int:0 c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntModInst", boxed)] norm_int_mod_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_MOD;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normIntPowInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:143",
        keys = "c:HPow.hPow:6 c:Int:0 * c:Int:0 * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntPowInst", boxed)] norm_int_pow_inst = 3, crate::lean_globals::lean::expr::INT_MK_INST_H_POW;
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Meta.Grind.Arith.normNatCastInst",
        lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:144",
        keys = "c:NatCast.natCast:3 c:Int:0 * *",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatCastInst", boxed)] norm_nat_cast_inst = 1, crate::lean_globals::lean::expr::MK_INST_NAT_CAST;
}

fn is_raw_nat_lit(n: &Expr) -> bool {
    match n.view() {
        ExprView::Lit { a0 } => matches!(a0.view(), LiteralView::NatVal { .. }),
        _ => false,
    }
}

fn app_arg_of_arity1(inst: &Expr, n: &Name) -> Option<Expr> {
    if let ExprView::App { r#fn, arg } = inst.view() {
        if is_const_of(r#fn, n) {
            return Some(arg.clone());
        }
    }
    None
}

/// `isNormNatNum α n inst` (private).
fn is_norm_nat_num(alpha: &Expr, n: &Expr, inst: &Expr) -> bool {
    if !is_const_of(alpha, NAT.get()) || !is_raw_nat_lit(n) {
        return false;
    }
    match app_arg_of_arity1(inst, INST_OF_NAT_NAT.get()) {
        Some(a) => lean_glue::instances::lean_expr_eqv(a.obj(), n.obj()),
        None => false,
    }
}

/// `normNatOfNatInst e`: a `Nat` numeral in normal form (`instOfNatNat n`).
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normNatOfNatInst",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:130",
    keys = "c:OfNat.ofNat:3 c:Nat:0 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatOfNatInst", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_nat_of_nat_inst(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    let (h, a) = spine(&e);
    let Some([alpha, n, inst]) = app_of(&h, &a, OF_NAT.get(), 3) else {
        return Ok(TransformStep::r#continue(LOption::none()));
    };
    if is_norm_nat_num(alpha, n, inst) {
        return Ok(TransformStep::done(e));
    }
    let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(meta(m), &e)?
        .get()
        .cloned()
    else {
        return Ok(TransformStep::r#continue(LOption::none()));
    };
    Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(v)))
}

/// `isNormIntNum α n inst` (private).
fn is_norm_int_num(alpha: &Expr, n: &Expr, inst: &Expr) -> bool {
    if !is_const_of(alpha, INT.get()) || !is_raw_nat_lit(n) {
        return false;
    }
    match app_arg_of_arity1(inst, INST_OF_NAT.get()) {
        Some(a) => lean_glue::instances::lean_expr_eqv(a.obj(), n.obj()),
        None => false,
    }
}

/// `normIntOfNatInst e`: an `Int` numeral in normal form (`instOfNat n`).
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normIntOfNatInst",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:155",
    keys = "c:OfNat.ofNat:3 c:Int:0 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntOfNatInst", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_int_of_nat_inst(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    let (h, a) = spine(&e);
    let Some([alpha, n, inst]) = app_of(&h, &a, OF_NAT.get(), 3) else {
        return Ok(TransformStep::r#continue(LOption::none()));
    };
    if is_norm_int_num(alpha, n, inst) {
        return Ok(TransformStep::done(e));
    }
    let Some(v) = crate::meta::lit_values::exports::get_int_value_q(meta(m), e.clone())?
        .get()
        .cloned()
    else {
        return Ok(TransformStep::r#continue(LOption::none()));
    };
    Ok(TransformStep::done(crate::data::vocab::expr3::mk_int_lit(
        &v,
    )))
}

/// `normNatCastNum e`: `↑n` of a `Nat` numeral as a numeral of the semiring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normNatCastNum",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:162",
    keys = "c:NatCast.natCast:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normNatCastNum", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_nat_cast_num(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let (f, a) = spine(e);
    let Some([alpha, _, x]) = app_of(&f, &a, NAT_CAST.get(), 3) else {
        return Ok(step_continue());
    };
    let (alpha, x) = (alpha.clone(), x.clone());
    let Some(k) = crate::meta::lit_values::exports::get_nat_value_q(meta(m), &x)?
        .get()
        .cloned()
    else {
        return Ok(step_continue());
    };
    let us = const_levels(&f);
    let semiring = Expr::app(c(SEMIRING.get(), us.clone()), alpha.clone());
    let Some(inst) = synth(meta(m), semiring)? else {
        return Ok(step_continue());
    };
    let n = crate::meta::app_builder::exports::mk_numeral(meta(m), alpha.clone(), k)?;
    let h = app_n(c(NATCAST_EQ_OFNAT.get(), us), &[alpha, inst, x]);
    Ok(step_done(n, Some(h)))
}

/// `normIntCastNum e`: `↑i` of an `Int` numeral as a (negated) numeral of the ring.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normIntCastNum",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:173",
    keys = "c:IntCast.intCast:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normIntCastNum", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_int_cast_num(m: &mut MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let (f, a) = spine(e);
    let Some([alpha, _, x]) = app_of(&f, &a, INT_CAST.get(), 3) else {
        return Ok(step_continue());
    };
    let (alpha, x) = (alpha.clone(), x.clone());
    let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(m), x.clone())?
        .get()
        .cloned()
    else {
        return Ok(step_continue());
    };
    let us = const_levels(&f);
    let ring = Expr::app(c(RING.get(), us.clone()), alpha.clone());
    let Some(ring_inst) = synth(meta(m), ring)? else {
        return Ok(step_continue());
    };
    let n = crate::meta::app_builder::exports::mk_numeral(meta(m), alpha.clone(), k.nat_abs())?;
    let rfl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
    if k < Int::from_i64(0) {
        let Some(neg_inst) = synth(meta(m), Expr::app(c(NEG.get(), us.clone()), alpha.clone()))?
        else {
            return Ok(step_continue());
        };
        let n = app_n(c(NEG_NEG.get(), us.clone()), &[alpha.clone(), neg_inst, n]);
        let h = app_n(c(INTCAST_NONPOS.get(), us), &[alpha, ring_inst, x, rfl]);
        return Ok(step_done(n, Some(h)));
    }
    let h = app_n(c(INTCAST_NONNEG.get(), us), &[alpha, ring_inst, x, rfl]);
    Ok(step_done(n, Some(h)))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `normInst`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normInst", boxed)]
pub fn entry_norm_inst(
    m: &mut MetaSimpM<'_>,
    inst_pos: &Nat,
    inst: Expr,
    e: Expr,
) -> Res<TransformStep> {
    let pos = inst_pos.to_u64().map_or(usize::MAX, |v| v as usize);
    norm_inst(m, pos, &inst, e)
}

/// `isNormNatNum`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Simproc.0.Lean.Meta.Grind.Arith.isNormNatNum",
    boxed
)]
pub fn entry_is_norm_nat_num(alpha: &Expr, n: &Expr, inst: &Expr) -> bool {
    is_norm_nat_num(alpha, n, inst)
}

/// `isNormIntNum`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Simproc.0.Lean.Meta.Grind.Arith.isNormIntNum",
    boxed
)]
pub fn entry_is_norm_int_num(alpha: &Expr, n: &Expr, inst: &Expr) -> bool {
    is_norm_int_num(alpha, n, inst)
}

/// `addSimproc s`: grind's arithmetic simprocs added (`expandPow01` and `expandDiv` as post,
/// the instance and numeral normalizers as pre), in `Simproc.lean`'s order.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.addSimproc", boxed)]
pub fn add_simproc(
    m: &mut lean_types::monad::CoreM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> crate::grind::handles::Res<lean_types::lean::meta::tactic::simp::types::Simprocs> {
    const SIMPROCS: [(&str, bool); 22] = [
        ("expandPow01", true),
        ("expandDiv", true),
        ("normNatAddInst", false),
        ("normNatMulInst", false),
        ("normNatSubInst", false),
        ("normNatDivInst", false),
        ("normNatModInst", false),
        ("normNatPowInst", false),
        ("normNatOfNatInst", false),
        ("normIntNegInst", false),
        ("normIntAddInst", false),
        ("normIntMulInst", false),
        ("normIntSubInst", false),
        ("normIntDivInst", false),
        ("normIntModInst", false),
        ("normIntPowInst", false),
        ("normNatCastInst", false),
        ("normIntOfNatInst", false),
        ("normNatCastNum", false),
        ("normIntCastNum", false),
        ("normPowRatInt", false),
        ("normFieldInv", false),
    ];
    let base = ["Lean", "Meta", "Grind", "Arith"]
        .iter()
        .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
            lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
        });
    let mut s = s;
    for (n, post) in SIMPROCS.iter() {
        let name = lean_types::init::prelude::Name::str(base.clone(), lean_obj::LString::new(n));
        s = crate::simp::simproc::simprocs_add(m, s, name, *post)?;
    }
    Ok(s)
}

name! {
    NFI_INV = "Inv.inv",
    NFI_NAT_CAST = "NatCast.natCast",
    NFI_OF_NAT = "OfNat.ofNat",
}

/// `normFieldInv` (simproc): an inverse in a field normalized to its numeral value
/// (`normFieldExpr?`, kernel-checked), unless its argument is already a cast or a numeral.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.Arith.normFieldInv",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:81",
    keys = "c:Inv.inv:3 * * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normFieldInv", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_field_inv(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    // The monadic `let_expr`: `instantiateMVarsIfMVarApp`.
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(m), &e);
    let (f, a) = spine(&e);
    let Some([alpha, _, arg]) = app_of(&f, &a, NFI_INV.get(), 3) else {
        return Ok(step_continue());
    };
    let (alpha, arg) = (alpha.clone(), arg.clone());
    if is_not_field_quick(&alpha) {
        return Ok(step_continue());
    }
    let (g, b) = spine(&arg);
    if app_of(&g, &b, NFI_NAT_CAST.get(), 3).is_some()
        || app_of(&g, &b, NFI_OF_NAT.get(), 3).is_some()
    {
        return Ok(step_continue());
    }
    let Some(p) =
        crate::grind::arith::field_norm_num::norm_field_expr_q(meta(m), e.clone(), alpha)?
            .get()
            .cloned()
    else {
        return Ok(step_continue());
    };
    let (expr, h) = (p.fst().clone(), p.snd().clone());
    crate::meta::check::exports::check_with_kernel(meta(m), h.clone())?;
    Ok(step_done(expr, Some(h)))
}

name! {
    NPRI_HPOW = "HPow.hPow",
}

/// `normPowRatInt` (dsimproc): a rational numeral to a nonnegative integer numeral power
/// evaluated (`toExpr (v₁ ^ v₂)`), when `checkExponent` allows the exponent.
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.Arith.normPowRatInt",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Simproc.lean:190",
    keys = "c:HPow.hPow:6 c:Rat:0 c:Int:0 c:Rat:0 * * *",
    sets = "simp seval"
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normPowRatInt", boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn norm_pow_rat_int(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let cont = || Ok(TransformStep::r#continue(LOption::none()));
    // The monadic `let_expr`: `instantiateMVarsIfMVarApp`.
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(m), &e);
    let (h, args) = spine(&e);
    let Some([_, _, _, _, a, b]) = app_of(&h, &args, NPRI_HPOW.get(), 6) else {
        return cont();
    };
    let (a, b) = (a.clone(), b.clone());
    let Some(v1) = crate::meta::lit_values::exports::get_rat_value_q(meta(m), a)?
        .get()
        .cloned()
    else {
        return cont();
    };
    let Some(v2) = crate::meta::lit_values::exports::get_int_value_q(meta(m), b)?
        .get()
        .cloned()
    else {
        return cont();
    };
    let warning = m.inner().ctx().config().warn_exponents();
    if !crate::env::safe_exponentiation::check_exponent(meta(m).inner_mut(), v2.nat_abs(), warning)?
    {
        return cont();
    }
    if v2 < lean_obj::Int::from_i64(0) {
        // `Rat.zpow_neg` is a normalization rule.
        return cont();
    }
    let p = slean_init::arith::init::data::rat::basic::pow(v1, &v2.nat_abs());
    Ok(TransformStep::done(
        crate::grind::arith::field_norm_num::rat_to_expr(&p),
    ))
}

type NameHashSet = lean_types::lean_std::data::hash_set::basic::HashSet<Name>;

static NOT_FIELD: lean_obj::LeanLazy<NameHashSet> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::HashSetExt;
    [
        "Nat", "Int", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16", "Int32",
        "Int64",
    ]
    .iter()
    .fold(<NameHashSet as HashSetExt<Name>>::empty(), |s, x| {
        s.insert(Name::str(Name::anonymous(), lean_obj::LString::new(x)))
    })
});

/// `notField` (private): the `foldl` insert of its names into `{}`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Simproc.0.Lean.Meta.Grind.Arith.notField",
    module = "Lean.Meta.Tactic.Grind.Arith.Simproc"
)]
pub fn not_field() -> NameHashSet {
    NOT_FIELD.get().clone()
}

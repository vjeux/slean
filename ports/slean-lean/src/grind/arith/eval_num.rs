//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/EvalNum.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): evaluating the simple `Nat` and `Int` expressions of the
//! type classes that configure `grind` (`evalNat?`, `evalInt?`), with the structural instance
//! tests (`grind` canonicalizes terms) and the exponent threshold of `grind`'s configuration
//! (`checkExp`).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::Res;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat};
use lean_types::Option as LOption;
use lean_types::lean::expr::Expr;
use lean_types::monad::{GrindM, MetaM, SymM};
use lean_types::prelude::*;

name! {
    NAT_ZERO = "Nat.zero",
    NAT_SUCC = "Nat.succ",
    INT_TO_NAT = "Int.toNat",
    INT_NAT_ABS = "Int.natAbs",
    HADD = "HAdd.hAdd",
    HMUL = "HMul.hMul",
    HSUB = "HSub.hSub",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    OF_NAT = "OfNat.ofNat",
    NEG = "Neg.neg",
    NAT_CAST = "NatCast.natCast",
    NAT_CAST2 = "Nat.cast",
    INST_NAT_CAST_INT = "instNatCastInt",
}

fn grind_sym<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut()
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    grind_sym(m).inner_mut()
}

/// A `Nat` in a message (`ToFormat Nat`).
fn nat_msg(n: &Nat) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `checkExp k`: fails (with an issue) when `k` exceeds `grind`'s `exp` threshold.
pub fn check_exp(m: &mut GrindM<'_>, k: &Nat) -> Res<Option<()>> {
    let exp = m.inner().ctx().config().exp().clone();
    if k > &exp {
        let msg = crate::m!(
            "exponent ",
            nat_msg(k),
            " exceeds threshold for exponentiation `(exp := ",
            nat_msg(&exp),
            ")`"
        );
        crate::sym::sym_m::report_issue_if_verbose(grind_sym(m), msg)?;
        return Ok(None);
    }
    Ok(Some(()))
}

/// `a ^ k` on integers (`Int.pow`).
pub(crate) fn int_pow(a: &Int, k: &Nat) -> Int {
    let mut r = Int::from_i64(1);
    let mut base = a.clone();
    let mut k = k.clone();
    let two = Nat::small(2);
    while !k.is_zero() {
        if !k.modulo(&two).is_zero() {
            r = r.mul(&base);
        }
        k = k.div(&two);
        if !k.is_zero() {
            base = base.mul(&base);
        }
    }
    r
}

/// `guard (← test inst)` (a structural instance test).
macro_rules! guard {
    ($m:expr, $test:expr, $inst:expr) => {
        if !$test(grind_meta($m), $inst.clone())? {
            return Ok(None);
        }
    };
}

/// `?` for `OptionT`: the value, or `failure`.
macro_rules! opt {
    ($e:expr) => {
        match $e? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}

/// `match_expr e`'s discriminant: instantiated (when its head is a metavariable) and cleaned of
/// annotations.
fn discr(m: &mut GrindM<'_>, e: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(
        crate::meta::offset::instantiate_mvars_if_mvar_app(grind_meta(m), e),
    )
}

/// `evalNatCore e` (private).
fn eval_nat_core(m: &mut GrindM<'_>, e: &Expr) -> Res<Option<Nat>> {
    let d = discr(m, e);
    let (f, args) = spine(&d);
    if app_of(&f, &args, NAT_ZERO.get(), 0).is_some() {
        return Ok(Some(Nat::small(0)));
    }
    if let Some([a]) = app_of(&f, &args, NAT_SUCC.get(), 1) {
        let v = opt!(eval_nat_core(m, a));
        return Ok(Some(v.add(&Nat::small(1))));
    }
    if let Some([a]) = app_of(&f, &args, INT_TO_NAT.get(), 1) {
        let v = opt!(eval_int_core(m, a));
        return Ok(Some(v.to_nat()));
    }
    if let Some([a]) = app_of(&f, &args, INT_NAT_ABS.get(), 1) {
        let v = opt!(eval_int_core(m, a));
        return Ok(Some(v.nat_abs()));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HADD.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_add_nat,
            inst
        );
        let x = opt!(eval_nat_core(m, a));
        let y = opt!(eval_nat_core(m, b));
        return Ok(Some(x.add(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HMUL.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_mul_nat,
            inst
        );
        let x = opt!(eval_nat_core(m, a));
        let y = opt!(eval_nat_core(m, b));
        return Ok(Some(x.mul(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HSUB.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_sub_nat,
            inst
        );
        let x = opt!(eval_nat_core(m, a));
        let y = opt!(eval_nat_core(m, b));
        return Ok(Some(x.sub(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HDIV.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_div_nat,
            inst
        );
        let x = opt!(eval_nat_core(m, a));
        let y = opt!(eval_nat_core(m, b));
        return Ok(Some(x.div(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HMOD.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_mod_nat,
            inst
        );
        let x = opt!(eval_nat_core(m, a));
        let y = opt!(eval_nat_core(m, b));
        return Ok(Some(x.modulo(&y)));
    }
    if app_of(&f, &args, OF_NAT.get(), 3).is_some() {
        // `getNatValue? e` (`Meta.getNatValue?`), of the original term.
        return crate::meta::lit_values::get_nat_value_q(grind_meta(m), e);
    }
    if let Some([_, _, _, inst, a, k]) = app_of(&f, &args, HPOW.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::nat_s_is_inst_h_pow_nat,
            inst
        );
        let k = opt!(eval_nat_core(m, k));
        opt!(check_exp(m, &k));
        let a = opt!(eval_nat_core(m, a));
        return Ok(Some(slean_rt::nat::pow(&a, &k)));
    }
    Ok(None)
}

/// `evalIntCore e` (private).
fn eval_int_core(m: &mut GrindM<'_>, e: &Expr) -> Res<Option<Int>> {
    let d = discr(m, e);
    let (f, args) = spine(&d);
    if let Some([_, i, a]) = app_of(&f, &args, NEG.get(), 3) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_neg_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        return Ok(Some(x.neg()));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HADD.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_add_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        let y = opt!(eval_int_core(m, b));
        return Ok(Some(x.add(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HSUB.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_sub_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        let y = opt!(eval_int_core(m, b));
        return Ok(Some(x.sub(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HMUL.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        let y = opt!(eval_int_core(m, b));
        return Ok(Some(x.mul(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HDIV.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_div_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        let y = opt!(eval_int_core(m, b));
        return Ok(Some(x.ediv(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HMOD.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_mod_int,
            i
        );
        let x = opt!(eval_int_core(m, a));
        let y = opt!(eval_int_core(m, b));
        return Ok(Some(x.emod(&y)));
    }
    if let Some([_, _, _, i, a, k]) = app_of(&f, &args, HPOW.get(), 6) {
        guard!(
            m,
            crate::meta::inst_testers::exports::int_s_is_inst_h_pow_int,
            i
        );
        let a = opt!(eval_int_core(m, a));
        let k = opt!(eval_nat_core(m, k));
        opt!(check_exp(m, &k));
        return Ok(Some(int_pow(&a, &k)));
    }
    if app_of(&f, &args, OF_NAT.get(), 3).is_some() {
        // `getIntValue? e` (`Meta.getIntValue?`), of the original term.
        return crate::meta::lit_values::get_int_value_q(grind_meta(m), e);
    }
    if let Some([_, i, a]) = app_of(&f, &args, NAT_CAST.get(), 3) {
        if !is_inst_nat_cast_int(grind_meta(m), i) {
            return Ok(None);
        }
        let v = opt!(eval_nat_core(m, a));
        return Ok(Some(v.to_int()));
    }
    if let Some([_, i, a]) = app_of(&f, &args, NAT_CAST2.get(), 3) {
        if !is_inst_nat_cast_int(grind_meta(m), i) {
            return Ok(None);
        }
        let v = opt!(eval_nat_core(m, a));
        return Ok(Some(v.to_int()));
    }
    Ok(None)
}

/// `let_expr instNatCastInt ← i`: `i` (instantiated, cleaned of annotations) is the constant
/// `instNatCastInt`.
fn is_inst_nat_cast_int(m: &mut MetaM<'_>, i: &Expr) -> bool {
    let i = crate::data::vocab::expr2::cleanup_annotations(
        crate::meta::offset::instantiate_mvars_if_mvar_app(m, i),
    );
    let (f, args) = spine(&i);
    app_of(&f, &args, INST_NAT_CAST_INT.get(), 0).is_some()
}

/// `evalNat? e`.
pub fn eval_nat_q(m: &mut GrindM<'_>, e: &Expr) -> Res<Option<Nat>> {
    eval_nat_core(m, e)
}

/// `evalInt? e`.
pub fn eval_int_q(m: &mut GrindM<'_>, e: &Expr) -> Res<Option<Int>> {
    eval_int_core(m, e)
}

// ----- C entries (the compiled signatures' argument forms)

/// `checkExp k` (`OptionT GrindM Unit`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.checkExp", boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_check_exp(m: &mut GrindM<'_>, k: Nat) -> Res<LOption<lean_obj::Obj>> {
    Ok(LOption::from_option(
        check_exp(m, &k)?.map(|_| lean_obj::Obj::boxed(0)),
    ))
}

/// `evalNat? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.evalNat?", boxed)]
pub fn entry_eval_nat_q(m: &mut GrindM<'_>, e: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(eval_nat_q(m, &e)?))
}

/// `evalInt? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.evalInt?", boxed)]
pub fn entry_eval_int_q(m: &mut GrindM<'_>, e: Expr) -> Res<LOption<Int>> {
    Ok(LOption::from_option(eval_int_q(m, &e)?))
}

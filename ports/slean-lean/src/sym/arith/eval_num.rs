//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/EvalNum.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): evaluating the simple `Nat` and `Int` expressions of type
//! classes (`evalNat?`, `evalInt?`) and splitting `Nat` offsets (`isOffset?`), with the
//! structural instance tests (`Sym.Canon` has already run).
//!
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::meta::inst_testers;
use crate::sym::arith::types::get_exp_threshold;
use crate::sym::expr_match::safe::{app_of, spine_m};
use crate::sym::lit_values::{get_int_value, get_nat_value};
use lean_obj::{Int, Nat};
use lean_types::Option as LOption;
use lean_types::ProdApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_init::arith::init::data::int::basic::pow as int_pow;

type Res<T> = Result<T, Exception>;

names! {
    NAT_ZERO = "Nat.zero";
    NAT_SUCC = "Nat.succ";
    INT_TO_NAT = "Int.toNat";
    INT_NAT_ABS = "Int.natAbs";
    HADD = "HAdd.hAdd";
    HMUL = "HMul.hMul";
    HSUB = "HSub.hSub";
    HDIV = "HDiv.hDiv";
    HMOD = "HMod.hMod";
    HPOW = "HPow.hPow";
    OF_NAT = "OfNat.ofNat";
    NEG = "Neg.neg";
    NAT_CAST = "NatCast.natCast";
    NAT_CAST2 = "Nat.cast";
    INST_NAT_CAST_INT = "instNatCastInt";
}

/// A `Nat` in a message (`ToFormat Nat`).
fn nat_msg(n: &Nat) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `checkExp k`: fails (with an issue) when `k` exceeds the exponent threshold.
pub fn check_exp(s: &mut SymM<'_>, k: &Nat) -> Res<Option<()>> {
    let exp = get_exp_threshold(s)?;
    if k > &exp {
        let msg = crate::m!(
            "exponent ",
            nat_msg(k),
            " exceeds threshold for exponentiation `(exp := ",
            nat_msg(&exp),
            ")`"
        );
        crate::sym::sym_m::report_issue_if_verbose(s, msg)?;
        return Ok(None);
    }
    Ok(Some(()))
}

/// `guard (← test inst)`.
macro_rules! guard {
    ($s:expr, $test:expr, $inst:expr) => {
        if !inst_testers::is_inst($s.inner_mut(), $test, $inst) {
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

/// `evalNatCore e` (private).
fn eval_nat_core(s: &mut SymM<'_>, e: &Expr) -> Res<Option<Nat>> {
    let (f, args) = spine_m(s.inner_mut(), e);
    if app_of(&f, &args, NAT_ZERO.get(), 0).is_some() {
        return Ok(Some(Nat::small(0)));
    }
    if let Some([a]) = app_of(&f, &args, NAT_SUCC.get(), 1) {
        let v = opt!(eval_nat_core(s, a));
        return Ok(Some(v.add(&Nat::small(1))));
    }
    if let Some([a]) = app_of(&f, &args, INT_TO_NAT.get(), 1) {
        let v = opt!(eval_int_core(s, a));
        return Ok(Some(v.to_nat()));
    }
    if let Some([a]) = app_of(&f, &args, INT_NAT_ABS.get(), 1) {
        let v = opt!(eval_int_core(s, a));
        return Ok(Some(v.nat_abs()));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HADD.get(), 6) {
        guard!(s, &inst_testers::nat::HADD, inst);
        let x = opt!(eval_nat_core(s, a));
        let y = opt!(eval_nat_core(s, b));
        return Ok(Some(x.add(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HMUL.get(), 6) {
        guard!(s, &inst_testers::nat::HMUL, inst);
        let x = opt!(eval_nat_core(s, a));
        let y = opt!(eval_nat_core(s, b));
        return Ok(Some(x.mul(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HSUB.get(), 6) {
        guard!(s, &inst_testers::nat::HSUB, inst);
        let x = opt!(eval_nat_core(s, a));
        let y = opt!(eval_nat_core(s, b));
        return Ok(Some(x.sub(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HDIV.get(), 6) {
        guard!(s, &inst_testers::nat::HDIV, inst);
        let x = opt!(eval_nat_core(s, a));
        let y = opt!(eval_nat_core(s, b));
        return Ok(Some(x.div(&y)));
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&f, &args, HMOD.get(), 6) {
        guard!(s, &inst_testers::nat::HMOD, inst);
        let x = opt!(eval_nat_core(s, a));
        let y = opt!(eval_nat_core(s, b));
        return Ok(Some(x.modulo(&y)));
    }
    if app_of(&f, &args, OF_NAT.get(), 3).is_some() {
        return Ok(get_nat_value(e));
    }
    if let Some([_, _, _, inst, a, k]) = app_of(&f, &args, HPOW.get(), 6) {
        guard!(s, &inst_testers::nat::HPOW, inst);
        let k = opt!(eval_nat_core(s, k));
        opt!(check_exp(s, &k));
        let a = opt!(eval_nat_core(s, a));
        return Ok(Some(slean_rt::nat::pow(&a, &k)));
    }
    Ok(None)
}

/// `evalIntCore e` (private).
fn eval_int_core(s: &mut SymM<'_>, e: &Expr) -> Res<Option<Int>> {
    let (f, args) = spine_m(s.inner_mut(), e);
    if let Some([_, i, a]) = app_of(&f, &args, NEG.get(), 3) {
        guard!(s, &inst_testers::int::NEG, i);
        let x = opt!(eval_int_core(s, a));
        return Ok(Some(x.neg()));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HADD.get(), 6) {
        guard!(s, &inst_testers::int::HADD, i);
        let x = opt!(eval_int_core(s, a));
        let y = opt!(eval_int_core(s, b));
        return Ok(Some(x.add(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HSUB.get(), 6) {
        guard!(s, &inst_testers::int::HSUB, i);
        let x = opt!(eval_int_core(s, a));
        let y = opt!(eval_int_core(s, b));
        return Ok(Some(x.sub(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HMUL.get(), 6) {
        guard!(s, &inst_testers::int::HMUL, i);
        let x = opt!(eval_int_core(s, a));
        let y = opt!(eval_int_core(s, b));
        return Ok(Some(x.mul(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HDIV.get(), 6) {
        guard!(s, &inst_testers::int::HDIV, i);
        let x = opt!(eval_int_core(s, a));
        let y = opt!(eval_int_core(s, b));
        return Ok(Some(x.ediv(&y)));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HMOD.get(), 6) {
        guard!(s, &inst_testers::int::HMOD, i);
        let x = opt!(eval_int_core(s, a));
        let y = opt!(eval_int_core(s, b));
        return Ok(Some(x.emod(&y)));
    }
    if let Some([_, _, _, i, a, k]) = app_of(&f, &args, HPOW.get(), 6) {
        guard!(s, &inst_testers::int::HPOW, i);
        let a = opt!(eval_int_core(s, a));
        let k = opt!(eval_nat_core(s, k));
        opt!(check_exp(s, &k));
        return Ok(Some(int_pow(&a, &k)));
    }
    if app_of(&f, &args, OF_NAT.get(), 3).is_some() {
        return Ok(get_int_value(e));
    }
    if let Some([_, i, a]) = app_of(&f, &args, NAT_CAST.get(), 3) {
        if !is_inst_nat_cast_int(s, i) {
            return Ok(None);
        }
        let v = opt!(eval_nat_core(s, a));
        return Ok(Some(v.to_int()));
    }
    if let Some([_, i, a]) = app_of(&f, &args, NAT_CAST2.get(), 3) {
        if !is_inst_nat_cast_int(s, i) {
            return Ok(None);
        }
        let v = opt!(eval_nat_core(s, a));
        return Ok(Some(v.to_int()));
    }
    Ok(None)
}

/// `let_expr instNatCastInt ← i`: `i` is the constant `instNatCastInt` (no arguments).
fn is_inst_nat_cast_int(s: &mut SymM<'_>, i: &Expr) -> bool {
    let (f, args) = spine_m(s.inner_mut(), i);
    app_of(&f, &args, INST_NAT_CAST_INT.get(), 0).is_some()
}

/// `evalNat? e`.
pub fn eval_nat_q(s: &mut SymM<'_>, e: &Expr) -> Res<Option<Nat>> {
    eval_nat_core(s, e)
}

/// `evalNat? e |>.run` in an action of `SymM`'s or above: `evalNat?` is no `OptionT`, so that this is [`SymM.run`](sym_m_run), a run with a
/// state of its own (spec 023 FR125). The threshold for exponents is Lean's default there, whatever the caller has set, and an issue
/// that it reports goes with it.
pub fn eval_nat_alone(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<Nat>> {
    crate::sym::sym_m::sym_m_run(m, |s| eval_nat_q(s, e))
}

/// `evalInt? e`.
pub fn eval_int_q(s: &mut SymM<'_>, e: &Expr) -> Res<Option<Int>> {
    eval_int_core(s, e)
}

/// `getOffset e` (private): `e` as `s + k`, at worst `(e, 0)`.
fn get_offset(s: &mut SymM<'_>, e: &Expr) -> Res<(Expr, Nat)> {
    Ok(is_offset_q(s, e)?.unwrap_or_else(|| (e.clone(), Nat::small(0))))
}

/// `isOffset? e`: `e` as `s + k` when it is `Nat.succ` or a `Nat` addition of a numeral.
pub fn is_offset_q(s: &mut SymM<'_>, e: &Expr) -> Res<Option<(Expr, Nat)>> {
    let (f, args) = spine_m(s.inner_mut(), e);
    if let Some([a]) = app_of(&f, &args, NAT_SUCC.get(), 1) {
        let (t, k) = get_offset(s, a)?;
        return Ok(Some((t, k.add(&Nat::small(1)))));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&f, &args, HADD.get(), 6) {
        guard!(s, &inst_testers::nat::HADD, i);
        // `add a b`.
        let v = opt!(eval_nat_q(s, b));
        let (t, k) = get_offset(s, a)?;
        return Ok(Some((t, k.add(&v))));
    }
    Ok(None)
}

// ----- C entries (the compiled signatures' argument forms)

/// `checkExp k` (`OptionT SymM Unit`).
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.checkExp", boxed)]
pub fn entry_check_exp(s: &mut SymM<'_>, k: Nat) -> Res<LOption<lean_obj::Obj>> {
    Ok(LOption::from_option(
        check_exp(s, &k)?.map(|_| lean_obj::Obj::boxed(0)),
    ))
}

/// `evalNat? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.evalNat?", boxed)]
pub fn entry_eval_nat_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Nat>> {
    eval_nat_q(s, &e).map(LOption::from_option)
}

/// `evalInt? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.evalInt?", boxed)]
pub fn entry_eval_int_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Int>> {
    eval_int_q(s, &e).map(LOption::from_option)
}

/// `isOffset? e` (`OptionT SymM (Expr × Nat)`).
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.isOffset?", boxed)]
pub fn entry_is_offset_q(s: &mut SymM<'_>, e: Expr) -> Res<LOption<lean_types::Prod<Expr, Nat>>> {
    Ok(LOption::from_option(
        is_offset_q(s, &e)?.map(|(t, k)| lean_types::Prod::new(t, k)),
    ))
}

/// `evalNatCore e` (private, `OptionT SymM Nat`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.EvalNum.0.Lean.Meta.Sym.Arith.evalNatCore",
    boxed
)]
pub fn entry_eval_nat_core(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Nat>> {
    eval_nat_core(s, &e).map(LOption::from_option)
}

/// `evalIntCore e` (private, `OptionT SymM Int`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.EvalNum.0.Lean.Meta.Sym.Arith.evalIntCore",
    boxed
)]
pub fn entry_eval_int_core(s: &mut SymM<'_>, e: Expr) -> Res<LOption<Int>> {
    eval_int_core(s, &e).map(LOption::from_option)
}

/// `getOffset e` (private): `e` and its offset, `(e, 0)` when it is not an offset.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.EvalNum.0.Lean.Meta.Sym.Arith.getOffset",
    boxed
)]
pub fn entry_get_offset(s: &mut SymM<'_>, e: Expr) -> Res<lean_types::Prod<Expr, Nat>> {
    let (t, k) = get_offset(s, &e)?;
    Ok(lean_types::Prod::new(t, k))
}

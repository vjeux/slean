//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Var.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat variables (`mkVar`, with the facts a
//! new variable brings: nonnegativity and nonlinear occurrences), and linear polynomials of
//! `Int` terms (`toPoly`).
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::nat::{assert_nat_cast, assert_nonneg, mk_nat_var};
use super::store::change;
use super::util::{CUTSAT_EXT, elim_eq, get, modify, var_map, vars};
use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::handles::{Res, meta, report_issue, trace};
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::is_def_eq;
use crate::m;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, spine, spine_m};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::int::linear::Poly as LPoly;
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::linear::{Poly, Term};
use slean_base::number::Integer;
use slean_init::arith::init::data::int::linear::lean_poly;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

names! {
    INT = "Int";
    HADD = "HAdd.hAdd";
    HMUL = "HMul.hMul";
    HDIV = "HDiv.hDiv";
    HMOD = "HMod.hMod";
    HPOW = "HPow.hPow";
    CLS_INTERNALIZE = "grind.debug.lia.internalize";
}

/// `isNonlinearTerm e` (private, `MetaM`): `a * b`, `a / b` and `a % b` with `b` not a
/// numeral, or `a ^ b` with a non-numeral, on `Int`.
fn is_nonlinear_term(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let (head, args) = spine(e);
    if let Some([_, _, _, i, _, _]) = app_of(&head, &args, HMUL.get(), 6) {
        return Ok(inst_testers::is_inst(m, &inst_testers::int::HMUL, i));
    }
    if let Some([_, _, _, i, _, b]) = app_of(&head, &args, HDIV.get(), 6) {
        return Ok(
            crate::meta::lit_values::exports::get_int_value_q(m, b.clone())?
                .get()
                .is_none()
                && inst_testers::is_inst(m, &inst_testers::int::HDIV, i),
        );
    }
    if let Some([_, _, _, i, _, b]) = app_of(&head, &args, HMOD.get(), 6) {
        return Ok(
            crate::meta::lit_values::exports::get_int_value_q(m, b.clone())?
                .get()
                .is_none()
                && inst_testers::is_inst(m, &inst_testers::int::HMOD, i),
        );
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HPOW.get(), 6) {
        if !inst_testers::is_inst(m, &inst_testers::int::HPOW, i) {
            return Ok(false);
        }
        return Ok(
            crate::meta::lit_values::exports::get_int_value_q(m, a.clone())?
                .get()
                .is_none()
                || crate::meta::lit_values::exports::get_int_value_q(m, b.clone())?
                    .get()
                    .is_none(),
        );
    }
    Ok(false)
}

type NonlinearOccs = PersistentHashMap<Nat, List<Nat>>;

/// `registerNonlinearOcc arg x` (private): `x` recorded as a nonlinear occurrence of `arg`'s
/// variable, unless that variable was eliminated and the term propagated.
fn register_nonlinear_occ(g: &mut GoalM<'_>, arg: Expr, x: &Nat) -> Res<()> {
    let y = mk_var(g, arg)?;
    if elim_eq(g, &(&y).into())?.is_some()
        && crate::grind::arith::cutsat::eq_cnstr::propagate_nonlinear_term(g, y.clone(), x.clone())?
    {
        return Ok(());
    }
    let occs = NonlinearOccs::cast_ref(get(g)?.nonlinear_occs())
        .find(&y)
        .cloned()
        .unwrap_or_else(List::nil);
    if occs.iter().any(|o| o == x) {
        return Ok(());
    }
    let x = x.clone();
    modify(g, |s| {
        let m = NonlinearOccs::from_obj(s.nonlinear_occs().clone()).insert(y, List::cons(x, occs));
        s.with_nonlinear_occs(m.into_obj())
    });
    Ok(())
}

/// `registerNonlinearOccsAt e x` (private): the nonlinear occurrences of `x`'s term `e`.
fn register_nonlinear_occs_at(g: &mut GoalM<'_>, e: &Expr, x: &Nat) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        register_go(g, a, x)?;
        return register_go(g, b, x);
    }
    if let Some([_, _, _, _, _, b]) = app_of(&head, &args, HDIV.get(), 6) {
        return register_nonlinear_occ(g, b.clone(), x);
    }
    if let Some([_, _, _, _, _, b]) = app_of(&head, &args, HMOD.get(), 6) {
        return register_nonlinear_occ(g, b.clone(), x);
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HPOW.get(), 6) {
        if crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .is_none()
        {
            register_nonlinear_occ(g, a.clone(), x)?;
        }
        if crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
            .get()
            .is_none()
            && crate::meta::lit_values::exports::get_nat_value_q(meta(g), b)?
                .get()
                .is_none()
        {
            let b2 = mk_nat_var(g, b.clone())?.fst().clone();
            let generation = crate::grind::goal_types::get_generation(g, b)?;
            crate::grind::internalize::internalize_impl(
                g,
                b2.clone(),
                generation,
                LOption::none(),
            )?;
            register_nonlinear_occ(g, b2, x)?;
        }
    }
    Ok(())
}

/// `registerNonlinearOccsAt.go e x`: the factors of a product.
fn register_go(g: &mut GoalM<'_>, e: &Expr, x: &Nat) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if inst_testers::is_inst(meta(g), &inst_testers::int::HMUL, i) {
            register_go(g, a, x)?;
            return register_go(g, b, x);
        }
    }
    register_nonlinear_occ(g, e.clone(), x)
}

/// `mkVar e` (`mkVarImpl`, exported as `lean_grind_cutsat_mk_var`): `e`'s cutsat variable, made
/// with empty constraint sets when new.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkVarImpl", symbol = "lean_grind_cutsat_mk_var", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_var(g: &mut GoalM<'_>, e: Expr) -> Res<Nat> {
    let key = ExprPtr::mk(e.clone());
    let s = get(g)?;
    if let Some(v) = var_map(&s).find(&key) {
        return Ok(v.clone());
    }
    let var = PersistentArrayApi::size(vars(&s)).clone();
    drop(s);
    trace(g, CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e.clone(), " ↦ #", of_text(&var.to_string())))
    })?;
    let (e2, var2) = (e.clone(), var.clone());
    modify(g, |s| {
        let vs = PersistentArray::<Expr>::from_obj(s.vars().clone()).push(e2);
        let vm = PersistentHashMap::<ExprPtr, Nat>::from_obj(s.var_map().clone()).insert(key, var2);
        let occurs = PersistentArray::<TreeSet<Nat>>::from_obj(s.occurs().clone())
            .push(slean_rt::containers::TreeSetExt::empty());
        s.with_vars(vs.into_obj())
            .with_var_map(vm.into_obj())
            .with_occurs(occurs.into_obj())
    });
    change(g, |s| s.add_variable())?;
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
        e.clone(),
    )?;
    assert_nat_cast(g, e.clone(), var.clone())?;
    assert_nonneg(g, e.clone(), var.clone())?;
    super::to_int::assert_to_int_bounds(g, &e, &var)?;
    if is_nonlinear_term(meta(g), &e)? {
        register_nonlinear_occs_at(g, &e, &var)?;
    }
    Ok(var)
}

/// `isInt e`: `e`'s type is defeq to `Int`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isInt", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn is_int(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    let ty = infer_type(meta(g), e)?;
    is_def_eq(meta(g), ty, Expr::r#const(INT.get().clone(), List::nil()))
}

fn non_standard(e: &Expr) -> lean_types::lean::message::MessageData {
    m!("found term with non-standard instance", indent_expr(e))
}

/// `isAdd? e report`: `(a, b)` when `e` is `a + b` on `Int` (reporting another instance).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isAdd?", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn is_add_q(g: &mut GoalM<'_>, e: Expr, report: bool) -> Res<LOption<Prod<Expr, Expr>>> {
    Ok(LOption::from_option(
        add(g, &e, report)?.map(|(a, b)| Prod::new(a, b)),
    ))
}

fn add(g: &mut GoalM<'_>, e: &Expr, report: bool) -> Res<Option<(Expr, Expr)>> {
    let (head, args) = spine_m(meta(g), e);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HADD.get(), 6) else {
        return Ok(None);
    };
    if !inst_testers::is_inst(meta(g), &inst_testers::int::HADD, inst) {
        if report {
            report_issue(g, non_standard(e))?;
        }
        return Ok(None);
    }
    Ok(Some((a.clone(), b.clone())))
}

/// `isAdd e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isAdd", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn is_add(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    Ok(add(g, &e, false)?.is_some())
}

/// `isMul? e report`: `(k, b)` when `e` is `k * b` on `Int` with `k` a numeral.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isMul?", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn is_mul_q(g: &mut GoalM<'_>, e: Expr, report: bool) -> Res<LOption<Prod<Int, Expr>>> {
    Ok(LOption::from_option(
        mul(g, &e, report)?.map(|(k, b)| Prod::new(k, b)),
    ))
}

fn mul(g: &mut GoalM<'_>, e: &Expr, report: bool) -> Res<Option<(Int, Expr)>> {
    let (head, args) = spine_m(meta(g), e);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HMUL.get(), 6) else {
        return Ok(None);
    };
    if !inst_testers::is_inst(meta(g), &inst_testers::int::HMUL, inst) {
        if report {
            report_issue(g, non_standard(e))?;
        }
        return Ok(None);
    }
    let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    Ok(Some((k, b.clone())))
}

/// `isMul e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.isMul", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn is_mul(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    Ok(mul(g, &e, false)?.is_some())
}

/// What a monomial puts in front of a polynomial, or in place of one that's 0.
enum Monomial {
    Term(Int, Nat),
    Number(Int),
}

/// `addMonomial e p`: what the monomial `e` (`k * x`, a numeral when `p` is zero, or a variable) adds to `p`.
fn monomial(g: &mut GoalM<'_>, e: Expr, p_is_zero: bool) -> Res<Monomial> {
    if let Some((k, x)) = mul(g, &e, true)? {
        return Ok(Monomial::Term(k, mk_var(g, x)?));
    }
    if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), e.clone())?
        .get()
        .cloned()
    {
        if p_is_zero {
            return Ok(Monomial::Number(k));
        }
        let msg = m!(
            "monomial expected, found numeral",
            indent_expr(&e),
            "\ninternalizing as variable"
        );
        report_issue(g, msg)?;
    }
    Ok(Monomial::Term(Int::from_i64(1), mk_var(g, e)?))
}

/// `addMonomial`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.addMonomial", boxed)]
pub fn entry_add_monomial(g: &mut GoalM<'_>, e: Expr, p: LPoly) -> Res<LPoly> {
    Ok(match monomial(g, e, super::util::poly_is_zero(&p))? {
        Monomial::Term(k, x) => LPoly::add(k, x, p),
        Monomial::Number(k) => LPoly::num(k),
    })
}

/// `toPoly e`: the linear polynomial of the sum `e`.
pub fn to_poly(g: &mut GoalM<'_>, mut e: Expr) -> Res<Poly> {
    // (the last term comes first)
    let (mut turned, mut constant) = (Vec::<Term>::new(), Integer::ZERO);
    let mut add_monomial = |g: &mut GoalM<'_>, e| {
        match monomial(g, e, turned.is_empty() && constant.is_zero())? {
            Monomial::Term(k, x) => turned.push(((&k).into(), (&x).into())),
            Monomial::Number(k) => constant = (&k).into(),
        }
        Ok(())
    };
    while let Some((a, b)) = add(g, &e, true)? {
        add_monomial(g, b)?;
        e = a;
    }
    add_monomial(g, e)?;
    turned.reverse();
    Ok(Poly::new(turned, constant))
}

/// `toPoly`'s entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.toPoly", boxed)]
pub fn entry_to_poly(g: &mut GoalM<'_>, e: Expr) -> Res<LPoly> {
    Ok(lean_poly(&to_poly(g, e)?))
}

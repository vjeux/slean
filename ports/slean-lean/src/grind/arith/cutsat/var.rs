//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Var.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat variables (`mkVar`, with the facts a
//! new variable brings: nonnegativity and nonlinear occurrences, and the reactivation of a
//! variable a backtracked case created), and linear polynomials of `Int` terms (`toPoly`, and
//! `toPoly?` for terms in the preprocessor's normal form).
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::nat::{assert_nat_cast, assert_nonneg, mk_nat_var};
use super::util::{CUTSAT_EXT, at, elim_eqs, get, idx, modify, var_map, vars};
use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::handles::{Res, instantiate_mvars, meta, report_issue, trace};
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::is_def_eq;
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, LArray, Nat, Value};
use lean_types::init::data::int::linear::Poly;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DvdCnstr, EqCnstr, LeCnstr, State,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Option as LOption, Prod};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    INT = "Int",
    OF_NAT = "OfNat.ofNat",
    NEG = "Neg.neg",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    CLS_INTERNALIZE = "grind.debug.lia.internalize",
}

/// `instantiateMVarsIfMVarApp e`: what a `match_expr e with` of a `do` block does first.
fn inst_if_mvar_app(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    crate::meta::offset::instantiate_mvars_if_mvar_app(m, e)
}

/// `isIntValue e` (Lean/Meta/LitValues.lean).
fn is_int_value(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    crate::meta::lit_values::is_int_value(m, e)
}

/// `isNonlinearTerm e` (private, `MetaM`): `a * b`, `a / b` and `a % b` with `b` not a
/// numeral, or `a ^ b` with a non-numeral, on `Int`.
fn is_nonlinear_term(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let e = inst_if_mvar_app(m, e);
    let (head, args) = spine(&e);
    if let Some([_, _, _, i, _, _]) = app_of(&head, &args, HMUL.get(), 6) {
        return crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(m, i.clone());
    }
    if let Some([_, _, _, i, _, b]) = app_of(&head, &args, HDIV.get(), 6) {
        return Ok(!is_int_value(m, b)?
            && crate::meta::inst_testers::exports::int_s_is_inst_h_div_int(m, i.clone())?);
    }
    if let Some([_, _, _, i, _, b]) = app_of(&head, &args, HMOD.get(), 6) {
        return Ok(!is_int_value(m, b)?
            && crate::meta::inst_testers::exports::int_s_is_inst_h_mod_int(m, i.clone())?);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HPOW.get(), 6) {
        if !crate::meta::inst_testers::exports::int_s_is_inst_h_pow_int(m, i.clone())? {
            return Ok(false);
        }
        return Ok(!is_int_value(m, a)? || !is_int_value(m, b)?);
    }
    Ok(false)
}

type NonlinearOccs = PersistentHashMap<Nat, List<Nat>>;

/// `registerNonlinearOcc arg x` (private): `x` recorded as a nonlinear occurrence of `arg`'s
/// variable, unless that variable was eliminated and the term propagated.
fn register_nonlinear_occ(g: &mut GoalM<'_>, arg: Expr, x: &Nat) -> Res<()> {
    let y = mk_var(g, arg)?;
    if at(elim_eqs(&get(g)?), idx(&y)).get().is_some()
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
    let e = inst_if_mvar_app(meta(g), e);
    let (head, args) = spine(&e);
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
        if !is_int_value(meta(g), a)? {
            register_nonlinear_occ(g, a.clone(), x)?;
        }
        if !is_int_value(meta(g), b)? && !crate::meta::lit_values::is_nat_value(meta(g), b)? {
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
    let ei = inst_if_mvar_app(meta(g), e);
    let (head, args) = spine(&ei);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(g), i.clone())? {
            register_go(g, a, x)?;
            return register_go(g, b, x);
        }
    }
    register_nonlinear_occ(g, e.clone(), x)
}

/// `assertVarFacts e x`: the facts of the new variable `x` whose term is `e` (its natural cast,
/// its nonnegativity, and its nonlinear occurrences).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.assertVarFacts", boxed)]
pub fn assert_var_facts(g: &mut GoalM<'_>, e: Expr, x: Nat) -> Res<()> {
    assert_nat_cast(g, &e, x.clone())?;
    assert_nonneg(g, e.clone(), x.clone())?;
    if is_nonlinear_term(meta(g), &e)? {
        register_nonlinear_occs_at(g, &e, &x)?;
    }
    Ok(())
}

type Active = PersistentArray<Boxed<bool>>;

/// `mkVar e` (`mkVarImpl`, exported as `lean_grind_cutsat_mk_var`): `e`'s cutsat variable
/// (reactivated when a backtracked case created it), made with empty constraint sets when new.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkVarImpl", symbol = "lean_grind_cutsat_mk_var", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_var(g: &mut GoalM<'_>, e: Expr) -> Res<Nat> {
    let key = ExprPtr::mk(e.clone());
    let s = get(g)?;
    if let Some(v) = var_map(&s).find(&key).cloned() {
        let active = at(Active::cast_ref(s.active()), idx(&v)).get();
        drop(s);
        if !active {
            super::eq_cnstr::reactivate_var(g, v.clone())?;
        }
        return Ok(v);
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
        let dvds =
            PersistentArray::<LOption<DvdCnstr>>::from_obj(s.dvds().clone()).push(LOption::none());
        let empty = || PersistentArray::<LeCnstr>::empty();
        let lowers =
            PersistentArray::<PersistentArray<LeCnstr>>::from_obj(s.lowers().clone()).push(empty());
        let uppers =
            PersistentArray::<PersistentArray<LeCnstr>>::from_obj(s.uppers().clone()).push(empty());
        let diseqs = PersistentArray::<lean_obj::Obj>::from_obj(s.diseqs().clone())
            .push(PersistentArray::<lean_obj::Obj>::empty().into_obj());
        let occurs = PersistentArray::<TreeSet<Nat>>::from_obj(s.occurs().clone())
            .push(slean_rt::containers::TreeSetExt::empty());
        let elim = PersistentArray::<LOption<EqCnstr>>::from_obj(s.elim_eqs().clone())
            .push(LOption::none());
        let active = Active::from_obj(s.active().clone()).push(Boxed::new(true));
        s.with_vars(vs.into_obj())
            .with_var_map(vm.into_obj())
            .with_dvds(dvds.into_obj())
            .with_lowers(lowers.into_obj())
            .with_uppers(uppers.into_obj())
            .with_diseqs(diseqs.into_obj())
            .with_occurs(occurs.into_obj())
            .with_elim_eqs(elim.into_obj())
            .with_active(active.into_obj())
    });
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
        e.clone(),
    )?;
    assert_var_facts(g, e, var.clone())?;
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
    let ei = instantiate_mvars(meta(g), e.clone());
    let (head, args) = spine(&ei);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HADD.get(), 6) else {
        return Ok(None);
    };
    if !crate::meta::inst_testers::exports::int_s_is_inst_h_add_int(meta(g), inst.clone())? {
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
    let ei = instantiate_mvars(meta(g), e.clone());
    let (head, args) = spine(&ei);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HMUL.get(), 6) else {
        return Ok(None);
    };
    if !crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(g), inst.clone())? {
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

/// `addMonomial e p`: the monomial `e` (`k * x`, a numeral when `p` is zero, or a variable)
/// added in front of `p`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.addMonomial", boxed)]
pub fn add_monomial(g: &mut GoalM<'_>, e: Expr, p: Poly) -> Res<Poly> {
    if let Some((k, x)) = mul(g, &e, true)? {
        let v = mk_var(g, x)?;
        return Ok(Poly::add(k, v, p));
    }
    if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), e.clone())?
        .get()
        .cloned()
    {
        if super::util::poly_is_zero(&p) {
            return Ok(Poly::num(k));
        }
        let msg = m!(
            "monomial expected, found numeral",
            indent_expr(&e),
            "\ninternalizing as variable"
        );
        report_issue(g, msg)?;
    }
    let v = mk_var(g, e)?;
    Ok(Poly::add(Int::from_i64(1), v, p))
}

/// `toPoly e`: the linear polynomial of the sum `e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.toPoly", boxed)]
pub fn to_poly(g: &mut GoalM<'_>, e: Expr) -> Res<Poly> {
    let zero = || Poly::num(Int::from_i64(0));
    let Some((a, b)) = add(g, &e, true)? else {
        return add_monomial(g, e, zero());
    };
    let mut p = add_monomial(g, b, zero())?;
    let mut e = a;
    loop {
        match add(g, &e, true)? {
            Some((a, b)) => {
                p = add_monomial(g, b, p)?;
                e = a;
            }
            None => return add_monomial(g, e, p),
        }
    }
}

/// `isLinearArith e` (private): `toLinearExpr` decomposes `e` (a numeral, `-a`, `a + b`, `a - b`,
/// or `k * a` / `a * k` for a numeral `k`).
fn is_linear_arith(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    use crate::meta::inst_testers::exports as t;
    let ei = inst_if_mvar_app(meta(g), e);
    let (head, args) = spine(&ei);
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return is_int_value(meta(g), e);
    }
    if let Some([_, i, _]) = app_of(&head, &args, NEG.get(), 3) {
        return t::int_s_is_inst_neg_int(meta(g), i.clone());
    }
    if let Some([_, _, _, i, _, _]) = app_of(&head, &args, HADD.get(), 6) {
        return t::int_s_is_inst_h_add_int(meta(g), i.clone());
    }
    if let Some([_, _, _, i, _, _]) = app_of(&head, &args, HSUB.get(), 6) {
        return t::int_s_is_inst_h_sub_int(meta(g), i.clone());
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if !t::int_s_is_inst_h_mul_int(meta(g), i.clone())? {
            return Ok(false);
        }
        return Ok(is_int_value(meta(g), a)? || is_int_value(meta(g), b)?);
    }
    Ok(false)
}

/// `toPoly? e`: the polynomial of `e` when `e` is in the normal form of the `grind`
/// preprocessor (a left-nested sum of monomials `k * a`, `k ∉ {0, 1}`, or `a`, then an optional
/// nonzero numeral, no atom decomposed by `toLinearExpr`), `none` otherwise.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.toPoly?", boxed)]
pub fn to_poly_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Poly>> {
    let zero = || Poly::num(Int::from_i64(0));
    if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), e.clone())?
        .get()
        .cloned()
    {
        return Ok(LOption::some(Poly::num(k)));
    }
    let Some((a, b)) = add(g, &e, true)? else {
        return Ok(LOption::from_option(to_poly_monomial(g, &e, zero())?));
    };
    let p = if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
        .get()
        .cloned()
    {
        if k == Int::from_i64(0) {
            return Ok(LOption::none());
        }
        Poly::num(k)
    } else {
        let Some(p) = to_poly_monomial(g, &b, zero())? else {
            return Ok(LOption::none());
        };
        p
    };
    Ok(LOption::from_option(to_poly_go(g, a, p)?))
}

/// `toPoly?.monomial? e p`: the monomial `e` in front of `p`.
fn to_poly_monomial(g: &mut GoalM<'_>, e: &Expr, p: Poly) -> Res<Option<Poly>> {
    if let Some((k, a)) = mul(g, e, true)? {
        // `(← isLinearArith a)` is lifted out of the condition: it runs first.
        let linear = is_linear_arith(g, &a)?;
        if k == Int::from_i64(0) || k == Int::from_i64(1) || linear {
            return Ok(None);
        }
        let x = mk_var(g, a)?;
        return Ok(Some(Poly::add(k, x, p)));
    }
    if is_linear_arith(g, e)? {
        return Ok(None);
    }
    let x = mk_var(g, e.clone())?;
    Ok(Some(Poly::add(Int::from_i64(1), x, p)))
}

/// `toPoly?.go e p`: the monomials of the sum `e` in front of `p`.
fn to_poly_go(g: &mut GoalM<'_>, e: Expr, p: Poly) -> Res<Option<Poly>> {
    let (mut e, mut p) = (e, p);
    loop {
        let Some((a, b)) = add(g, &e, true)? else {
            return to_poly_monomial(g, &e, p);
        };
        let Some(q) = to_poly_monomial(g, &b, p)? else {
            return Ok(None);
        };
        e = a;
        p = q;
    }
}

#[allow(dead_code)]
fn unused(_: Name, _: LArray<Nat>, _: State) {}

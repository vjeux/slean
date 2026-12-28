//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/EqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's equalities (eliminated eagerly,
//! substituted into every stored constraint), disequalities, the nonlinear terms an
//! elimination linearizes, the core's equalities and disequalities, and the internalization of
//! `Int`, `Nat` and `ToInt` terms.
//!
//! The constraints and the rules that make one of others are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the goal's
//! state as [`super::store`] says. A function that a program calls by name is given Lean's constraints.

use super::known::{Diseq, Eqn, Given, diseq, dvd, eqn, normal};
use super::le_cnstr::{self, refines};
use super::nat::{is_nat_term, mk_nat_var, nat_to_int};
use super::norm::to_linear_expr;
use super::proof::set_inconsistent;
use super::store::{change, known, read};
use super::to_int::{
    ToIntM, get_to_int_id_q, get_to_int_term_type_q, is_to_int_term, to_int, to_int_q,
};
use super::util::{
    CUTSAT_EXT, add_occ, at, diseq_is_trivial, diseq_pp, diseq_satisfied, diseq_unexpected,
    elim_eq, entry_get_var, eq_pp, eq_satisfied, eq_unexpected, find_var_to_subst, get, get_var,
    has_var, inconsistent, int_msg, is_int_term, modify, poly_norm_comm_ring, poly_pp,
    poly_update_occs, reset_assignment_from, var_map,
};
use super::var::{mk_var, to_poly};
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, called, config, meta, once, panic_goal, sym, throw_error, trace, with_inc_rec_depth,
};
use crate::grind::util::apps;
use crate::m;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, spine, spine_m};
use lean_obj::{Int, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::to_int_info::{
    ToIntInfoApi, ToIntTermInfo, ToIntTermInfoApi,
};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::EqCnstr;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::heartbeats;
use slean_base::linear::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::basic::pow as int_pow;
use slean_init::arith::init::data::int::linear::{difference, normalized};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    DiseqWhy, DvdWhy, EqWhy, Kind as Constraint, Unsat, Why, diseq_apply_eq, diseq_without,
    divided, elim_apply_eq, eq_without, le_and_not_eq, norm,
};
use slean_rt::containers::{PersistentHashMapExt, PersistentHashSetExt, TreeSetExt};

names! {
    CLS_SUBST = "grind.debug.lia.subst";
    CLS_ASSERT = "grind.lia.assert";
    CLS_UNSAT = "grind.lia.assert.unsat";
    CLS_TRIVIAL = "grind.lia.assert.trivial";
    CLS_STORE = "grind.lia.assert.store";
    CLS_ELIM_EQ = "grind.debug.lia.elimEq";
    CLS_INTERNALIZE = "grind.debug.lia.internalize";
    CLS_TO_INT = "grind.debug.lia.toInt";
    HADD = "HAdd.hAdd";
    HSUB = "HSub.hSub";
    HMUL = "HMul.hMul";
    HDIV = "HDiv.hDiv";
    HMOD = "HMod.hMod";
    HPOW = "HPow.hPow";
    OF_NAT = "OfNat.ofNat";
    NEG = "Neg.neg";
    NAT_ABS = "Int.natAbs";
    TO_NAT = "Int.toNat";
    NAT_CAST = "NatCast.natCast";
    FIN = "Fin";
    FIN_VAL = "Fin.val";
    FIN_MK = "Fin.mk";
    TO_INT_TO_INT = "Lean.Grind.ToInt.toInt";
    EQ = "Eq";
    NAT = "Nat";
    INT = "Int";
    LE = "LE.le";
    DVD = "Dvd.dvd";
    OF_EQ = "Nat.ToInt.of_eq";
    OF_DISEQ = "Nat.ToInt.of_diseq";
    EMOD_ZERO = "Int.emod_zero";
    EDIV_ZERO = "Int.ediv_zero";
    EMOD_ONE = "Int.emod_one";
    EDIV_ONE = "Int.ediv_one";
    EMOD_MINUS_ONE = "Int.emod_minus_one";
    EDIV_MINUS_ONE = "Int.ediv_minus_one";
    EDIV_EMOD = "Int.Internal.Linear.ediv_emod";
    EMOD_NONNEG = "Int.Internal.Linear.emod_nonneg";
    EMOD_LE = "Int.Internal.Linear.emod_le";
    OF_NAT_NAT_ABS = "Lean.Omega.Int.ofNat_natAbs";
    OF_NAT_TO_NAT = "Nat.ToInt.ofNat_toNat";
    NAT_CAST_SUB = "Int.Internal.Linear.natCast_sub";
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn eager_refl_bool_true() -> Expr {
    Expr::cast_ref(lean_glue::globals::EAGER_REFL_BOOL_TRUE.get()).clone()
}

type Occurs = PersistentArray<TreeSet<Nat>>;
type NonlinearOccs = PersistentHashMap<Nat, List<Nat>>;
type NatToIntMap = PersistentHashMap<ExprPtr, Prod<Expr, Expr>>;
type NatDef = PersistentHashMap<ExprPtr, Nat>;
type DivMod = PersistentHashSet<Prod<Expr, Int>>;
type ToIntTermMap = PersistentHashMap<ExprPtr, ToIntTermInfo>;
type ToIntVarMap = PersistentHashMap<ExprPtr, Expr>;

/// `x + k`
fn var_and(x: impl Into<Natural>, k: Integer) -> Poly {
    Poly::new(vec![(Integer::ONE, x.into())], k)
}

/// `-x + p`
fn less_var(x: &Nat, p: &Poly) -> Poly {
    Poly::add(-Integer::ONE, x.into(), p)
}

// ----- substitution

/// `c.applySubsts` of an equation or a disequality: what `without` makes of it for each variable that was eliminated.
fn apply_substs<C: Constraint<Given>>(
    g: &mut GoalM<'_>,
    c: Arc<C>,
    pp: fn(&mut GoalM<'_>, &Poly) -> Res<MessageData>,
    without: fn(&Integer, &Natural, &Eqn, &Arc<C>) -> Arc<C>,
) -> Res<Arc<C>> {
    with_inc_rec_depth(g, |g| {
        // `Poly.substVar`
        let Some((a, x, c1)) = find_var_to_subst(g, c.p())? else {
            return Ok(c);
        };
        let new = without(&a, &x, &c1, &c);
        called(beats::substituted(c.p().terms().len(), c1.p.terms().len()));
        trace(g, CLS_SUBST.get(), |g| {
            let p = poly_pp(g, c.p())?;
            let v = get_var(g, &x)?;
            let cp = eq_pp(g, &c1.p)?;
            let b = c1.p.coeff(&x);
            let p2 = poly_pp(g, new.p())?;
            Ok(m!(
                p,
                ", ",
                int_msg(&a),
                ", ",
                v,
                ", ",
                cp,
                ", ",
                int_msg(&b),
                ", ",
                p2
            ))
        })?;
        trace(g, CLS_SUBST.get(), |g| {
            let v = get_var(g, &x)?;
            let cp = pp(g, c.p())?;
            let c1p = eq_pp(g, &c1.p)?;
            Ok(m!(v, ", ", cp, ", ", c1p))
        })?;
        apply_substs(g, new, pp, without)
    })
}

/// `DiseqCnstr.findLe c` (private): a bound refined by `c` (`p ≤ 0 → p ≠ 0 → p + 1 ≤ 0`).
fn diseq_find_le(g: &mut GoalM<'_>, c: &Diseq) -> Res<bool> {
    let Some((_, x, _)) = c.p.split() else {
        return diseq_unexpected(g, &c.p);
    };
    for lower in [true, false] {
        let cs = read(g, |s| s.bounds(lower).get(x))?;
        if let Some(c2) = cs.iter().find(|c2| refines(&c.p, &c2.p)) {
            le_cnstr::erase(g, &c2.p)?;
            le_cnstr::assert(g, le_and_not_eq(Arc::clone(c2), Arc::clone(c)))?;
            return Ok(true);
        }
    }
    Ok(false)
}

/// `DiseqCnstr.assert c`.
pub(super) fn diseq_assert(g: &mut GoalM<'_>, c: Diseq) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    called(beats::DISEQ);
    trace(g, CLS_ASSERT.get(), |g| diseq_pp(g, &c.p))?;
    let c = apply_substs(g, normal(c, norm), diseq_pp, diseq_without)?;
    if c.p.is_zero() {
        trace(g, CLS_UNSAT.get(), |g| diseq_pp(g, &c.p))?;
        return set_inconsistent(g, Unsat::Diseq(c));
    }
    if diseq_is_trivial(&c.p) {
        return trace(g, CLS_TRIVIAL.get(), |g| diseq_pp(g, &c.p));
    }
    let k = c.p.gcd_coeffs(c.p.constant());
    let c = normal(c, |c| divided(c, &k));
    called(beats::diseq_kept(c.p.terms().len()));
    if diseq_find_le(g, &c)? {
        return Ok(());
    }
    let Some((_, x, _)) = c.p.split() else {
        return diseq_unexpected(g, &c.p);
    };
    poly_update_occs(g, &c.p)?;
    trace(g, CLS_STORE.get(), |g| diseq_pp(g, &c.p))?;
    change(g, |s| s.diseqs.push(x, Arc::clone(&c)))?;
    if diseq_satisfied(g, &c.p)? == LBool::False {
        reset_assignment_from(g, x)?;
    }
    Ok(())
}

// ----- substituting an elimination into the stored constraints

/// The coefficient of `x` in `p`, if it has one that isn't 0.
fn with(p: &Poly, x: &Natural) -> Option<Integer> {
    Some(p.coeff(x)).filter(|k| !k.is_zero())
}

/// `updateDvdCnstr a x c y` (private).
fn update_dvd_cnstr(g: &mut GoalM<'_>, a: &Integer, x: &Natural, c: &Eqn, y: &Nat) -> Res<()> {
    let y = Natural::from(y);
    let Some(c2) = read(g, |s| s.dvds.get(&y).cloned())? else {
        return Ok(());
    };
    let b = c2.p.coeff(x);
    if b.is_zero() {
        return Ok(());
    }
    change(g, |s| s.dvds.set(&y, None))?;
    let c2 = super::dvd_cnstr::apply_eq(g, a, x, c, &b, c2)?;
    super::dvd_cnstr::assert(g, c2)
}

/// `updateLowers a x c y` / `updateUppers a x c y` (private).
fn update_bounds(
    g: &mut GoalM<'_>,
    a: &Integer,
    x: &Natural,
    c: &Eqn,
    y: &Nat,
    lower: bool,
) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let y = Natural::from(y);
    for (b, c2) in change(g, |s| s.bounds_mut(lower).take(&y, |c| with(&c.p, x)))? {
        let c2 = le_cnstr::apply_eq(g, a, x, c, &b, c2)?;
        le_cnstr::assert(g, c2)?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `updateDiseqs a x c y` (private).
fn update_diseqs(g: &mut GoalM<'_>, a: &Integer, x: &Natural, c: &Eqn, y: &Nat) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let y = Natural::from(y);
    for (b, c2) in change(g, |s| s.diseqs.take(&y, |c| with(&c.p, x)))? {
        // `DiseqCnstr.applyEq`
        trace(g, CLS_SUBST.get(), |g| {
            let v = get_var(g, x)?;
            let p1 = eq_pp(g, &c.p)?;
            let p2 = diseq_pp(g, &c2.p)?;
            Ok(m!(v, ", ", p1, ", ", p2))
        })?;
        called(beats::applied(c2.p.terms().len(), c.p.terms().len()));
        diseq_assert(g, diseq_apply_eq(a, x, c, &b, c2))?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `isVarEqConst? y` (private): `(k, c)` when `y` was eliminated by `c : a*y + b = 0` with
/// `a ∣ b` (`y = k`).
fn is_var_eq_const(g: &mut GoalM<'_>, y: &Nat) -> Res<Option<(Integer, Eqn)>> {
    let Some(c) = elim_eq(g, &y.into())? else {
        return Ok(None);
    };
    let [(k1, _)] = c.p.terms() else {
        return Ok(None);
    };
    let k2 = c.p.constant();
    if !heartbeats::int(k2.ediv_emod(k1).1).is_zero() {
        return Ok(None);
    }
    let k = heartbeats::int(heartbeats::int(-k2).ediv_emod(k1).0);
    Ok(Some((k, c)))
}

/// `isExprEqConst? e` (private).
fn is_expr_eq_const(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Integer, Eqn)>> {
    let Some(x) = var_map(&get(g)?).find(&ExprPtr::mk(e.clone())).cloned() else {
        return Ok(None);
    };
    is_var_eq_const(g, &x)
}

/// `PropagateMul.State`.
struct MulState {
    a: Option<Expr>,
    k: Integer,
    /// `cs`: the factors that are known, and each one's number with its equation.
    known: Vec<Expr>,
    cs: Vec<(Integer, Eqn)>,
    n: usize,
}

/// `propagateNonlinearMul x` (private): `x`'s product linearized when at most one factor is
/// unknown.
fn propagate_nonlinear_mul(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    let e = entry_get_var(g, x)?;
    let mut st = MulState {
        a: None,
        k: Integer::ONE,
        known: Vec::new(),
        cs: Vec::new(),
        n: 0,
    };
    mul_go(g, &e, &mut st)?;
    let MulState { a, k, known, cs, n } = st;
    if k.is_zero() || n == 0 {
        let given = Given::Mul { a: None, known };
        eq_assert(g, eqn(var_and(x, -k), EqWhy::Mul(given, cs)))?;
        return Ok(true);
    }
    if n > 1 {
        return Ok(false);
    }
    let Some(a) = a else {
        return panic_goal(
            g,
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearMul Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:204:23: unreachable code has been reached",
        );
    };
    let y = mk_var(g, a.clone())?;
    let terms = vec![(Integer::ONE, x.into()), (-k, (&y).into())];
    let given = Given::Mul { a: Some(a), known };
    eq_assert(
        g,
        eqn(Poly::new(terms, Integer::ZERO), EqWhy::Mul(given, cs)),
    )?;
    Ok(true)
}

fn mul_go_var(g: &mut GoalM<'_>, e: &Expr, st: &mut MulState) -> Res<()> {
    if let Some((k2, c)) = is_expr_eq_const(g, e)? {
        st.k = &st.k * &k2;
        st.known.push(e.clone());
        st.cs.push((k2, c));
    } else if st.n == 0 {
        st.a = Some(e.clone());
        st.n = 1;
    } else {
        st.n += 1;
    }
    Ok(())
}

fn mul_go(g: &mut GoalM<'_>, e: &Expr, st: &mut MulState) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) else {
        return mul_go_var(g, e, st);
    };
    if inst_testers::is_inst(meta(g), &inst_testers::int::HMUL, i) {
        mul_go(g, a, st)?;
        mul_go(g, b, st)
    } else {
        mul_go_var(g, e, st)
    }
}

/// `propagateNonlinearDiv x` / `propagateNonlinearMod x` (private): `a / k` and `a % k` once the
/// divisor is known to be the constant `k`.
fn propagate_nonlinear_div_mod(g: &mut GoalM<'_>, x: &Nat, div: bool) -> Res<bool> {
    let e = entry_get_var(g, x)?;
    let (head, args) = spine(&e);
    let op = if div { HDIV.get() } else { HMOD.get() };
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, op, 6) else {
        return Ok(false);
    };
    let ok = if div {
        inst_testers::is_inst(meta(g), &inst_testers::int::HDIV, i)
    } else {
        inst_testers::is_inst(meta(g), &inst_testers::int::HMOD, i)
    };
    if !ok {
        return Ok(false);
    }
    let Some((k, c)) = is_expr_eq_const(g, b)? else {
        return Ok(false);
    };
    let why = |y, k: Integer, c| match div {
        true => EqWhy::Div(k, y, c),
        false => EqWhy::Mod(k, y, c),
    };
    let c2 = if let Some(av) =
        crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .cloned()
    {
        let (q, r) = Integer::from(&av).ediv_emod(&k);
        eqn(var_and(x, -(if div { q } else { r })), why(None, k, c))
    } else {
        use crate::data::vocab::expr3::{mk_int_div, mk_int_lit, mk_int_mod};
        let lit = mk_int_lit(&Int::from(&k));
        let t = if div {
            mk_int_div(a.clone(), lit)
        } else {
            mk_int_mod(a.clone(), lit)
        };
        let t = crate::sym::sym_m::share_common(sym(g), t)?;
        let generation = crate::grind::goal_types::get_generation(g, &e)?;
        crate::grind::internalize::internalize_impl(g, t.clone(), generation, LOption::none())?;
        let y = Natural::from(&mk_var(g, t)?);
        let one = Integer::ONE;
        let terms = vec![(one.clone(), x.into()), (-one, y.clone())];
        eqn(Poly::new(terms, Integer::ZERO), why(Some(y), k, c))
    };
    eq_assert(g, c2)?;
    Ok(true)
}

/// `checkExp k` (`Grind.Arith.checkExp`, `OptionT GrindM Unit` run): false (after reporting) when
/// `k` exceeds the exponent threshold.
fn check_exp(g: &mut GoalM<'_>, k: &Nat) -> Res<bool> {
    Ok(crate::grind::arith::eval_num::check_exp(crate::grind::handles::grind(g), k)?.is_some())
}

/// `propagateNonlinearPow x` (private): `a ^ b` once both are known constants.
fn propagate_nonlinear_pow(g: &mut GoalM<'_>, x: &Nat) -> Res<bool> {
    let e = entry_get_var(g, x)?;
    let (head, args) = spine(&e);
    let Some([_, _, _, i, a, b]) = app_of(&head, &args, HPOW.get(), 6) else {
        return Ok(false);
    };
    if !inst_testers::is_inst(meta(g), &inst_testers::int::HPOW, i) {
        return Ok(false);
    }
    let (ka, ca) = if let Some(ka) =
        crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .cloned()
    {
        (ka, None)
    } else if let Some((ka, ca)) = is_expr_eq_const(g, a)? {
        (Int::from(&ka), Some(ca))
    } else {
        return Ok(false);
    };
    let (kb, cb) = if let Some(kb) = crate::meta::lit_values::exports::get_nat_value_q(meta(g), b)?
        .get()
        .cloned()
    {
        (kb, None)
    } else {
        let b2 = mk_nat_var(g, b.clone())?.fst().clone();
        match is_expr_eq_const(g, &b2)? {
            Some((kb, cb)) => (Nat::from(&kb.to_natural()), Some(cb)),
            None => return Ok(false),
        }
    };
    if !check_exp(g, &kb)? {
        return Ok(false);
    }
    let p = var_and(x, -Integer::from(&int_pow(&ka, &kb)));
    let why = EqWhy::Pow(((&ka).into(), ca), ((&kb).into(), cb));
    eq_assert(g, eqn(p, why))?;
    Ok(true)
}

/// `propagateNonlinearTerm y x` (`propagateNonlinearTermImpl`, exported as
/// `lean_cutsat_propagate_nonlinear`): `x`'s nonlinear term linearized now that `y` is a
/// constant.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearTermImpl", symbol = "lean_cutsat_propagate_nonlinear", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn propagate_nonlinear_term(g: &mut GoalM<'_>, y: Nat, x: Nat) -> Res<bool> {
    if is_var_eq_const(g, &y)?.is_none() {
        return Ok(false);
    }
    let e = entry_get_var(g, &x)?;
    let (head, args) = spine(&e);
    if app_of(&head, &args, HMUL.get(), 6).is_some() {
        propagate_nonlinear_mul(g, &x)
    } else if app_of(&head, &args, HDIV.get(), 6).is_some() {
        propagate_nonlinear_div_mod(g, &x, true)
    } else if app_of(&head, &args, HMOD.get(), 6).is_some() {
        propagate_nonlinear_div_mod(g, &x, false)
    } else if app_of(&head, &args, HPOW.get(), 6).is_some() {
        propagate_nonlinear_pow(g, &x)
    } else {
        Ok(false)
    }
}

/// `propagateNonlinearTerms y`: the nonlinear occurrences of `y` that stay nonlinear.
pub fn propagate_nonlinear_terms(g: &mut GoalM<'_>, y: Nat) -> Res<()> {
    let Some(occs) = NonlinearOccs::cast_ref(get(g)?.nonlinear_occs())
        .find(&y)
        .cloned()
    else {
        return Ok(());
    };
    let mut kept = Vec::new();
    for x in occs.iter() {
        if !propagate_nonlinear_term(g, y.clone(), x.clone())? {
            kept.push(x.clone());
        }
    }
    let kept = List::from_vec(kept);
    modify(g, |s| {
        let m = NonlinearOccs::from_obj(s.nonlinear_occs().clone()).insert(y, kept);
        s.with_nonlinear_occs(m.into_obj())
    });
    Ok(())
}

/// `updateElimEqs a x c y` (private): `x` substituted in `y`'s elimination equation.
fn update_elim_eqs(g: &mut GoalM<'_>, a: &Integer, x: &Natural, c: &Eqn, y: &Nat) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    if *x == Natural::from(y) {
        return panic_goal(
            g,
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.updateElimEqs Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:297:2: assertion violation: x != y\n  ",
        );
    }
    let Some(c2) = elim_eq(g, &y.into())? else {
        return Ok(());
    };
    let b = c2.p.coeff(x);
    if b.is_zero() {
        return Ok(());
    }
    called(beats::applied(c2.p.terms().len(), c.p.terms().len()));
    let c2 = elim_apply_eq(a, x, c, &b, c2);
    trace(g, CLS_ELIM_EQ.get(), |g| {
        let v = entry_get_var(g, y)?;
        let cp = eq_pp(g, &c2.p)?;
        Ok(m!("updated: ", v, ", ", cp))
    })?;
    change(g, |s| s.elims.set(&y.into(), Some(c2)))?;
    propagate_nonlinear_terms(g, y.clone())
}

/// `updateOccsAt k x c y` (private).
fn update_occs_at(g: &mut GoalM<'_>, k: &Integer, x: &Natural, c: &Eqn, y: &Nat) -> Res<()> {
    called(beats::OCCURS_AT);
    update_dvd_cnstr(g, k, x, c, y)?;
    update_bounds(g, k, x, c, y, true)?;
    update_bounds(g, k, x, c, y, false)?;
    update_diseqs(g, k, x, c, y)
}

/// `updateOccs k x c` (private): `x`'s elimination applied wherever `x` occurs.
fn update_occs(g: &mut GoalM<'_>, k: &Integer, x: &Natural, c: &Eqn) -> Res<()> {
    let xn = Nat::from(x);
    let ys = at(Occurs::cast_ref(get(g)?.occurs()), &xn);
    modify(g, |s| {
        let o = crate::data::data::persistent_array::set(
            Occurs::from_obj(s.occurs().clone()),
            &xn,
            TreeSet::empty(),
        );
        s.with_occurs(o.into_obj())
    });
    update_occs_at(g, k, x, c, &xn)?;
    let ys: Vec<Nat> = ys.foldl(Vec::new(), |mut v, y| {
        v.push(y.clone());
        v
    });
    for y in ys {
        update_occs_at(g, k, x, c, &y)?;
        update_elim_eqs(g, k, x, c, &y)?;
    }
    Ok(())
}

/// `EqCnstr.assert c`
pub(super) fn eq_assert(g: &mut GoalM<'_>, c: Eqn) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    called(beats::EQ);
    trace(g, CLS_ASSERT.get(), |g| eq_pp(g, &c.p))?;
    let c = apply_substs(g, normal(c, norm), eq_pp, eq_without)?;
    if c.p.is_unsat_eq() {
        trace(g, CLS_UNSAT.get(), |g| eq_pp(g, &c.p))?;
        return set_inconsistent(g, Unsat::Eq(c));
    }
    if c.p.is_zero() {
        return trace(g, CLS_TRIVIAL.get(), |g| eq_pp(g, &c.p));
    }
    let k = Integer::from(heartbeats::as_int(&c.p.gcd_of_coeffs()).clone());
    if heartbeats::int(c.p.constant().ediv_emod(&k).1) > Integer::ZERO {
        return set_inconsistent(g, Unsat::Eq(c));
    }
    let c = normal(c, |c| divided(c, &k));
    let Some((k, x)) = c.p.pick_var_to_elim() else {
        return eq_unexpected(g, &c.p);
    };
    trace(g, CLS_SUBST.get(), |g| {
        let v = get_var(g, x)?;
        let cp = eq_pp(g, &c.p)?;
        Ok(m!(">> ", v, ", ", cp))
    })?;
    trace(g, CLS_STORE.get(), |g| eq_pp(g, &c.p))?;
    trace(g, CLS_ELIM_EQ.get(), |g| {
        let v = get_var(g, x)?;
        let cp = eq_pp(g, &c.p)?;
        Ok(m!(v, ", ", cp))
    })?;
    let xn = Nat::from(x);
    if eq_satisfied(g, &c.p)? == LBool::False {
        reset_assignment_from(g, x)?;
    }
    change(g, |s| s.elims.set(x, Some(Arc::clone(&c))))?;
    modify(g, |s| {
        let stack = List::cons(xn.clone(), s.elim_stack().clone());
        s.with_elim_stack(stack)
    });
    update_occs(g, k, x, &c)?;
    // `Poly.updateOccsForElimEq`
    for (_, y) in c.p.terms().iter().filter(|(_, y)| y != x) {
        add_occ(g, Nat::from(y), xn.clone())?;
    }
    if inconsistent(g)? {
        return Ok(());
    }
    let d = heartbeats::nat_abs(k);
    if *d != Natural::ONE {
        let p = c.p.insert(&heartbeats::int(-k), x);
        let d = heartbeats::as_int(d).clone().into();
        let why = DvdWhy::OfEq(x.clone(), Arc::clone(&c));
        super::dvd_cnstr::assert(g, dvd(d, p, why))?;
    }
    if inconsistent(g)? {
        return Ok(());
    }
    propagate_nonlinear_terms(g, xn)
}

/// `EqCnstr.assert c` (`assertImpl`, exported as `lean_grind_cutsat_assert_eq`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.EqCnstr.assertImpl", symbol = "lean_grind_cutsat_assert_eq", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn entry_eq_assert(g: &mut GoalM<'_>, c: EqCnstr) -> Res<()> {
    let c = known(g, |known| known.eq_of(&c));
    once(eq_assert(g, c))
}

// ----- the core's equalities and disequalities

/// `exprAsPoly a` (private): a numeral or an existing variable as a polynomial.
fn expr_as_poly(g: &mut GoalM<'_>, a: &Expr) -> Res<Poly> {
    if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
        .get()
        .cloned()
    {
        return Ok(Poly::num((&k).into()));
    }
    if let Some(var) = var_map(&get(g)?).find(&ExprPtr::mk(a.clone())) {
        return Ok(var_and(var, Integer::ZERO));
    }
    throw_error(
        g,
        m!(
            "internal `grind` error, expression is not relevant to cutsat",
            indent_expr(a)
        ),
    )
}

/// `EqCnstr.assertCore c` (private).
fn eq_assert_core(g: &mut GoalM<'_>, c: Eqn) -> Res<()> {
    let c = match poly_norm_comm_ring(g, &c.p)? {
        Some(((e, rp), p)) => {
            let why = Why::CommRingNorm(c, Given::Ring(e, rp));
            eqn(p, EqWhy::Common(why))
        }
        None => c,
    };
    eq_assert(g, c)
}

/// `p₁ - p₂`
fn minus(p1: &Poly, p2: &Poly) -> Poly {
    let one = Integer::ONE;
    p1.combine_multiples(&one, p2, &-&one)
}

/// `processNewIntEq a b` (private).
fn process_new_int_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let p = [expr_as_poly(g, &a)?, expr_as_poly(g, &b)?];
    let q = minus(&p[0], &p[1]);
    let given = Given::Two { a, b, p };
    eq_assert_core(g, eqn(q, EqWhy::Common(Why::Given(given))))
}

/// `natToIntExt a` (private): `natToInt a`, reusing an existing translation.
fn nat_to_int_ext(g: &mut GoalM<'_>, a: &Expr) -> Res<(Expr, Expr)> {
    if let Some(p) = NatToIntMap::cast_ref(get(g)?.nat_to_int_map()).find(&ExprPtr::mk(a.clone())) {
        return Ok((p.fst().clone(), p.snd().clone()));
    }
    let r = nat_to_int(g, a.clone())?;
    Ok((r.fst().clone(), r.snd().clone()))
}

/// The linear constraint of `a = b` / `a ≠ b` on `Nat` (`processNewNatEq` / `processNewNatDiseq`).
fn nat_cnstr(g: &mut GoalM<'_>, a: Expr, b: Expr, thm: &Name) -> Res<(Poly, Given)> {
    let ga = crate::grind::goal_types::get_generation(g, &a)?;
    let gb = crate::grind::goal_types::get_generation(g, &b)?;
    let generation = if ga > gb { ga } else { gb };
    let (a2, h1) = nat_to_int_ext(g, &a)?;
    let (b2, h2) = nat_to_int_ext(g, &b)?;
    let thm = apps(
        konst(thm),
        [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2],
    );
    let lhs = to_linear_expr(g, a2, generation.clone())?;
    let rhs = to_linear_expr(g, b2, generation)?;
    let p = difference(&lhs, &rhs);
    let sides = [lhs, rhs];
    Ok((p, Given::ToInt { a, b, thm, sides }))
}

/// `processNewToIntEq a b` / `processNewToIntDiseq a b` (private): the constraint of
/// `toInt a = toInt b` / `toInt a ≠ toInt b`.
fn process_new_to_int_eq(m: &mut ToIntM<'_, '_>, a: Expr, b: Expr, diseq: bool) -> Res<()> {
    let ga = crate::grind::goal_types::get_generation(m.g, &a)?;
    let gb = crate::grind::goal_types::get_generation(m.g, &b)?;
    let generation = if ga > gb { ga } else { gb };
    let (a2, h1) = to_int(m, &a)?;
    let (b2, h2) = to_int(m, &b)?;
    let info = m.info()?;
    let of_eq = if diseq { info.of_diseq() } else { info.of_eq() };
    let thm = apps(
        of_eq.clone(),
        [a.clone(), b.clone(), a2.clone(), b2.clone(), h1, h2],
    );
    let lhs = to_linear_expr(m.g, a2, generation.clone())?;
    let rhs = to_linear_expr(m.g, b2, generation)?;
    let p = difference(&lhs, &rhs);
    let sides = [lhs, rhs];
    let given = Given::ToInt { a, b, thm, sides };
    if diseq {
        diseq_assert_core(
            m.g,
            super::known::diseq(p, DiseqWhy::Common(Why::Given(given))),
        )
    } else {
        eq_assert_core(m.g, eqn(p, EqWhy::Common(Why::Given(given))))
    }
}

/// `processNewEq`/`processNewDiseq`'s last case: `a` and `b` translated terms of the same `ToInt`
/// type.
fn process_new_to_int(g: &mut GoalM<'_>, a: Expr, b: Expr, diseq: bool) -> Res<()> {
    let Some(alpha) = get_to_int_term_type_q(g, &a)? else {
        return Ok(());
    };
    let Some(beta) = get_to_int_term_type_q(g, &b)? else {
        return Ok(());
    };
    if !alpha.ptr_eq(&beta) {
        return Ok(());
    }
    super::to_int::run(g, &alpha, |m| process_new_to_int_eq(m, a, b, diseq))
}

/// `processNewEq a b`: an equality from the core between two cutsat terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if is_nat_term(g, &a)? && is_nat_term(g, &b)? {
        let (p, given) = nat_cnstr(g, a, b, OF_EQ.get())?;
        eq_assert_core(g, eqn(p, EqWhy::Common(Why::Given(given))))
    } else if is_int_term(g, &a)? && is_int_term(g, &b)? {
        process_new_int_eq(g, a, b)
    } else {
        process_new_to_int(g, a, b, false)
    }
}

/// `processNewIntDiseq a b` (private).
fn process_new_int_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let p1 = expr_as_poly(g, &a)?;
    let k = crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?;
    let (p, given) = if matches!(k.get(), Some(k) if *k == int(0)) {
        (p1, Given::Zero { a, zero: b })
    } else {
        let p2 = expr_as_poly(g, &b)?;
        let p = [p1, p2];
        (minus(&p[0], &p[1]), Given::Two { a, b, p })
    };
    diseq_assert(g, diseq(p, DiseqWhy::Common(Why::Given(given))))
}

/// `DiseqCnstr.assertCore c` (private).
fn diseq_assert_core(g: &mut GoalM<'_>, c: Diseq) -> Res<()> {
    let c = match poly_norm_comm_ring(g, &c.p)? {
        Some(((e, rp), p)) => {
            let why = Why::CommRingNorm(c, Given::Ring(e, rp));
            diseq(p, DiseqWhy::Common(why))
        }
        None => c,
    };
    diseq_assert(g, c)
}

/// `processNewDiseq a b`: a disequality from the core between two cutsat terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if is_nat_term(g, &a)? && is_nat_term(g, &b)? {
        let (p, given) = nat_cnstr(g, a, b, OF_DISEQ.get())?;
        diseq_assert_core(g, diseq(p, DiseqWhy::Common(Why::Given(given))))
    } else if is_int_term(g, &a)? && is_int_term(g, &b)? {
        process_new_int_diseq(g, a, b)
    } else {
        process_new_to_int(g, a, b, true)
    }
}

// ----- internalization

/// `SupportedTermKind` (private).
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Add,
    Mul,
    Num,
    Div,
    Mod,
    Sub,
    Pow,
    NatAbs,
    ToNat,
    NatCast,
    Neg,
    ToInt,
    FinVal,
    FinMk,
}

/// `getKindAndType? e` (private).
fn get_kind_and_type(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Kind, Expr)>> {
    Ok(match kind_and_type(e) {
        Some((Kind::FinMk, n)) => Some((
            Kind::FinMk,
            crate::sym::sym_m::share_common(sym(g), Expr::app(konst(FIN.get()), n))?,
        )),
        r => r,
    })
}

/// `getKindAndType?`'s match (a `Fin.mk n _ _`'s `n` in place of its type `Fin n`).
fn kind_and_type(e: &Expr) -> Option<(Kind, Expr)> {
    let (head, args) = spine(e);
    for (op, k) in [
        (HADD.get(), Kind::Add),
        (HSUB.get(), Kind::Sub),
        (HMUL.get(), Kind::Mul),
        (HDIV.get(), Kind::Div),
        (HMOD.get(), Kind::Mod),
        (HPOW.get(), Kind::Pow),
    ] {
        if let Some([alpha, _, _, _, _, _]) = app_of(&head, &args, op, 6) {
            return Some((k, alpha.clone()));
        }
    }
    if let Some([alpha, _, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return Some((Kind::Num, alpha.clone()));
    }
    if let Some([alpha, _, a]) = app_of(&head, &args, NEG.get(), 3) {
        let (h2, a2) = spine(a);
        let k = if app_of(&h2, &a2, OF_NAT.get(), 3).is_some() {
            Kind::Num
        } else {
            Kind::Neg
        };
        return Some((k, alpha.clone()));
    }
    let nat = || konst(NAT.get());
    if app_of(&head, &args, NAT_ABS.get(), 1).is_some() {
        return Some((Kind::NatAbs, nat()));
    }
    if app_of(&head, &args, TO_NAT.get(), 1).is_some() {
        return Some((Kind::ToNat, nat()));
    }
    if let Some([alpha, _, _]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        return Some((Kind::NatCast, alpha.clone()));
    }
    if app_of(&head, &args, FIN_VAL.get(), 2).is_some() {
        return Some((Kind::FinVal, nat()));
    }
    if app_of(&head, &args, TO_INT_TO_INT.get(), 4).is_some() {
        return Some((Kind::ToInt, konst(INT.get())));
    }
    if let Some([n, _, _]) = app_of(&head, &args, FIN_MK.get(), 3) {
        return Some((Kind::FinMk, n.clone()));
    }
    None
}

/// `isForbiddenParent parent? k` (private): terms whose parent already handles them.
fn is_forbidden_parent(parent: Option<&Expr>, k: Kind) -> bool {
    let Some(parent) = parent else {
        return false;
    };
    let mut f = parent;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    if decl_name == NAT_CAST.get() {
        return true;
    }
    if matches!(
        k,
        Kind::Div
            | Kind::Mod
            | Kind::Sub
            | Kind::Pow
            | Kind::Neg
            | Kind::NatAbs
            | Kind::ToNat
            | Kind::NatCast
            | Kind::ToInt
            | Kind::FinVal
            | Kind::FinMk
    ) {
        return false;
    }
    if decl_name == HADD.get() || decl_name == LE.get() || decl_name == DVD.get() {
        return true;
    }
    match k {
        Kind::Add => false,
        Kind::Mul => decl_name == HMUL.get(),
        Kind::Num => decl_name == HMUL.get() || decl_name == HPOW.get(),
        _ => {
            crate::grind::handles::report_panic(
                "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.isForbiddenParent Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:544:9: unreachable code has been reached",
            );
            false
        }
    }
}

/// `internalizeInt e` (private): a cutsat variable `x` for `e`, with `x = toPoly e` asserted
/// unless trivial.
fn internalize_int(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    if has_var(g, e)? {
        return Ok(());
    }
    let p = to_poly(g, e.clone())?;
    trace(g, CLS_INTERNALIZE.get(), |g| {
        let pp = poly_pp(g, &p)?;
        Ok(m!(
            crate::data::vocab::message_format::aquote(
                crate::data::vocab::message_format::of_expr_port(e.clone())
            ),
            ":= ",
            pp
        ))
    })?;
    let x = mk_var(g, e.clone())?;
    if p == var_and(&x, Integer::ZERO) {
        return Ok(());
    }
    let is = to_linear_expr(g, e.clone(), Nat::small(0))?;
    let e = e.clone();
    let (q, given) = match poly_norm_comm_ring(g, &p)? {
        Some((ring, p2)) => {
            let q = less_var(&x, &p2);
            let p = [p, p2];
            (q, Given::DefnCommRing { e, is, p, ring })
        }
        None => (less_var(&x, &p), Given::Defn { e, is }),
    };
    eq_assert(g, eqn(q, EqWhy::Common(Why::Given(given))))
}

/// `expandDivMod a b` (private): the facts of `a / b` and `a % b` for a numeral `b`.
fn expand_div_mod(g: &mut GoalM<'_>, a: &Expr, b: &Int) -> Res<()> {
    let key = Prod::new(a.clone(), b.clone());
    if DivMod::cast_ref(get(g)?.div_mod()).contains(&key) {
        return Ok(());
    }
    modify(g, |s| {
        let d = DivMod::from_obj(s.div_mod().clone()).insert(key);
        s.with_div_mod(d.into_obj())
    });
    let b2 = crate::sym::sym_m::share_common(sym(g), crate::data::vocab::expr3::mk_int_lit(b))?;
    if *b == int(0) || *b == int(1) || *b == int(-1) {
        let generation = crate::grind::goal_types::get_generation(g, a)?;
        let internalize = |g: &mut GoalM<'_>, t: Expr| -> Res<Expr> {
            let t = crate::sym::sym_m::share_common(sym(g), t)?;
            crate::grind::internalize::internalize_impl(
                g,
                t.clone(),
                generation.clone(),
                LOption::none(),
            )?;
            Ok(t)
        };
        crate::grind::internalize::internalize_impl(
            g,
            b2.clone(),
            generation.clone(),
            LOption::none(),
        )?;
        let ediv = internalize(
            g,
            crate::data::vocab::expr3::mk_int_div(a.clone(), b2.clone()),
        )?;
        let emod = internalize(
            g,
            crate::data::vocab::expr3::mk_int_mod(a.clone(), b2.clone()),
        )?;
        let thm = |n: &Name| Expr::app(konst(n), a.clone());
        if *b == int(0) {
            crate::grind::goal_types::push_eq(g, emod, a.clone(), thm(EMOD_ZERO.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, b2, thm(EDIV_ZERO.get()))?;
        } else if *b == int(1) {
            let zero = internalize(g, crate::data::vocab::expr3::mk_int_lit(&int(0)))?;
            crate::grind::goal_types::push_eq(g, emod, zero, thm(EMOD_ONE.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, a.clone(), thm(EDIV_ONE.get()))?;
        } else {
            let zero = internalize(g, crate::data::vocab::expr3::mk_int_lit(&int(0)))?;
            let neg_a = internalize(g, crate::data::vocab::expr3::mk_int_neg(a.clone()))?;
            crate::grind::goal_types::push_eq(g, emod, zero, thm(EMOD_MINUS_ONE.get()))?;
            crate::grind::goal_types::push_eq(g, ediv, neg_a, thm(EDIV_MINUS_ONE.get()))?;
        }
    } else {
        let n = int(1).sub(&b.nat_abs().to_int());
        crate::grind::simp::push_new_fact(
            g,
            apps(konst(EDIV_EMOD.get()), [a.clone(), b2.clone()]),
            Nat::small(0),
        )?;
        crate::grind::simp::push_new_fact(
            g,
            apps(
                konst(EMOD_NONNEG.get()),
                [a.clone(), b2.clone(), eager_refl_bool_true()],
            ),
            Nat::small(0),
        )?;
        let n = crate::sym::arith::to_expr::int_to_expr(&n);
        crate::grind::simp::push_new_fact(
            g,
            apps(
                konst(EMOD_LE.get()),
                [a.clone(), b2, n, eager_refl_bool_true()],
            ),
            Nat::small(0),
        )?;
    }
    Ok(())
}

/// `propagateDiv e` / `propagateMod e` (private).
fn propagate_div_mod(g: &mut GoalM<'_>, e: &Expr, div: bool) -> Res<()> {
    let (head, args) = spine_m(meta(g), e);
    let op = if div { HDIV.get() } else { HMOD.get() };
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, op, 6) else {
        return Ok(());
    };
    let ok = if div {
        inst_testers::is_inst(meta(g), &inst_testers::int::HDIV, inst)
    } else {
        inst_testers::is_inst(meta(g), &inst_testers::int::HMOD, inst)
    };
    if ok {
        match crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
            .get()
            .cloned()
        {
            Some(b) => expand_div_mod(g, a, &b)?,
            None => {
                mk_var(g, e.clone())?;
            }
        }
    }
    Ok(())
}

/// `internalizeIntTerm e type parent? k` (private).
fn internalize_int_term(
    g: &mut GoalM<'_>,
    e: &Expr,
    ty: &Expr,
    parent: Option<&Expr>,
    k: Kind,
) -> Res<()> {
    if is_forbidden_parent(parent, k) {
        return Ok(());
    }
    trace(g, CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e.clone(), " : ", ty.clone()))
    })?;
    match k {
        Kind::Div => propagate_div_mod(g, e, true),
        Kind::Mod => propagate_div_mod(g, e, false),
        Kind::ToInt => propagate_to_int(g, e),
        _ => internalize_int(g, e),
    }
}

/// `propagateToInt e` (private): for `e = toInt a`, `e = a'` with `a'` the translation of `a`
/// (or, `a` translated already, `a ↦ e` recorded for the model).
fn propagate_to_int(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    let Some([alpha, _, _, a]) = app_of(&head, &args, TO_INT_TO_INT.get(), 4) else {
        return Ok(());
    };
    let (alpha, a) = (alpha.clone(), a.clone());
    if is_to_int_term(g, &a)? {
        // Save the mapping `a ==> e` for model construction
        let (key, e2) = (ExprPtr::mk(a), e.clone());
        modify(g, |s| {
            let m = ToIntVarMap::from_obj(s.to_int_var_map().clone()).insert(key, e2);
            s.with_to_int_var_map(m.into_obj())
        });
        return Ok(());
    }
    let Some((e_to_int, he)) = to_int_q(g, &a, &alpha)? else {
        return Ok(());
    };
    mk_var(g, e.clone())?;
    if e.ptr_eq(&e_to_int) {
        return Ok(());
    }
    let entry = ToIntTermInfo::mk(e_to_int.clone(), alpha, he.clone());
    let key = ExprPtr::mk(a);
    modify(g, |s| {
        let m = ToIntTermMap::from_obj(s.to_int_term_map().clone()).insert(key, entry);
        s.with_to_int_term_map(m.into_obj())
    });
    let prop = crate::data::vocab::expr3::mk_int_eq(e.clone(), e_to_int);
    crate::grind::simp::push_new_fact(
        g,
        crate::grind::meta_calls::mk_expected_prop_hint(he, prop),
        Nat::small(0),
    )
}

/// `isToIntForbiddenParent parent?` (private): the parent is a term this module internalizes.
fn is_to_int_forbidden_parent(g: &mut GoalM<'_>, parent: Option<&Expr>) -> Res<bool> {
    match parent {
        Some(p) => Ok(get_kind_and_type(g, p)?.is_some()),
        None => Ok(false),
    }
}

/// `internalizeToIntTerm e type` (private): `e`'s translation recorded in `toIntTermMap`.
fn internalize_to_int_term(g: &mut GoalM<'_>, e: &Expr, ty: &Expr) -> Res<()> {
    if is_to_int_term(g, e)? {
        return Ok(()); // already internalized
    }
    if let Some((e_to_int, he)) = to_int_q(g, e, ty)? {
        trace(g, CLS_INTERNALIZE.get(), |_| {
            Ok(m!(e.clone(), " : ", ty.clone()))
        })?;
        trace(g, CLS_TO_INT.get(), |_| {
            Ok(m!(e.clone(), " ==> ", e_to_int.clone()))
        })?;
        let entry = ToIntTermInfo::mk(e_to_int, ty.clone(), he);
        let key = ExprPtr::mk(e.clone());
        modify(g, |s| {
            let m = ToIntTermMap::from_obj(s.to_int_term_map().clone()).insert(key, entry);
            s.with_to_int_term_map(m.into_obj())
        });
        crate::grind::solver_ext::entry_mark_term(
            g,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
            e.clone(),
        )?;
    }
    Ok(())
}

/// `propagateNatSub e` (private): `↑(a - b)`'s fact for `-` on `Nat`.
fn propagate_nat_sub(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HSUB.get(), 6) else {
        return Ok(());
    };
    if !inst_testers::is_inst(meta(g), &inst_testers::nat::HSUB, inst) {
        return Ok(());
    }
    mk_nat_var(g, a.clone())?;
    mk_nat_var(g, b.clone())?;
    crate::grind::simp::push_new_fact(
        g,
        apps(konst(NAT_CAST_SUB.get()), [a.clone(), b.clone()]),
        Nat::small(0),
    )?;
    Ok(())
}

/// `internalizeNatTerm e type parent? k` (private): `e`'s `Int` image, with `↑e = e'` asserted
/// through a variable for `↑e`.
fn internalize_nat_term(
    g: &mut GoalM<'_>,
    e: &Expr,
    ty: &Expr,
    parent: Option<&Expr>,
    k: Kind,
) -> Res<()> {
    if is_nat_term(g, e)? {
        return Ok(());
    }
    match k {
        Kind::Sub => propagate_nat_sub(g, e)?,
        Kind::NatAbs => propagate_nat_abs(g, e)?,
        Kind::ToNat => propagate_to_nat(g, e)?,
        _ => {}
    }
    if is_forbidden_parent(parent, k) {
        return Ok(());
    }
    let key = ExprPtr::mk(e.clone());
    if NatToIntMap::cast_ref(get(g)?.nat_to_int_map()).contains(&key) {
        return Ok(());
    }
    let eh = nat_to_int(g, e.clone())?;
    trace(g, CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e.clone(), " : ", ty.clone()))
    })?;
    trace(g, CLS_TO_INT.get(), |_| {
        Ok(m!(e.clone(), " ==> ", eh.fst().clone()))
    })?;
    let (key2, eh2) = (key.clone(), eh.clone());
    modify(g, |s| {
        let m = NatToIntMap::from_obj(s.nat_to_int_map().clone()).insert(key2, eh2);
        s.with_nat_to_int_map(m.into_obj())
    });
    crate::grind::solver_ext::entry_mark_term(
        g,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
        e.clone(),
    )?;
    let (head, args) = spine(eh.fst());
    if let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3)
        && lean_glue::instances::lean_expr_eqv(e.obj(), a.obj())
    {
        return Ok(());
    }
    let is = to_linear_expr(g, eh.fst().clone(), Nat::small(0))?;
    let p = normalized(&is);
    let nat_cast_e = crate::sym::sym_m::share_common(
        sym(g),
        crate::data::vocab::expr3::mk_int_nat_cast(e.clone()),
    )?;
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::internalize::internalize_impl(
        g,
        nat_cast_e.clone(),
        generation,
        LOption::none(),
    )?;
    let x = mk_var(g, nat_cast_e)?;
    let x2 = x.clone();
    modify(g, |s| {
        let m = NatDef::from_obj(s.nat_def().clone()).insert(key, x2);
        s.with_nat_def(m.into_obj())
    });
    let h = eh.snd().clone();
    let (q, given) = match poly_norm_comm_ring(g, &p)? {
        Some((ring, p2)) => {
            let q = less_var(&x, &p2);
            let (x, p) = (Natural::from(&x), [p, p2]);
            (q, Given::DefnNatCommRing { h, x, is, p, ring })
        }
        None => {
            let q = less_var(&x, &p);
            let x = Natural::from(&x);
            (q, Given::DefnNat { h, x, is })
        }
    };
    eq_assert(g, eqn(q, EqWhy::Common(Why::Given(given))))
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `internalize e parent?`: `Int`, `Nat` and `ToInt` terms, and the sides of an equality over a
/// `ToInt` type (a finite type: all its terms must be internalized).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent_q: LOption<Expr>) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    let parent = parent_q.get();
    if let Some((k, ty)) = get_kind_and_type(g, &e)? {
        if is_const_named(&ty, INT.get()) {
            internalize_int_term(g, &e, &ty, parent, k)
        } else if is_const_named(&ty, NAT.get()) {
            internalize_nat_term(g, &e, &ty, parent, k)
        } else {
            if is_to_int_forbidden_parent(g, parent)? {
                return Ok(());
            }
            internalize_to_int_term(g, &e, &ty)
        }
    } else {
        // Types implementing `ToInt` have finitely many elements: the terms occurring in
        // equalities are internalized too (no model-based theory combination for them yet).
        let (head, args) = spine(&e);
        let Some([alpha, a, b]) = app_of(&head, &args, EQ.get(), 3) else {
            return Ok(());
        };
        let (alpha, a, b) = (alpha.clone(), a.clone(), b.clone());
        if !crate::grind::goal_types::already_internalized(g, &e)? {
            // Core invokes `Solver.internalize` for top-level equations that are not internalized:
            // this module has handlers for `newEq` and `newDiseq`.
            return Ok(());
        }
        if get_to_int_id_q(g, &alpha)?.is_none() {
            return Ok(());
        }
        internalize_to_int_term(g, &a, &alpha)?;
        internalize_to_int_term(g, &b, &alpha)
    }
}

/// `propagateNatAbs e` (private): `Int.natAbs a` gives the fact `Lean.Omega.Int.ofNat_natAbs a`.
pub fn propagate_nat_abs(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_ABS.get(), 1) {
        crate::grind::simp::push_new_fact(
            g,
            Expr::app(konst(OF_NAT_NAT_ABS.get()), a.clone()),
            Nat::small(0),
        )?;
    }
    Ok(())
}

/// `propagateToNat e` (private): `Int.toNat a` gives the fact `Nat.ToInt.ofNat_toNat a`.
pub fn propagate_to_nat(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, TO_NAT.get(), 1) {
        crate::grind::simp::push_new_fact(
            g,
            Expr::app(konst(OF_NAT_TO_NAT.get()), a.clone()),
            Nat::small(0),
        )?;
    }
    Ok(())
}

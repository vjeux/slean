//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/EqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's equalities (eliminated eagerly, a non-unit coefficient by an
//! Omega-test step, substituted into every stored constraint), disequalities, the nonlinear terms an
//! elimination linearizes, the core's equalities and disequalities, the internalization of
//! `Int`, `Nat` and embedded-type terms, and the reactivation of the variables a backtracked case created.
//!
//! The constraints and the rules that make one of others are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the goal's
//! state as [`super::store`] says. A function that a program calls by name is given Lean's constraints.

use super::known::{Diseq, Eqn, Given, diseq, eqn, le, normal};
use super::le_cnstr::{self, refines};
use super::nat::{is_nat_term, mk_nat_var, nat_to_int};
use super::norm::to_linear_expr;
use super::proof::set_inconsistent;
use super::store::{change, known, read};
use super::util::{
    CUTSAT_EXT, add_occ, at, can_be_evaluated, diseq_is_trivial, diseq_pp, diseq_satisfied,
    diseq_unexpected, elim_eq, entry_get_var, eq_pp, eq_satisfied, eq_unexpected,
    find_var_to_subst, get, get_var, has_var, inconsistent, int_msg, is_int_term, mark_stored,
    modify, poly_norm_comm_ring, poly_pp, poly_update_occs, reset_assignment_from, var_map,
};
use super::var::{mk_var, to_poly_q};
use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::handles::{
    Res, called, config, meta, once, panic_goal, report_issue, sym, throw_error, trace,
    with_inc_rec_depth,
};
use crate::grind::meta_calls::{infer_type, mk_eq_refl};
use crate::grind::util::apps;
use crate::m;
use crate::meta::inst_testers;
use crate::sym::expr_match::safe::{app_of, spine, spine_m};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::int::linear::Expr as LinExpr;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::EqCnstr;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};
use slean_base::heartbeats;
use slean_base::linear::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::ring::Poly as RingPoly;
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::basic::pow as int_pow;
use slean_init::arith::init::data::int::linear::{difference, normalized};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    DiseqWhy, EqWhy, Kind as Constraint, LeWhy, Unsat, Why, diseq_apply_eq, diseq_without, divided,
    dvd_of_eq, elim_apply_eq, eq_of_dvd, eq_without, le_and_not_eq, norm,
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
    CLS_NORM = "grind.debug.lia.norm";
    CLS_REACTIVATE = "grind.debug.lia.reactivate";
    LIA = "lia";
    EQ = "Eq";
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
    FIN_SUCC = "Fin.succ";
    BIT_VEC = "BitVec";
    BV_TO_NAT = "BitVec.toNat";
    BV_TO_INT = "BitVec.toInt";
    UINT8 = "UInt8";
    UINT16 = "UInt16";
    UINT32 = "UInt32";
    UINT64 = "UInt64";
    INT8 = "Int8";
    INT16 = "Int16";
    INT32 = "Int32";
    INT64 = "Int64";
    UINT8_TO_BV = "UInt8.toBitVec";
    UINT16_TO_BV = "UInt16.toBitVec";
    UINT32_TO_BV = "UInt32.toBitVec";
    UINT64_TO_BV = "UInt64.toBitVec";
    USIZE_TO_BV = "USize.toBitVec";
    INT8_TO_BV = "Int8.toBitVec";
    INT16_TO_BV = "Int16.toBitVec";
    INT32_TO_BV = "Int32.toBitVec";
    INT64_TO_BV = "Int64.toBitVec";
    ISIZE_TO_BV = "ISize.toBitVec";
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
    let x = x.clone();
    let c = mark_stored(g, c)?;
    poly_update_occs(g, &c.p)?;
    trace(g, CLS_STORE.get(), |g| diseq_pp(g, &c.p))?;
    change(g, |s| s.diseqs.push(&x, Arc::clone(&c)))?;
    if diseq_satisfied(g, &c.p)? == LBool::False {
        reset_assignment_from(g, &x)?;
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
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.propagateNonlinearMul Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:207:23: unreachable code has been reached",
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

/// `Sym.Arith.checkExp k` (Lean/Meta/Sym/Arith/EvalNum.lean), `OptionT SymM Unit` run: false
/// (after reporting) when `k` exceeds the exponent threshold.
fn check_exp(g: &mut GoalM<'_>, k: &Nat) -> Res<bool> {
    let exp = crate::sym::arith::types::get_exp_threshold(sym(g))?;
    if *k > exp {
        let msg = m!(
            "exponent ",
            of_text(&k.to_string()),
            " exceeds threshold for exponentiation `(exp := ",
            of_text(&exp.to_string()),
            ")`"
        );
        report_issue(g, msg)?;
        return Ok(false);
    }
    Ok(true)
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
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.updateElimEqs Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:300:2: assertion violation: x != y\n  ",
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
    let c2 = mark_stored(g, elim_apply_eq(a, x, c, &b, c2))?;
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

/// `EqCnstr.elimVar c k x` (private): `x` eliminated with `c`, where `k`, the coefficient of `x` in it, is 1 or -1.
fn elim_var(g: &mut GoalM<'_>, c: Eqn, k: &Integer, x: &Natural) -> Res<()> {
    let c = mark_stored(g, c)?;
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
    propagate_nonlinear_terms(g, xn)
}

/// `Poly.toLinearExpr p` (private): `k*x + p` is `.add (.mulL k (.var x)) p`.
fn to_linear(p: &Poly) -> LinExpr {
    let end = LinExpr::num(Int::from(p.constant()));
    p.terms().iter().rev().fold(end, |e, (k, x)| {
        let x = LinExpr::var(Nat::from(x));
        LinExpr::add(LinExpr::mul_l(Int::from(k), x), e)
    })
}

/// `denoteLinearExpr` (private) of [`to_linear`].
fn denote_linear(g: &mut GoalM<'_>, p: &Poly) -> Res<Expr> {
    use crate::data::vocab::expr3::{mk_int_add, mk_int_mul};
    use crate::sym::arith::to_expr::int_to_expr;
    let mut terms = Vec::new();
    for (k, x) in p.terms() {
        terms.push(mk_int_mul(int_to_expr(&Int::from(k)), get_var(g, x)?));
    }
    let end = int_to_expr(&Int::from(p.constant()));
    Ok(terms.into_iter().rev().fold(end, |e, t| mk_int_add(t, e)))
}

/// `EqCnstr.elimNonUnit c k x` (private): `x`, whose coefficient `k` in `c` is the smallest and neither 1 nor -1, eliminated as in the Omega
/// test: with `m := |k| + 1` and the coefficients of `c.p` modulo `m`, by balanced residues, the new variable `σ` for `p / m` gives
/// `p - m*σ = 0`, where `x`'s coefficient is 1 or -1. Then `c` is asserted again.
fn elim_non_unit(g: &mut GoalM<'_>, c: Eqn, k: &Integer, x: &Natural) -> Res<()> {
    let dvd = dvd_of_eq(k, &c);
    called(3 * beats::CNSTR + dvd.p.terms().len());
    let e = to_linear(&dvd.p);
    let a = denote_linear(g, &dvd.p)?;
    let a = crate::sym::sym_m::share_common(sym(g), a)?;
    let m = Int::from(&dvd.d);
    let t = crate::data::vocab::expr3::mk_int_div(
        a.clone(),
        crate::sym::arith::to_expr::int_to_expr(&m),
    );
    let t = crate::sym::sym_m::share_common(sym(g), t)?;
    // `t` must be internalized in the core, but `expandDivMod` facts would be redundant with the equation below.
    modify(g, |s| {
        let d = DivMod::from_obj(s.div_mod().clone()).insert(Prod::new(a, m));
        s.with_div_mod(d.into_obj())
    });
    let of = get_var(g, x)?;
    let generation = crate::grind::goal_types::get_generation(g, &of)?;
    crate::grind::internalize::internalize_impl(g, t.clone(), generation, LOption::none())?;
    // `σ` may not be fresh: a backtracked case may have created it, and `reorderVars` renumbered it, so it's not necessarily the maximal variable.
    let sigma = Natural::from(&mk_var(g, t.clone())?);
    let c2 = eq_of_dvd(dvd, sigma, Given::DvdDiv { e, t });
    trace(g, CLS_ELIM_EQ.get(), |g| {
        let v = get_var(g, x)?;
        let cp = eq_pp(g, &c2.p)?;
        Ok(m!("omega step for ", v, ": ", cp))
    })?;
    let k = c2.p.coeff(x);
    elim_var(g, c2, &k, x)?;
    if inconsistent(g)? {
        return Ok(());
    }
    eq_assert(g, c)
}

/// `EqCnstr.assert c`
pub(super) fn eq_assert(g: &mut GoalM<'_>, c: Eqn) -> Res<()> {
    with_inc_rec_depth(g, |g| eq_assert_body(g, c))
}

fn eq_assert_body(g: &mut GoalM<'_>, c: Eqn) -> Res<()> {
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
    let Some((k, x)) = c.p.pick_var_to_elim().cloned() else {
        return eq_unexpected(g, &c.p);
    };
    match *heartbeats::nat_abs(&k) == Natural::ONE {
        true => elim_var(g, c, &k, &x),
        false => elim_non_unit(g, c, &k, &x),
    }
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
    if has_var(g, a)? {
        let var = mk_var(g, a.clone())?;
        return Ok(var_and(&var, Integer::ZERO));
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
        Ok(())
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
        Ok(())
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
    FinVal,
    FinMk,
}

/// `getKindAndType? e` (private): an arithmetic operator's kind and type when its operands and
/// result have the same type (`Sym.Arith.homoType?`, by pointer); heterogeneous applications
/// (e.g., `c * xs` with `xs` a vector) are not terms of the type.
fn get_kind_and_type(e: &Expr) -> Option<(Kind, Expr)> {
    let (head, args) = spine(e);
    for (op, k) in [
        (HADD.get(), Kind::Add),
        (HSUB.get(), Kind::Sub),
        (HMUL.get(), Kind::Mul),
        (HDIV.get(), Kind::Div),
        (HMOD.get(), Kind::Mod),
    ] {
        if let Some([alpha, beta, gamma, _, _, _]) = app_of(&head, &args, op, 6) {
            return homo_type(alpha, beta, gamma).map(|t| (k, t));
        }
    }
    if let Some([alpha, _, gamma, _, _, _]) = app_of(&head, &args, HPOW.get(), 6) {
        return homo_type(alpha, alpha, gamma).map(|t| (Kind::Pow, t));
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
    if let Some([n, _, _]) = app_of(&head, &args, FIN_MK.get(), 3) {
        return Some((Kind::FinMk, Expr::app(konst(FIN.get()), n.clone())));
    }
    if let Some([n, _]) = app_of(&head, &args, FIN_SUCC.get(), 2) {
        let n1 = crate::data::vocab::expr3::mk_nat_add(
            n.clone(),
            crate::data::vocab::expr::mk_nat_lit(Nat::small(1)),
        );
        return Some((Kind::FinMk, Expr::app(konst(FIN.get()), n1)));
    }
    None
}

/// `Sym.Arith.homoType? α β γ`.
fn homo_type(alpha: &Expr, beta: &Expr, gamma: &Expr) -> Option<Expr> {
    crate::sym::arith::classify::homo_type_q(alpha, beta, gamma)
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
                "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr.0.Lean.Meta.Grind.Arith.Cutsat.isForbiddenParent Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr:561:9: unreachable code has been reached",
            );
            false
        }
    }
}

/// `x = p`, for the variable `x` of a term that `given` defines, asserted in its normal form as a polynomial of the ring where it has another
/// one: `by_ring` says so then.
fn assert_defn(
    g: &mut GoalM<'_>,
    x: &Nat,
    p: Poly,
    given: impl FnOnce(Poly) -> Given,
    by_ring: impl FnOnce([Poly; 2], (RingExpr, RingPoly)) -> Given,
) -> Res<()> {
    let (q, given) = match poly_norm_comm_ring(g, &p)? {
        Some((ring, p2)) => (less_var(x, &p2), by_ring([p, p2], ring)),
        None => (less_var(x, &p), given(p)),
    };
    eq_assert(g, eqn(q, EqWhy::Common(Why::Given(given))))
}

/// The same for the linear expression `is`, which the term is by `h` (`assertNatDefn`).
fn assert_defn_expr(g: &mut GoalM<'_>, h: Expr, is: LinExpr, p: Poly, x: &Nat) -> Res<()> {
    let of = Natural::from(x);
    let (h2, x2, is2) = (h.clone(), of.clone(), is.clone());
    assert_defn(
        g,
        x,
        p,
        |_| Given::DefnExpr { h, x: of, is },
        |p, ring| Given::DefnExprCommRing {
            h: h2,
            x: x2,
            is: is2,
            p,
            ring,
        },
    )
}

/// `internalizeIntCore e` (private): a cutsat variable `x` for `e`, with `x = p` asserted unless trivial: `p` is `toPoly? e` when `e` is in the
/// preprocessor's normal form, else the normal form of `toLinearExpr e` (`e` in a dependent position).
fn internalize_int_core(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let told = |g: &mut GoalM<'_>, p: &Poly| {
        trace(g, CLS_INTERNALIZE.get(), |g| {
            let pp = poly_pp(g, p)?;
            Ok(m!(
                crate::data::vocab::message_format::aquote(
                    crate::data::vocab::message_format::of_expr_port(e.clone())
                ),
                ":= ",
                pp
            ))
        })
    };
    if let Some(p) = to_poly_q(g, e.clone())? {
        told(g, &p)?;
        let x = mk_var(g, e.clone())?;
        if p == var_and(&x, Integer::ZERO) {
            return Ok(());
        }
        if p.as_num().is_none() {
            trace(g, CLS_NORM.get(), |_| Ok(m!("normalized: ", e.clone())))?;
        }
        let e = || e.clone();
        return assert_defn(
            g,
            &x,
            p,
            |p| Given::Defn { e: e(), p },
            |p, ring| Given::DefnCommRing { e: e(), p, ring },
        );
    }
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    let is = to_linear_expr(g, e.clone(), generation)?;
    let p = normalized(&is);
    told(g, &p)?;
    trace(g, CLS_NORM.get(), |_| Ok(m!("not normalized: ", e.clone())))?;
    let x = mk_var(g, e.clone())?;
    let h = mk_eq_refl(meta(g), e.clone())?;
    assert_defn_expr(g, h, is, p, &x)
}

/// `internalizeInt e` (private): `e`'s variable reactivated by `mkVar` when it exists, else
/// `internalizeIntCore e`.
fn internalize_int(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    if has_var(g, e)? {
        return mk_var(g, e.clone()).map(drop);
    }
    internalize_int_core(g, e)
}

/// `pushDivModFact proof gen` (private): a linear fact about `a / b` and `a % b`, pushed without
/// the `simp`-based preprocessor (cutsat normalizes such linear combinations itself).
fn push_div_mod_fact(g: &mut GoalM<'_>, proof: Expr, generation: &Nat) -> Res<()> {
    let ty = infer_type(meta(g), proof.clone())?;
    let prop = crate::grind::simp::preprocess_light(g, ty)?;
    crate::grind::goal_types::push_new_fact_core(g, prop, proof, generation.clone())
}

/// `assertLinearFact h gen` (private): the fact `h : lhs = rhs` or `h : lhs ≤ rhs` over `Int`
/// asserted directly into cutsat, without adding it to the E-graph.
fn assert_linear_fact(g: &mut GoalM<'_>, h: Expr, generation: &Nat) -> Res<()> {
    let ty = infer_type(meta(g), h.clone())?;
    let ty = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), &ty);
    let (head, args) = spine(&ty);
    let of_eq = app_of(&head, &args, EQ.get(), 3).map(|a| (&a[1], &a[2]));
    let of_le = app_of(&head, &args, LE.get(), 4).map(|a| (&a[2], &a[3]));
    let Some((l, r)) = of_eq.or(of_le) else {
        let ty = infer_type(meta(g), h)?;
        return throw_error(
            g,
            m!(
                "internal `grind` error, unexpected linear fact",
                indent_expr(&ty)
            ),
        );
    };
    let lhs = to_linear_expr(g, l.clone(), generation.clone())?;
    let rhs = to_linear_expr(g, r.clone(), generation.clone())?;
    let p = difference(&lhs, &rhs);
    let sides = [lhs, rhs];
    let given = Given::Hyp { h, sides };
    match of_eq.is_some() {
        true => eq_assert_core(g, eqn(p, EqWhy::Common(Why::Given(given)))),
        false => le_cnstr::assert(g, le(p, LeWhy::Common(Why::Given(given)))),
    }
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
        let n = crate::sym::arith::to_expr::int_to_expr(&n);
        let (a, b, t) = (|| a.clone(), || b2.clone(), eager_refl_bool_true);
        let facts = [
            apps(konst(EDIV_EMOD.get()), [a(), b()]),
            apps(konst(EMOD_NONNEG.get()), [a(), b(), t()]),
            apps(konst(EMOD_LE.get()), [a(), b(), n, t()]),
        ];
        let generation = crate::grind::goal_types::get_generation(g, &a())?;
        // Cutsat is the only arithmetic solver in `lia`. Elsewhere, solvers such as the ring solver use these facts through the E-graph.
        let is_alone = crate::grind::handles::identity(g) == LIA.get();
        for h in facts {
            match is_alone {
                true => assert_linear_fact(g, h, &generation)?,
                false => push_div_mod_fact(g, h, &generation)?,
            }
        }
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
        _ => internalize_int(g, e),
    }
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
    let p = normalized(&is);
    assert_defn_expr(g, eh.snd().clone(), is, p, &x)
}

/// `reactivateVar x` (`reactivateVarImpl`, exported as `lean_grind_cutsat_reactivate_var`): the
/// inactive variable `x`, which a refuted case created and backtracking kept, made active, and the
/// constraints asserted when it was created (its facts, its definition, the `div`/`mod` facts, its
/// natural-cast definition) asserted again.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.reactivateVarImpl", symbol = "lean_grind_cutsat_reactivate_var", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn reactivate_var(g: &mut GoalM<'_>, x: Nat) -> Res<()> {
    modify(g, |s| {
        let active = PersistentArray::<Boxed<bool>>::from_obj(s.active().clone());
        let active = crate::data::data::persistent_array::set(active, &x, Boxed::new(true));
        s.with_active(active.into_obj())
    });
    let e = entry_get_var(g, &x)?;
    trace(g, CLS_REACTIVATE.get(), |_| {
        Ok(m!(
            crate::grind::arith::util::quote_if_arith_term(e.clone()),
            " ↦ #",
            of_text(&x.to_string())
        ))
    })?;
    super::var::assert_var_facts(g, e.clone(), x.clone())?;
    let Some((k, ty)) = get_kind_and_type(&e) else {
        return Ok(());
    };
    if !is_const_named(&ty, INT.get()) {
        return Ok(());
    }
    match k {
        Kind::Div => propagate_div_mod(g, &e, true)?,
        Kind::Mod => propagate_div_mod(g, &e, false)?,
        _ => internalize_int_core(g, &e)?,
    }
    let (head, args) = spine(&e);
    let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3) else {
        return Ok(());
    };
    let (key, s) = (ExprPtr::mk(a.clone()), get(g)?);
    if NatDef::cast_ref(s.nat_def()).find(&key) != Some(&x) {
        return Ok(());
    }
    let Some(eh) = NatToIntMap::cast_ref(s.nat_to_int_map())
        .find(&key)
        .cloned()
    else {
        return Ok(());
    };
    drop(s);
    let is = to_linear_expr(g, eh.fst().clone(), Nat::small(0))?;
    let p = normalized(&is);
    assert_defn_expr(g, eh.snd().clone(), is, p, &x)
}

fn embedding_arg(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    if let Some([_, a]) = app_of(&head, &args, FIN_VAL.get(), 2) {
        return Some(a.clone());
    }
    let through = |a: &Expr, convs: [&Name; 5]| -> Expr {
        let (h, xs) = spine(a);
        for c in convs {
            if let Some([x]) = app_of(&h, &xs, c, 1) {
                return x.clone();
            }
        }
        a.clone()
    };
    if let Some([_, a]) = app_of(&head, &args, BV_TO_NAT.get(), 2) {
        return Some(through(
            a,
            [
                UINT8_TO_BV.get(),
                UINT16_TO_BV.get(),
                UINT32_TO_BV.get(),
                UINT64_TO_BV.get(),
                USIZE_TO_BV.get(),
            ],
        ));
    }
    if let Some([_, a]) = app_of(&head, &args, BV_TO_INT.get(), 2) {
        return Some(through(
            a,
            [
                INT8_TO_BV.get(),
                INT16_TO_BV.get(),
                INT32_TO_BV.get(),
                INT64_TO_BV.get(),
                ISIZE_TO_BV.get(),
            ],
        ));
    }
    None
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `internalize e parent?`: `Int` and `Nat` terms, and the embedding markers of other supported
/// types' terms.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent: &LOption<Expr>) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if let Some(arg) = embedding_arg(&e) {
        crate::grind::solver_ext::entry_mark_term(
            g,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
            arg,
        )?;
    }
    let Some((k, ty)) = get_kind_and_type(&e) else {
        return Ok(());
    };
    let parent = parent.get();
    if is_const_named(&ty, INT.get()) {
        return internalize_int_term(g, &e, &ty, parent, k);
    }
    if is_const_named(&ty, NAT.get()) {
        return internalize_nat_term(g, &e, &ty, parent, k);
    }
    if is_forbidden_parent(parent, k) {
        return Ok(());
    }
    if k == Kind::Num && can_be_evaluated(g, &ty)? {
        crate::grind::solver_ext::entry_mark_term(
            g,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(CUTSAT_EXT.get().clone())),
            e,
        )?;
        return Ok(());
    }
    if has_var(g, &e)? {
        return Ok(());
    }
    let (head, args) = spine(&ty);
    let lit = |n: u64| crate::data::vocab::expr::mk_nat_lit(Nat::small(n as usize));
    let marker = if let Some([n]) = app_of(&head, &args, FIN.get(), 1) {
        apps(konst(FIN_VAL.get()), [n.clone(), e.clone()])
    } else if let Some([n]) = app_of(&head, &args, BIT_VEC.get(), 1) {
        apps(konst(BV_TO_NAT.get()), [n.clone(), e.clone()])
    } else {
        let fixed: [(&Name, &Name, &Name, u64); 8] = [
            (UINT8.get(), BV_TO_NAT.get(), UINT8_TO_BV.get(), 8),
            (UINT16.get(), BV_TO_NAT.get(), UINT16_TO_BV.get(), 16),
            (UINT32.get(), BV_TO_NAT.get(), UINT32_TO_BV.get(), 32),
            (UINT64.get(), BV_TO_NAT.get(), UINT64_TO_BV.get(), 64),
            (INT8.get(), BV_TO_INT.get(), INT8_TO_BV.get(), 8),
            (INT16.get(), BV_TO_INT.get(), INT16_TO_BV.get(), 16),
            (INT32.get(), BV_TO_INT.get(), INT32_TO_BV.get(), 32),
            (INT64.get(), BV_TO_INT.get(), INT64_TO_BV.get(), 64),
        ];
        let Some(m) = fixed.into_iter().find_map(|(t, acc, conv, w)| {
            app_of(&head, &args, t, 0)
                .map(|_| apps(konst(acc), [lit(w), Expr::app(konst(conv), e.clone())]))
        }) else {
            return Ok(());
        };
        m
    };
    let marker = crate::sym::sym_m::share_common(sym(g), marker)?;
    if !crate::grind::goal_types::already_internalized(g, &marker)? {
        let generation = crate::grind::goal_types::get_generation(g, &e)?;
        crate::grind::internalize::internalize_impl(g, marker, generation, LOption::none())?;
    }
    Ok(())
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

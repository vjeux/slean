//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Search.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's model search: variables assigned in
//! order (rational first, then integer with Cooper case splits), bounds tightened with the divisibility
//! constraints, conflicts resolved by backtracking the decision stack (the variables created below a decision kept, inactive), and the integer
//! search restarted after reordering the variables when a Cooper split is too large.
//!
//! The constraints and the rules that make one of others are the engine's ([`slean_meta_arena::grind::cutsat`]); they stand in the goal's
//! state as [`super::store`] says, and what the search is at ([`Search`], Lean's `Search.State`) nobody else sees.

use super::known::{Diseq, Dvd, Given, Le, Pred, Split, Unsat, le};
use super::proof::{collect_dec_vars, set_inconsistent, unsat_to_expr_proof};
use super::search_m::{
    FVarIdSet, add_penalty, add_steps, is_past_max_steps, note_split, to_reorder,
};
use super::store::{Cutsat, change, known, read, restore, save};
use super::util::{
    cooper_pp, diseq_pp, diseq_unexpected, dvd_pp, dvd_unexpected, elim_eq, entry_eliminated,
    entry_get_var, eq_unexpected, get, inconsistent, le_pp, le_unexpected, modify, poly_eval_q,
    poly_satisfied_le, unsat_pp, vars,
};
use super::{dvd_cnstr, le_cnstr};
use crate::core::rt::message::{format_text, of_format, of_list, of_text};
use crate::grind::arith::by_variable::Values;
use crate::grind::arith::util::quote_if_arith_term;
use crate::grind::goal_types::is_inconsistent;
use crate::grind::handles::{Res, called, config, core, meta, report_panic, throw_error, trace};
use crate::grind::solver_store::Saved;
use crate::m;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::int::linear::Poly as LPoly;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::{
    Case as LCase, CaseApi, CaseKindView,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_base::heartbeats::{as_int, int, nat, nat_abs};
use slean_base::linear::{Poly, cdiv, gcd_ext};
use slean_base::number::{Integer, Natural};
use slean_base::rational::Rational;
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::linear::lean_poly;
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    CooperPred, CooperSplit, LeWhy, SplitWhy, Why, diseq_negated, dvd_elim, is_unary_conflict,
    le_combined, less_multiple, split_dvd, split_dvd_of_dvd, split_le, tight, without_variable,
};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::{PersistentArrayExt, TreeSetExt};

names! {
    CLS_ASSIGN = "grind.debug.lia.search.assign";
    CLS_CONFLICT = "grind.debug.lia.search.conflict";
    CLS_LIA_CONFLICT = "grind.lia.conflict";
    CLS_SEARCH = "grind.debug.lia.search";
    CLS_SPLIT = "grind.debug.lia.search.split";
    CLS_BACKTRACK = "grind.debug.lia.search.backtrack";
    CLS_CNSTRS = "grind.debug.lia.search.cnstrs";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Search";

/// `CaseKind`
enum CaseKind {
    /// `diseq d`
    Diseq(Diseq),
    /// `cooper s hs decVars`: the cases that were refuted, by their decisions.
    Cooper {
        pred: Pred,
        refuted: Vec<FVarId>,
        hs: Vec<Unsat>,
        dec_vars: FVarIdSet,
    },
}

/// `Case`
struct Case {
    kind: CaseKind,
    fvar_id: FVarId,
    saved: Saved<Cutsat>,
}

/// What a search is at: `Search.State`, but for the set of its decisions, which nothing asks for.
struct Search {
    /// `Search.Kind.rat`: a variable may be a rational number.
    approx: bool,
    precise: bool,
    cases: Vec<Case>,
    steps: u64,
    /// `reorderRequest?`
    to_reorder: Option<Expr>,
}

fn text(s: &str) -> MessageData {
    of_format(format_text(LString::new(s)))
}

fn rat_msg(r: &Rational) -> MessageData {
    text(&r.to_string())
}

fn int_msg(i: &Integer) -> MessageData {
    text(&i.to_string())
}

fn list_msg(xs: impl IntoIterator<Item = MessageData>) -> MessageData {
    of_list(List::from_vec(xs.into_iter().collect()))
}

fn names_msg<'a>(ids: impl IntoIterator<Item = &'a FVarId>) -> MessageData {
    list_msg(ids.into_iter().map(|f| m!(f.name().clone())))
}

/// `quoteIfArithTerm (← getVar x)`
fn var_msg(g: &mut GoalM<'_>, x: &Nat) -> Res<MessageData> {
    Ok(quote_if_arith_term(entry_get_var(g, x)?))
}

/// `CooperSplit.assert cs`: the constraints a Cooper case split implies.
fn cooper_split_assert(g: &mut GoalM<'_>, cs: Split) -> Res<()> {
    let pred = &cs.pred;
    let of = if pred.left { &pred.lower } else { &pred.upper };
    let (n, m) = (pred.lower.p.terms().len(), pred.upper.p.terms().len());
    called(beats::combined_tails(n, m) + beats::CNSTR);
    le_cnstr::assert(g, split_le(&cs))?;
    if inconsistent(g)? {
        return Ok(());
    }
    if let Some(c) = split_dvd(&cs) {
        called(c.p.terms().len() + beats::CNSTR);
        dvd_cnstr::assert(g, c)?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    let Some((dvd, c)) = pred.dvd.as_ref().zip(split_dvd_of_dvd(&cs)) else {
        return Ok(());
    };
    let (n, m) = (of.p.terms().len(), dvd.p.terms().len());
    called(beats::combined_tails(n, m) + beats::CNSTR);
    dvd_cnstr::assert(g, c)
}

/// `checkIsNextVar x` (private).
fn check_is_next_var(g: &mut GoalM<'_>, x: &Nat) -> Res<()> {
    if *x != read(g, |s| s.values.size())? {
        return throw_error(
            g,
            m!("`grind` internal error, assigning variable out of order"),
        );
    }
    Ok(())
}

/// `traceAssignment x v` (private).
fn trace_assignment(g: &mut GoalM<'_>, x: &Nat, v: &Rational) -> Res<()> {
    trace(g, CLS_ASSIGN.get(), |g| {
        Ok(m!(var_msg(g, x)?, " := ", rat_msg(v)))
    })
}

/// `setAssignment x v` (private).
fn set_assignment(g: &mut GoalM<'_>, x: &Nat, v: Rational) -> Res<()> {
    check_is_next_var(g, x)?;
    trace_assignment(g, x, &v)?;
    called(beats::VALUE);
    change(g, |s| s.values.push(v))
}

/// `setAssignment x v`, of a whole number.
fn set_whole(g: &mut GoalM<'_>, x: &Nat, v: Integer) -> Res<()> {
    called(beats::WHOLE);
    set_assignment(g, x, v.into())
}

/// `skipAssignment x` (private).
fn skip_assignment(g: &mut GoalM<'_>, x: &Nat) -> Res<()> {
    check_is_next_var(g, x)?;
    called(beats::SKIPPED);
    change(g, |s| s.values.push(Rational::ZERO))
}

/// `assignElimVars` (private): the eliminated variables from their equations, last eliminated
/// first.
fn assign_elim_vars(g: &mut GoalM<'_>) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let xs: Vec<Nat> = get(g)?.elim_stack().iter().cloned().collect();
    for x in xs {
        let of = Natural::from(&x);
        let Some(c) = elim_eq(g, &of)? else {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, eliminated variable must have equation associated with it"
                ),
            );
        };
        let a = c.p.coeff(&of);
        if a.is_zero() {
            return eq_unexpected(g, &c.p);
        }
        called(beats::ELIMINATED);
        change(g, |s| s.values.set(&of, Rational::ZERO))?;
        let Some(v) = poly_eval_q(g, &c.p)? else {
            return eq_unexpected(g, &c.p);
        };
        let v = -v / Rational::from(a);
        trace_assignment(g, &x, &v)?;
        change(g, |s| s.values.set(&of, v))?;
    }
    Ok(())
}

/// The value of what `p` has behind its first term: `None` where a variable of it has none.
fn rest(g: &mut GoalM<'_>, p: &Poly) -> Res<Option<Rational>> {
    called(beats::eval(p.terms().len().saturating_sub(1)));
    read(g, |s| p.eval_rest(|x| s.values.get(x)))
}

/// `Bound`: a variable's best one, with the constraint that says it. `free` is the best of what depends on no decision: a conflict that such
/// bounds explain holds for the other cases, too.
struct Bound {
    val: Rational,
    c: Le,
    free: (Rational, Le),
}

/// `tightUsingDvds c decFreeOnly`: `of` tightened with the divisibility constraints of its variables: those of the state from before the first
/// split, which depend on no decision, and, unless `is_free` is asked for, the current ones that differ from them.
fn tight_by_dvds(s: &Search, g: &mut GoalM<'_>, of: &Le, is_free: bool) -> Res<Le> {
    let before = s.cases.first().map(|case| &case.saved);
    read(g, |now| {
        let first = before.map_or(&now.dvds, |saved| &saved.of().dvds);
        let mut c = Arc::clone(of);
        let mut tighten = |a: &Integer, by: &Dvd| {
            let Some(less) = less_multiple(&c, a, by) else {
                return;
            };
            called(beats::tried(by.p.terms().len(), less.1.terms().len()));
            if let Some(new) = tight(&c, by, less) {
                called(beats::tightened(new.p.terms().len()));
                c = new;
            }
        };
        for (a, z) in of.p.terms() {
            // (`z` may have been created after the state was saved)
            let by = first.find(z);
            by.into_iter().for_each(|by| tighten(a, by));
            if is_free {
                continue;
            }
            let other = now.dvds.get(z);
            let other = other.filter(|c| by.is_none_or(|by| by.d != c.d || by.p != c.p));
            other.into_iter().for_each(|by| tighten(a, by));
        }
        c
    })
}

/// `evalBound c lower` (private): the bound that `c` is for its first variable.
fn eval_bound(g: &mut GoalM<'_>, c: &Le, lower: bool) -> Res<Rational> {
    let Some((k, ..)) = c.p.split() else {
        return le_unexpected(g, &c.p);
    };
    let Some(v) = rest(g, &c.p)? else {
        return le_unexpected(g, &c.p);
    };
    // (one number, which Lean works out by other ones for a lower bound)
    let k = Rational::from(k.clone());
    Ok(if lower { v / -k } else { -v / k })
}

/// `getBestLower? x` / `getBestUpper? x`.
fn best_bound(s: &Search, g: &mut GoalM<'_>, x: &Nat, lower: bool) -> Res<Option<Bound>> {
    let cs = read(g, |s| s.bounds(lower).get(&x.into()))?;
    called(beats::BOUNDS);
    let is_better = |a: &Rational, b: &Rational| match lower {
        true => b < a,
        false => a < b,
    };
    let mut best: Option<Bound> = None;
    for of in cs.iter() {
        let c = tight_by_dvds(s, g, of, false)?;
        let free = tight_by_dvds(s, g, of, true)?;
        let val = eval_bound(g, &c, lower)?;
        let free = (eval_bound(g, &free, lower)?, free);
        let is_best = best.as_ref().is_none_or(|b| is_better(&free.0, &b.free.0));
        called(beats::bound(of.p.terms().len(), is_best));
        match &mut best {
            None => best = Some(Bound { val, c, free }),
            Some(best) => {
                if is_better(&val, &best.val) {
                    (best.val, best.c) = (val, c);
                }
                if is_best {
                    best.free = free;
                }
            }
        }
    }
    Ok(best)
}

/// The values that disequalities leave out, each with its own.
type LeftOut = [(Rational, Diseq)];

/// `getDiseqValues x`: the values the disequalities of `x` exclude.
fn diseq_values(s: &Search, g: &mut GoalM<'_>, x: &Nat) -> Res<Vec<(Rational, Diseq)>> {
    let cs = read(g, |s| s.diseqs.get(&x.into()))?;
    called(beats::BOUNDS);
    let mut all = Vec::new();
    for c in cs.iter() {
        let Some((k, ..)) = c.p.split() else {
            return diseq_unexpected(g, &c.p);
        };
        let before = all.len();
        let Some(v) = rest(g, &c.p)? else {
            return diseq_unexpected(g, &c.p);
        };
        if s.approx {
            all.push((-v / Rational::from(k.clone()), Arc::clone(c)));
        } else {
            let v = v.numerator();
            if int(v.ediv_emod(k).1).is_zero() {
                let bound = -Rational::from(v.clone()) / Rational::from(k.clone());
                all.push((bound, Arc::clone(c)));
            }
        }
        called(beats::left_out(all.len() > before));
    }
    Ok(all)
}

/// `DvdSolution`: the numbers `d * k + b`.
struct Solutions {
    d: Integer,
    b: Integer,
}

impl Solutions {
    /// Every number.
    const ALL: Solutions = Solutions {
        d: Integer::ONE,
        b: Integer::ZERO,
    };
}

/// `DvdCnstr.getSolutions c`: the solutions `{ d, b }` of `d ∣ a*x + b` for the current assignment, `None` where there are none. Where `b` is
/// not an integer the constraint says nothing, and the search is imprecise.
fn dvd_solutions(s: &mut Search, g: &mut GoalM<'_>, c: &Dvd) -> Res<Option<Solutions>> {
    let d = &c.d;
    let Some((a, ..)) = c.p.split() else {
        return dvd_unexpected(g, d, &c.p);
    };
    let Some(b) = rest(g, &c.p)? else {
        return dvd_unexpected(g, d, &c.p);
    };
    if *b.denominator() != Natural::ONE {
        called(beats::IMPRECISE);
        s.precise = false;
        return Ok(Some(Solutions::ALL));
    }
    let by = nat(nat_abs(d).gcd(nat_abs(a)));
    let by = Integer::from(as_int(&by).clone());
    let (b, left) = b.numerator().ediv_emod(&by);
    let has_some = int(left).is_zero();
    called(beats::solved(has_some));
    if !has_some {
        return Ok(None);
    }
    let (d, a) = (int(d.ediv_emod(&by).0), int(a.ediv_emod(&by).0));
    let (_, alpha, _) = gcd_ext(&a, &d);
    let a = match alpha.is_below_zero() {
        true => int(alpha.ediv_emod(&d).1),
        false => alpha,
    };
    let b = int(int(-int(b)) * a);
    Ok(Some(Solutions { d, b }))
}

impl Solutions {
    /// `DvdSolution.ge s v`: the least solution `≥ v`.
    fn at_least(&self, v: &Integer) -> Integer {
        int(int(cdiv(&int(v - &self.b), &self.d) * &self.d) + &self.b)
    }

    /// `DvdSolution.le s v`: the greatest solution `≤ v`.
    fn at_most(&self, v: &Integer) -> Integer {
        let k = int(int(v - &self.b).ediv_emod(&self.d).0);
        int(int(k * &self.d) + &self.b)
    }

    /// `DvdSolution.geAvoiding s v dvals`.
    fn at_least_avoiding(&self, mut v: Integer, dvals: &LeftOut) -> Integer {
        loop {
            let w = self.at_least(&v);
            if diseq_of(&w, dvals).is_none() {
                return w;
            }
            v = int(w + Integer::ONE);
        }
    }

    /// `DvdSolution.leAvoiding s v dvals`.
    fn at_most_avoiding(&self, mut v: Integer, dvals: &LeftOut) -> Integer {
        loop {
            let w = self.at_most(&v);
            if diseq_of(&w, dvals).is_none() {
                return w;
            }
            v = int(w - Integer::ONE);
        }
    }

    /// `findIntVal s lower upper dvals`.
    fn between(&self, lower: &Integer, upper: &Integer, dvals: &LeftOut) -> FoundInt {
        let mut v = self.at_least(lower);
        if v > *upper {
            return FoundInt::Dvd;
        }
        while let Some(c) = diseq_of(&v, dvals) {
            let w = self.at_least(&int(v + Integer::ONE));
            if w > *upper {
                return FoundInt::Diseq(Arc::clone(c));
            }
            v = w;
        }
        FoundInt::Found(v)
    }
}

/// `FindIntValResult`
enum FoundInt {
    /// `found val`
    Found(Integer),
    /// `diseq c`: this one leaves out the last that was left.
    Diseq(Diseq),
    /// `dvd`: no number within the bounds fits the divisibility.
    Dvd,
}

/// `resolveDvdConflict c`.
fn resolve_dvd_conflict(g: &mut GoalM<'_>, c: &Dvd) -> Res<()> {
    trace(g, CLS_CONFLICT.get(), |g| dvd_pp(g, &c.d, &c.p))?;
    match dvd_elim(c) {
        Some(c) => {
            called(beats::CNSTR);
            dvd_cnstr::assert(g, c)
        }
        None => dvd_unexpected(g, &c.d, &c.p),
    }
}

/// `findDiseq? v dvals`.
fn diseq_of<'a>(v: &Integer, dvals: &'a LeftOut) -> Option<&'a Diseq> {
    dvals.iter().find(|(d, _)| d.is(v)).map(|(_, c)| c)
}

/// `findRatDiseq? v dvals`.
fn rat_diseq_of<'a>(v: &Rational, dvals: &'a LeftOut) -> Option<&'a Diseq> {
    dvals.iter().find(|(d, _)| d == v).map(|(_, c)| c)
}

/// `findRatVal lower upper diseqVals`.
fn rat_between(lower: &Rational, mut upper: Rational, dvals: &LeftOut) -> Rational {
    let two = Rational::from(Integer::from(2));
    loop {
        called(beats::BETWEEN);
        let v = (lower + &upper) / two.clone();
        if rat_diseq_of(&v, dvals).is_none() {
            return v;
        }
        upper = v;
    }
}

/// `resolveRealLowerUpperConflict c₁ c₂`: the combination of the two bounds asserted when it is
/// unsatisfied.
fn resolve_real_lower_upper_conflict(g: &mut GoalM<'_>, c1: &Le, c2: &Le) -> Res<bool> {
    trace(g, CLS_CONFLICT.get(), |g| {
        let a = le_pp(g, &c1.p)?;
        let b = le_pp(g, &c2.p)?;
        Ok(m!(a, ", ", b))
    })?;
    called(beats::combined_tails(
        c1.p.terms().len(),
        c2.p.terms().len(),
    ));
    let p = match without_variable(c1, c2) {
        Ok(p) => p,
        Err(c) => return le_unexpected(g, &c.p),
    };
    if poly_satisfied_le(g, &p)? != LBool::False {
        trace(g, CLS_LIA_CONFLICT.get(), |_| Ok(m!("not resolved")))?;
        return Ok(false);
    }
    called(beats::CNSTR);
    let c = le_combined(p, Arc::clone(c1), Arc::clone(c2));
    trace(g, CLS_CONFLICT.get(), |g| {
        let pp = le_pp(g, &c.p)?;
        Ok(m!("resolved: ", pp))
    })?;
    le_cnstr::assert(g, c)?;
    Ok(true)
}

/// `mkCase kind`: a decision variable for the case split, with a snapshot of the cutsat state.
fn mk_case(s: &mut Search, g: &mut GoalM<'_>, kind: CaseKind) -> Res<FVarId> {
    called(beats::CASE);
    let fvar_id = MetaOps::mk_fresh_fvar_id(meta(g));
    let saved = save(g)?;
    s.cases.push(Case {
        kind,
        fvar_id: fvar_id.clone(),
        saved,
    });
    note_split(g);
    Ok(fvar_id)
}

fn split_at(pred: Pred, k: Natural, fvar_id: FVarId) -> Split {
    called(beats::SPLIT);
    let why = SplitWhy::Decided(Given::Decided(fvar_id));
    shared(CooperSplit { pred, k, why })
}

/// `resolveCooperPred pred`: a Cooper case split on `pred`, first case asserted.
fn resolve_cooper_pred(s: &mut Search, g: &mut GoalM<'_>, pred: Pred) -> Res<()> {
    let n = pred.num_cases();
    trace(g, CLS_CONFLICT.get(), |g| {
        let pp = cooper_pp(g, &pred)?;
        Ok(m!("[", of_text(&n.to_string()), "]: ", pp))
    })?;
    // `resolveCooperUnary`
    if let Some(dvd) = pred.dvd.as_ref().filter(|_| is_unary_conflict(&pred)) {
        let (lower, upper) = (Arc::clone(&pred.lower), Arc::clone(&pred.upper));
        return set_inconsistent(g, Unsat::Cooper(lower, upper, Arc::clone(dvd)));
    }
    if Nat::from(&n) > *config(g).lia_reorder_cases() {
        let Some((_, x, _)) = pred.lower.p.split() else {
            return le_unexpected(g, &pred.lower.p);
        };
        s.to_reorder = to_reorder(g, &x.into())?;
        if s.to_reorder.is_some() {
            return Ok(());
        }
    }
    let kind = CaseKind::Cooper {
        pred: Arc::clone(&pred),
        refuted: Vec::new(),
        hs: Vec::new(),
        dec_vars: FVarIdSet::empty(),
    };
    let fvar_id = mk_case(s, g, kind)?;
    cooper_split_assert(g, split_at(pred, n - Natural::ONE, fvar_id))
}

/// `resolveCooper c₁ c₂`, and `resolveCooperDvd c₁ c₂ c₃`.
fn resolve_cooper(
    s: &mut Search,
    g: &mut GoalM<'_>,
    lower: Le,
    upper: Le,
    dvd: Option<Dvd>,
) -> Res<()> {
    let left = nat_abs(&lower.p.lead_coeff()) < nat_abs(&upper.p.lead_coeff());
    let pred = CooperPred {
        left,
        lower,
        upper,
        dvd,
    };
    resolve_cooper_pred(s, g, shared(pred))
}

/// `DiseqCnstr.split c`: the case `p + 1 ≤ 0` of `p ≠ 0` (its decision variable reused when the
/// split was made before).
fn diseq_split(s: &mut Search, g: &mut GoalM<'_>, c: Diseq) -> Res<Le> {
    use crate::data::data::persistent_hash_map::{find_q, insert};
    use crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN;
    use slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY;
    type Splits = lean_types::lean::data::persistent_hash_map::PersistentHashMap<LPoly, FVarId>;
    let p = lean_poly(&c.p);
    let (eq, hash) = (INST_B_EQ_POLY.get(), INST_HASHABLE_POLY_LEAN.get());
    let state = get(g)?;
    let splits = Splits::cast_ref(state.diseq_splits());
    let split = find_q(eq.clone(), hash.clone(), splits, p.clone());
    drop(state);
    let fvar_id = match split.get().cloned() {
        Some(fvar_id) => {
            trace(g, CLS_SPLIT.get(), |g| {
                let pp = diseq_pp(g, &c.p)?;
                Ok(m!(pp, ", reusing ", fvar_id.name().clone()))
            })?;
            fvar_id
        }
        None => {
            let fvar_id = mk_case(s, g, CaseKind::Diseq(Arc::clone(&c)))?;
            trace(g, CLS_SPLIT.get(), |g| {
                let pp = diseq_pp(g, &c.p)?;
                Ok(m!(pp, ", ", fvar_id.name().clone()))
            })?;
            modify(g, |s| {
                let splits = Splits::from_obj(s.diseq_splits().clone());
                let s = s.with_diseq_splits(Obj::boxed(0));
                let splits = insert(eq.clone(), hash.clone(), splits, p, fvar_id.clone());
                s.with_diseq_splits(splits.into_obj())
            });
            fvar_id
        }
    };
    let why = LeWhy::Common(Why::Given(Given::Decided(fvar_id)));
    Ok(le(c.p.add_const(&Integer::ONE), why))
}

/// `resolveCooperDiseq c₁ c₂ c₃?`.
fn resolve_cooper_diseq(
    s: &mut Search,
    g: &mut GoalM<'_>,
    c1: Diseq,
    c2: Le,
    c3: Option<Dvd>,
) -> Res<()> {
    let c1 = diseq_negated(c1, |a| *a > Integer::ZERO);
    let c1 = diseq_split(s, g, c1)?;
    if resolve_real_lower_upper_conflict(g, &c1, &c2)? {
        return Ok(());
    }
    resolve_cooper(s, g, c1, c2, c3)
}

/// `resolveRatDiseq c₁ c`.
fn resolve_rat_diseq(s: &mut Search, g: &mut GoalM<'_>, c1: Le, c: Diseq) -> Res<()> {
    let c = diseq_negated(c, Integer::is_below_zero);
    let c2 = diseq_split(s, g, c)?;
    if !resolve_real_lower_upper_conflict(g, &c1, &c2)? {
        report_panic(&format!(
            "PANIC at Lean.Meta.Grind.Arith.Cutsat.resolveRatDiseq {MODULE}:423:2: assertion violation: b\n\n"
        ));
    }
    Ok(())
}

/// `processVar x`: `x` assigned from its bounds, divisibility and disequality constraints, or a
/// conflict resolved.
fn process_var(s: &mut Search, g: &mut GoalM<'_>, x: &Nat) -> Res<()> {
    if entry_eliminated(g, x)? {
        trace(g, CLS_SEARCH.get(), |g| {
            Ok(m!("eliminated: ", entry_get_var(g, x)?))
        })?;
        return skip_assignment(g, x);
    }
    let dvd = read(g, |s| s.dvds.get(&x.into()).cloned())?;
    let solutions = match &dvd {
        Some(c) => match dvd_solutions(s, g, c)? {
            Some(solutions) => solutions,
            // Some variable has a value that ignores one of its constraints: what `c` says of the others may be there already, and saying it again
            // wouldn't come further. The search with integers handles the conflict.
            None if s.approx && !s.precise => Solutions::ALL,
            None => {
                trace(g, CLS_SEARCH.get(), |g| {
                    let pp = dvd_pp(g, &c.d, &c.p)?;
                    Ok(m!("dvd conflict: ", pp))
                })?;
                return resolve_dvd_conflict(g, c);
            }
        },
        None => Solutions::ALL,
    };
    let lower = best_bound(s, g, x, true)?;
    let upper = best_bound(s, g, x, false)?;
    let dvals = diseq_values(s, g, x)?;
    let (lower, upper) = match (lower, upper) {
        (None, None) => {
            let v = solutions.at_least_avoiding(Integer::ZERO, &dvals);
            return set_whole(g, x, v);
        }
        (Some(lower), None) => {
            let lower = lower.val.ceil();
            let v = solutions.at_least_avoiding(lower.clone(), &dvals);
            trace(g, CLS_SEARCH.get(), |g| {
                let e = var_msg(g, x)?;
                Ok(m!(int_msg(&lower), " ≤ ", e, " := ", int_msg(&v)))
            })?;
            return set_whole(g, x, v);
        }
        (None, Some(upper)) => {
            let upper = upper.val.floor();
            let v = solutions.at_most_avoiding(upper.clone(), &dvals);
            trace(g, CLS_SEARCH.get(), |g| {
                let e = var_msg(g, x)?;
                Ok(m!(e, " := ", int_msg(&v), " ≤ ", int_msg(&upper)))
            })?;
            return set_whole(g, x, v);
        }
        (Some(lower), Some(upper)) => (lower, upper),
    };
    let (free1, free2) = (lower.free, upper.free);
    let (lower, c1, upper, c2) = (lower.val, lower.c, upper.val, upper.c);
    let (first, last) = (lower.ceil(), upper.floor());
    trace(g, CLS_SEARCH.get(), |g| {
        let e = var_msg(g, x)?;
        Ok(m!(
            rat_msg(&lower),
            " ≤ ",
            int_msg(&first),
            " ≤ ",
            e,
            " ≤ ",
            int_msg(&last),
            " ≤ ",
            rat_msg(&upper)
        ))
    })?;
    if upper < lower {
        // Prefer the explanation that does not depend on decisions.
        let (c1, c2) = match free2.0 < free1.0 {
            true => (&free1.1, &free2.1),
            false => (&c1, &c2),
        };
        if !resolve_real_lower_upper_conflict(g, c1, c2)? {
            return throw_error(g, m!("`grind` internal error, conflict resolution failed"));
        }
        return Ok(());
    }
    if first > last {
        if resolve_real_lower_upper_conflict(g, &free1.1, &free2.1)?
            || resolve_real_lower_upper_conflict(g, &c1, &c2)?
        {
            return Ok(());
        }
        if !s.approx {
            return resolve_cooper(s, g, c1, c2, None);
        }
    }
    let r = solutions.between(&first, &last, &dvals);
    if !matches!(r, FoundInt::Dvd) {
        called(beats::FOUND);
    }
    if let FoundInt::Found(v) = r {
        return set_whole(g, x, v);
    }
    if s.approx {
        s.precise = false;
        if lower < upper {
            let v = rat_between(&lower, upper, &dvals);
            return set_assignment(g, x, v);
        }
        if let Some(c) = rat_diseq_of(&lower, &dvals) {
            return resolve_rat_diseq(s, g, c1, Arc::clone(c));
        }
        return set_assignment(g, x, lower);
    }
    match r {
        FoundInt::Diseq(c) => resolve_cooper_diseq(s, g, c, c2, dvd),
        _ => {
            let dvd = dvd.map_or_else(|| default_dvd(g), Ok)?;
            resolve_cooper(s, g, c1, c2, Some(dvd))
        }
    }
}

/// `dvd?.get!` where there's none.
fn default_dvd(g: &mut GoalM<'_>) -> Res<Dvd> {
    let default = super::types::inst_inhabited_dvd_cnstr().default().clone();
    let c = crate::data::panic::option_get_bang_none(default);
    Ok(known(g, |known| known.dvd_of(&c)))
}

/// `hasAssignment`: every variable is assigned.
fn has_assignment(g: &mut GoalM<'_>) -> Res<bool> {
    let n = PersistentArrayExt::size(vars(&get(g)?)).clone();
    Ok(n == read(g, |s| s.values.size())?)
}

/// `restoreState saved` (private): the state `saved` of a case split, keeping the variables created after it was saved (by an equation without a
/// unit coefficient, or nonlinear propagation) as inactive ones, and `natToIntMap` and `natDef`: their constraints are asserted again when
/// their variables are reactivated.
fn restore_state(g: &mut GoalM<'_>, mut saved: Saved<Cutsat>) -> Res<()> {
    use crate::data::data::persistent_array::rightpad;
    let now = get(g)?;
    let n = PersistentArrayExt::size(vars(&now)).clone();
    if *PersistentArrayExt::size(vars(saved.state())) != n {
        let part = saved.part();
        part.dvds.pad(&n);
        part.lowers.pad(&n);
        part.uppers.pad(&n);
        part.diseqs.pad(&n);
        part.elims.pad(&n);
        saved.update(|s| {
            let occurs = PersistentArray::<TreeSet<Nat>>::from_obj(s.occurs().clone());
            let occurs = rightpad(&n, TreeSet::empty(), occurs);
            let active = PersistentArray::<Boxed<bool>>::from_obj(s.active().clone());
            let active = rightpad(&n, Boxed::new(false), active);
            s.with_vars(now.vars().clone())
                .with_var_map(now.var_map().clone())
                .with_occurs(occurs.into_obj())
                .with_active(active.into_obj())
        });
    }
    saved.update(|s| {
        s.with_nat_to_int_map(now.nat_to_int_map().clone())
            .with_nat_def(now.nat_def().clone())
    });
    restore(g, saved);
    Ok(())
}

/// `findCase decVars` (private): the last case of the stack whose decision variable the
/// conflict depends on (the cases above it popped).
fn find_case(s: &mut Search, g: &mut GoalM<'_>, dec_vars: &FVarIdSet) -> Res<Option<Case>> {
    while let Some(case) = s.cases.pop() {
        if dec_vars.contains(fvar_cmp, &case.fvar_id) {
            return Ok(Some(case));
        }
        trace(g, CLS_BACKTRACK.get(), |_| {
            Ok(m!("skipping ", case.fvar_id.name().clone()))
        })?;
    }
    Ok(None)
}

/// The decisions of `s`, in its order.
fn var_ids(s: &FVarIdSet) -> Vec<FVarId> {
    s.foldl(Vec::new(), |mut v, f| {
        v.push(f.clone());
        v
    })
}

/// `resolveConflict h`: the goal closed when the conflict depends on no decision, else the
/// decision stack backtracked to the conflict's last decision and its next case taken.
fn resolve_conflict(s: &mut Search, g: &mut GoalM<'_>, h: Unsat) -> Res<()> {
    trace(g, CLS_BACKTRACK.get(), |_| {
        let ids = s.cases.iter().map(|c| &c.fvar_id);
        Ok(m!("resolve conflict, decision stack: ", names_msg(ids)))
    })?;
    let (found, seen, again) = collect_dec_vars(&h);
    called(beats::resolved(seen, again, found.len()));
    let dec_vars = found
        .into_iter()
        .fold(FVarIdSet::empty(), |s, x| s.insert(fvar_cmp, x));
    trace(g, CLS_BACKTRACK.get(), |_| {
        Ok(m!("dec vars: ", names_msg(&var_ids(&dec_vars))))
    })?;
    if dec_vars.is_empty() {
        trace(g, CLS_BACKTRACK.get(), |g| {
            let pp = unsat_pp(g, &h)?;
            Ok(m!("close goal: ", pp))
        })?;
        let p = unsat_to_expr_proof(g, &h)?;
        return crate::grind::types_misc::close_goal(g, p);
    }
    let case = find_case(s, g, &dec_vars)?;
    let case = if let Some(case) = case {
        case
    } else {
        // Lean's step has `.done` of nothing as its default: the loop ends, and what stands after it is `unreachable!`.
        for what in [
            "545:4: assertion violation: numCases > 0\n    ",
            "552:2: unreachable code has been reached",
        ] {
            report_panic(&format!(
                "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.Cutsat.findCase {MODULE}:{what}"
            ));
        }
        default_case(g)
    };
    let (kind, f) = (case.kind, case.fvar_id);
    restore_state(g, case.saved)?;
    trace(g, CLS_BACKTRACK.get(), |_| {
        Ok(m!("backtracking ", f.name().clone()))
    })?;
    let dec_vars = dec_vars.erase(fvar_cmp, &f);
    match kind {
        CaseKind::Diseq(c1) => {
            let one = Integer::ONE;
            let p = c1.p.mul(&-&one).add_const(&one);
            let given = Given::DiseqSplit {
                dec_var: f,
                dec_vars: LArray::from_vec(var_ids(&dec_vars)),
            };
            let c2 = le(p, LeWhy::OfDiseqSplit(c1, h, given));
            trace(g, CLS_BACKTRACK.get(), |g| {
                let pp = le_pp(g, &c2.p)?;
                Ok(m!("resolved diseq split: ", pp))
            })?;
            le_cnstr::assert(g, c2)
        }
        CaseKind::Cooper {
            pred,
            mut refuted,
            mut hs,
            dec_vars: others,
        } => {
            let dec_vars = var_ids(&others)
                .into_iter()
                .fold(dec_vars, |acc, f| acc.insert(fvar_cmp, f));
            let n = pred.num_cases();
            refuted.push(f);
            hs.push(h);
            let there = refuted.len();
            trace(g, CLS_BACKTRACK.get(), |g| {
                let pp = cooper_pp(g, &pred)?;
                Ok(m!(
                    "cooper #",
                    of_text(&(there + 1).to_string()),
                    ", ",
                    pp,
                    ", ",
                    names_msg(&refuted)
                ))
            })?;
            let split = if Natural::from(there + 1) < n {
                let kind = CaseKind::Cooper {
                    pred: Arc::clone(&pred),
                    refuted,
                    hs,
                    dec_vars,
                };
                let fvar_id = mk_case(s, g, kind)?;
                split_at(pred, n - Natural::from(there + 1), fvar_id)
            } else {
                let dec_vars = LArray::from_vec(var_ids(&dec_vars));
                trace(g, CLS_BACKTRACK.get(), |g| {
                    let pp = cooper_pp(g, &pred)?;
                    Ok(m!(
                        "cooper last case, ",
                        pp,
                        ", dec vars: ",
                        names_msg(dec_vars.iter())
                    ))
                })?;
                let why = SplitWhy::Last(hs, Given::Last { refuted, dec_vars });
                let k = Natural::ZERO;
                shared(CooperSplit { pred, k, why })
            };
            cooper_split_assert(g, split)
        }
    }
}

/// `default : Case`
fn default_case(g: &mut GoalM<'_>) -> Case {
    let case = <LCase as lean_types::derive::Inhabited>::default_value();
    let CaseKindView::Diseq { d } = case.kind().view() else {
        unreachable!("the first constructor")
    };
    Case {
        kind: CaseKind::Diseq(known(g, |known| known.diseq_of(d))),
        fvar_id: case.fvar_id().clone(),
        saved: Saved::made(g, case.saved().clone()),
    }
}

/// `searchAssignmentMain` (private): the main search loop.
fn search_assignment_main(s: &mut Search, g: &mut GoalM<'_>) -> Res<()> {
    loop {
        trace(g, CLS_SEARCH.get(), |_| Ok(m!("main loop")))?;
        crate::env::core_m_ops::check_system(core(g), LString::new("cutsat"))?;
        if s.to_reorder.is_some() || has_assignment(g)? || is_inconsistent(g)? {
            return Ok(());
        }
        let conflict = read(g, |s| s.conflict().cloned())?;
        let is_resolved = conflict.is_some();
        if let Some(h) = conflict {
            resolve_conflict(s, g, h)?;
            // Resolving a conflict is a step, too, below a decision: the next case of a split may be refuted as soon as it's asserted. At level zero
            // the next round resolves what's pending.
            if s.cases.is_empty() {
                continue;
            }
        }
        s.steps += 1;
        if is_past_max_steps(g, &Nat::from_u64(s.steps))? {
            trace(g, CLS_SEARCH.get(), |_| {
                Ok(m!("search interrupted, maximum number of steps reached"))
            })?;
            called(beats::IMPRECISE);
            s.precise = false;
            return Ok(());
        }
        if is_resolved {
            continue;
        }
        called(beats::ROUND);
        let x = read(g, |s| s.values.size())?;
        trace(g, CLS_SEARCH.get(), |g| {
            let v = entry_get_var(g, &x)?;
            let values = read(g, |s| list_msg(s.values.iter().map(rat_msg)))?;
            Ok(m!(
                "next var: ",
                v,
                ", ",
                of_text(&x.to_string()),
                ", ",
                values
            ))
        })?;
        process_var(s, g, &x)?;
    }
}

/// `resetDecisionStack` (private): the cutsat state of the first decision restored (`restoreState`), the assignment kept.
fn reset_decision_stack(s: &mut Search, g: &mut GoalM<'_>) -> Res<()> {
    let Some(mut first) = s.cases.drain(..).next() else {
        return Ok(());
    };
    let values = read(g, |s| s.values.clone())?;
    first.saved.part().values.replace(values);
    restore_state(g, first.saved)
}

/// `traceActiveCnstrs` (private).
fn trace_active_cnstrs(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(g, CLS_CNSTRS.get()) {
        return Ok(());
    }
    let n = PersistentArrayExt::size(vars(&get(g)?)).cut();
    for (x, ()) in n.times().enumerate() {
        let x = Nat::small(x);
        if entry_eliminated(g, &x)? {
            continue;
        }
        let x = Natural::from(&x);
        if let Some(c) = read(g, |s| s.dvds.get(&x).cloned())? {
            trace(g, CLS_CNSTRS.get(), |g| dvd_pp(g, &c.d, &c.p))?;
        }
        for lower in [true, false] {
            for c in read(g, |s| s.bounds(lower).get(&x))?.iter() {
                trace(g, CLS_CNSTRS.get(), |g| le_pp(g, &c.p))?;
            }
        }
        for c in read(g, |s| s.diseqs.get(&x))?.iter() {
            trace(g, CLS_CNSTRS.get(), |g| diseq_pp(g, &c.p))?;
        }
    }
    Ok(())
}

/// `searchAssignment`: a rational model first; when it is imprecise and `qlia` is off, an integer
/// model with Cooper resolution; then the eliminated variables.
fn search_assignment(g: &mut GoalM<'_>) -> Res<()> {
    // `searchQLiaAssignment`
    let precise = search(g, true)?.precise;
    if is_inconsistent(g)? {
        return Ok(());
    }
    if !config(g).qlia() && !precise {
        trace(g, CLS_SEARCH.get(), |_| {
            Ok(m!("restart using Cooper resolution"))
        })?;
        change(g, |s| s.values.replace(Values::default()))?;
        // `searchLiaAssignment`: again with another order of the variables as often as the search asks for one
        trace_active_cnstrs(g)?;
        super::reorder_vars::reorder_vars(g, false)?;
        trace_active_cnstrs(g)?;
        while let Some(e) = search(g, false)?.to_reorder {
            add_penalty(g, e);
            trace(g, CLS_SEARCH.get(), |g| {
                let n = get(g)?.num_reorder_requests().clone();
                Ok(m!(
                    "restart after reordering request #",
                    of_text(&n.to_string())
                ))
            })?;
            change(g, |s| s.values.replace(Values::default()))?;
            super::reorder_vars::reorder_vars(g, true)?;
            trace_active_cnstrs(g)?;
        }
        trace(g, CLS_SEARCH.get(), |g| {
            let b = is_inconsistent(g)?;
            Ok(m!(
                "after search int model, inconsistent: ",
                of_text(if b { "true" } else { "false" })
            ))
        })?;
        if is_inconsistent(g)? {
            return Ok(());
        }
    }
    if !has_assignment(g)? {
        return Ok(());
    }
    assign_elim_vars(g)
}

/// The search from its start, with rational numbers where `approx` says so; then the decisions are taken back, and the steps saved.
fn search(g: &mut GoalM<'_>, approx: bool) -> Res<Search> {
    let mut s = Search {
        approx,
        precise: true,
        cases: Vec::new(),
        steps: 0,
        to_reorder: None,
    };
    search_assignment_main(&mut s, g)?;
    reset_decision_stack(&mut s, g)?;
    add_steps(g, &Nat::from_u64(s.steps));
    Ok(s)
}

/// `check`: an assignment searched for when there is none (and the `liaSteps` threshold was not
/// reached), under `profileitM "grind cutsat"`; whether a search ran.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.check", boxed)]
pub fn check(g: &mut GoalM<'_>) -> Res<bool> {
    crate::grind::handles::profileit_goal(g, "grind cutsat", |g| {
        if has_assignment(g)? {
            return Ok(lean_types::Boxed::new(false));
        }
        let steps = get(g)?.steps().clone();
        if &steps >= config(g).lia_steps() {
            return Ok(lean_types::Boxed::new(false));
        }
        search_assignment(g)?;
        Ok(lean_types::Boxed::new(true))
    })
    .map(|b| b.get())
}

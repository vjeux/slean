//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Search.lean` and `SearchM.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the search for a model: one variable after the other gets a value within its bounds, two bounds that leave none
//! are resolved, a disequality in the way is split, and a conflict takes back the last decision that it depends on. The arithmetic on values
//! is the engine's ([`slean_meta_arena::grind::linear::values`]). A program's own `SearchM` has Lean's code, but for `mkCase` ([`super::entries`]).

use super::ineq_cnstr;
use super::known::{Diseq, Eqn, Given, Ineq, Unsat};
use super::linear_m::{
    get_prime, get_struct, get_var, has_lawful_lt, inconsistent, is_linear_order,
    modify_struct_with, run, say,
};
use super::proof::{decisions, of_unsat};
use super::store::{self, By, Linear};
use super::var::{denote_diseq, denote_eq, denote_ineq};
use crate::core::rt::message::{indent_d, of_list, of_name, of_text};
use crate::grind::goal_types::is_inconsistent;
use crate::grind::handles::{Res, charge, throw_error};
use crate::grind::solver_store::Saved;
use crate::m;
use crate::meta::arena::OffTheCount;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::grind::ordered::linarith::Poly as LPoly;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::arith::linear::types::Struct;
use lean_types::monad::{GoalM, LinearM};
use lean_types::prelude::*;
use slean_base::linarith::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::rational::Rational;
use slean_init::tactics::init::grind::ordered::linarith::{block, lean_poly};
use slean_meta_arena::grind::linear::beats;
use slean_meta_arena::grind::linear::cnstr::{IneqCnstr, IneqWhy, diseq_negated, resolved};
use slean_meta_arena::grind::linear::values::{
    LeftOut, at_least, best_lower, best_upper, integer_between, leaves_out, left_out,
    rational_between,
};
use slean_meta_arena::grind::shared::shared;
use slean_meta_arena::lean_map::Key as _;
use slean_rt::containers::PersistentArrayExt;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::phash_map::raw;

names! {
    CLS_ASSIGN = "grind.debug.linarith.search.assign";
    CLS_CONFLICT = "grind.debug.linarith.search.conflict";
    CLS_SEARCH = "grind.debug.linarith.search";
    CLS_SPLIT = "grind.debug.linarith.search.split";
    CLS_BACKTRACK = "grind.debug.linarith.search.backtrack";
}

/// `Case`: the disequality `c` is split, `x` stands for `p < 0`, and `saved` is the structure as it was before.
struct Case {
    c: Diseq,
    x: FVarId,
    saved: Saved<Linear>,
}

fn value(v: &Rational) -> MessageData {
    of_text(&v.to_string())
}

fn values<'a>(all: impl IntoIterator<Item = &'a Rational>) -> MessageData {
    of_list(lean_types::List::from_vec(
        all.into_iter().map(value).collect(),
    ))
}

fn names<'a>(all: impl IntoIterator<Item = &'a FVarId>) -> MessageData {
    let all = all.into_iter().map(|x| of_name(x.name())).collect();
    of_list(lean_types::List::from_vec(all))
}

/// `c.throwUnexpected`, for what `c` denotes.
fn throw_unexpected<T>(m: &mut LinearM<'_>, e: Expr) -> Res<T> {
    let what = "`grind linarith` internal error, unexpected";
    throw_error(m.inner_mut(), m!(what, indent_d(m!(e))))
}

fn unexpected_ineq<T>(m: &mut LinearM<'_>, c: &Ineq) -> Res<T> {
    let e = denote_ineq(m, c)?;
    throw_unexpected(m, e)
}

fn unexpected_eq<T>(m: &mut LinearM<'_>, c: &Eqn) -> Res<T> {
    let e = denote_eq(m, c)?;
    throw_unexpected(m, e)
}

/// `traceAssignment x v` (private).
fn say_assignment(m: &mut LinearM<'_>, x: &Nat, v: &Rational) -> Res<()> {
    say(m, CLS_ASSIGN.get(), |m| {
        let x = crate::grind::arith::util::quote_if_arith_term(get_var(m, x)?);
        Ok(m!(x, " := ", value(v)))
    })
}

/// `setAssignment x v` (private), for the next variable `x`.
fn assign(m: &mut LinearM<'_>, x: &Nat, v: Rational) -> Res<()> {
    say_assignment(m, x, &v)?;
    charge(beats::VALUE);
    store::change(m, |c| c.values.push(v))
}

/// `resolveLowerUpperConflict c₁ c₂`: the combination of conflicting bounds asserted.
fn resolve_bounds(m: &mut LinearM<'_>, c1: &Ineq, c2: &Ineq) -> Res<()> {
    say(m, CLS_CONFLICT.get(), |m| {
        let c1 = denote_ineq(m, c1)?;
        Ok(m!(c1, ", ", denote_ineq(m, c2)?))
    })?;
    // (each without its first term)
    charge(beats::combined(c1.p.len(), c2.p.len()).saturating_sub(2));
    match resolved(c1, c2) {
        Ok(c) => ineq_cnstr::assert(m, c),
        Err(c) => unexpected_ineq(m, &c),
    }
}

/// `mkCase c`: a decision variable for splitting `c`, the structure saved.
fn mk_case(m: &mut LinearM<'_>, cases: &mut Vec<Case>, c: Diseq) -> Res<FVarId> {
    let meta = crate::grind::handles::meta(m.inner_mut());
    let x = crate::meta::basic::MetaOps::mk_fresh_fvar_id(meta);
    let saved = store::save(m)?;
    cases.push(Case {
        c,
        x: x.clone(),
        saved,
    });
    modify_struct_with(m, |s: Struct| s.with_case_splits(true));
    Ok(x)
}

/// The `Hashable` and the `BEq` of polynomials.
fn by_poly() -> impl KeyOps {
    By(|p: &Obj| block(LPoly::cast_ref(p)))
}

/// `diseqSplits.find? p`
fn split_before(s: &Struct, p: &Poly) -> Option<FVarId> {
    let _off = OffTheCount::from_here();
    let key = lean_poly(p).into_obj();
    let found = raw::find_entry_aux(&by_poly(), s.diseq_splits(), p.hash(), &key);
    found.map(|(_, x)| FVarId::cast_ref(x).clone())
}

/// `{ s with diseqSplits := s.diseqSplits.insert p x }`
fn with_split(s: Struct, p: &Poly, x: FVarId) -> Struct {
    let _off = OffTheCount::from_here();
    let splits = s.diseq_splits().clone();
    let s = s.with_diseq_splits(Obj::boxed(0));
    let (h, key) = (p.hash(), lean_poly(p).into_obj());
    s.with_diseq_splits(raw::insert_aux(&by_poly(), splits, h, 1, key, x.into_obj()))
}

/// `c.split`: the strict inequality of `c`'s case split (its decision variable reused
/// when `c`'s polynomial was split before).
fn split(m: &mut LinearM<'_>, cases: &mut Vec<Case>, c: &Diseq) -> Res<Ineq> {
    let found = split_before(&get_struct(m)?, &c.p);
    charge(beats::split(found.is_none()));
    let x = match found {
        Some(x) => {
            say(m, CLS_SPLIT.get(), |m| {
                Ok(m!(denote_diseq(m, c)?, ", reusing ", of_name(x.name())))
            })?;
            x
        }
        None => {
            let x = mk_case(m, cases, c.clone())?;
            say(m, CLS_SPLIT.get(), |m| {
                Ok(m!(denote_diseq(m, c)?, ", ", of_name(x.name())))
            })?;
            modify_struct_with(m, |s| with_split(s, &c.p, x.clone()));
            x
        }
    };
    Ok(shared(IneqCnstr {
        p: c.p.clone(),
        strict: true,
        why: IneqWhy::Given(Given::Dec(x)),
    }))
}

/// `resolveLowerDiseqConflict c₁ c`: `c` split (with a positive leading coefficient) and its
/// upper bound resolved with the lower bound `c₁`.
fn resolve_diseq(m: &mut LinearM<'_>, cases: &mut Vec<Case>, c1: &Ineq, c: Diseq) -> Res<()> {
    let c = match c.p.lead_coeff().is_below_zero() {
        true => diseq_negated(c),
        false => c,
    };
    let c2 = split(m, cases, &c)?;
    resolve_bounds(m, c1, &c2)
}

/// `processVar x`: `x`'s value under its bounds and disequalities, or the bounds' conflict.
fn process_var(m: &mut LinearM<'_>, cases: &mut Vec<Case>, x: &Nat) -> Res<()> {
    let (all, so_far) = (Natural::from(x), store::read(m, |c| c.values.clone())?);
    let of = |x: &Natural| so_far.get(x);
    let lowers = store::read(m, |c| c.lowers.get(&all))?;
    charge(beats::bounds(lowers.iter()));
    let lower = match best_lower(lowers.iter(), of) {
        Ok(lower) => lower,
        Err(c) => return unexpected_ineq(m, &c),
    };
    let uppers = store::read(m, |c| c.uppers.get(&all))?;
    charge(beats::bounds(uppers.iter()));
    let upper = match best_upper(uppers.iter(), of) {
        Ok(upper) => upper,
        Err(c) => return unexpected_ineq(m, &c),
    };
    let diseqs = store::read(m, |c| c.diseqs.get(&all))?;
    charge(beats::left_out(diseqs.iter()));
    let dvals = match left_out(diseqs.iter(), of) {
        Ok(dvals) => dvals,
        Err(c) => {
            let e = denote_diseq(m, &c)?;
            return throw_unexpected(m, e);
        }
    };
    drop((lowers, uppers, diseqs, so_far));
    let one = || Rational::ONE;
    let (lower, c1, upper, c2) = match (lower, upper) {
        (None, None) => {
            let v = at_least(Rational::ZERO, &dvals);
            return choose(m, x, v, &[], &dvals);
        }
        (Some((lower, _)), None) => {
            let v = at_least(Rational::from(lower.ceil()) + one(), &dvals);
            return choose(m, x, v, &[(", lower: ", &lower)], &dvals);
        }
        (None, Some((upper, _))) => {
            let v = at_least(Rational::from(upper.floor()) - one(), &dvals);
            return choose(m, x, v, &[(", upper: ", &upper)], &dvals);
        }
        (Some((lower, c1)), Some((upper, c2))) => (lower, c1, upper, c2),
    };
    if lower > upper || lower == upper && (c1.strict || c2.strict) {
        return resolve_bounds(m, &c1, &c2);
    }
    if lower != upper {
        let v = integer_between((&lower, c1.strict), (&upper, c2.strict), &dvals)
            .unwrap_or_else(|| rational_between(lower.clone(), &upper, &dvals));
        return choose(
            m,
            x,
            v,
            &[(", lower: ", &lower), (", upper: ", &upper)],
            &dvals,
        );
    }
    let bounds: &[(&str, &Rational)] = &[(", lower, upper: ", &lower)];
    let Some(d) = leaves_out(&lower, &dvals).cloned() else {
        return choose(m, x, lower.clone(), bounds, &dvals);
    };
    if is_linear_order(m)? && has_lawful_lt(m)? {
        return resolve_diseq(m, cases, &c1, d);
    }
    let d = denote_diseq(m, &d)?;
    ineq_cnstr::ignore(m, d);
    say(m, CLS_SEARCH.get(), |_| {
        let (v, out) = (value(&lower), values(dvals.iter().map(|(v, _)| v)));
        let bound = value(&lower);
        Ok(m!(
            "v: ",
            v,
            ", lower, upper: ",
            bound,
            ", **ignore diseq**, diseqs: ",
            out
        ))
    })?;
    assign(m, x, lower)
}

/// The variable `x` gets the value `v`, within `bounds`.
fn choose(
    m: &mut LinearM<'_>,
    x: &Nat,
    v: Rational,
    bounds: &[(&str, &Rational)],
    dvals: &LeftOut<Given>,
) -> Res<()> {
    say(m, CLS_SEARCH.get(), |_| {
        let mut msg = m!("v: ", value(&v));
        for (what, bound) in bounds {
            msg = m!(msg, *what, value(bound));
        }
        Ok(m!(msg, ", diseqs: ", values(dvals.iter().map(|(v, _)| v))))
    })?;
    assign(m, x, v)
}

/// `hasAssignment`: every variable has a value.
fn has_assignment(m: &mut LinearM<'_>) -> Res<bool> {
    let s = get_struct(m)?;
    let vars = PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(s.vars())).clone();
    store::read(m, |c| vars == c.values.size())
}

/// `findCase decVars` (private): the innermost case the conflict depends on, the others popped.
fn find_case(m: &mut LinearM<'_>, cases: &mut Vec<Case>, on: &[FVarId]) -> Res<Case> {
    while let Some(case) = cases.pop() {
        if on.binary_search_by(|x| fvar_cmp(x, &case.x)).is_ok() {
            return Ok(case);
        }
        say(m, CLS_BACKTRACK.get(), |_| {
            Ok(m!("skipping ", of_name(case.x.name())))
        })?;
    }
    let what = "`grind linarith` internal cases, cases stack is empty";
    throw_error(m.inner_mut(), m!(what))
}

/// `resolveConflict h`: the goal closed when `h` depends on no decision, else the innermost
/// decision it depends on flipped.
fn resolve_conflict(m: &mut LinearM<'_>, cases: &mut Vec<Case>, h: Unsat) -> Res<()> {
    say(m, CLS_BACKTRACK.get(), |_| {
        let stack = names(cases.iter().map(|c| &c.x));
        Ok(m!("resolve conflict, decision stack: ", stack))
    })?;
    let (mut on, met) = decisions(&h);
    charge(beats::conflict(met));
    say(m, CLS_BACKTRACK.get(), |_| Ok(m!("dec vars: ", names(&on))))?;
    if on.is_empty() {
        let h = of_unsat(m, &h)?;
        return crate::grind::types_misc::close_goal(m.inner_mut(), h);
    }
    let Case { c, x, saved } = find_case(m, cases, &on)?;
    store::restore(m, saved);
    say(m, CLS_BACKTRACK.get(), |_| {
        Ok(m!("backtracking ", of_name(x.name())))
    })?;
    on.retain(|y| fvar_cmp(y, &x).is_ne());
    let (dec_var, dec_vars) = (x, LArray::from_vec(on));
    let c = shared(IneqCnstr {
        p: c.p.mul(&-Integer::ONE),
        strict: true,
        why: IneqWhy::OfDiseqSplit(c, h, Given::Split { dec_var, dec_vars }),
    });
    say(m, CLS_BACKTRACK.get(), |m| {
        Ok(m!("resolved diseq split: ", denote_ineq(m, &c)?))
    })?;
    ineq_cnstr::assert(m, c)
}

/// `assignElimVars` (private): the eliminated variables assigned from their equations.
fn assign_eliminated(m: &mut LinearM<'_>) -> Res<()> {
    if inconsistent(m)? {
        return Ok(());
    }
    let s = get_struct(m)?;
    for x in s.elim_stack().iter() {
        let i = Natural::from(x);
        let Some(c) = store::read(m, |all| all.elims.get(&i).cloned())? else {
            let what =
                "`grind` internal error, eliminated variable must have equation associated with it";
            return throw_error(m.inner_mut(), m!(what));
        };
        let a = c.p.coeff(&i);
        if a.is_zero() {
            return unexpected_eq(m, &c);
        }
        // (0 while the rest of the equation is worked out)
        let rest = store::change(m, |all| {
            all.values.set(&i, Rational::ZERO);
            all.eval(&c.p)
        })?;
        let Some(rest) = rest else {
            return unexpected_eq(m, &c);
        };
        charge(beats::ELIMINATED + beats::eval(c.p.len()));
        let v = -rest / Rational::from(a);
        say_assignment(m, x, &v)?;
        store::change(m, |all| all.values.set(&i, v))?;
    }
    Ok(())
}

/// `searchAssignmentMain` (private): decide variables in order, resolving conflicts, until the
/// assignment is complete or the goal is closed.
fn search(m: &mut LinearM<'_>, cases: &mut Vec<Case>) -> Res<()> {
    loop {
        say(m, CLS_SEARCH.get(), |_| Ok(m!("main loop")))?;
        charge(beats::ROUND);
        crate::env::core_m_ops::check_system(
            crate::grind::handles::core(m.inner_mut()),
            lean_obj::LString::new("linarith"),
        )?;
        if has_assignment(m)? {
            say(m, CLS_SEARCH.get(), |_| Ok(m!("found assignment")))?;
            return assign_eliminated(m);
        }
        if is_inconsistent(m.inner_mut())? {
            return Ok(());
        }
        let (conflict, x) = store::read(m, |c| (c.conflict().cloned(), c.values.size()))?;
        if let Some(h) = conflict {
            resolve_conflict(m, cases, h)?;
            continue;
        }
        say(m, CLS_SEARCH.get(), |m| {
            let v = get_var(m, &x)?;
            let so_far = store::read(m, |c| values(c.values.iter()))?;
            let i = of_text(&x.to_string());
            Ok(m!("next var: ", v, ", ", i, ", ", so_far))
        })?;
        process_var(m, cases, &x)?;
    }
}

/// `searchAssignment` (private): the search run from an empty decision stack, its changes
/// (except the assignment) backtracked.
fn search_assignment(m: &mut LinearM<'_>) -> Res<()> {
    let mut cases = Vec::new();
    charge(beats::SEARCH);
    search(m, &mut cases)?;
    // (`resetDecisionStack`)
    if let Some(Case { mut saved, .. }) = cases.into_iter().next() {
        let found = store::read(m, |c| c.values.clone())?;
        saved.part().values.replace(found);
        store::restore(m, saved);
    }
    Ok(())
}

/// `check`: an assignment searched for every structure without one, under `profileitM
/// "grind linarith"`; whether any work was done (an assignment built or an inconsistency found).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.check", boxed)]
pub fn check(g: &mut GoalM<'_>) -> Res<bool> {
    let progress = crate::grind::handles::profileit_goal(g, "grind linarith", |g| {
        let mut progress = false;
        for i in 0..get_prime(g)?.structs().len() {
            progress |= run(g, Nat::small(i), |m| {
                if has_assignment(m)? {
                    return Ok(false);
                }
                search_assignment(m)?;
                Ok(true)
            })?;
            if is_inconsistent(g)? {
                return Ok(lean_types::Boxed::new(true));
            }
        }
        Ok(lean_types::Boxed::new(progress))
    });
    Ok(progress?.get())
}

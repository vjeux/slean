//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Search.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's model search: variables assigned in
//! order (rational first, then integer with Cooper case splits), bounds tightened with the
//! divisibility constraints, conflicts resolved by backtracking the decision stack (the variables
//! created below a decision kept, inactive), and the integer search restarted after reordering the
//! variables when a Cooper split is too large.
//!
//! Safe code over lean-types handles and lean-containers;
//! entries from export!.

use super::dvd_cnstr;
use super::le_cnstr;
use super::search_m::{Cases, FVarIdSet, fvar_cmp, goal, is_approx, mk_case, set_imprecise};
use super::types::{diseq_cnstr, dvd_cnstr, le_cnstr};
use super::util::{
    at, cooper_pp, diseq_pp, diseq_throw_unexpected, dvd_pp, dvd_throw_unexpected, elim_eqs,
    eliminated, eq_throw_unexpected, gcd_coeffs_prime, get, get_var, idx, inconsistent, le_pp,
    le_throw_unexpected, modify, poly_eval_q, poly_satisfied_le, vars,
};
use crate::core::rt::message::{format_text, of_format, of_list, of_text};
use crate::grind::arith::cutsat::proof::{
    set_inconsistent_safe as set_inconsistent,
    unsat_proof_to_expr_proof_safe as unsat_proof_to_expr_proof,
};
use crate::grind::handles::{Res, config, core, panic_m, throw_error, trace};
use crate::m;
use crate::name;
use lean_obj::{Int, LArray, LString, Nat, Value};
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::init::data::rat::basic::Rat;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::FVarId;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::arith::cutsat::search::{
    Bound, DvdSolution, DvdSolutionResult, DvdSolutionResultView, FindIntValResult,
    FindIntValResultView,
};
use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::{
    Case, CaseKind, CaseKindView,
};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplit, CooperSplitPred, CooperSplitProof, DiseqCnstr, DiseqCnstrProof, DvdCnstr,
    DvdCnstrProof, EqCnstr, LeCnstr, LeCnstrProof, State, UnsatProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, SearchM};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};
use slean_init::arith::init::data::int::linear as poly_ops;
use slean_init::arith::init::data::rat::basic as rat;
use slean_rt::containers::{PersistentArrayExt, TreeSetExt};

name! {
    CLS_ASSIGN = "grind.debug.lia.search.assign",
    CLS_CONFLICT = "grind.debug.lia.search.conflict",
    CLS_LIA_CONFLICT = "grind.lia.conflict",
    CLS_SEARCH = "grind.debug.lia.search",
    CLS_SPLIT = "grind.debug.lia.search.split",
    CLS_BACKTRACK = "grind.debug.lia.search.backtrack",
    CLS_CNSTRS = "grind.debug.lia.search.cnstrs",
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Search";

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

fn rat_of(i: &Int) -> Rat {
    rat::of_int(i.clone())
}

fn rat_lt(a: &Rat, b: &Rat) -> bool {
    rat::inst_decidable_lt(a.clone(), b.clone())
}

fn rat_div(a: &Rat, b: &Rat) -> Rat {
    rat::div(a, b.clone())
}

/// `toString` of a `Rat` (`num` when `den = 1`, else `num/den`).
fn rat_string(r: &Rat) -> String {
    if *r.den() == Nat::small(1) {
        r.num().to_string()
    } else {
        format!("{}/{}", r.num(), r.den())
    }
}

fn rat_msg(r: &Rat) -> MessageData {
    of_format(format_text(LString::new(&rat_string(r))))
}

fn int_msg(i: &Int) -> MessageData {
    of_format(format_text(LString::new(&i.to_string())))
}

fn list_msg(xs: impl IntoIterator<Item = MessageData>) -> MessageData {
    of_list(List::from_vec(xs.into_iter().collect()))
}

/// `CooperSplit.assert cs`: the constraints a Cooper case split implies.
pub fn cooper_split_assert(g: &mut GoalM<'_>, cs: CooperSplit) -> Res<()> {
    let pred = cs.pred().clone();
    let (c1, c2, c3, left) = (
        pred.c1().clone(),
        pred.c2().clone(),
        pred.c3_q().get().cloned(),
        pred.left(),
    );
    let k = cs.k().to_int();
    let (p1, p2) = (c1.p().clone(), c2.p().clone());
    let p = poly_ops::tail(&p1);
    let q = poly_ops::tail(&p2);
    let a = poly_ops::lead_coeff(&p1);
    let b = poly_ops::lead_coeff(&p2);
    let p1n = poly_ops::combine(
        poly_ops::mul(p.clone(), &b),
        poly_ops::mul(q.clone(), &a.neg()),
    );
    let p1n = poly_ops::add_const(p1n, &if left { b.mul(&k) } else { a.neg().mul(&k) });
    le_cnstr::assert(g, le_cnstr(p1n, LeCnstrProof::cooper(cs.clone())))?;
    if inconsistent(g)? {
        return Ok(());
    }
    let d = if left { a.clone() } else { b.clone() };
    if d.nat_abs() != Nat::small(1) {
        let p2n = poly_ops::add_const(if left { p.clone() } else { q.clone() }, &k);
        dvd_cnstr::assert(g, dvd_cnstr(d, p2n, DvdCnstrProof::cooper1(cs.clone())))?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    let Some(c3) = c3 else {
        return Ok(());
    };
    let p3 = c3.p().clone();
    let d = c3.d().clone();
    let s = poly_ops::tail(&p3);
    let c = poly_ops::lead_coeff(&p3);
    let c3n = if left {
        let p3n = poly_ops::combine(poly_ops::mul(p, &c), poly_ops::mul(s, &a.neg()));
        let p3n = poly_ops::add_const(p3n, &c.mul(&k));
        dvd_cnstr(a.mul(&d), p3n, DvdCnstrProof::cooper2(cs))
    } else {
        let p3n = poly_ops::combine(poly_ops::mul(q, &c.neg()), poly_ops::mul(s, &b));
        let p3n = poly_ops::add_const(p3n, &c.neg().mul(&k));
        dvd_cnstr(b.mul(&d), p3n, DvdCnstrProof::cooper2(cs))
    };
    dvd_cnstr::assert(g, c3n)
}

type Assignment = PersistentArray<Rat>;

fn assignment(g: &mut GoalM<'_>) -> Res<Assignment> {
    Ok(Assignment::cast_ref(get(g)?.assignment()).clone())
}

/// `checkIsNextVar x` (private).
fn check_is_next_var(g: &mut GoalM<'_>, x: &Nat) -> Res<()> {
    if *x != Nat::small(PersistentArrayExt::size(&assignment(g)?)) {
        return throw_error(
            g,
            m!("`grind` internal error, assigning variable out of order"),
        );
    }
    Ok(())
}

/// `traceAssignment x v` (private).
fn trace_assignment(g: &mut GoalM<'_>, x: &Nat, v: &Rat) -> Res<()> {
    trace(g, CLS_ASSIGN.get(), |g| {
        let e = get_var(g, x)?;
        Ok(m!(
            crate::grind::arith::util::quote_if_arith_term(e),
            " := ",
            rat_msg(v)
        ))
    })
}

/// `setAssignment x v` (private).
fn set_assignment(g: &mut GoalM<'_>, x: &Nat, v: Rat) -> Res<()> {
    check_is_next_var(g, x)?;
    trace_assignment(g, x, &v)?;
    modify(g, |s| {
        let a = Assignment::from_obj(s.assignment().clone()).push(v);
        s.with_assignment(a.into_obj())
    });
    Ok(())
}

/// `skipAssignment x` (private).
fn skip_assignment(g: &mut GoalM<'_>, x: &Nat) -> Res<()> {
    check_is_next_var(g, x)?;
    modify(g, |s| {
        let a = Assignment::from_obj(s.assignment().clone()).push(rat_of(&int(0)));
        s.with_assignment(a.into_obj())
    });
    Ok(())
}

fn set_assignment_at(g: &mut GoalM<'_>, x: &Nat, v: Rat) {
    let x = x.clone();
    modify(g, |s| {
        let a = crate::data::data::persistent_array::set(
            Assignment::from_obj(s.assignment().clone()),
            &x,
            v,
        );
        s.with_assignment(a.into_obj())
    });
}

/// `assignElimVars` (private): the eliminated variables from their equations, last eliminated
/// first.
fn assign_elim_vars(g: &mut GoalM<'_>) -> Res<()> {
    if inconsistent(g)? {
        return Ok(());
    }
    let xs: Vec<Nat> = get(g)?.elim_stack().iter().cloned().collect();
    for x in xs {
        let Some(c) = at(elim_eqs(&get(g)?), idx(&x)).get().cloned() else {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, eliminated variable must have equation associated with it"
                ),
            );
        };
        let a = poly_ops::coeff(c.p(), &x);
        if a == int(0) {
            eq_throw_unexpected(g, c.clone())?;
        }
        set_assignment_at(g, &x, rat_of(&int(0)));
        let Some(v) = poly_eval_q(g, c.p().clone())?.get().cloned() else {
            eq_throw_unexpected(g, c)?;
            return Ok(());
        };
        let v = rat_div(&rat::neg(v), &rat_of(&a));
        trace_assignment(g, &x, &v)?;
        set_assignment_at(g, &x, v);
    }
    Ok(())
}

/// `tightUsingDvds.tighten c a dvd`: `c` tightened by `dvd : d ∣ p'`, whose leading coefficient is
/// `±1`: `r := c.p - t*p'` with `t := a * lead`, `g` the gcd of `d` and `r`'s coefficients; when
/// `g > 1` the value of `c.p` is known modulo `g`, and its constant is shifted by
/// `-(cmod r.getConst g)`.
fn tighten(c: &LeCnstr, a: &Int, dvd: &DvdCnstr) -> Option<LeCnstr> {
    let PolyView::Add { k: lead, .. } = dvd.p().view() else {
        return None;
    };
    if lead.nat_abs() != Nat::small(1) {
        return None;
    }
    let t = a.mul(lead);
    let r = poly_ops::combine(c.p().clone(), poly_ops::mul(dvd.p().clone(), &t.neg()));
    let g = poly_ops::gcd_coeffs(&r, dvd.d().nat_abs().to_int());
    if g <= int(1) {
        return None;
    }
    let shift = poly_ops::cmod(&poly_ops::get_const(&r), &g).neg();
    if shift == int(0) {
        return None;
    }
    Some(le_cnstr(
        poly_ops::add_const(c.p().clone(), &shift),
        LeCnstrProof::dvd_tight_mod(dvd.clone(), c.clone(), t, g),
    ))
}

type Dvds = PersistentArray<LOption<DvdCnstr>>;

/// `tightUsingDvds c decFreeOnly`: `c` tightened with the divisibility constraints of the
/// variables of `c.p`: those of the state saved at the first case split (which depend on no
/// decision), then, unless `decFreeOnly`, the current ones that differ from them.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.tightUsingDvds", boxed)]
pub fn tight_using_dvds(m: &mut SearchM<'_>, c: LeCnstr, dec_free_only: bool) -> Res<LeCnstr> {
    let s = get(goal(m))?;
    let cases = m
        .inner_mut()
        .with_state(|st| Cases::cast_ref(st.cases()).clone());
    let s0 = cases
        .get(0)
        .map(|case| case.saved().clone())
        .unwrap_or_else(|| s.clone());
    let mut c = c;
    let mut p = c.p().clone();
    loop {
        let PolyView::Add {
            k: a,
            v: z,
            p: rest,
        } = p.view()
        else {
            break;
        };
        let (a, z, rest) = (a.clone(), z.clone(), rest.clone());
        p = rest;
        // `z` may have been created after the snapshot was taken.
        let dvd0 = Dvds::cast_ref(s0.dvds())
            .get(idx(&z))
            .and_then(|d| d.get().cloned());
        if let Some(dvd0) = &dvd0
            && let Some(c2) = tighten(&c, &a, dvd0)
        {
            c = c2;
        }
        if !dec_free_only && let Some(dvd) = at(Dvds::cast_ref(s.dvds()), idx(&z)).get().cloned() {
            let differs = dvd0.as_ref().is_none_or(|dvd0| {
                dvd0.d() != dvd.d() || !lean_types::derive::beq(dvd0.p(), dvd.p())
            });
            if differs && let Some(c2) = tighten(&c, &a, &dvd) {
                c = c2;
            }
        }
    }
    Ok(c)
}

<<<<<<< branch
/// `Bound.update b? val c val₀ c₀ better` (private): the best bound so far, its two halves
/// (all divisibility constraints, decision-free ones) updated independently.
fn bound_update(
    b: Option<Bound>,
    val: Rat,
    c: LeCnstr,
    val0: Rat,
    c0: LeCnstr,
    better: impl Fn(&Rat, &Rat) -> bool,
) -> Option<Bound> {
    let Some(b) = b else {
        return Some(Bound::mk(val, c, val0, c0));
||||||| base
/// `tightUsingDvd c dvd?`: `c`'s constant tightened by a divisibility constraint with the same
/// (or opposite) coefficients.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.tightUsingDvd",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn tight_using_dvd(_g: &mut GoalM<'_>, c: LeCnstr, dvd: LOption<DvdCnstr>) -> Res<LeCnstr> {
    let Some(dvd) = dvd.get().cloned() else {
        return Ok(c);
=======
/// `tightUsingDvd c dvd?`: `c`'s constant tightened by a divisibility constraint with the same
/// (or opposite) coefficients.
pub fn tight_using_dvd(_g: &mut GoalM<'_>, c: LeCnstr, dvd: LOption<DvdCnstr>) -> Res<LeCnstr> {
    let Some(dvd) = dvd.get().cloned() else {
        return Ok(c);
>>>>>>> main
    };
    let b = if better(&val, b.val()) {
        b.with_val(val).with_c(c)
    } else {
        b
    };
    let b = if better(&val0, b.val0()) {
        b.with_val0(val0).with_c0(c0)
    } else {
        b
    };
    Some(b)
}

/// `evalBound c lower` (private): the bound `c` gives its leading variable.
fn eval_bound(g: &mut GoalM<'_>, c: &LeCnstr, lower: bool) -> Res<Rat> {
    let PolyView::Add { k, p, .. } = c.p().view() else {
        le_throw_unexpected(g, c.clone())?;
        unreachable!("throwUnexpected returned");
    };
    let (k, p) = (k.clone(), p.clone());
    let Some(v) = poly_eval_q(g, p)?.get().cloned() else {
        le_throw_unexpected(g, c.clone())?;
        unreachable!("throwUnexpected returned");
    };
    Ok(if lower {
        rat_div(&v, &rat_of(&k.neg()))
    } else {
        rat_div(&rat::neg(v), &rat_of(&k))
    })
}

type Bounds = PersistentArray<PersistentArray<LeCnstr>>;

/// `getBestLower? x` / `getBestUpper? x`.
fn get_best(m: &mut SearchM<'_>, x: &Nat, lower: bool) -> Res<LOption<Bound>> {
    let s = get(goal(m))?;
    let cs = if lower {
        at(Bounds::cast_ref(s.lowers()), idx(x))
    } else {
        at(Bounds::cast_ref(s.uppers()), idx(x))
    };
    drop(s);
    let cs: Vec<LeCnstr> = cs.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    let mut best: Option<Bound> = None;
    for c in cs {
        let c1 = tight_using_dvds(m, c.clone(), false)?;
        let c0 = tight_using_dvds(m, c, true)?;
        let v1 = eval_bound(goal(m), &c1, lower)?;
        let v0 = eval_bound(goal(m), &c0, lower)?;
        best = if lower {
            bound_update(best, v1, c1, v0, c0, |a, b| rat_lt(b, a))
        } else {
            bound_update(best, v1, c1, v0, c0, rat_lt)
        };
    }
    Ok(LOption::from_option(best))
}

<<<<<<< branch
/// `getBestLower? x`: the best lower bound of `x` under the partial assignment.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getBestLower?", boxed)]
pub fn get_best_lower_q(m: &mut SearchM<'_>, x: &Nat) -> Res<LOption<Bound>> {
    get_best(m, x, true)
||||||| base
/// `getBestLower? x dvd?`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getBestLower?", boxed)]
pub fn get_best_lower_q(
    g: &mut GoalM<'_>,
    x: &Nat,
    dvd: LOption<DvdCnstr>,
) -> Res<LOption<Prod<Rat, LeCnstr>>> {
    get_best(g, x, &dvd, true)
=======
/// `getBestLower? x dvd?`.
pub fn get_best_lower_q(
    g: &mut GoalM<'_>,
    x: &Nat,
    dvd: LOption<DvdCnstr>,
) -> Res<LOption<Prod<Rat, LeCnstr>>> {
    get_best(g, x, &dvd, true)
>>>>>>> main
}

<<<<<<< branch
/// `getBestUpper? x`: the best upper bound of `x` under the partial assignment.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getBestUpper?", boxed)]
pub fn get_best_upper_q(m: &mut SearchM<'_>, x: &Nat) -> Res<LOption<Bound>> {
    get_best(m, x, false)
||||||| base
/// `getBestUpper? x dvd?`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getBestUpper?", boxed)]
pub fn get_best_upper_q(
    g: &mut GoalM<'_>,
    x: &Nat,
    dvd: LOption<DvdCnstr>,
) -> Res<LOption<Prod<Rat, LeCnstr>>> {
    get_best(g, x, &dvd, false)
=======
/// `getBestUpper? x dvd?`.
pub fn get_best_upper_q(
    g: &mut GoalM<'_>,
    x: &Nat,
    dvd: LOption<DvdCnstr>,
) -> Res<LOption<Prod<Rat, LeCnstr>>> {
    get_best(g, x, &dvd, false)
>>>>>>> main
}

type Diseqs = PersistentArray<PersistentArray<DiseqCnstr>>;
type DiseqVals = LArray<Prod<Rat, DiseqCnstr>>;

/// `getDiseqValues x`: the values the disequalities of `x` exclude.
pub fn get_diseq_values(m: &mut SearchM<'_>, x: &Nat) -> Res<DiseqVals> {
    let approx = is_approx(m)?;
    let g = goal(m);
    let cs = at(Diseqs::cast_ref(get(g)?.diseqs()), idx(x));
    let cs: Vec<DiseqCnstr> = cs.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    let mut r = Vec::new();
    for c in cs {
        let PolyView::Add { k, p, .. } = c.p().view() else {
            diseq_throw_unexpected(g, c.clone())?;
            return Ok(LArray::from_vec(Vec::new()));
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(g, p)?.get().cloned() else {
            diseq_throw_unexpected(g, c.clone())?;
            return Ok(LArray::from_vec(Vec::new()));
        };
        if approx {
            r.push(Prod::new(rat_div(&rat::neg(v), &rat_of(&k)), c));
        } else {
            let vn = v.num().clone();
            if vn.emod(&k) == int(0) {
                r.push(Prod::new(rat_of(&vn.neg().ediv(&k)), c));
            }
        }
    }
    Ok(LArray::from_vec(r))
}

<<<<<<< branch
/// `DvdCnstr.getSolutions c`: the solutions `{ d, b }` of `d ∣ a*x + b` for the current
/// assignment, `.unsat` when there are none, `.skip` when `b` is not an integer (the search is
/// then imprecise).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.getSolutions", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn dvd_get_solutions(m: &mut SearchM<'_>, c: DvdCnstr) -> Res<DvdSolutionResult> {
||||||| base
/// `DvdCnstr.getSolutions? c`: the solutions `{ d, b }` of `d ∣ a*x + b` for the current
/// assignment, `none` when there are none (or `b` is not an integer, which makes the search
/// imprecise).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.getSolutions?", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn dvd_get_solutions_q(m: &mut SearchM<'_>, c: DvdCnstr) -> Res<LOption<DvdSolution>> {
=======
/// `DvdCnstr.getSolutions? c`: the solutions `{ d, b }` of `d ∣ a*x + b` for the current
/// assignment, `none` when there are none (or `b` is not an integer, which makes the search
/// imprecise).
pub fn dvd_get_solutions_q(m: &mut SearchM<'_>, c: DvdCnstr) -> Res<LOption<DvdSolution>> {
>>>>>>> main
    let d = c.d().clone();
    let g = goal(m);
    let PolyView::Add { k: a, p, .. } = c.p().view() else {
        dvd_throw_unexpected(g, c.clone())?;
        unreachable!("throwUnexpected returned");
    };
    let (a, p) = (a.clone(), p.clone());
    let Some(b) = poly_eval_q(g, p)?.get().cloned() else {
        dvd_throw_unexpected(g, c.clone())?;
        unreachable!("throwUnexpected returned");
    };
    if *b.den() != Nat::small(1) {
        set_imprecise(m)?;
        return Ok(DvdSolutionResult::skip());
    }
    let b = b.num().clone();
    let gg = d.gcd(&a).to_int();
    if b.emod(&gg) != int(0) {
        return Ok(DvdSolutionResult::unsat());
    }
    let (d, a, b) = (d.ediv(&gg), a.ediv(&gg), b.ediv(&gg));
    let r = crate::grind::arith::util::gcd_ext(&a, &d);
    let alpha = r.snd().fst().clone();
    let a2 = if alpha < int(0) {
        alpha.emod(&d)
    } else {
        alpha
    };
    Ok(DvdSolutionResult::found(DvdSolution::mk(
        d,
        b.neg().mul(&a2),
    )))
}

/// `resolveDvdConflict c`.
pub fn resolve_dvd_conflict(g: &mut GoalM<'_>, c: DvdCnstr) -> Res<()> {
    trace(g, CLS_CONFLICT.get(), |g| dvd_pp(g, c.clone()))?;
    let d = c.d().clone();
    let PolyView::Add { k: a, p, .. } = c.p().view() else {
        dvd_throw_unexpected(g, c.clone())?;
        return Ok(());
    };
    let (a, p) = (a.clone(), p.clone());
    dvd_cnstr::assert(g, dvd_cnstr(a.gcd(&d).to_int(), p, DvdCnstrProof::elim(c)))
}

/// `DvdSolution.ge s v`: the least solution `≥ v`.
pub fn dvd_solution_ge(s: &DvdSolution, v: &Int) -> Int {
    poly_ops_cdiv(&v.sub(s.b()), s.d()).mul(s.d()).add(s.b())
}

fn poly_ops_cdiv(a: &Int, b: &Int) -> Int {
    poly_ops::cdiv(a, b)
}

/// `DvdSolution.le s v`: the greatest solution `≤ v`.
pub fn dvd_solution_le(s: &DvdSolution, v: &Int) -> Int {
    v.sub(s.b()).ediv(s.d()).mul(s.d()).add(s.b())
}

/// `findDiseq? v dvals`.
pub fn find_diseq_q(v: &Int, dvals: &DiseqVals) -> LOption<DiseqCnstr> {
    LOption::from_option(
        dvals
            .iter()
            .find(|p| *p.fst().den() == Nat::small(1) && p.fst().num() == v)
            .map(|p| p.snd().clone()),
    )
}

/// `inDiseqValues v dvals`.
pub fn in_diseq_values(v: &Int, dvals: &DiseqVals) -> bool {
    find_diseq_q(v, dvals).get().is_some()
}

/// `findRatDiseq? v dvals`.
pub fn find_rat_diseq_q(v: &Rat, dvals: &DiseqVals) -> LOption<DiseqCnstr> {
    LOption::from_option(
        dvals
            .iter()
            .find(|p| {
                ::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
                    crate::data::derive_rt::Rt,
                >(v, p.fst())
            })
            .map(|p| p.snd().clone()),
    )
}

/// `DvdSolution.geAvoiding s v dvals`.
pub fn dvd_solution_ge_avoiding(s: &DvdSolution, v: Int, dvals: &DiseqVals) -> Int {
    let mut v = v;
    loop {
        let w = dvd_solution_ge(s, &v);
        if in_diseq_values(&w, dvals) {
            v = w.add(&int(1));
        } else {
            return w;
        }
    }
}

/// `DvdSolution.leAvoiding s v dvals`.
pub fn dvd_solution_le_avoiding(s: &DvdSolution, v: Int, dvals: &DiseqVals) -> Int {
    let mut v = v;
    loop {
        let w = dvd_solution_le(s, &v);
        if in_diseq_values(&w, dvals) {
            v = w.sub(&int(1));
        } else {
            return w;
        }
    }
}

/// `findIntVal s lower upper dvals`.
pub fn find_int_val(
    s: &DvdSolution,
    lower: &Int,
    upper: &Int,
    dvals: &DiseqVals,
) -> FindIntValResult {
    let mut v = dvd_solution_ge(s, lower);
    if v > *upper {
        return FindIntValResult::dvd();
    }
    loop {
        match find_diseq_q(&v, dvals).get() {
            Some(c) => {
                let w = dvd_solution_ge(s, &v.add(&int(1)));
                if w > *upper {
                    return FindIntValResult::diseq(c.clone());
                }
                v = w;
            }
            None => return FindIntValResult::found(v),
        }
    }
}

/// `findRatVal lower upper diseqVals`.
pub fn find_rat_val(lower: Rat, upper: Rat, diseq_vals: &DiseqVals) -> Rat {
    let two = rat_of(&int(2));
    let mut upper = upper;
    loop {
        let v = rat_div(&rat::add(lower.clone(), upper.clone()), &two);
        if find_rat_diseq_q(&v, diseq_vals).get().is_some() {
            upper = v;
        } else {
            return v;
        }
    }
}

/// `resolveRealLowerUpperConflict c₁ c₂`: the combination of the two bounds asserted when it is
/// unsatisfied.
pub fn resolve_real_lower_upper_conflict(g: &mut GoalM<'_>, c1: LeCnstr, c2: LeCnstr) -> Res<bool> {
    trace(g, CLS_CONFLICT.get(), |g| {
        let a = le_pp(g, c1.clone())?;
        let b = le_pp(g, c2.clone())?;
        Ok(m!(a, ", ", b))
    })?;
    let PolyView::Add { k: a1, p: p1, .. } = c1.p().view() else {
        le_throw_unexpected(g, c1.clone())?;
        return Ok(false);
    };
    let PolyView::Add { k: a2, p: p2, .. } = c2.p().view() else {
        le_throw_unexpected(g, c2.clone())?;
        return Ok(false);
    };
    let p = poly_ops::combine(
        poly_ops::mul(p1.clone(), &a2.nat_abs().to_int()),
        poly_ops::mul(p2.clone(), &a1.nat_abs().to_int()),
    );
    if poly_satisfied_le(g, p.clone())? != LBool::False {
        trace(g, CLS_LIA_CONFLICT.get(), |_| Ok(m!("not resolved")))?;
        return Ok(false);
    }
    let k = gcd_coeffs_prime(&p);
    let c = if k == Nat::small(1) {
        le_cnstr(p, LeCnstrProof::combine(c1, c2))
    } else {
        le_cnstr(
            poly_ops::div(&k.to_int(), p),
            LeCnstrProof::combine_div_coeffs(c1, c2, k.to_int()),
        )
    };
    trace(g, CLS_CONFLICT.get(), |g| {
        let pp = le_pp(g, c.clone())?;
        Ok(m!("resolved: ", pp))
    })?;
    le_cnstr::assert(g, c)?;
    Ok(true)
}

/// `resolveCooperUnary pred`: the conflict of a one-variable Cooper predicate, without a split.
pub fn resolve_cooper_unary(m: &mut SearchM<'_>, pred: CooperSplitPred) -> Res<bool> {
    let Some(c3) = pred.c3_q().get().cloned() else {
        return Ok(false);
    };
    let unary = |p: &Poly, k: Option<i64>| -> Option<(Int, Int)> {
        let PolyView::Add { k: c, p: rest, .. } = p.view() else {
            return None;
        };
        if let Some(k) = k
            && *c != int(k)
        {
            return None;
        }
        let PolyView::Num { k: e } = rest.view() else {
            return None;
        };
        Some((c.clone(), e.clone()))
    };
    let Some((_, a)) = unary(pred.c1().p(), Some(-1)) else {
        return Ok(false);
    };
    let Some((_, b)) = unary(pred.c2().p(), Some(1)) else {
        return Ok(false);
    };
    let Some((c, e)) = unary(c3.p(), None) else {
        return Ok(false);
    };
    let d = c3.d().clone();
    let r = crate::grind::arith::util::gcd_ext(&c, &d);
    if *r.fst() != int(1) {
        return Ok(false);
    }
    let alpha = r.snd().fst().clone();
    let t = alpha.neg().mul(&e).emod(&d);
    if !(b.neg() < poly_ops_cdiv(&a.sub(&t), &d).mul(&d).add(&t)) {
        return Ok(false);
    }
    let g = goal(m);
    set_inconsistent(
        g,
        UnsatProof::cooper(pred.c1().clone(), pred.c2().clone(), c3),
    )?;
    Ok(true)
}

/// `resolveCooperPred pred`: a Cooper case split on `pred`, first case asserted.
pub fn resolve_cooper_pred(m: &mut SearchM<'_>, pred: CooperSplitPred) -> Res<()> {
    let n = crate::grind::arith::cutsat::util::cooper_num_cases(&pred);
    {
        let g = goal(m);
        let (p2, n2) = (pred.clone(), n.clone());
        trace(g, CLS_CONFLICT.get(), |g| {
            let pp = cooper_pp(g, p2)?;
            Ok(m!("[", of_text(&n2.to_string()), "]: ", pp))
        })?;
    }
    if resolve_cooper_unary(m, pred.clone())? {
        return Ok(());
    }
    if n > *config(goal(m)).lia_reorder_cases() {
        let PolyView::Add { v: x, .. } = pred.c1().p().view() else {
            le_throw_unexpected(goal(m), pred.c1().clone())?;
            unreachable!("throwUnexpected returned");
        };
        let x = x.clone();
        if super::search_m::request_reorder(m, &x)? {
            return Ok(());
        }
    }
    let fvar_id = mk_case(
        m,
        CaseKind::cooper(
            pred.clone(),
            LArray::from_vec(Vec::new()),
            FVarIdSet::empty(),
        ),
    )?;
    let k = n.sub(&Nat::small(1));
    cooper_split_assert(
        goal(m),
        CooperSplit::mk(pred, k, CooperSplitProof::dec(fvar_id)),
    )
}

fn lead_abs(c: &LeCnstr) -> Nat {
    poly_ops::lead_coeff(c.p()).nat_abs()
}

/// `resolveCooper c₁ c₂`.
pub fn resolve_cooper(m: &mut SearchM<'_>, c1: LeCnstr, c2: LeCnstr) -> Res<()> {
    let left = lead_abs(&c1) < lead_abs(&c2);
    resolve_cooper_pred(m, CooperSplitPred::mk(left, c1, c2, LOption::none()))
}

/// `resolveCooperDvd c₁ c₂ c₃`.
pub fn resolve_cooper_dvd(m: &mut SearchM<'_>, c1: LeCnstr, c2: LeCnstr, c3: DvdCnstr) -> Res<()> {
    let left = lead_abs(&c1) < lead_abs(&c2);
    resolve_cooper_pred(m, CooperSplitPred::mk(left, c1, c2, LOption::some(c3)))
}

type DiseqSplits = PersistentHashMap<Poly, FVarId>;

/// `DiseqCnstr.split c`: the case `p + 1 ≤ 0` of `p ≠ 0` (its decision variable reused when the
/// split was made before).
pub fn diseq_split(m: &mut SearchM<'_>, c: DiseqCnstr) -> Res<LeCnstr> {
    let existing = {
        let g = goal(m);
        let s = get(g)?;
        crate::data::data::persistent_hash_map::find_q(
            slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY
                .get()
                .clone(),
            crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN
                .get()
                .clone(),
            DiseqSplits::cast_ref(s.diseq_splits()),
            c.p().clone(),
        )
        .get()
        .cloned()
    };
    let fvar_id = match existing {
        Some(fvar_id) => {
            let g = goal(m);
            let f2 = fvar_id.clone();
            trace(g, CLS_SPLIT.get(), |g| {
                let pp = diseq_pp(g, c.clone())?;
                Ok(m!(pp, ", reusing ", f2.name().clone()))
            })?;
            fvar_id
        }
        None => {
            let fvar_id = mk_case(m, CaseKind::diseq(c.clone()))?;
            let g = goal(m);
            let f2 = fvar_id.clone();
            trace(g, CLS_SPLIT.get(), |g| {
                let pp = diseq_pp(g, c.clone())?;
                Ok(m!(pp, ", ", f2.name().clone()))
            })?;
            let (p, f3) = (c.p().clone(), fvar_id.clone());
            modify(g, move |s| {
                let m2 = crate::data::data::persistent_hash_map::insert(
                    slean_init::lean_globals::init::data::int::linear::INST_B_EQ_POLY.get().clone(),
                    crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::INST_HASHABLE_POLY_LEAN.get().clone(),
                    DiseqSplits::from_obj(s.diseq_splits().clone()),
                    p,
                    f3,
                );
                s.with_diseq_splits(m2.into_obj())
            });
            fvar_id
        }
    };
    let p2 = poly_ops::add_const(c.p().clone(), &int(1));
    Ok(le_cnstr(p2, LeCnstrProof::dec(fvar_id)))
}

/// `resolveCooperDiseq c₁ c₂ c₃?`.
pub fn resolve_cooper_diseq(
    m: &mut SearchM<'_>,
    c1: DiseqCnstr,
    c2: LeCnstr,
    c3: LOption<DvdCnstr>,
) -> Res<()> {
    let c1 = if poly_ops::lead_coeff(c1.p()) > int(0) {
        diseq_cnstr(
            poly_ops::mul(c1.p().clone(), &int(-1)),
            DiseqCnstrProof::neg(c1),
        )
    } else {
        c1
    };
    let c1 = diseq_split(m, c1)?;
    if resolve_real_lower_upper_conflict(goal(m), c1.clone(), c2.clone())? {
        return Ok(());
    }
    match c3.get().cloned() {
        Some(c3) => resolve_cooper_dvd(m, c1, c2, c3),
        None => resolve_cooper(m, c1, c2),
    }
}

/// `resolveRatDiseq c₁ c`.
pub fn resolve_rat_diseq(m: &mut SearchM<'_>, c1: LeCnstr, c: DiseqCnstr) -> Res<()> {
    let c = if poly_ops::lead_coeff(c.p()) < int(0) {
        diseq_cnstr(
            poly_ops::mul(c.p().clone(), &int(-1)),
            DiseqCnstrProof::neg(c),
        )
    } else {
        c
    };
    let c2 = diseq_split(m, c)?;
    let b = resolve_real_lower_upper_conflict(goal(m), c1, c2)?;
    if !b {
        panic_m::<()>(&format!(
            "PANIC at Lean.Meta.Grind.Arith.Cutsat.resolveRatDiseq {MODULE}:423:2: assertion violation: b\n\n"
        ))?;
    }
    Ok(())
}

/// `processVar x`: `x` assigned from its bounds, divisibility and disequality constraints, or a
/// conflict resolved.
pub fn process_var(m: &mut SearchM<'_>, x: &Nat) -> Res<()> {
    let g = goal(m);
    if eliminated(g, x)? {
        trace(g, CLS_SEARCH.get(), |g| {
            let v = get_var(g, x)?;
            Ok(m!("eliminated: ", v))
        })?;
        return skip_assignment(g, x);
    }
    let dvd = at(
        PersistentArray::<LOption<DvdCnstr>>::cast_ref(get(g)?.dvds()),
        idx(x),
    );
    let no_solution = || DvdSolution::mk(int(1), int(0));
    let dvd_sol = match dvd.get().cloned() {
        Some(c) => {
            let r = dvd_get_solutions(m, c.clone())?;
            match r.view() {
                DvdSolutionResultView::Found { s } => s.clone(),
                DvdSolutionResultView::Skip => no_solution(),
                DvdSolutionResultView::Unsat => {
                    let approx = is_approx(m)?;
                    let precise = m.inner_mut().with_state(|s| s.precise());
                    if approx && !precise {
                        // Some variable was assigned a value that ignores one of its constraints,
                        // so the resolvent may already be present and resolving would not make
                        // progress. The `.int` search handles the conflict.
                        no_solution()
                    } else {
                        let g = goal(m);
                        trace(g, CLS_SEARCH.get(), |g| {
                            let pp = dvd_pp(g, c.clone())?;
                            Ok(m!("dvd conflict: ", pp))
                        })?;
                        return resolve_dvd_conflict(g, c);
                    }
                }
            }
        }
        None => no_solution(),
    };
    let lower = get_best_lower_q(m, x)?.get().cloned();
    let upper = get_best_upper_q(m, x)?.get().cloned();
    let diseq_vals = get_diseq_values(m, x)?;
    let g = goal(m);
    match (lower, upper) {
        (None, None) => {
            let v = dvd_solution_ge_avoiding(&dvd_sol, int(0), &diseq_vals);
            set_assignment(g, x, rat_of(&v))
        }
        (Some(lo), None) => {
            let lower = rat::ceil(lo.val().clone());
            let v = dvd_solution_ge_avoiding(&dvd_sol, lower.clone(), &diseq_vals);
            trace(g, CLS_SEARCH.get(), |g| {
                let e = get_var(g, x)?;
                Ok(m!(
                    int_msg(&lower),
                    " ≤ ",
                    crate::grind::arith::util::quote_if_arith_term(e),
                    " := ",
                    int_msg(&v)
                ))
            })?;
            set_assignment(g, x, rat_of(&v))
        }
        (None, Some(up)) => {
            let upper = rat::floor(up.val().clone());
            let v = dvd_solution_le_avoiding(&dvd_sol, upper.clone(), &diseq_vals);
            trace(g, CLS_SEARCH.get(), |g| {
                let e = get_var(g, x)?;
                Ok(m!(
                    crate::grind::arith::util::quote_if_arith_term(e),
                    " := ",
                    int_msg(&v),
                    " ≤ ",
                    int_msg(&upper)
                ))
            })?;
            set_assignment(g, x, rat_of(&v))
        }
        (Some(lo), Some(up)) => {
            let (lower, upper) = (lo.val().clone(), up.val().clone());
            let (c1, c2) = (lo.c().clone(), up.c().clone());
            let lc = rat::ceil(lower.clone());
            let uf = rat::floor(upper.clone());
            trace(g, CLS_SEARCH.get(), |g| {
                let e = get_var(g, x)?;
                Ok(m!(
                    rat_msg(&lower),
                    " ≤ ",
                    int_msg(&lc),
                    " ≤ ",
                    crate::grind::arith::util::quote_if_arith_term(e),
                    " ≤ ",
                    int_msg(&uf),
                    " ≤ ",
                    rat_msg(&upper)
                ))
            })?;
            if rat_lt(&upper, &lower) {
                // Prefer the explanation that does not depend on decisions.
                let (c1, c2) = if rat_lt(up.val0(), lo.val0()) {
                    (lo.c0().clone(), up.c0().clone())
                } else {
                    (c1, c2)
                };
                if !resolve_real_lower_upper_conflict(g, c1, c2)? {
                    return throw_error(
                        g,
                        m!("`grind` internal error, conflict resolution failed"),
                    );
                }
                return Ok(());
            }
            if lc > uf {
                if resolve_real_lower_upper_conflict(g, lo.c0().clone(), up.c0().clone())? {
                    return Ok(());
                }
                if resolve_real_lower_upper_conflict(goal(m), c1.clone(), c2.clone())? {
                    // Resolved conflict using "real" shadow.
                    return Ok(());
                }
                if !is_approx(m)? {
                    return resolve_cooper(m, c1, c2);
                }
            }
            let r = find_int_val(&dvd_sol, &lc, &uf, &diseq_vals);
            if let FindIntValResultView::Found { val } = r.view() {
                return set_assignment(goal(m), x, rat_of(val));
            }
            if is_approx(m)? {
                set_imprecise(m)?;
                let g = goal(m);
                if rat_lt(&lower, &upper) {
                    let v = find_rat_val(lower, upper, &diseq_vals);
                    return set_assignment(g, x, v);
                }
                if let Some(c) = find_rat_diseq_q(&lower, &diseq_vals).get().cloned() {
                    return resolve_rat_diseq(m, c1, c);
                }
                return set_assignment(goal(m), x, lower);
            }
            match r.view() {
                FindIntValResultView::Dvd => {
                    let Some(dvd) = dvd.get().cloned() else {
                        return panic_m(
                            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                        );
                    };
                    resolve_cooper_dvd(m, c1, c2, dvd)
                }
                FindIntValResultView::Diseq { c } => {
                    resolve_cooper_diseq(m, c.clone(), c2, dvd.clone())
                }
                _ => panic_m(&format!(
                    "PANIC at Lean.Meta.Grind.Arith.Cutsat.processVar {MODULE}:509:13: unreachable code has been reached"
                )),
            }
        }
    }
}

/// `hasAssignment`: every variable is assigned.
pub fn has_assignment(g: &mut GoalM<'_>) -> Res<bool> {
    let s = get(g)?;
    Ok(PersistentArrayExt::size(vars(&s))
        == PersistentArrayExt::size(Assignment::cast_ref(s.assignment())))
}

/// `restoreState saved` (private): the cutsat state `saved` of a case split, keeping the variables
/// created after it was saved (by `EqCnstr.elimNonUnit` or nonlinear propagation) as inactive
/// variables, and keeping `natToIntMap` and `natDef` (their constraints are asserted again when
/// their variables are reactivated).
fn restore_state(m: &mut SearchM<'_>, saved: State) {
    use crate::data::data::persistent_array::rightpad;
    modify(goal(m), move |s| {
        let r = saved
            .clone()
            .with_nat_to_int_map(s.nat_to_int_map().clone())
            .with_nat_def(s.nat_def().clone());
        let n = PersistentArrayApi::size(vars(&s)).clone();
        if PersistentArrayApi::size(vars(&saved)) == &n {
            // No variable was created after `saved`.
            return r;
        }
        let dvds = rightpad(
            &n,
            LOption::<DvdCnstr>::none(),
            PersistentArray::<LOption<DvdCnstr>>::cast_ref(saved.dvds()).clone(),
        );
        let lowers = rightpad(
            &n,
            PersistentArray::<LeCnstr>::empty(),
            Bounds::cast_ref(saved.lowers()).clone(),
        );
        let uppers = rightpad(
            &n,
            PersistentArray::<LeCnstr>::empty(),
            Bounds::cast_ref(saved.uppers()).clone(),
        );
        let diseqs = rightpad(
            &n,
            PersistentArray::<DiseqCnstr>::empty(),
            Diseqs::cast_ref(saved.diseqs()).clone(),
        );
        let occurs = rightpad(
            &n,
            TreeSet::<Nat>::empty(),
            PersistentArray::<TreeSet<Nat>>::cast_ref(saved.occurs()).clone(),
        );
        let elim_eqs = rightpad(&n, LOption::<EqCnstr>::none(), elim_eqs(&saved).clone());
        let active = rightpad(
            &n,
            Boxed::new(false),
            PersistentArray::<Boxed<bool>>::cast_ref(saved.active()).clone(),
        );
        r.with_vars(s.vars().clone())
            .with_var_map(s.var_map().clone())
            .with_dvds(dvds.into_obj())
            .with_lowers(lowers.into_obj())
            .with_uppers(uppers.into_obj())
            .with_diseqs(diseqs.into_obj())
            .with_occurs(occurs.into_obj())
            .with_elim_eqs(elim_eqs.into_obj())
            .with_active(active.into_obj())
    });
}

/// `findCase decVars` (private): the last case of the stack whose decision variable the
/// conflict depends on (the cases above it popped).
pub fn find_case(m: &mut SearchM<'_>, dec_vars: &FVarIdSet) -> Res<Case> {
    loop {
        let cases = m
            .inner_mut()
            .with_state(|s| Cases::cast_ref(s.cases()).clone());
        let n = PersistentArrayExt::size(&cases);
        if n == 0 {
            panic_m::<()>(&format!(
                "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Search.0.Lean.Meta.Grind.Arith.Cutsat.findCase {MODULE}:545:4: assertion violation: numCases > 0\n    "
            ))?;
        }
        let case = at(&cases, n.saturating_sub(1));
        m.inner_mut().state().update(|s| {
            let c = crate::data::data::persistent_array::pop(::lean_obj::Value::from_obj(
                ::lean_obj::Value::into_obj(Cases::from_obj(s.cases().clone())),
            ));
            s.with_cases(c.into_obj())
        });
        if dec_vars.contains(fvar_cmp, case.fvar_id()) {
            return Ok(case);
        }
        let g = goal(m);
        let f = case.fvar_id().clone();
        trace(g, CLS_BACKTRACK.get(), |_| {
            Ok(m!("skipping ", f.name().clone()))
        })?;
    }
}

fn names_msg<'a>(ids: impl IntoIterator<Item = &'a FVarId>) -> MessageData {
    list_msg(ids.into_iter().map(|f| m!(f.name().clone())))
}

fn set_to_vec(s: &FVarIdSet) -> Vec<FVarId> {
    s.foldl(Vec::new(), |mut v, f| {
        v.push(f.clone());
        v
    })
}

/// `resolveConflict h`: the goal closed when the conflict depends on no decision, else the
/// decision stack backtracked to the conflict's last decision and its next case taken.
pub fn resolve_conflict(m: &mut SearchM<'_>, h: UnsatProof) -> Res<()> {
    {
        let cases = m
            .inner_mut()
            .with_state(|s| Cases::cast_ref(s.cases()).clone());
        let g = goal(m);
        trace(g, CLS_BACKTRACK.get(), |_| {
            let ids: Vec<FVarId> = cases.foldl(Vec::new(), |mut v, c| {
                v.push(c.fvar_id().clone());
                v
            });
            Ok(m!(
                "resolve conflict, decision stack: ",
                names_msg(ids.iter())
            ))
        })?;
    }
    let all_dec = m.inner_mut().with_state(|s| s.dec_vars().clone());
    let dec_vars = unsat_proof_collect_dec_vars_run(h.clone(), &all_dec);
    {
        let g = goal(m);
        let dv = set_to_vec(&dec_vars);
        trace(g, CLS_BACKTRACK.get(), |_| {
            Ok(m!("dec vars: ", names_msg(dv.iter())))
        })?;
    }
    if dec_vars.is_empty() {
        let g = goal(m);
        trace(g, CLS_BACKTRACK.get(), |g| {
            let pp = crate::grind::arith::cutsat::util::unsat_pp(g, h.clone())?;
            Ok(m!("close goal: ", pp))
        })?;
        let p = unsat_proof_to_expr_proof(g, h)?;
        crate::grind::types_misc::close_goal(g, p)?;
        return Ok(());
    }
    let c = find_case(m, &dec_vars)?;
    restore_state(m, c.saved().clone());
    {
        let g = goal(m);
        let f = c.fvar_id().clone();
        trace(g, CLS_BACKTRACK.get(), |_| {
            Ok(m!("backtracking ", f.name().clone()))
        })?;
    }
    let dec_vars = dec_vars.erase(fvar_cmp, c.fvar_id());
    match c.kind().view() {
        CaseKindView::Diseq { d: c1 } => {
            let dv = LArray::from_vec(set_to_vec(&dec_vars));
            let p2 = poly_ops::add_const(poly_ops::mul(c1.p().clone(), &int(-1)), &int(1));
            let c2 = le_cnstr(
                p2,
                LeCnstrProof::of_diseq_split(c1.clone(), c.fvar_id().clone(), h, dv),
            );
            let g = goal(m);
            trace(g, CLS_BACKTRACK.get(), |g| {
                let pp = le_pp(g, c2.clone())?;
                Ok(m!("resolved diseq split: ", pp))
            })?;
            le_cnstr::assert(g, c2)
        }
        CaseKindView::Cooper {
            s: pred,
            hs,
            dec_vars: dv2,
        } => {
            let merged = set_to_vec(dv2)
                .into_iter()
                .fold(dec_vars, |acc, f| acc.insert(fvar_cmp, f));
            let n = crate::grind::arith::cutsat::util::cooper_num_cases(pred);
            let mut hs_v: Vec<Prod<FVarId, UnsatProof>> = hs.iter().cloned().collect();
            hs_v.push(Prod::new(c.fvar_id().clone(), h));
            let hs = LArray::from_vec(hs_v);
            {
                let g = goal(m);
                let (p2, hs2) = (pred.clone(), hs.clone());
                trace(g, CLS_BACKTRACK.get(), |g| {
                    let pp = cooper_pp(g, p2)?;
                    let ids: Vec<FVarId> = hs2.iter().map(|p| p.fst().clone()).collect();
                    Ok(m!(
                        "cooper #",
                        of_text(&(hs2.len() + 1).to_string()),
                        ", ",
                        pp,
                        ", ",
                        names_msg(ids.iter())
                    ))
                })?;
            }
            let split = if Nat::small(hs.len() + 1) < n {
                let fvar_id = mk_case(m, CaseKind::cooper(pred.clone(), hs.clone(), merged))?;
                let k = n.sub(&Nat::small(hs.len())).sub(&Nat::small(1));
                CooperSplit::mk(pred.clone(), k, CooperSplitProof::dec(fvar_id))
            } else {
                let dv = LArray::from_vec(set_to_vec(&merged));
                let g = goal(m);
                let (p2, dv2) = (pred.clone(), dv.clone());
                trace(g, CLS_BACKTRACK.get(), |g| {
                    let pp = cooper_pp(g, p2)?;
                    Ok(m!(
                        "cooper last case, ",
                        pp,
                        ", dec vars: ",
                        names_msg(dv2.iter())
                    ))
                })?;
                CooperSplit::mk(pred.clone(), Nat::small(0), CooperSplitProof::last(hs, dv))
            };
            cooper_split_assert(goal(m), split)
        }
    }
}

/// `h.collectDecVars.run decVars`: the decisions `h` depends on, as an `FVarIdSet`.
fn unsat_proof_collect_dec_vars_run(h: UnsatProof, _dec_vars: &FVarIdSet) -> FVarIdSet {
    crate::grind::arith::cutsat::proof::unsat_proof_collect_dec_vars(&h)
        .into_iter()
        .fold(FVarIdSet::empty(), |s, x| s.insert(fvar_cmp, x))
}

/// `searchAssignmentMain` (private): the main search loop.
pub fn search_assignment_main(m: &mut SearchM<'_>) -> Res<()> {
    loop {
        let g = goal(m);
        trace(g, CLS_SEARCH.get(), |_| Ok(m!("main loop")))?;
        crate::env::core_m_ops::check_system(core(g), LString::new("cutsat"))?;
        if m.inner_mut()
            .with_state(|s| s.reorder_request_q().get().is_some())
        {
            return Ok(());
        }
        let g = goal(m);
        if has_assignment(g)? {
            return Ok(());
        }
        if crate::grind::goal_types::is_inconsistent(g)? {
            return Ok(());
        }
        if let Some(c) = get(g)?.conflict_q().get().cloned() {
            resolve_conflict(m, c)?;
            // Resolving a conflict is a step too: the next case of a Cooper or disequality split
            // may be refuted as soon as it is asserted. Only below a decision, whose reset discards
            // a pending `conflict?` with the cases; at level zero the next iteration resolves it.
            let below = m
                .inner_mut()
                .with_state(|s| PersistentArrayExt::size(Cases::cast_ref(s.cases())) != 0);
            if below && super::search_m::check_max_steps(m)? {
                let g = goal(m);
                trace(g, CLS_SEARCH.get(), |_| {
                    Ok(m!("search interrupted, maximum number of steps reached"))
                })?;
                set_imprecise(m)?;
                return Ok(());
            }
        } else if super::search_m::check_max_steps(m)? {
            let g = goal(m);
            trace(g, CLS_SEARCH.get(), |_| {
                Ok(m!("search interrupted, maximum number of steps reached"))
            })?;
            set_imprecise(m)?;
            return Ok(());
        } else {
            let g = goal(m);
            let x = Nat::small(PersistentArrayExt::size(&assignment(g)?));
            trace(g, CLS_SEARCH.get(), |g| {
                let v = get_var(g, &x)?;
                let a: Vec<Rat> = assignment(g)?.foldl(Vec::new(), |mut v, r| {
                    v.push(r.clone());
                    v
                });
                Ok(m!(
                    "next var: ",
                    v,
                    ", ",
                    of_text(&x.to_string()),
                    ", ",
                    list_msg(a.iter().map(rat_msg))
                ))
            })?;
            process_var(m, &x)?;
        }
    }
}

<<<<<<< branch
/// `resetDecisionStack` (private): the cutsat state of the first decision restored
/// (`restoreState`), the assignment kept.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Search.0.Lean.Meta.Grind.Arith.Cutsat.resetDecisionStack", boxed, red_arg(x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
||||||| base
/// `resetDecisionStack` (private): the cutsat state of the first decision, the assignment kept.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Search.0.Lean.Meta.Grind.Arith.Cutsat.resetDecisionStack", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
=======
/// `resetDecisionStack` (private): the cutsat state of the first decision, the assignment kept.
>>>>>>> main
pub fn reset_decision_stack(m: &mut SearchM<'_>) -> Res<()> {
    let cases = m
        .inner_mut()
        .with_state(|s| Cases::cast_ref(s.cases()).clone());
    if PersistentArrayExt::size(&cases) == 0 {
        return Ok(());
    }
    let assignment = get(goal(m))?.assignment().clone();
    restore_state(m, at(&cases, 0).saved().clone());
    modify(goal(m), move |s| s.with_assignment(assignment));
    Ok(())
}

/// `traceActiveCnstrs` (private).
pub fn trace_active_cnstrs(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(g, CLS_CNSTRS.get()) {
        return Ok(());
    }
    let s = get(g)?;
    let n = PersistentArrayExt::size(vars(&s));
    for x in 0..n {
        let xn = Nat::small(x);
        if eliminated(g, &xn)? {
            continue;
        }
        if let Some(dvd) = at(PersistentArray::<LOption<DvdCnstr>>::cast_ref(s.dvds()), x)
            .get()
            .cloned()
        {
            trace(g, CLS_CNSTRS.get(), |g| dvd_pp(g, dvd))?;
        }
        for css in [s.lowers(), s.uppers()] {
            let cs = at(Bounds::cast_ref(css), x);
            let cs: Vec<LeCnstr> = cs.foldl(Vec::new(), |mut v, c| {
                v.push(c.clone());
                v
            });
            for c in cs {
                trace(g, CLS_CNSTRS.get(), |g| le_pp(g, c))?;
            }
        }
        let cs = at(Diseqs::cast_ref(s.diseqs()), x);
        let cs: Vec<DiseqCnstr> = cs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        });
        for c in cs {
            trace(g, CLS_CNSTRS.get(), |g| diseq_pp(g, c))?;
        }
    }
    Ok(())
}

/// `searchAssignment`: a rational model first; when it is imprecise and `qlia` is off, an integer
/// model with Cooper resolution; then the eliminated variables.
pub fn search_assignment(g: &mut GoalM<'_>) -> Res<()> {
    let precise = search_q_lia_assignment(g)?;
    if crate::grind::goal_types::is_inconsistent(g)? {
        return Ok(());
    }
    if !config(g).qlia() && !precise {
        trace(g, CLS_SEARCH.get(), |_| {
            Ok(m!("restart using Cooper resolution"))
        })?;
        modify(g, |s| s.with_assignment(Assignment::empty().into_obj()));
        search_lia_assignment(g)?;
        trace(g, CLS_SEARCH.get(), |g| {
            let b = crate::grind::goal_types::is_inconsistent(g)?;
            Ok(m!(
                "after search int model, inconsistent: ",
                of_text(if b { "true" } else { "false" })
            ))
        })?;
        if crate::grind::goal_types::is_inconsistent(g)? {
            return Ok(());
        }
    }
    if !has_assignment(g)? {
        return Ok(());
    }
    assign_elim_vars(g)
}

/// `check`: an assignment searched for when there is none (and the `liaSteps` threshold was not
/// reached), under `profileitM "grind cutsat"`; whether a search ran.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.check", boxed)]
pub fn check(g: &mut GoalM<'_>) -> Res<bool> {
    crate::grind::handles::profileit_goal(g, "grind cutsat", |g| {
        use lean_types::init::grind::config::ConfigApi;
        use lean_types::lean::meta::tactic::grind::arith::cutsat::types::StateApi;
        if has_assignment(g)? {
            return Ok(lean_types::Boxed::new(false));
        }
        let steps = crate::grind::arith::cutsat::util::get(g)?.steps().clone();
        if &steps >= crate::grind::handles::config(g).lia_steps() {
            return Ok(lean_types::Boxed::new(false));
        }
        search_assignment(g)?;
        Ok(lean_types::Boxed::new(true))
    })
    .map(|b| b.get())
}

/// `({} : Search.State)`: no cases, precise, no decision variables, no steps, no reordering
/// request.
fn empty_search_state() -> lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::State {
    use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::{State, StateApi as _};
    use slean_rt::containers::TreeSetExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    State::mk(
        lean_types::lean::data::persistent_array::PersistentArray::<lean_obj::Obj>::empty()
            .into_obj(),
        true,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        lean_obj::Nat::small(0),
        LOption::none(),
    )
}

/// `searchQLiaAssignment` (private): the search with rational assignments (`.rat`) from the empty
/// search state, its precision, then the decision stack reset and the steps saved.
pub fn search_q_lia_assignment(g: &mut GoalM<'_>) -> Res<bool> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::StateApi as _;
    let (r, _) = lean_obj::monad::StateLayer::run(empty_search_state(), g.reborrow(), |sl| {
        let mut m = lean_obj::monad::ScalarReaderLayer::new(0u8, sl.reborrow());
        search_assignment_main(&mut m)?;
        let precise = m.inner().with_state(|s| s.precise());
        reset_decision_stack(&mut m)?;
        super::search_m::save_steps(&mut m)?;
        Ok(precise)
    });
    r
}

/// `searchLiaAssignment` (private): the active constraints traced around the variable reordering,
<<<<<<< branch
/// then the search with integer assignments (`.int`, Cooper splits) from the empty search state,
/// restarted after reordering the variables whenever it requests it (`requestReorder`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Search.0.Lean.Meta.Grind.Arith.Cutsat.searchLiaAssignment",
    boxed
)]
||||||| base
/// then the search with integer assignments (`.int`, Cooper splits) from the empty search state.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Search.0.Lean.Meta.Grind.Arith.Cutsat.searchLiaAssignment",
    boxed
)]
=======
/// then the search with integer assignments (`.int`, Cooper splits) from the empty search state.
>>>>>>> main
pub fn search_lia_assignment(g: &mut GoalM<'_>) -> Res<()> {
    use lean_obj::monad::MonadHandle as _;
    trace_active_cnstrs(g)?;
    super::reorder_vars::reorder_vars(g, false)?;
    trace_active_cnstrs(g)?;
    loop {
        let (r, _) = lean_obj::monad::StateLayer::run(empty_search_state(), g.reborrow(), |sl| {
            let mut m = lean_obj::monad::ScalarReaderLayer::new(1u8, sl.reborrow());
            search_assignment_main(&mut m)?;
            reset_decision_stack(&mut m)?;
            super::search_m::save_steps(&mut m)?;
            super::search_m::save_reorder_request(&mut m)
        });
        if !r? {
            return Ok(());
        }
        trace(g, CLS_SEARCH.get(), |g| {
            let n = get(g)?.num_reorder_requests().clone();
            Ok(m!(
                "restart after reordering request #",
                of_text(&n.to_string())
            ))
        })?;
        modify(g, |s| s.with_assignment(Assignment::empty().into_obj()));
        super::reorder_vars::reorder_vars(g, true)?;
        trace_active_cnstrs(g)?;
    }
}

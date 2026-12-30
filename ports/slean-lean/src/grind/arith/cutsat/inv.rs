//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's state invariants, checked by
//! `assert!`. A violation prints Lean's panic message (the compiled code's literal) and throws
//! the default exception, as the panic's `default` action does.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use super::known::{Dvd, Eqn};
use super::store::read;
use super::util::{elim_eq, get, get_occurs_of, inconsistent, nat_cmp, var_map, vars};
use crate::data::panic::persistent_expr;
use crate::grind::handles::{Res, panic_goal};
use lean_obj::{Nat, Value};
use lean_types::Boxed;
use lean_types::init::data::int::linear::Poly as LPoly;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::meta::sym::expr_ptr::ExprPtrApi;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::LeCnstr;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::linear::Poly;
use slean_base::number::{Integer, Natural};
use slean_init::arith::init::data::int::linear::block;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv";

/// `assert! c` at `decl`'s `line:col`, with the assertion's reprinted source `msg`.
fn check(g: &mut GoalM<'_>, c: bool, decl: &str, line: u32, col: u32, msg: &str) -> Res<()> {
    if c {
        return Ok(());
    }
    let report = format!("PANIC at {decl} {MODULE}:{line}:{col}: assertion violation: {msg}");
    panic_goal(g, &report)
}

fn unreachable<T>(g: &mut GoalM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    let report =
        format!("PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached");
    panic_goal(g, &report)
}

/// `Poly.checkNoElimVars p`.
fn check_no_elim_vars(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    for (_, x) in p.terms() {
        let elim = elim_eq(g, x)?.is_some();
        check(
            g,
            !elim,
            "Int.Internal.Linear.Poly.checkNoElimVars",
            23,
            2,
            "!( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.3889168869._hygCtx._hyg.33.0 )\n  ",
        )?;
    }
    Ok(())
}

/// `Poly.checkNoElimVars`' entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.checkNoElimVars", boxed)]
pub fn poly_check_no_elim_vars(g: &mut GoalM<'_>, p: &LPoly) -> Res<()> {
    check_no_elim_vars(g, &block(p))
}

/// `Poly.checkOccs p`: the leading variable occurs in every other variable's occurrences.
fn check_occs(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    let Some((_, y, rest)) = p.split() else {
        return Ok(());
    };
    let y = Nat::from(y);
    for (_, x) in rest {
        let occs = get_occurs_of(g, &Nat::from(x))?;
        check(
            g,
            occs.contains(nat_cmp, &y),
            "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.0.Int.Internal.Linear.Poly.checkOccs.go",
            30,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.990649928._hygCtx._hyg.65.0 ).contains y\n    ",
        )?;
    }
    Ok(())
}

/// `Poly.checkCnstrOf p x`: a stored constraint of `x`.
fn check_cnstr_of(g: &mut GoalM<'_>, p: &Poly, x: &Natural) -> Res<()> {
    const DECL: &str = "Int.Internal.Linear.Poly.checkCnstrOf";
    check(g, p.is_sorted(), DECL, 35, 2, "p.isSorted\n  ")?;
    check(g, p.check_coeffs(), DECL, 36, 2, "p.checkCoeffs\n  ")?;
    if !inconsistent(g)? {
        check_no_elim_vars(g, p)?;
        check_occs(g, p)?;
    }
    let Some((_, y, _)) = p.split() else {
        return unreachable(g, DECL, 40, 24);
    };
    check(g, x == y, DECL, 41, 2, "x == y\n\n")
}

/// `Poly.checkCnstrOf`'s entry.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.checkCnstrOf", boxed)]
pub fn poly_check_cnstr_of(g: &mut GoalM<'_>, p: &LPoly, x: &Nat) -> Res<()> {
    check_cnstr_of(g, &block(p), &x.into())
}

/// `checkLeCnstrs css isLower`, of the polynomials in `css`.
fn check_bounds(g: &mut GoalM<'_>, css: &[Vec<Poly>], is_lower: bool) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkLeCnstrs";
    for (x, cs) in css.iter().enumerate() {
        for p in cs {
            check_cnstr_of(g, p, &x.into())?;
            let Some((a, ..)) = p.split() else {
                return unreachable(g, DECL, 48, 30);
            };
            let ok = is_lower == a.is_below_zero();
            check(g, ok, DECL, 49, 6, "isLower == (a < 0)\n    ")?;
        }
    }
    Ok(())
}

/// `checkLowers`, or `checkUppers`.
fn check_le(g: &mut GoalM<'_>, lower: bool, decl: &str, line: u32, msg: &str) -> Res<()> {
    let css: Vec<Vec<Poly>> = read(g, |s| {
        let lists = s.bounds(lower).lists();
        lists
            .map(|cs| cs.iter().map(|c| c.p.clone()).collect())
            .collect()
    })?;
    let size = read(g, |s| s.bounds(lower).size())?;
    let ok = size == *PersistentArrayExt::size(vars(&get(g)?));
    check(g, ok, decl, line, 2, msg)?;
    check_bounds(g, &css, lower)
}

/// `checkLowers`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkLowers", boxed)]
pub fn check_lowers(g: &mut GoalM<'_>) -> Res<()> {
    let decl = "Lean.Meta.Grind.Arith.Cutsat.checkLowers";
    check_le(g, true, decl, 55, "s.lowers.size == s.vars.size\n  ")
}

/// `checkUppers`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkUppers", boxed)]
pub fn check_uppers(g: &mut GoalM<'_>) -> Res<()> {
    let decl = "Lean.Meta.Grind.Arith.Cutsat.checkUppers";
    check_le(g, false, decl, 60, "s.uppers.size == s.vars.size\n  ")
}

/// `checkDvds`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkDvds", boxed)]
pub fn check_dvds(g: &mut GoalM<'_>) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkDvds";
    let size = read(g, |s| s.dvds.size())?;
    let ok = *PersistentArrayExt::size(vars(&get(g)?)) == size;
    check(g, ok, DECL, 65, 2, "s.vars.size == s.dvds.size\n  ")?;
    let dvds: Vec<_> = read(g, |s| s.dvds.iter().map(Option::<&Dvd>::cloned).collect())?;
    for (x, c) in dvds.iter().enumerate() {
        if let Some(c) = c {
            check_cnstr_of(g, &c.p, &x.into())?;
            check(g, c.d > Integer::ONE, DECL, 70, 6, "c.d > 1\n    ")?;
        }
    }
    Ok(())
}

/// `checkVars`: `varMap` and `vars` agree.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkVars", boxed)]
pub fn check_vars(g: &mut GoalM<'_>) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkVars";
    let s = get(g)?;
    let vs = vars(&s);
    let entries: Vec<(lean_types::lean::expr::Expr, Nat)> =
        // order: whether each is right
        var_map(&s).foldl_in_any_order(Vec::new(), |mut v, k, x| {
            v.push((k.expr().clone(), x.clone()));
            v
        });
    let mut num = 0usize;
    for (expr, var) in entries {
        if var < *PersistentArrayExt::size(vs) {
            let expr2 = persistent_expr(vs, &var);
            check(
                g,
                expr.ptr_eq(&expr2),
                DECL,
                79,
                6,
                "isSameExpr expr expr'\n    ",
            )?;
        } else {
            return unreachable(g, DECL, 81, 6);
        }
        num += 1;
    }
    check(
        g,
        *PersistentArrayExt::size(vs) == Nat::small(num),
        DECL,
        83,
        2,
        "s.vars.size == num\n  ",
    )?;
    let active = PersistentArray::<Boxed<bool>>::cast_ref(s.active());
    let ok = PersistentArrayExt::size(active) == PersistentArrayExt::size(vs);
    check(g, ok, DECL, 84, 2, "s.active.size == s.vars.size\n\n")
}

/// `checkElimEqs`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkElimEqs", boxed)]
pub fn check_elim_eqs(g: &mut GoalM<'_>) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkElimEqs";
    let s = get(g)?;
    let ok = read(g, |s| s.elims.size())? == *PersistentArrayExt::size(vars(&s));
    check(g, ok, DECL, 88, 2, "s.elimEqs.size == s.vars.size\n  ")?;
    let eqs: Vec<_> = read(g, |s| s.elims.iter().map(Option::<&Eqn>::cloned).collect())?;
    let stack = s.elim_stack().clone();
    for (x, c) in eqs.iter().enumerate() {
        if let Some(c) = c {
            let p = &c.p;
            check(g, p.is_sorted(), DECL, 92, 6, "c.p.isSorted\n      ")?;
            check(g, p.check_coeffs(), DECL, 93, 6, "c.p.checkCoeffs\n      ")?;
            let on_stack = stack.iter().any(|y| *y == Nat::small(x));
            check(g, on_stack, DECL, 94, 6, "s.elimStack.contains x\n      ")?;
            let has_x = !p.coeff(&x.into()).is_zero();
            check(g, has_x, DECL, 95, 6, "c.p.coeff x != 0\n    ")?;
        }
    }
    Ok(())
}

/// `checkElimStack`: every variable on the elimination stack is eliminated.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkElimStack", boxed)]
pub fn check_elim_stack(g: &mut GoalM<'_>) -> Res<()> {
    let stack = get(g)?.elim_stack().clone();
    for x in stack.iter() {
        let elim = elim_eq(g, &x.into())?.is_some();
        check(
            g,
            elim,
            "Lean.Meta.Grind.Arith.Cutsat.checkElimStack",
            100,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.109525974._hygCtx._hyg.26.0 )\n\n",
        )?;
    }
    Ok(())
}

/// `checkDiseqCnstrs`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkDiseqCnstrs", boxed)]
pub fn check_diseq_cnstrs(g: &mut GoalM<'_>) -> Res<()> {
    let css: Vec<Vec<Poly>> = read(g, |s| {
        let lists = s.diseqs.lists();
        lists
            .map(|cs| cs.iter().map(|c| c.p.clone()).collect())
            .collect()
    })?;
    let ok = *PersistentArrayExt::size(vars(&get(g)?)) == read(g, |s| s.diseqs.size())?;
    check(
        g,
        ok,
        "Lean.Meta.Grind.Arith.Cutsat.checkDiseqCnstrs",
        104,
        2,
        "s.vars.size == s.diseqs.size\n  ",
    )?;
    for (x, cs) in css.iter().enumerate() {
        for p in cs {
            check_cnstr_of(g, p, &x.into())?;
        }
    }
    Ok(())
}

/// `checkInvariants`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkInvariants", boxed)]
pub fn check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    check_vars(g)?;
    check_dvds(g)?;
    check_lowers(g)?;
    check_uppers(g)?;
    check_elim_eqs(g)?;
    check_elim_stack(g)?;
    check_diseq_cnstrs(g)
}

/// `checkLeCnstrs`' entry.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkLeCnstrs", boxed)]
pub fn entry_check_le_cnstrs(g: &mut GoalM<'_>, css: &lean_obj::Obj, is_lower: bool) -> Res<()> {
    let css = PersistentArray::<PersistentArray<LeCnstr>>::cast_ref(css);
    let css: Vec<Vec<Poly>> = css.foldl(Vec::new(), |mut all, cs| {
        all.push(cs.foldl(Vec::new(), |mut all, c| {
            all.push(block(c.p()));
            all
        }));
        all
    });
    check_bounds(g, &css, is_lower)
}

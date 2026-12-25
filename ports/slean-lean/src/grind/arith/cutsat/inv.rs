//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's state invariants, checked by
//! `assert!`. A violation prints Lean's panic message (the compiled code's literal) and throws
//! the default exception, as the panic's `default` action does.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use super::util::{
    at, elim_eqs, eliminated, get, get_occurs_of, idx, inconsistent, nat_cmp, poly_is_sorted,
    var_map, vars,
};
use crate::grind::handles::{Res, panic_goal};
use lean_obj::{Int, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::data::int::linear::{Poly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::meta::sym::expr_ptr::ExprPtrApi;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{DiseqCnstr, DvdCnstr, LeCnstr};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_init::arith::init::data::int::linear as poly_ops;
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

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `Poly.checkCoeffs p`: no coefficient is `0`.
pub fn poly_check_coeffs(p: &Poly) -> bool {
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Num { .. } => return true,
            PolyView::Add { k, p: rest, .. } => {
                if *k == int(0) {
                    return false;
                }
                p = rest;
            }
        }
    }
}

/// `Poly.checkNoElimVars p`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.checkNoElimVars", boxed)]
pub fn poly_check_no_elim_vars(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    let mut p = p;
    while let PolyView::Add { v: x, p: rest, .. } = p.view() {
        let elim = eliminated(g, x)?;
        check(
            g,
            !elim,
            "Int.Internal.Linear.Poly.checkNoElimVars",
            23,
            2,
            "!( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.3889168869._hygCtx._hyg.33.0 )\n  ",
        )?;
        p = rest;
    }
    Ok(())
}

/// `Poly.checkOccs p`: the leading variable occurs in every other variable's occurrences.
pub fn poly_check_occs(g: &mut GoalM<'_>, p: &Poly) -> Res<()> {
    let PolyView::Add { v: y, p: rest, .. } = p.view() else {
        return Ok(());
    };
    let mut q = rest;
    while let PolyView::Add { v: x, p: rest, .. } = q.view() {
        let occs = get_occurs_of(g, x)?;
        check(
            g,
            occs.contains(nat_cmp, y),
            "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.0.Int.Internal.Linear.Poly.checkOccs.go",
            30,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.990649928._hygCtx._hyg.65.0 ).contains y\n    ",
        )?;
        q = rest;
    }
    Ok(())
}

/// `Poly.checkCnstrOf p x`: a stored constraint of `x`.
#[lean_obj::lean_export("Int.Internal.Linear.Poly.checkCnstrOf", boxed)]
pub fn poly_check_cnstr_of(g: &mut GoalM<'_>, p: &Poly, x: &Nat) -> Res<()> {
    const DECL: &str = "Int.Internal.Linear.Poly.checkCnstrOf";
    check(g, poly_is_sorted(p), DECL, 35, 2, "p.isSorted\n  ")?;
    check(g, poly_check_coeffs(p), DECL, 36, 2, "p.checkCoeffs\n  ")?;
    if !inconsistent(g)? {
        poly_check_no_elim_vars(g, p)?;
        poly_check_occs(g, p)?;
    }
    let PolyView::Add { v: y, .. } = p.view() else {
        return unreachable(g, DECL, 40, 24);
    };
    check(g, x == y, DECL, 41, 2, "x == y\n\n")
}

/// `checkLeCnstrs css isLower`.
pub fn check_le_cnstrs(
    g: &mut GoalM<'_>,
    css: &PersistentArray<PersistentArray<LeCnstr>>,
    is_lower: bool,
) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkLeCnstrs";
    let all: Vec<PersistentArray<LeCnstr>> = css.foldl(Vec::new(), |mut v, cs| {
        v.push(cs.clone());
        v
    });
    for (x, cs) in all.iter().enumerate() {
        let x = Nat::small(x);
        let cs: Vec<LeCnstr> = cs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        });
        for c in cs {
            poly_check_cnstr_of(g, c.p(), &x)?;
            let PolyView::Add { k: a, .. } = c.p().view() else {
                return unreachable(g, DECL, 48, 30);
            };
            check(
                g,
                is_lower == (*a < int(0)),
                DECL,
                49,
                6,
                "isLower == (a < 0)\n    ",
            )?;
        }
    }
    Ok(())
}

type Bounds = PersistentArray<PersistentArray<LeCnstr>>;

/// `checkLowers`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkLowers", boxed)]
pub fn check_lowers(g: &mut GoalM<'_>) -> Res<()> {
    let s = get(g)?;
    let lowers = Bounds::cast_ref(s.lowers()).clone();
    check(
        g,
        PersistentArrayExt::size(&lowers) == PersistentArrayExt::size(vars(&s)),
        "Lean.Meta.Grind.Arith.Cutsat.checkLowers",
        55,
        2,
        "s.lowers.size == s.vars.size\n  ",
    )?;
    check_le_cnstrs(g, &lowers, true)
}

/// `checkUppers`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkUppers", boxed)]
pub fn check_uppers(g: &mut GoalM<'_>) -> Res<()> {
    let s = get(g)?;
    let uppers = Bounds::cast_ref(s.uppers()).clone();
    check(
        g,
        PersistentArrayExt::size(&uppers) == PersistentArrayExt::size(vars(&s)),
        "Lean.Meta.Grind.Arith.Cutsat.checkUppers",
        60,
        2,
        "s.uppers.size == s.vars.size\n  ",
    )?;
    check_le_cnstrs(g, &uppers, false)
}

/// `checkDvds`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkDvds", boxed)]
pub fn check_dvds(g: &mut GoalM<'_>) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkDvds";
    let s = get(g)?;
    let dvds = PersistentArray::<LOption<DvdCnstr>>::cast_ref(s.dvds()).clone();
    check(
        g,
        PersistentArrayExt::size(vars(&s)) == PersistentArrayExt::size(&dvds),
        DECL,
        65,
        2,
        "s.vars.size == s.dvds.size\n  ",
    )?;
    let all: Vec<LOption<DvdCnstr>> = dvds.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    for (x, c) in all.iter().enumerate() {
        if let Some(c) = c.get() {
            poly_check_cnstr_of(g, c.p(), &Nat::small(x))?;
            check(g, *c.d() > int(1), DECL, 70, 6, "c.d > 1\n    ")?;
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
        var_map(&s).foldl(Vec::new(), |mut v, k, x| {
            v.push((k.expr().clone(), x.clone()));
            v
        });
    let mut num = 0usize;
    for (expr, var) in entries {
        if var < *PersistentArrayExt::size(vs) {
            let expr2 = at(&vs, idx(&var));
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
    check(
        g,
        PersistentArrayExt::size(PersistentArray::<lean_types::Boxed<bool>>::cast_ref(
            s.active(),
        )) == PersistentArrayExt::size(vs),
        DECL,
        84,
        2,
        "s.active.size == s.vars.size\n\n",
    )
}

/// `checkElimEqs`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkElimEqs", boxed)]
pub fn check_elim_eqs(g: &mut GoalM<'_>) -> Res<()> {
    const DECL: &str = "Lean.Meta.Grind.Arith.Cutsat.checkElimEqs";
    let s = get(g)?;
    let eqs = elim_eqs(&s).clone();
    check(
        g,
        PersistentArrayExt::size(&eqs) == PersistentArrayExt::size(vars(&s)),
        DECL,
        88,
        2,
        "s.elimEqs.size == s.vars.size\n  ",
    )?;
    let stack = s.elim_stack().clone();
    let all: Vec<LOption<lean_types::lean::meta::tactic::grind::arith::cutsat::types::EqCnstr>> =
        eqs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        });
    for (x, c) in all.iter().enumerate() {
        if let Some(c) = c.get() {
            let x = Nat::small(x);
            check(
                g,
                poly_is_sorted(c.p()),
                DECL,
                92,
                6,
                "c.p.isSorted\n      ",
            )?;
            check(
                g,
                poly_check_coeffs(c.p()),
                DECL,
                93,
                6,
                "c.p.checkCoeffs\n      ",
            )?;
            check(
                g,
                stack.iter().any(|y| *y == x),
                DECL,
                94,
                6,
                "s.elimStack.contains x\n      ",
            )?;
            check(
                g,
                poly_ops::coeff(c.p(), &x) != int(0),
                DECL,
                95,
                6,
                "c.p.coeff x != 0\n    ",
            )?;
        }
    }
    Ok(())
}

/// `checkElimStack`: every variable on the elimination stack is eliminated.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkElimStack", boxed)]
pub fn check_elim_stack(g: &mut GoalM<'_>) -> Res<()> {
    let stack = get(g)?.elim_stack().clone();
    for x in stack.iter() {
        let elim = eliminated(g, x)?;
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
    let s = get(g)?;
    let diseqs = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()).clone();
    check(
        g,
        PersistentArrayExt::size(vars(&s)) == PersistentArrayExt::size(&diseqs),
        "Lean.Meta.Grind.Arith.Cutsat.checkDiseqCnstrs",
        104,
        2,
        "s.vars.size == s.diseqs.size\n  ",
    )?;
    let all: Vec<PersistentArray<DiseqCnstr>> = diseqs.foldl(Vec::new(), |mut v, cs| {
        v.push(cs.clone());
        v
    });
    for (x, cs) in all.iter().enumerate() {
        let x = Nat::small(x);
        let cs: Vec<DiseqCnstr> = cs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        });
        for c in cs {
            poly_check_cnstr_of(g, c.p(), &x)?;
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

/// `checkLeCnstrs`'s C entry signature (the array of arrays as an object).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkLeCnstrs", boxed)]
pub fn entry_check_le_cnstrs(g: &mut GoalM<'_>, css: &lean_obj::Obj, is_lower: bool) -> Res<()> {
    check_le_cnstrs(g, Bounds::cast_ref(css), is_lower)
}

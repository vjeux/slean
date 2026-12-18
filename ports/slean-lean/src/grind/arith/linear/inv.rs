//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's state invariants, checked by
//! `assert!` when `grind.debug` is on. A violation prints Lean's panic message (the compiled
//! code's literal) and throws the default exception, as the panic's `default` action does.

use super::linear_m::{
    eliminated, get_occurs_of, get_prime, get_struct, get_struct_id, inconsistent, run,
};
use crate::grind::handles::{Res, panic_m};
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ordered::linarith::{Poly, PolyView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, DiseqCnstrApi, IneqCnstr, IneqCnstrApi, StateApi, StructApi,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Linear.Inv";
const PRIV: &str = "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.0.";

/// `assert! c` in `decl` at `line:col`, with the assertion's reprinted source `msg`.
fn check(c: bool, decl: &str, line: u32, col: u32, msg: &str) -> Res<()> {
    if c {
        Ok(())
    } else {
        panic_m(&format!(
            "PANIC at {decl} {MODULE}:{line}:{col}: assertion violation: {msg}"
        ))
    }
}

fn unreachable<T>(decl: &str, line: u32, col: u32) -> Res<T> {
    panic_m(&format!(
        "PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached"
    ))
}

fn priv_decl(name: &str) -> String {
    format!("{PRIV}{name}")
}

/// `Lean.Grind.Linarith.Poly.isSorted p`: the variables in decreasing order.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.0.Lean.Grind.Linarith.Poly.isSorted",
    boxed
)]
pub fn poly_is_sorted(p: &Poly) -> bool {
    let mut prev: Option<&Nat> = None;
    let mut p = p;
    while let PolyView::Add { v: y, p: rest, .. } = p.view() {
        if let Some(x) = prev {
            if !(x > y) {
                return false;
            }
        }
        prev = Some(y);
        p = rest;
    }
    true
}

/// `Lean.Grind.Linarith.Poly.checkCoeffs p`: no coefficient is `0`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.0.Lean.Grind.Linarith.Poly.checkCoeffs",
    boxed
)]
pub fn poly_check_coeffs(p: &Poly) -> bool {
    let zero = Int::from_i64(0);
    let mut p = p;
    while let PolyView::Add { k, p: rest, .. } = p.view() {
        if *k == zero {
            return false;
        }
        p = rest;
    }
    true
}

/// `Poly.checkOccs p`: the leading variable occurs in every other variable's occurrences.
fn poly_check_occs(m: &mut LinearM<'_>, p: &Poly) -> Res<()> {
    let PolyView::Add { v: y, p: rest, .. } = p.view() else {
        return Ok(());
    };
    let decl = priv_decl("Lean.Grind.Linarith.Poly.checkOccs.go");
    let mut p = rest;
    while let PolyView::Add { v: x, p: rest, .. } = p.view() {
        let occs: TreeSet<Nat> = get_occurs_of(m, x)?;
        check(
            occs.contains(|a, b| a.cmp(b), y),
            &decl,
            32,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.2982430543._hygCtx._hyg.65.0 ).contains y\n    ",
        )?;
        p = rest;
    }
    Ok(())
}

/// `Poly.checkNoElimVars p`.
fn poly_check_no_elim_vars(m: &mut LinearM<'_>, p: &Poly) -> Res<()> {
    let decl = priv_decl("Lean.Grind.Linarith.Poly.checkNoElimVars");
    let mut p = p;
    while let PolyView::Add { v: x, p: rest, .. } = p.view() {
        let elim = eliminated(m, x)?;
        check(
            !elim,
            &decl,
            38,
            2,
            "!( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.341169003._hygCtx._hyg.33.0 )\n  ",
        )?;
        p = rest;
    }
    Ok(())
}

/// `Poly.checkCnstrOf p x`: a constraint of `x` is normalized with leading variable `x`.
fn poly_check_cnstr_of(m: &mut LinearM<'_>, p: &Poly, x: &Nat) -> Res<()> {
    let decl = priv_decl("Lean.Grind.Linarith.Poly.checkCnstrOf");
    check(poly_is_sorted(p), &decl, 42, 2, "p.isSorted\n  ")?;
    check(poly_check_coeffs(p), &decl, 43, 2, "p.checkCoeffs\n  ")?;
    if !inconsistent(m)? {
        poly_check_no_elim_vars(m, p)?;
        poly_check_occs(m, p)?;
    }
    let PolyView::Add { v: y, .. } = p.view() else {
        return unreachable(&decl, 48, 24);
    };
    check(x == y, &decl, 49, 2, "x == y\n\n")
}

fn parray_items<T: Value + Clone>(a: &PersistentArray<T>) -> Vec<T> {
    a.foldl(Vec::new(), |mut v, x| {
        v.push(x.clone());
        v
    })
}

/// `checkLeCnstrs css isLower`.
fn check_le_cnstrs(
    m: &mut LinearM<'_>,
    css: &PersistentArray<PersistentArray<IneqCnstr>>,
    is_lower: bool,
) -> Res<()> {
    let decl = priv_decl("Lean.Meta.Grind.Arith.Linear.checkLeCnstrs");
    for (x, cs) in parray_items(css).iter().enumerate() {
        let x = Nat::small(x);
        for c in parray_items(cs) {
            poly_check_cnstr_of(m, c.p(), &x)?;
            let PolyView::Add { k: a, .. } = c.p().view() else {
                return unreachable(&decl, 56, 30);
            };
            check(
                is_lower == (*a < Int::from_i64(0)),
                &decl,
                57,
                6,
                "isLower == (a < 0)\n    ",
            )?;
        }
    }
    Ok(())
}

type Bounds = PersistentArray<PersistentArray<IneqCnstr>>;

/// `checkLowers`.
fn check_lowers(m: &mut LinearM<'_>) -> Res<()> {
    let s = get_struct(m)?;
    let lowers = Bounds::cast_ref(s.lowers());
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    check(
        PersistentArrayExt::size(lowers) == PersistentArrayExt::size(vars),
        &priv_decl("Lean.Meta.Grind.Arith.Linear.checkLowers"),
        63,
        2,
        "s.lowers.size == s.vars.size\n  ",
    )?;
    check_le_cnstrs(m, lowers, true)
}

/// `checkUppers`.
fn check_uppers(m: &mut LinearM<'_>) -> Res<()> {
    let s = get_struct(m)?;
    let uppers = Bounds::cast_ref(s.uppers());
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    check(
        PersistentArrayExt::size(uppers) == PersistentArrayExt::size(vars),
        &priv_decl("Lean.Meta.Grind.Arith.Linear.checkUppers"),
        68,
        2,
        "s.uppers.size == s.vars.size\n  ",
    )?;
    check_le_cnstrs(m, uppers, false)
}

/// `checkDiseqCnstrs`.
fn check_diseq_cnstrs(m: &mut LinearM<'_>) -> Res<()> {
    let s = get_struct(m)?;
    let diseqs = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs());
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    check(
        PersistentArrayExt::size(vars) == PersistentArrayExt::size(diseqs),
        &priv_decl("Lean.Meta.Grind.Arith.Linear.checkDiseqCnstrs"),
        73,
        2,
        "s.vars.size == s.diseqs.size\n  ",
    )?;
    for (x, cs) in parray_items(diseqs).iter().enumerate() {
        let x = Nat::small(x);
        for c in parray_items(cs) {
            poly_check_cnstr_of(m, c.p(), &x)?;
        }
    }
    Ok(())
}

/// `checkVars`: `varMap` and `vars` agree.
fn check_vars(m: &mut LinearM<'_>) -> Res<()> {
    let decl = priv_decl("Lean.Meta.Grind.Arith.Linear.checkVars");
    let s = get_struct(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    let entries: Vec<(Expr, Nat)> = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map()).foldl(
        Vec::new(),
        |mut v, k, x| {
            v.push((k.expr().clone(), x.clone()));
            v
        },
    );
    let mut num = 0usize;
    for (expr, var) in entries {
        match var
            .to_small()
            .filter(|&i| i < PersistentArrayExt::size(vars))
        {
            Some(i) => {
                let expr2 = vars.get(i).cloned().unwrap_or_else(|| expr.clone());
                check(
                    expr.as_obj().ptr_eq(expr2.as_obj()),
                    &decl,
                    87,
                    6,
                    "isSameExpr expr expr'\n    ",
                )?;
            }
            None => return unreachable(&decl, 89, 6),
        }
        num += 1;
    }
    check(
        PersistentArrayExt::size(vars) == num,
        &decl,
        91,
        2,
        "s.vars.size == num\n\n",
    )
}

/// `checkStructInvs`.
fn check_struct_invs(m: &mut LinearM<'_>) -> Res<()> {
    check_vars(m)?;
    check_lowers(m)?;
    check_uppers(m)?;
    check_diseq_cnstrs(m)
}

/// `checkInvariants`: every structure's invariants, when `grind.debug` is on.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.checkInvariants", boxed)]
pub fn check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::types_misc::is_debug_enabled(g.inner_mut())? {
        return Ok(());
    }
    let n = get_prime(g)?.structs().len();
    for struct_id in 0..n {
        run(g, Nat::small(struct_id), |m| {
            let id = get_struct_id(m)?;
            check(
                id == Nat::small(struct_id),
                "Lean.Meta.Grind.Arith.Linear.checkInvariants",
                103,
                6,
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.3119225764._hygCtx._hyg.60.0 ) == structId\n      ",
            )?;
            check_struct_invs(m)
        })?;
    }
    Ok(())
}

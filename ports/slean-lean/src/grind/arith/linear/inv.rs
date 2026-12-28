//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Inv.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's state invariants, checked by
//! `assert!` when `grind.debug` is on. A violation prints Lean's panic message (the compiled
//! code's literal) and throws the default exception, as the panic's `default` action does.

use super::linear_m::{
    eliminated, get_occurs_of, get_prime, get_struct, get_struct_id, inconsistent, run,
};
use super::store;
use crate::grind::handles::{Res, panic_goal};
use lean_obj::{Nat, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{StateApi, StructApi};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM};
use slean_base::linarith::Poly;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Linear.Inv";
const PRIV: &str = "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.0.";

/// `assert! c` in `decl` at `line:col`, with the assertion's reprinted source `msg`.
fn check(m: &mut LinearM<'_>, c: bool, decl: &str, line: u32, col: u32, msg: &str) -> Res<()> {
    if c {
        return Ok(());
    }
    let report = format!("PANIC at {decl} {MODULE}:{line}:{col}: assertion violation: {msg}");
    panic_goal(m.inner_mut(), &report)
}

fn unreachable<T>(m: &mut LinearM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    let report =
        format!("PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached");
    panic_goal(m.inner_mut(), &report)
}

fn priv_decl(name: &str) -> String {
    format!("{PRIV}{name}")
}

/// `p.checkOccs`: the leading variable occurs in every other variable's occurrences.
fn check_occs(m: &mut LinearM<'_>, p: &Poly) -> Res<()> {
    let Some((_, y, rest)) = p.split() else {
        return Ok(());
    };
    let (y, decl) = (
        Nat::from(y),
        priv_decl("Lean.Grind.Linarith.Poly.checkOccs.go"),
    );
    for (_, x) in rest {
        let occs: TreeSet<Nat> = get_occurs_of(m, &Nat::from(x))?;
        check(
            m,
            occs.contains(|a, b| a.cmp(b), &y),
            &decl,
            32,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.2982430543._hygCtx._hyg.65.0 ).contains y\n    ",
        )?;
    }
    Ok(())
}

/// `p.checkNoElimVars`.
fn check_no_elim_vars(m: &mut LinearM<'_>, p: &Poly) -> Res<()> {
    let decl = priv_decl("Lean.Grind.Linarith.Poly.checkNoElimVars");
    for (_, x) in p.terms() {
        let elim = eliminated(m, &Nat::from(x))?;
        check(
            m,
            !elim,
            &decl,
            38,
            2,
            "!( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Linear.Inv.341169003._hygCtx._hyg.33.0 )\n  ",
        )?;
    }
    Ok(())
}

/// `p.checkCnstrOf x`: a constraint of `x` is normalized with leading variable `x`. (Whether its coefficient is below 0.)
fn check_cnstr_of(m: &mut LinearM<'_>, p: &Poly, x: usize) -> Res<bool> {
    let decl = priv_decl("Lean.Grind.Linarith.Poly.checkCnstrOf");
    check(m, p.is_sorted(), &decl, 42, 2, "p.isSorted\n  ")?;
    check(m, p.check_coeffs(), &decl, 43, 2, "p.checkCoeffs\n  ")?;
    if !inconsistent(m)? {
        check_no_elim_vars(m, p)?;
        check_occs(m, p)?;
    }
    let Some((a, y, _)) = p.split() else {
        return unreachable(m, &decl, 48, 24);
    };
    check(m, *y == x.into(), &decl, 49, 2, "x == y\n\n")?;
    Ok(a.is_below_zero())
}

/// `checkLowers`, `checkUppers`.
fn check_bounds(m: &mut LinearM<'_>, lower: bool) -> Res<()> {
    let (name, line, msg) = match lower {
        true => ("Lowers", 63, "s.lowers.size == s.vars.size\n  "),
        false => ("Uppers", 68, "s.uppers.size == s.vars.size\n  "),
    };
    let n = store::read(m, |c| c.bounds(lower).size())?;
    let vars = vars_size(m)?;
    let decl = priv_decl(&format!("Lean.Meta.Grind.Arith.Linear.check{name}"));
    check(m, n == vars, &decl, line, 2, msg)?;
    let decl = priv_decl("Lean.Meta.Grind.Arith.Linear.checkLeCnstrs");
    let all: Vec<_> = store::read(m, |c| c.bounds(lower).lists().cloned().collect())?;
    for (x, cs) in all.iter().enumerate() {
        for c in cs.iter() {
            let is_lower = check_cnstr_of(m, &c.p, x)?;
            check(
                m,
                lower == is_lower,
                &decl,
                57,
                6,
                "isLower == (a < 0)\n    ",
            )?;
        }
    }
    Ok(())
}

fn vars_size(m: &mut LinearM<'_>) -> Res<Nat> {
    let s = get_struct(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    Ok(PersistentArrayExt::size(vars).clone())
}

/// `checkDiseqCnstrs`.
fn check_diseq_cnstrs(m: &mut LinearM<'_>) -> Res<()> {
    let n = store::read(m, |c| c.diseqs.size())?;
    let vars = vars_size(m)?;
    check(
        m,
        vars == n,
        &priv_decl("Lean.Meta.Grind.Arith.Linear.checkDiseqCnstrs"),
        73,
        2,
        "s.vars.size == s.diseqs.size\n  ",
    )?;
    let all: Vec<_> = store::read(m, |c| c.diseqs.lists().cloned().collect())?;
    for (x, cs) in all.iter().enumerate() {
        for c in cs.iter() {
            check_cnstr_of(m, &c.p, x)?;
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
        let default = crate::data::vocab::expr_consts::inst_inhabited_expr;
        match crate::data::data::persistent_array::get_elem_q(vars, &var, default) {
            Some(expr2) => {
                check(
                    m,
                    expr.as_obj().ptr_eq(expr2.as_obj()),
                    &decl,
                    87,
                    6,
                    "isSameExpr expr expr'\n    ",
                )?;
            }
            None => return unreachable(m, &decl, 89, 6),
        }
        num += 1;
    }
    check(
        m,
        *PersistentArrayExt::size(vars) == Nat::small(num),
        &decl,
        91,
        2,
        "s.vars.size == num\n\n",
    )
}

/// `checkStructInvs`.
fn check_struct_invs(m: &mut LinearM<'_>) -> Res<()> {
    check_vars(m)?;
    check_bounds(m, true)?;
    check_bounds(m, false)?;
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
                m,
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

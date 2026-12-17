//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Beta.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `f args = lam args` for the lambdas in `f`'s equivalence class.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::grind::handles::{Res, get_enode, grind, meta, trace_goal};
use crate::grind::meta_calls::mk_eq;
use crate::m;
use crate::name;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, ENode, SplitSource};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    CLS_BETA = "grind.beta",
}

/// `foldEqc e init f`: `f` over `e`'s equivalence class, starting at `e`.
pub fn fold_eqc<A>(
    g: &mut GoalM<'_>,
    e: &Expr,
    init: A,
    mut f: impl FnMut(&mut GoalM<'_>, &ENode, A) -> Res<A>,
) -> Res<A> {
    let mut curr = e.clone();
    let mut r = init;
    loop {
        let n = get_enode(g, curr)?;
        r = f(g, &n, r)?;
        if n.next().ptr_eq(e) {
            return Ok(r);
        }
        curr = n.next().clone();
    }
}

/// `getEqcLambdas root`: the lambdas of `root`'s equivalence class.
#[lean_obj::lean_export("Lean.Meta.Grind.getEqcLambdas", boxed)]
pub fn get_eqc_lambdas(g: &mut GoalM<'_>, root: &ENode) -> Res<LArray<Expr>> {
    if !root.has_lambdas() {
        return Ok(LArray::from_vec(Vec::new()));
    }
    let lams = fold_eqc(g, root.self_(), Vec::new(), |_, n, mut lams| {
        if matches!(n.self_().view(), ExprView::Lam { .. }) {
            lams.push(n.self_().clone());
        }
        Ok(lams)
    })?;
    Ok(LArray::from_vec(lams))
}

/// `e.getAppFn`.
fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// `getFnRoots e`: the roots of the functions applied in `e`'s equivalence class.
#[lean_obj::lean_export("Lean.Meta.Grind.getFnRoots", boxed)]
pub fn get_fn_roots(g: &mut GoalM<'_>, e: Expr) -> Res<LArray<Expr>> {
    let fns = fold_eqc(g, &e, Vec::new(), |g, n, mut fns: Vec<Expr>| {
        let f = app_fn(n.self_()).clone();
        let root = crate::grind::goal_types::get_root_q(g, &f)?
            .get()
            .cloned()
            .unwrap_or(f);
        if !fns.iter().any(|x| x.ptr_eq(&root)) {
            fns.push(root);
        }
        Ok(fns)
    })?;
    Ok(LArray::from_vec(fns))
}

/// `propagateBetaEqs lams f args`: `f args = lam args` for each `lam` (stopping at the
/// generation bound).
pub fn propagate_beta_eqs(
    g: &mut GoalM<'_>,
    lams: &LArray<Expr>,
    f: Expr,
    args: &LArray<Expr>,
) -> Res<()> {
    if args.is_empty() {
        return Ok(());
    }
    for lam in lams.iter() {
        let rhs = crate::data::vocab::expr2::beta(lam.clone(), args.clone());
        if matches!(rhs.view(), ExprView::Lam { .. }) {
            continue;
        }
        let gl = crate::grind::goal_types::get_generation(g, lam)?;
        let gf = crate::grind::goal_types::get_generation(g, &f)?;
        let mut generation = if gl > gf { gl } else { gf };
        for arg in args.iter() {
            let ga = crate::grind::goal_types::get_generation(g, arg)?;
            if ga > generation {
                generation = ga;
            }
        }
        let generation = generation.add(&Nat::small(1));
        if generation >= crate::grind::grind_m::get_max_generation(grind(g))? {
            return Ok(());
        }
        let lhs = args.iter().cloned().fold(f.clone(), Expr::app);
        if crate::grind::goal_types::has_same_type(meta(g), f.clone(), lam.clone())? {
            let mut h = crate::grind::proof::mk_eq_proof(g, f.clone(), lam.clone())?;
            for arg in args.iter() {
                h = crate::meta::app_builder::exports::mk_congr_fun(meta(g), h, arg.clone())?;
            }
            let eq = mk_eq(meta(g), lhs, rhs)?;
            trace_goal(g, CLS_BETA.get(), |_| {
                Ok(m!(eq.clone(), ", using ", lam.clone()))
            })?;
            crate::grind::goal_limits::add_new_raw_fact(
                g,
                h,
                eq,
                generation,
                SplitSource::beta(lam.clone()),
                EMatchDiagSource::other(),
            )?;
        }
    }
    Ok(())
}

/// `isPropagateBetaTarget e` (private): some prefix of `e`'s application has lambdas in its
/// class.
fn is_propagate_beta_target(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let ExprView::App { r#fn, .. } = e.view() else {
        return Ok(false);
    };
    let mut f = r#fn.clone();
    loop {
        if let Some(root) = crate::grind::goal_types::get_root_enode_q(g, &f)?.get()
            && root.has_lambdas()
        {
            return Ok(true);
        }
        let ExprView::App { r#fn, .. } = f.view() else {
            return Ok(false);
        };
        f = r#fn.clone();
    }
}

/// `propagateBetaForNewApp e`: beta-reduction for the lambdas of each prefix's class.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBetaForNewApp", boxed)]
pub fn propagate_beta_for_new_app(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !is_propagate_beta_target(g, &e)? {
        return Ok(());
    }
    let mut e = e;
    let mut args: Vec<Expr> = Vec::new();
    loop {
        if !args.is_empty()
            && let Some(root) = crate::grind::goal_types::get_root_enode_q(g, &e)?
                .get()
                .cloned()
            && root.has_lambdas()
        {
            let lams = get_eqc_lambdas(g, &root)?;
            let rev = LArray::from_vec(args.iter().rev().cloned().collect());
            propagate_beta_eqs(g, &lams, e.clone(), &rev)?;
        }
        let ExprView::App { r#fn, arg } = e.view() else {
            return Ok(());
        };
        let (f, a) = (r#fn.clone(), arg.clone());
        e = f;
        args.push(a);
    }
}

/// `propagateBetaEqs`'s C entry signature (`args` owned).
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBetaEqs", boxed)]
pub fn entry_propagate_beta_eqs(
    g: &mut GoalM<'_>,
    lams: &LArray<Expr>,
    f: Expr,
    args: LArray<Expr>,
) -> Res<()> {
    propagate_beta_eqs(g, lams, f, &args)
}

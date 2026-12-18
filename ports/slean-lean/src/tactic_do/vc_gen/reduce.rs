//! `Lean.Elab.Tactic.VCGen.Reduce` (`Lean/Elab/Tactic/VCGen/Reduce.lean`): the `SymM`-level
//! head-redex reducer `vcgen` uses throughout.

use super::handles::{meta_s, with_reducible_and_instances, with_reducible_s};
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::mk_app_rev_s;
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_s::beta_rev_s;
use crate::sym::sym_m::share_common_inc;
use crate::tactic_do::util::{get_app_args, get_app_fn};
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

/// `reduceProjAndUnfold? e`: `Meta.reduceProj?`, the projected field `Sym.unfoldReducible`d
/// when whnf reduced the structure.
pub fn reduce_proj_and_unfold_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::Proj {
        idx, r#struct: s, ..
    } = e.view()
    else {
        return Ok(None);
    };
    let s2 = m.whnf(s.clone())?;
    let f = crate::meta::whnf::exports::project_core_q(m, s2.clone(), idx)?;
    let Some(f) = f.get().cloned() else {
        return Ok(None);
    };
    if is_same_expr(s, &s2) {
        Ok(Some(f))
    } else {
        Ok(Some(crate::sym::sym_m::entry_unfold_reducible(m, f)?))
    }
}

/// `e.getAppRevArgs`.
pub fn get_app_rev_args(e: &Expr) -> Vec<Expr> {
    let mut v = get_app_args(e);
    v.reverse();
    v
}

/// `mkAppRev f revArgs`.
pub fn mk_app_rev(f: &Expr, rargs: &[Expr]) -> Expr {
    let mut e = f.clone();
    for a in rargs.iter().rev() {
        e = Expr::app(e, a.clone());
    }
    e
}

/// `reduceHead? e`: `e` with its head redexes (beta, iota at reducible transparency,
/// projections, projection functions, assigned metavariables) reduced until none is left; `none`
/// when none was.
pub fn reduce_head_q(s: &mut SymM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    with_reducible_s(s, |s| {
        let f = get_app_fn(e).clone();
        reduce_head_go(s, None, f, get_app_rev_args(e))
    })
}

/// `reduceHead?.go lastReduction f rargs`.
fn reduce_head_go(
    s: &mut SymM<'_>,
    mut last_reduction: Option<Expr>,
    mut f: Expr,
    mut rargs: Vec<Expr>,
) -> MetaResult<Option<Expr>> {
    loop {
        match f.view() {
            ExprView::Mdata { expr, .. } => {
                let e = expr.clone();
                f = e;
            }
            ExprView::App { r#fn, arg } => {
                rargs.push(arg.clone());
                let g = r#fn.clone();
                f = g;
            }
            ExprView::Lam { .. } => {
                if rargs.is_empty() {
                    return Ok(last_reduction);
                }
                let e2 = beta_rev_s(s, &f, &LArray::from_vec(rargs))?;
                f = get_app_fn(&e2).clone();
                rargs = get_app_rev_args(&e2);
                last_reduction = Some(e2);
            }
            ExprView::Const { decl_name, .. } => {
                let env = meta_s(s).env();
                if crate::core::proj_fns::is_projection_fn(env, decl_name.clone()) {
                    let app = mk_app_rev(&f, &rargs);
                    let Some(e2) = slean_meta_unfold_definition_q(meta_s(s), app)? else {
                        return Ok(last_reduction);
                    };
                    let e2 = share_common_inc(s, e2)?;
                    // intentional lastReduction! see the docstring
                    f = get_app_fn(&e2).clone();
                    rargs = get_app_rev_args(&e2);
                } else {
                    let app = mk_app_rev(&f, &rargs);
                    let r = crate::meta::whnf::exports::reduce_rec_matcher_q(meta_s(s), &app)?;
                    match r.get().cloned() {
                        Some(e2) => {
                            let e2 = share_common_inc(s, e2)?;
                            f = get_app_fn(&e2).clone();
                            rargs = get_app_rev_args(&e2);
                            last_reduction = Some(e2);
                        }
                        None => return Ok(last_reduction),
                    }
                }
            }
            ExprView::Proj { .. } => {
                let r =
                    with_reducible_and_instances(meta_s(s), |m| reduce_proj_and_unfold_q(m, &f))?;
                match r {
                    Some(f2) => {
                        let f2 = share_common_inc(s, f2)?;
                        let e2 = mk_app_rev_s(s, f2, &LArray::from_vec(rargs))?;
                        f = get_app_fn(&e2).clone();
                        rargs = get_app_rev_args(&e2);
                        last_reduction = Some(e2);
                    }
                    None => return Ok(last_reduction),
                }
            }
            ExprView::Mvar { mvar_id } => {
                // An assigned metavariable's value substituted, then beta-reduced.
                let Some(val) = meta_s(s).get_expr_mvar_assignment(mvar_id) else {
                    return Ok(last_reduction);
                };
                let val = crate::sym::sym_m::share_common(s, val)?;
                let e2 = beta_rev_s(s, &val, &LArray::from_vec(rargs))?;
                f = get_app_fn(&e2).clone();
                rargs = get_app_rev_args(&e2);
                last_reduction = Some(e2);
            }
            _ => return Ok(last_reduction),
        }
    }
}

/// `Meta.unfoldDefinition? e`.
fn slean_meta_unfold_definition_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Option<Expr>> {
    Ok(
        crate::meta::whnf::exports::unfold_definition_q(m, e, false)?
            .get()
            .cloned(),
    )
}

/// `reduceHead e`: `e` with its head redexes reduced.
pub fn reduce_head(s: &mut SymM<'_>, e: &Expr) -> MetaResult<Expr> {
    Ok(reduce_head_q(s, e)?.unwrap_or_else(|| e.clone()))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Reduce.0.Lean.Elab.Tactic.VCGen.reduceProjAndUnfold?",
        boxed
    )]
    pub fn reduce_proj_and_unfold_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::reduce_proj_and_unfold_q(
            m, &e,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.reduceHead?", boxed)]
    pub fn reduce_head_q(s: &mut SymM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::reduce_head_q(s, &e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.reduceHead", boxed)]
    pub fn reduce_head(s: &mut SymM<'_>, e: Expr) -> MetaResult<Expr> {
        super::reduce_head(s, &e)
    }

    #[allow(dead_code)]
    fn _unused(_: Nat) {}
}

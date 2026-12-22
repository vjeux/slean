//! `Lean.Elab.Tactic.VCGen.BinderName` (`Lean/Elab/Tactic/VCGen/BinderName.lean`): accessible names
//! from the program, through the `binderNameHint`s a specification states.

use super::handles::{meta_v, sym_v};
use super::reduce::reduce_head;
use super::util::{is_program_name, replace_target_def_eq_fast};
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::mk_app_n_s;
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s;
use crate::sym::instantiate_s::beta_rev_s;
use crate::tactic::calls;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{get_app_args, get_app_fn, has_macro_scopes, is_const_of};
use crate::tactic_do_name;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;

tactic_do_name! {
    PROD_MK = "Prod.mk",
    BINDER_NAME_HINT = "binderNameHint",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TRACE_VCGEN = "Elab.Tactic.Do.vcgen",
}

/// `stateMatcherAltNames? f`: the binder names of the matcher a state lambda applies to its own
/// argument.
fn state_matcher_alt_names_q(v: &mut VCGenM<'_>, f: &Expr) -> MetaResult<Vec<Name>> {
    let ExprView::Lam { body, .. } = f.view() else {
        return Ok(Vec::new());
    };
    let app = crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
        meta_v(v),
        body.clone(),
        false,
    )?;
    let Some(app) = app.get() else {
        return Ok(Vec::new());
    };
    let discrs = app.discrs();
    let ok = discrs.len() == 1
        && matches!(
            calls::cleanup_annotations(discrs.get(0).cloned().unwrap()).view(),
            ExprView::Bvar { de_bruijn_index } if de_bruijn_index.to_small() == Some(0)
        );
    if !ok {
        return Ok(Vec::new());
    }
    let Some(alt) = app.alts().get(0).cloned() else {
        return Ok(Vec::new());
    };
    let mut names = Vec::new();
    let mut alt = alt;
    while let ExprView::Lam {
        binder_name, body, ..
    } = alt.view()
    {
        names.push(binder_name.clone());
        let b = body.clone();
        alt = b;
    }
    Ok(names)
}

/// `hintNames binder`: the names a hint's binder argument carries.
fn hint_names(v: &mut VCGenM<'_>, binder: &Expr) -> MetaResult<Vec<Name>> {
    let mut binder = calls::cleanup_annotations(binder.clone());
    if !matches!(binder.view(), ExprView::Lam { .. }) {
        let b = instantiate_mvars_if_mvar_app_s(sym_v(v), binder)?;
        binder = calls::head_beta(calls::cleanup_annotations(b));
    }
    if let ExprView::Lam { binder_name, .. } = binder.view()
        && is_program_name(binder_name)
    {
        return Ok(vec![binder_name.clone()]);
    }
    state_matcher_alt_names_q(v, &binder)
}

/// `tupleLeaves e acc`: the components of the right-nested tuple `e`.
fn tuple_leaves(e: &Expr, mut acc: Vec<Expr>) -> Vec<Expr> {
    let mut e = e.clone();
    loop {
        match match_expr(&e, PROD_MK.get(), 4) {
            Some(args) => {
                acc.push(args[2].clone());
                e = args[3].clone();
            }
            None => {
                acc.push(e);
                return acc;
            }
        }
    }
}

/// `consumeBinderNameHintExpr goal e`: the variables the `binderNameHint`s at the head of `e` name
/// renamed, and the payload they wrap.
fn consume_binder_name_hint_expr(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    e: &Expr,
) -> MetaResult<Option<(MVarId, Expr)>> {
    if !is_const_of(get_app_fn(e), BINDER_NAME_HINT.get()) {
        return Ok(None);
    }
    let args = get_app_args(e);
    let n = args.len();
    if n < 6 {
        return Ok(None);
    }
    let leaves = tuple_leaves(&args[3], Vec::new());
    let names = hint_names(v, &args[4])?;
    let mut goal = goal.clone();
    if names.len() == leaves.len() {
        for (leaf, name) in leaves.iter().zip(names.iter()) {
            let ExprView::Fvar { fvar_id } = leaf.view() else {
                continue;
            };
            let decl = crate::meta::basic::MetaOps::get_fvar_local_decl(meta_v(v), leaf)?;
            let user_name = match decl.view() {
                LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
                    user_name.clone()
                }
                _ => unreachable!(),
            };
            if has_macro_scopes(&user_name) && is_program_name(name) {
                trace(meta_v(v), TRACE_VCGEN.get(), || {
                    m!(
                        "binder-name-hint: rename ",
                        Expr::fvar(fvar_id.clone()),
                        " to ",
                        name.clone()
                    )
                })?;
                goal = crate::tactic::meta::tactic::rename::rename(
                    meta_v(v),
                    &goal,
                    fvar_id,
                    name.clone(),
                )?;
            }
        }
    }
    let payload = args[5].clone();
    let stripped = if n == 6 {
        payload
    } else {
        let mut rev: Vec<Expr> = args[6..n].to_vec();
        rev.reverse();
        beta_rev_s(sym_v(v), &payload, &LArray::from_vec(rev))?
    };
    Ok(Some(
        consume_binder_name_hint_expr(v, &goal, &stripped)?.unwrap_or((goal, stripped)),
    ))
}

/// `consumeBinderNameHint? goal target`: the hints of the target, and of either side of
/// `pre ⊑ rhs`, consumed.
pub fn consume_binder_name_hint_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    if let Some((goal, stripped)) = consume_binder_name_hint_expr(v, goal, target)? {
        return Ok(Some(replace_target_def_eq_fast(
            meta_v(v),
            &goal,
            &stripped,
        )?));
    }
    let Some(args) = match_expr(target, PARTIAL_ORDER_REL.get(), 4) else {
        return Ok(None);
    };
    let (alpha, inst, pre, rhs) = (&args[0], &args[1], &args[2], &args[3]);
    let mut goal = goal.clone();
    let mut pre2 = pre.clone();
    let mut rhs2 = rhs.clone();
    if let Some((g, stripped)) = consume_binder_name_hint_expr(v, &goal, pre)? {
        goal = g;
        // The stripped hint exposes `inv pref suff (a, b)`; reduce it to the invariant's body.
        pre2 = reduce_head(sym_v(v), &stripped)?;
    }
    if let Some((g, stripped)) = consume_binder_name_hint_expr(v, &goal, rhs)? {
        goal = g;
        rhs2 = stripped;
    }
    if is_same_expr(pre, &pre2) && is_same_expr(rhs, &rhs2) {
        return Ok(None);
    }
    let target2 = mk_app_n_s(
        sym_v(v),
        get_app_fn(target).clone(),
        &LArray::from_vec(vec![alpha.clone(), inst.clone(), pre2, rhs2]),
    )?;
    Ok(Some(replace_target_def_eq_fast(
        meta_v(v),
        &goal,
        &target2,
    )?))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.BinderName.0.Lean.Elab.Tactic.VCGen.stateMatcherAltNames?",
        boxed
    )]
    pub fn state_matcher_alt_names_q(v: &mut VCGenM<'_>, f: Expr) -> MetaResult<LArray<Name>> {
        Ok(LArray::from_vec(super::state_matcher_alt_names_q(v, &f)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.BinderName.0.Lean.Elab.Tactic.VCGen.hintNames",
        boxed
    )]
    pub fn hint_names(v: &mut VCGenM<'_>, binder: Expr) -> MetaResult<LArray<Name>> {
        Ok(LArray::from_vec(super::hint_names(v, &binder)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.BinderName.0.Lean.Elab.Tactic.VCGen.tupleLeaves"
    )]
    pub fn tuple_leaves(e: Expr, acc: LArray<Expr>) -> LArray<Expr> {
        LArray::from_vec(super::tuple_leaves(&e, acc.iter().cloned().collect()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.BinderName.0.Lean.Elab.Tactic.VCGen.consumeBinderNameHintExpr",
        boxed
    )]
    pub fn consume_binder_name_hint_expr(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        e: Expr,
    ) -> MetaResult<LOption<lean_types::Prod<MVarId, Expr>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::consume_binder_name_hint_expr(v, &goal, &e)?
                .map(|(g, e)| lean_types::Prod::new(g, e)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.consumeBinderNameHint?", boxed)]
    pub fn consume_binder_name_hint_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::consume_binder_name_hint_q(
            v, &goal, &target,
        )?))
    }
}

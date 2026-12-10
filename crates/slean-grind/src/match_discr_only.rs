//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MatchDiscrOnly.lean`: the
//! `Grind.simpMatchDiscrsOnly` gadget (only a `match`'s discriminants are simplified): marking,
//! recognizing, the `reduceSimpMatchDiscrsOnly` simproc, and its erasure after preprocessing.
//!
//! Safe code over the `MetaM` / `MetaSimpM` handles and lean-types views; entries from export!.

use crate::handles::Res;
use lean_obj::LArray;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::simp::types::{Result as SResult, ResultApi, Step, StepApi};
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use slean_meta::expr_match::safe::app_args;

slean_sym::name! {
    SIMP_MATCH_DISCRS_ONLY = "Lean.Grind.simpMatchDiscrsOnly",
}

fn meta<'b, 'a>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut()
}

/// `markAsSimpMatchDiscrsOnly e`: `Grind.simpMatchDiscrsOnly e`.
pub fn mark_as_simp_match_discrs_only(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    lean_calls::lean::meta::app_builder::mk_app_m(
        m,
        SIMP_MATCH_DISCRS_ONLY.get().clone(),
        LArray::from_vec(vec![e]),
    )
}

/// `isSimpMatchDiscrsOnly e`.
pub fn is_simp_match_discrs_only(e: &Expr) -> bool {
    let mut f = e;
    let mut n = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        n += 1;
    }
    n == 2
        && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == SIMP_MATCH_DISCRS_ONLY.get())
}

/// `reduceSimpMatchDiscrsOnly` (the simproc on `Grind.simpMatchDiscrsOnly _`): the `match`'s
/// discriminants simplified, the result marked again.
pub fn reduce_simp_match_discrs_only(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    let d = slean_meta::offset::instantiate_mvars_if_mvar_app(meta(m), &e);
    let Some(args) = app_args(&d, SIMP_MATCH_DISCRS_ONLY.get(), 2) else {
        return Ok(Step::r#continue(LOption::none()));
    };
    let mt = args[1].clone();
    let done_e = |e: Expr| Step::done(SResult::mk(e, LOption::none(), true));
    let mut f = &mt;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(done_e(e));
    };
    let env = slean_core::rt::core_m::CoreOps::env(meta(m).inner_mut());
    let Some(info) = slean_meta::imports::get_matcher_info_q(&env, decl_name) else {
        return Ok(done_e(e));
    };
    if let Some(r) =
        lean_calls::lean::meta::tactic::simp::rewrite::simp_match_discrs_q(m, info, mt.clone())?
            .get()
    {
        let r = r.clone();
        let marked = mark_as_simp_match_discrs_only(meta(m), r.expr().clone())?;
        return Ok(Step::done(r.with_expr(marked)));
    }
    Ok(done_e(e))
}

/// Whether a subterm of `e` is a `Grind.simpMatchDiscrsOnly` application (`e.find?`), shared
/// subterms visited once.
fn has_simp_match_discrs_only(e: &Expr) -> bool {
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![e.clone()];
    while let Some(x) = stack.pop() {
        if !visited.insert(x.obj().addr()) {
            continue;
        }
        if is_simp_match_discrs_only(&x) {
            return true;
        }
        match x.view() {
            ExprView::App { r#fn, arg } => {
                stack.push(r#fn.clone());
                stack.push(arg.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(r#type.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// `eraseSimpMatchDiscrsOnly e`: the gadgets erased (by `Core.transform`), with the hint that the
/// result is equal (the gadget is not reducible).
pub fn erase_simp_match_discrs_only(m: &mut MetaM<'_>, e: Expr) -> Res<SResult> {
    use slean_meta::transform::{Step as TStep, core_transform};
    if !has_simp_match_discrs_only(&e) {
        return Ok(SResult::mk(e, LOption::none(), true));
    }
    let mut pre = |_: &mut lean_types::monad::CoreM<'_>, x: &Expr| -> Res<TStep> {
        Ok(match app_args(x, SIMP_MATCH_DISCRS_ONLY.get(), 2) {
            Some(a) => TStep::Continue(Some(a[1].clone())),
            None => TStep::Continue(Some(x.clone())),
        })
    };
    let mut post = |_: &mut lean_types::monad::CoreM<'_>, x: &Expr| -> Res<TStep> {
        Ok(TStep::Done(x.clone()))
    };
    let e2 = core_transform(m.inner_mut(), &e, &mut pre, &mut post)?;
    let refl = lean_calls::lean::meta::app_builder::mk_eq_refl(m, e2.clone())?;
    let eq = lean_calls::lean::meta::app_builder::mk_eq(m, e, e2.clone())?;
    let h = lean_calls::lean::meta::app_builder::mk_expected_prop_hint(refl, eq);
    Ok(SResult::mk(e2, LOption::some(h), true))
}

// C entry signatures.

/// `markAsSimpMatchDiscrsOnly`'s C entry signature.
pub fn entry_mark_as_simp_match_discrs_only(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    mark_as_simp_match_discrs_only(m, e)
}

/// `isSimpMatchDiscrsOnly`'s C entry signature.
pub fn entry_is_simp_match_discrs_only(e: &Expr) -> bool {
    is_simp_match_discrs_only(e)
}

/// `reduceSimpMatchDiscrsOnly`'s C entry signature.
pub fn entry_reduce_simp_match_discrs_only(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
    reduce_simp_match_discrs_only(m, e)
}

/// `eraseSimpMatchDiscrsOnly`'s C entry signature.
pub fn entry_erase_simp_match_discrs_only(m: &mut MetaM<'_>, e: Expr) -> Res<SResult> {
    erase_simp_match_discrs_only(m, e)
}

//! `Lean.Elab.Tactic.Do.VCGen.Split` (`Lean/Elab/Tactic/Do/VCGen/Split.lean`): the splitters
//! `mvcgen` and `vcgen` recognize (`ite`, `dite`, `cond` and matchers) as `SplitInfo`.
//!
//! Stays compiled: the derived `Inhabited` instance, the monad-generic `withAbstract` and
//! `splitWith`, and `rwIfOrMatcher` (its `rwIfWith`/`rwMatcher` callees are not reachable from
//! Rust yet).

use crate::name;
use crate::util::{get_app_args, is_app_of};
use lean_obj::{LArray, Nat};
use lean_types::lean::elab::tactic::r#do::vc_gen::split::{SplitInfo, SplitInfoApi, SplitInfoView};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_meta::imports::MetaResult;

name! {
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
}

/// `e.getArg! i`.
fn arg(e: &Expr, i: usize) -> Expr {
    get_app_args(e)
        .get(i)
        .cloned()
        .unwrap_or_else(slean_tactic::calls::default_expr)
}

/// `SplitInfo.resTy info`: the result type of the split expression (for a matcher, `none` when
/// it depends on the discriminants).
pub fn res_ty(info: &SplitInfo) -> Option<Expr> {
    match info.view() {
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } | SplitInfoView::Cond { e } => {
            Some(arg(e, 0))
        }
        SplitInfoView::Matcher { matcher_app } => {
            let motive = matcher_app.motive();
            let n = matcher_app.to_matcher_info().discr_infos().len();
            let mut e = Some(motive.clone());
            for _ in 0..n {
                e = match e.as_ref().map(|e| e.view()) {
                    Some(ExprView::Lam { body, .. }) => Some(body.clone()),
                    _ => None,
                };
            }
            let e = e?;
            (e.loose_bvar_range() == motive.loose_bvar_range()).then_some(e)
        }
        _ => unreachable!(),
    }
}

/// `SplitInfo.altInfos info`: the number of parameters and the alternative of each branch.
pub fn alt_infos(info: &SplitInfo) -> Vec<(usize, Expr)> {
    match info.view() {
        SplitInfoView::Ite { e } => vec![(0, arg(e, 3)), (0, arg(e, 4))],
        SplitInfoView::Dite { e } => vec![(1, arg(e, 3)), (1, arg(e, 4))],
        SplitInfoView::Cond { e } => vec![(0, arg(e, 2)), (0, arg(e, 3))],
        SplitInfoView::Matcher { matcher_app } => {
            let nums = lean_calls::lean::meta::r#match::matcher_app::basic::alt_num_params(
                matcher_app.clone(),
            );
            let alts = matcher_app.alts();
            nums.iter()
                .enumerate()
                .map(|(idx, n)| {
                    (
                        n.to_small().unwrap_or(usize::MAX),
                        alts.get(idx)
                            .cloned()
                            .unwrap_or_else(slean_tactic::calls::default_expr),
                    )
                })
                .collect()
        }
        _ => unreachable!(),
    }
}

/// `SplitInfo.expr info`: the split expression.
pub fn expr(info: &SplitInfo) -> Expr {
    match info.view() {
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } | SplitInfoView::Cond { e } => {
            e.clone()
        }
        SplitInfoView::Matcher { matcher_app } => {
            lean_calls::lean::meta::r#match::matcher_app::basic::to_expr(matcher_app.clone())
        }
        _ => unreachable!(),
    }
}

/// `SplitInfo.simpDiscrs? info e`: the matcher's discriminants simplified.
pub fn simp_discrs_q(
    m: &mut MetaSimpM<'_>,
    info: &SplitInfo,
    e: &Expr,
) -> MetaResult<Option<SimpResult>> {
    match info.view() {
        // Tricky because we need to simultaneously rewrite `[Decidable c]`
        SplitInfoView::Dite { .. } | SplitInfoView::Ite { .. } | SplitInfoView::Cond { .. } => {
            Ok(None)
        }
        SplitInfoView::Matcher { matcher_app } => Ok(
            lean_calls::lean::meta::tactic::simp::rewrite::simp_match_discrs_q(
                m,
                matcher_app.to_matcher_info().clone(),
                e.clone(),
            )?
            .get()
            .cloned(),
        ),
        _ => unreachable!(),
    }
}

/// `getSplitInfo? e`: the splitter `e` applies, if any.
pub fn get_split_info_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<SplitInfo>> {
    if is_app_of(e, ITE.get()) {
        return Ok(Some(SplitInfo::ite(e.clone())));
    }
    if is_app_of(e, DITE.get()) {
        return Ok(Some(SplitInfo::dite(e.clone())));
    }
    if is_app_of(e, COND.get()) {
        return Ok(Some(SplitInfo::cond(e.clone())));
    }
    let r =
        lean_calls::lean::meta::tactic::split::match_matcher_app_q_at_split(m, e.clone(), true)?;
    Ok(r.get()
        .map(|app: &MatcherApp| SplitInfo::matcher(app.clone())))
}

name! {
    RW_BOOL_TRUE = "Bool.true",
    RW_BOOL_FALSE = "Bool.false",
}

/// `rwIfOrMatcher idx e`: `e` (an `ite`, `dite`, `cond` or matcher application) rewritten to its
/// `idx`-th branch, using the hypothesis for that branch's condition in the local context.
pub fn rw_if_or_matcher(m: &mut MetaM<'_>, idx: &Nat, e: &Expr) -> MetaResult<SimpResult> {
    use slean_core::m;
    let is_zero = *idx == Nat::small(0);
    if is_app_of(e, ITE.get()) || is_app_of(e, DITE.get()) {
        let c = arg(e, 1);
        let c = if is_zero {
            c
        } else {
            slean_data::vocab::expr3::mk_not(c)
        };
        let fv =
            lean_calls::lean::meta::tactic::assumption::find_local_decl_with_type_q(m, c.clone())?;
        let Some(fv) = fv.get().cloned() else {
            return slean_tactic::meta::tactic::util::throw_error(
                m,
                m!("Failed to find proof for if condition ", c),
            );
        };
        lean_calls::lean::meta::r#match::rewrite::rw_if_with(m, Expr::fvar(fv), e.clone())
    } else if is_app_of(e, COND.get()) {
        let c = arg(e, 1);
        let b = if is_zero {
            RW_BOOL_TRUE.get()
        } else {
            RW_BOOL_FALSE.get()
        };
        let h =
            slean_tactic::calls::mk_eq(m, c, Expr::r#const(b.clone(), lean_types::List::nil()))?;
        let fv =
            lean_calls::lean::meta::tactic::assumption::find_local_decl_with_type_q(m, h.clone())?;
        let Some(fv) = fv.get().cloned() else {
            return slean_tactic::meta::tactic::util::throw_error(
                m,
                m!("Failed to find proof for cond condition ", h),
            );
        };
        lean_calls::lean::meta::r#match::rewrite::rw_if_with(m, Expr::fvar(fv), e.clone())
    } else {
        lean_calls::lean::meta::r#match::rewrite::rw_matcher(m, idx.clone(), e.clone())
    }
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn rw_if_or_matcher(m: &mut MetaM<'_>, idx: Nat, e: Expr) -> MetaResult<SimpResult> {
        crate::util::init();
        super::rw_if_or_matcher(m, &idx, &e)
    }

    pub fn res_ty(info: SplitInfo) -> LOption<Expr> {
        LOption::from_option(super::res_ty(&info))
    }

    pub fn alt_infos(info: SplitInfo) -> LArray<Prod<Nat, Expr>> {
        LArray::from_vec(
            super::alt_infos(&info)
                .into_iter()
                .map(|(n, e)| Prod::new(Nat::small(n), e))
                .collect(),
        )
    }

    pub fn expr(info: SplitInfo) -> Expr {
        super::expr(&info)
    }

    pub fn simp_discrs_q(
        m: &mut MetaSimpM<'_>,
        info: SplitInfo,
        e: Expr,
    ) -> MetaResult<LOption<SimpResult>> {
        Ok(LOption::from_option(super::simp_discrs_q(m, &info, &e)?))
    }

    pub fn get_split_info_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<SplitInfo>> {
        Ok(LOption::from_option(super::get_split_info_q(m, &e)?))
    }
}

//! `Lean.Elab.Tactic.Do.VCGen.Split` (`Lean/Elab/Tactic/Do/VCGen/Split.lean`): the splitters
//! `mvcgen` and `vcgen` recognize (`ite`, `dite`, `cond` and matchers) as `SplitInfo`.
//!
//! Stays compiled: the derived `Inhabited` instance, the monad-generic `withAbstract` and
//! `splitWith` (their `MetaM` instances are below, for the Rust callers), and `rwIfOrMatcher`
//! (its `rwIfWith`/`rwMatcher` callees are not reachable from Rust yet).

use crate::meta::imports::MetaResult;
use crate::tactic_do::util::{get_app_args, is_app_of};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::lean::elab::tactic::r#do::vc_gen::split::{SplitInfo, SplitInfoApi, SplitInfoView};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;
use lean_types::monad::{MetaM, MetaSimpM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

tactic_do_name! {
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
}

/// `e.getArg! i`.
fn arg(e: &Expr, i: usize) -> Expr {
    get_app_args(e)
        .get(i)
        .cloned()
        .unwrap_or_else(crate::tactic::calls::default_expr)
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
            let nums = crate::meta_match::match_::matcher_app::basic::exports::alt_num_params(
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
                            .unwrap_or_else(crate::tactic::calls::default_expr),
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
            crate::meta_match::match_::matcher_app::basic::exports::to_expr(matcher_app.clone())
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
        SplitInfoView::Matcher { matcher_app } => {
            Ok(crate::simp::rewrite::exports::simp_match_discrs_q(
                m,
                matcher_app.to_matcher_info().clone(),
                e.clone(),
            )?
            .get()
            .cloned())
        }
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
        crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(m, e.clone(), true)?;
    Ok(r.get()
        .map(|app: &MatcherApp| SplitInfo::matcher(app.clone())))
}

tactic_do_name! {
    RW_BOOL_TRUE = "Bool.true",
    RW_BOOL_FALSE = "Bool.false",
}

/// `rwIfOrMatcher idx e`: `e` (an `ite`, `dite`, `cond` or matcher application) rewritten to its
/// `idx`-th branch, using the hypothesis for that branch's condition in the local context.
pub fn rw_if_or_matcher(m: &mut MetaM<'_>, idx: &Nat, e: &Expr) -> MetaResult<SimpResult> {
    use crate::m;
    let is_zero = *idx == Nat::small(0);
    if is_app_of(e, ITE.get()) || is_app_of(e, DITE.get()) {
        let c = arg(e, 1);
        let c = if is_zero {
            c
        } else {
            crate::data::vocab::expr3::mk_not(c)
        };
        let fv = crate::tactic::meta::tactic::assumption::exports::find_local_decl_with_type_q(
            m,
            c.clone(),
        )?;
        let Some(fv) = fv.get().cloned() else {
            return crate::tactic::meta::tactic::util::throw_error(
                m,
                m!("Failed to find proof for if condition ", c),
            );
        };
        crate::meta_match::match_::rewrite::exports::rw_if_with(m, Expr::fvar(fv), e.clone())
    } else if is_app_of(e, COND.get()) {
        let c = arg(e, 1);
        let b = if is_zero {
            RW_BOOL_TRUE.get()
        } else {
            RW_BOOL_FALSE.get()
        };
        let h =
            crate::tactic::calls::mk_eq(m, c, Expr::r#const(b.clone(), lean_types::List::nil()))?;
        let fv = crate::tactic::meta::tactic::assumption::exports::find_local_decl_with_type_q(
            m,
            h.clone(),
        )?;
        let Some(fv) = fv.get().cloned() else {
            return crate::tactic::meta::tactic::util::throw_error(
                m,
                m!("Failed to find proof for cond condition ", h),
            );
        };
        crate::meta_match::match_::rewrite::exports::rw_if_with(m, Expr::fvar(fv), e.clone())
    } else {
        crate::meta_match::match_::rewrite::exports::rw_matcher(m, &idx, e.clone())
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.rwIfOrMatcher", boxed)]
    pub fn rw_if_or_matcher(m: &mut MetaM<'_>, idx: &Nat, e: Expr) -> MetaResult<SimpResult> {
        let idx = idx.clone();
        crate::tactic_do::util::init();
        super::rw_if_or_matcher(m, &idx, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SplitInfo.resTy")]
    pub fn res_ty(info: SplitInfo) -> LOption<Expr> {
        LOption::from_option(super::res_ty(&info))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SplitInfo.altInfos")]
    pub fn alt_infos(info: SplitInfo) -> LArray<Prod<Nat, Expr>> {
        LArray::from_vec(
            super::alt_infos(&info)
                .into_iter()
                .map(|(n, e)| Prod::new(Nat::small(n), e))
                .collect(),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SplitInfo.expr")]
    pub fn expr(info: SplitInfo) -> Expr {
        super::expr(&info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SplitInfo.simpDiscrs?", boxed)]
    pub fn simp_discrs_q(
        m: &mut MetaSimpM<'_>,
        info: SplitInfo,
        e: Expr,
    ) -> MetaResult<LOption<SimpResult>> {
        Ok(LOption::from_option(super::simp_discrs_q(m, &info, &e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.getSplitInfo?", boxed)]
    pub fn get_split_info_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<SplitInfo>> {
        Ok(LOption::from_option(super::get_split_info_q(m, &e)?))
    }
}

// ---- `SplitInfo.withAbstract` and `SplitInfo.splitWith` at `MetaM` (Split.lean) ----

tactic_do_name! {
    N_C = "c",
    N_DEC = "dec",
    N_T = "t",
    N_E = "e",
    N_DISCR = "discr",
    N_ALT = "alt",
    N_H = "h",
    N_IS_TRUE = "isTrue",
    N_IS_FALSE = "isFalse",
    DECIDABLE = "Decidable",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_DCOND = "Bool.dcond",
    NOT = "Not",
}

type AltFVars = lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars;
type Name = lean_types::init::prelude::Name;

/// `splitWith`'s `onAlt name expAltType idx altFVars`.
pub type OnAlt<'c> = dyn Fn(&mut MetaM<'_>, Name, Expr, usize, AltFVars) -> MetaResult<Expr> + 'c;

fn konst(n: &Name, us: Vec<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::from_vec(us))
}

/// `mkNot p`.
fn mk_not(p: &Expr) -> Expr {
    Expr::app(konst(NOT.get(), Vec::new()), p.clone())
}

fn app_n(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `{ args, fields }` (the other fields empty).
fn alt_fvars(args: &[Expr], fields: &[Expr]) -> AltFVars {
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVarsApi;
    AltFVars::mk(
        LArray::from_vec(args.to_vec()),
        LArray::from_vec(fields.to_vec()),
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
    )
}

/// `mkLambdaFVars xs e` (Lean's defaults).
fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> MetaResult<Expr> {
    crate::meta::binding::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

fn mk_fresh_user_name(m: &mut MetaM<'_>, n: &Name) -> MetaResult<Name> {
    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), n.clone())
}

/// `withLocalDeclD n type k`.
fn with_local_decl_d<R>(
    m: &mut MetaM<'_>,
    n: &Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::MetaOps as _;
    m.with_local_decl(
        n.clone(),
        lean_types::lean::expr::BinderInfo::Default,
        ty,
        k,
    )
}

/// `withLocalDeclsD declInfos k` (`withLocalDecls`' loop with default binders): each type is
/// built from the free variables before it.
#[allow(clippy::type_complexity)]
fn with_local_decls_d<R>(
    m: &mut MetaM<'_>,
    decls: &[(Name, &dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>)],
    acc: Vec<Expr>,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    if acc.len() >= decls.len() {
        return k(m, acc);
    }
    let (n, ty_of) = &decls[acc.len()];
    let ty = ty_of(m, &acc)?;
    with_local_decl_d(m, n, ty, move |m, x| {
        let mut acc = acc;
        acc.push(x);
        with_local_decls_d(m, decls, acc, k)
    })
}

/// `SplitInfo.withAbstract info resTy k` at `MetaM`: `k` on the split with its components
/// abstracted as free variables (the condition, its `Decidable` instance and the branches; for a
/// matcher, the discriminants as a dependent telescope, a non-dependent motive and the
/// alternatives, eta-expanded), and those variables.
pub fn with_abstract<R>(
    m: &mut MetaM<'_>,
    info: &SplitInfo,
    res_ty: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, SplitInfo, Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::level::{Level, LevelApi};
    let get_level = |m: &mut MetaM<'_>| crate::meta::infer_type::get_level(m, res_ty);
    match info.view() {
        SplitInfoView::Ite { .. } => {
            with_local_decl_d(m, N_C.get(), Expr::sort(Level::zero()), |m, c| {
                let dec_ty = Expr::app(konst(DECIDABLE.get(), Vec::new()), c.clone());
                with_local_decl_d(m, N_DEC.get(), dec_ty, |m, dec| {
                    with_local_decl_d(m, N_T.get(), res_ty.clone(), |m, t| {
                        with_local_decl_d(m, N_E.get(), res_ty.clone(), |m, e| {
                            let u = get_level(m)?;
                            let x = app_n(konst(ITE.get(), vec![u]), &[res_ty, &c, &dec, &t, &e]);
                            k(
                                m,
                                SplitInfo::ite(x),
                                vec![c.clone(), dec.clone(), t.clone(), e],
                            )
                        })
                    })
                })
            })
        }
        SplitInfoView::Dite { .. } => {
            with_local_decl_d(m, N_C.get(), Expr::sort(Level::zero()), |m, c| {
                let dec_ty = Expr::app(konst(DECIDABLE.get(), Vec::new()), c.clone());
                with_local_decl_d(m, N_DEC.get(), dec_ty, |m, dec| {
                    let t_ty =
                        crate::env::core_m_ops::mk_arrow(m.inner_mut(), c.clone(), res_ty.clone())?;
                    let e_ty = crate::env::core_m_ops::mk_arrow(
                        m.inner_mut(),
                        mk_not(&c),
                        res_ty.clone(),
                    )?;
                    with_local_decl_d(m, N_T.get(), t_ty, |m, t| {
                        with_local_decl_d(m, N_E.get(), e_ty, |m, e| {
                            let u = get_level(m)?;
                            let x = app_n(konst(DITE.get(), vec![u]), &[res_ty, &c, &dec, &t, &e]);
                            k(
                                m,
                                SplitInfo::dite(x),
                                vec![c.clone(), dec.clone(), t.clone(), e],
                            )
                        })
                    })
                })
            })
        }
        SplitInfoView::Cond { .. } => {
            with_local_decl_d(m, N_C.get(), konst(BOOL.get(), Vec::new()), |m, c| {
                with_local_decl_d(m, N_T.get(), res_ty.clone(), |m, t| {
                    with_local_decl_d(m, N_E.get(), res_ty.clone(), |m, e| {
                        let u = get_level(m)?;
                        let x = app_n(konst(COND.get(), vec![u]), &[res_ty, &c, &t, &e]);
                        k(m, SplitInfo::cond(x), vec![c.clone(), t.clone(), e])
                    })
                })
            })
        }
        SplitInfoView::Matcher { matcher_app } => {
            let ma = matcher_app.clone();
            let discrs: Vec<Expr> = ma.discrs().iter().cloned().collect();
            // The discriminants as a dependent telescope: a later discriminant's type may mention
            // an earlier one.
            let ty_fns: Vec<Box<dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>>> = (0..discrs
                .len())
                .map(|i| {
                    let discrs = discrs.clone();
                    Box::new(move |m: &mut MetaM<'_>, prior: &[Expr]| {
                        let mut ty =
                            crate::meta::infer_type::exports::infer_type_imp(m, discrs[i].clone())?;
                        for j in 0..i {
                            if matches!(discrs[j].view(), ExprView::Fvar { .. }) {
                                let p = prior
                                    .get(j)
                                    .cloned()
                                    .unwrap_or_else(crate::tactic::calls::default_expr);
                                ty = crate::data::vocab::expr2::replace_fvar(
                                    &ty,
                                    discrs[j].clone(),
                                    &p,
                                );
                            }
                        }
                        Ok(ty)
                    })
                        as Box<dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>>
                })
                .collect();
            let decls: Vec<(Name, &dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>)> = ty_fns
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    (
                        crate::meta_match::util::append_index_after(N_DISCR.get(), i + 1),
                        f.as_ref(),
                    )
                })
                .collect();
            with_local_decls_d(m, &decls, Vec::new(), |m, new_discrs| {
                // Non-dependent motive: `fun _ … _ => resTy`.
                let motive = crate::meta::imports::lambda_telescope_imp(
                    m,
                    ma.motive().clone(),
                    true,
                    false,
                    true,
                    false,
                    None,
                    false,
                    |m, motive_args, _| mk_lambda_fvars(m, motive_args, res_ty.clone()),
                )?;
                let levels = match ma.to_matcher_info().u_elim_pos_q().get() {
                    None => ma.matcher_levels().clone(),
                    Some(pos) => {
                        let u_elim = get_level(m)?;
                        let mut ls: Vec<Level> = ma.matcher_levels().iter().cloned().collect();
                        // `matcherLevels.set! pos uElim` (`uElimPos?` indexes the matcher's
                        // levels; out of bounds, `set!` keeps the array).
                        if let Some(p) = pos.to_u64().and_then(|p| usize::try_from(p).ok()) {
                            if p < ls.len() {
                                ls[p] = u_elim;
                            }
                        }
                        LArray::from_vec(ls)
                    }
                };
                let mut partial = konst(ma.matcher_name(), levels.iter().cloned().collect());
                for p in ma.params().iter() {
                    partial = Expr::app(partial, p.clone());
                }
                partial = Expr::app(partial, motive.clone());
                for d in &new_discrs {
                    partial = Expr::app(partial, d.clone());
                }
                let orig_alt_types =
                    crate::meta::infer_type::infer_argument_types_n(m, ma.alts().len(), &partial)?;
                let alt_tys: Vec<Expr> = orig_alt_types.iter().cloned().collect();
                let alt_fns: Vec<Box<dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>>> =
                    alt_tys
                        .iter()
                        .map(|ty| {
                            let ty = ty.clone();
                            Box::new(move |_: &mut MetaM<'_>, _: &[Expr]| Ok(ty.clone()))
                                as Box<dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>>
                        })
                        .collect();
                let alt_decls: Vec<(Name, &dyn Fn(&mut MetaM<'_>, &[Expr]) -> MetaResult<Expr>)> =
                    alt_fns
                        .iter()
                        .enumerate()
                        .map(|(i, f)| {
                            (
                                crate::meta_match::util::append_index_after(N_ALT.get(), i + 1),
                                f.as_ref(),
                            )
                        })
                        .collect();
                with_local_decls_d(m, &alt_decls, Vec::new(), |m, alts| {
                    // Eta-expand the fvar alternatives so `splitWith`/`matcherApp.transform` can
                    // `instantiateLambda` them.
                    let mut eta = Vec::with_capacity(alts.len());
                    for a in &alts {
                        eta.push(crate::meta::basic_misc::eta_expand(m, a.clone())?);
                    }
                    let abstract_ma = ma
                        .clone()
                        .with_matcher_levels(levels.clone())
                        .with_discrs(LArray::from_vec(new_discrs.clone()))
                        .with_motive(motive.clone())
                        .with_alts(LArray::from_vec(eta))
                        .with_remaining(LArray::from_vec(Vec::new()));
                    let mut fvars = new_discrs.clone();
                    fvars.extend(alts.iter().cloned());
                    k(m, SplitInfo::matcher(abstract_ma), fvars)
                })
            })
        }
    }
}

/// `SplitInfo.splitWith info resTy onAlt useSplitter` at `MetaM`: the split rebuilt with each
/// alternative replaced by `onAlt` (under the alternative's hypotheses when splitting with the
/// splitter: `dite` for `ite`, `Bool.dcond` for `cond`, the matcher's splitter otherwise).
pub fn split_with(
    m: &mut MetaM<'_>,
    info: &SplitInfo,
    res_ty: &Expr,
    on_alt: &OnAlt<'_>,
    use_splitter: bool,
) -> MetaResult<Expr> {
    match info.view() {
        SplitInfoView::Ite { e } => {
            let u = crate::meta::infer_type::get_level(m, res_ty)?;
            let c = arg(e, 1);
            let h = arg(e, 2);
            if use_splitter {
                let n = mk_fresh_user_name(m, N_H.get())?;
                let t = with_local_decl_d(m, &n, c.clone(), |m, h| {
                    let b = on_alt(
                        m,
                        N_IS_TRUE.get().clone(),
                        res_ty.clone(),
                        0,
                        alt_fvars(&[], &[h.clone()]),
                    )?;
                    mk_lambda_fvars(m, &[h], b)
                })?;
                let e2 = with_local_decl_d(m, &n, mk_not(&c), |m, h| {
                    let b = on_alt(
                        m,
                        N_IS_FALSE.get().clone(),
                        res_ty.clone(),
                        1,
                        alt_fvars(&[], &[h.clone()]),
                    )?;
                    mk_lambda_fvars(m, &[h], b)
                })?;
                Ok(app_n(
                    konst(DITE.get(), vec![u]),
                    &[res_ty, &c, &h, &t, &e2],
                ))
            } else {
                let t = on_alt(
                    m,
                    N_IS_TRUE.get().clone(),
                    res_ty.clone(),
                    0,
                    alt_fvars(&[], &[]),
                )?;
                let e2 = on_alt(
                    m,
                    N_IS_FALSE.get().clone(),
                    res_ty.clone(),
                    1,
                    alt_fvars(&[], &[]),
                )?;
                Ok(app_n(konst(ITE.get(), vec![u]), &[res_ty, &c, &h, &t, &e2]))
            }
        }
        SplitInfoView::Dite { e } => {
            let u = crate::meta::infer_type::get_level(m, res_ty)?;
            let c = arg(e, 1);
            let h = arg(e, 2);
            let n = mk_fresh_user_name(m, N_H.get())?;
            let t = with_local_decl_d(m, &n, c.clone(), |m, h| {
                let fv = [h.clone()];
                let b = on_alt(
                    m,
                    N_IS_TRUE.get().clone(),
                    res_ty.clone(),
                    0,
                    alt_fvars(&fv, &fv),
                )?;
                mk_lambda_fvars(m, &[h], b)
            })?;
            let e2 = with_local_decl_d(m, &n, mk_not(&c), |m, h| {
                let fv = [h.clone()];
                let b = on_alt(
                    m,
                    N_IS_FALSE.get().clone(),
                    res_ty.clone(),
                    1,
                    alt_fvars(&fv, &fv),
                )?;
                mk_lambda_fvars(m, &[h], b)
            })?;
            Ok(app_n(
                konst(DITE.get(), vec![u]),
                &[res_ty, &c, &h, &t, &e2],
            ))
        }
        SplitInfoView::Cond { e } => {
            let u = crate::meta::infer_type::get_level(m, res_ty)?;
            let c = arg(e, 1);
            if use_splitter {
                let n = mk_fresh_user_name(m, N_H.get())?;
                let h_true = crate::meta::app_builder::mk_eq(
                    m,
                    c.clone(),
                    konst(BOOL_TRUE.get(), Vec::new()),
                )?;
                let h_false = crate::meta::app_builder::mk_eq(
                    m,
                    c.clone(),
                    konst(BOOL_FALSE.get(), Vec::new()),
                )?;
                let t = with_local_decl_d(m, &n, h_true, |m, h| {
                    let b = on_alt(
                        m,
                        N_IS_TRUE.get().clone(),
                        res_ty.clone(),
                        0,
                        alt_fvars(&[], &[h.clone()]),
                    )?;
                    mk_lambda_fvars(m, &[h], b)
                })?;
                let e2 = with_local_decl_d(m, &n, h_false, |m, h| {
                    let b = on_alt(
                        m,
                        N_IS_FALSE.get().clone(),
                        res_ty.clone(),
                        1,
                        alt_fvars(&[], &[h.clone()]),
                    )?;
                    mk_lambda_fvars(m, &[h], b)
                })?;
                Ok(app_n(
                    konst(BOOL_DCOND.get(), vec![u]),
                    &[res_ty, &c, &t, &e2],
                ))
            } else {
                let t = on_alt(
                    m,
                    N_IS_TRUE.get().clone(),
                    res_ty.clone(),
                    0,
                    alt_fvars(&[], &[]),
                )?;
                let e2 = on_alt(
                    m,
                    N_IS_FALSE.get().clone(),
                    res_ty.clone(),
                    1,
                    alt_fvars(&[], &[]),
                )?;
                Ok(app_n(konst(COND.get(), vec![u]), &[res_ty, &c, &t, &e2]))
            }
        }
        SplitInfoView::Matcher { matcher_app } => {
            use lean_types::lean::meta::r#match::matcher_info::DiscrInfoApi;
            // `match h :` discriminants stay: the alternatives' equality binders mention them.
            let discr_infos = matcher_app.to_matcher_info().discr_infos().clone();
            let mask: Vec<bool> = matcher_app
                .discrs()
                .iter()
                .enumerate()
                .map(|(i, d)| {
                    matches!(d.view(), ExprView::Fvar { .. })
                        && discr_infos
                            .get(i)
                            .is_none_or(|di| di.h_name_q().get().is_none())
                })
                .collect();
            let masked = |xs: &[Expr]| -> Vec<Expr> {
                mask.iter()
                    .zip(xs.iter())
                    .filter(|(b, _)| **b)
                    .map(|(_, x)| x.clone())
                    .collect()
            };
            let discrs: Vec<Expr> = matcher_app.discrs().iter().cloned().collect();
            let masked_discrs = LArray::from_vec(masked(&discrs));
            let abs_motive_body = crate::meta::binding::abstract_range_m(
                m,
                res_ty.clone(),
                &Nat::small(masked_discrs.len()),
                &masked_discrs,
            )?;
            let on_motive = |_: &mut MetaM<'_>, xs: &[Expr], _: &Expr| -> MetaResult<Expr> {
                Ok(slean_leanobj::instantiate::instantiate_rev(
                    &abs_motive_body,
                    &LArray::from_vec(masked(xs)),
                ))
            };
            let on_alt2 = |m: &mut MetaM<'_>,
                           idx: usize,
                           exp_alt_type: &Expr,
                           alt_fvars: &AltFVars,
                           _: &Expr|
             -> MetaResult<Expr> {
                on_alt(
                    m,
                    crate::meta_match::util::append_index_after(N_H.get(), idx + 1),
                    exp_alt_type.clone(),
                    idx,
                    alt_fvars.clone(),
                )
            };
            let cb = crate::meta_match::match_::matcher_app::transform::TransformCallbacks {
                on_params: None,
                on_motive: Some(&on_motive),
                on_alt: Some(&on_alt2),
                on_remaining: None,
            };
            let r = crate::meta_match::match_::matcher_app::transform::transform(
                m,
                matcher_app,
                use_splitter,
                use_splitter,
                &cb,
            )?;
            Ok(crate::meta_match::match_::matcher_app::basic::to_expr(&r))
        }
    }
}

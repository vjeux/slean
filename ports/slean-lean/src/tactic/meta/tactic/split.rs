//! `Lean.Meta.Tactic.Split` (Lean v4.37.0's `Lean/Meta/Tactic/Split.lean`): splitting a
//! `match`-expression with its splitter theorem (`applyMatchSplitterCore`, `applyMatchSplitter`,
//! `splitMatch`), refining a goal into a matcher's cases (`refineMatch`), and `splitTarget?` /
//! `splitLocalDecl?` for the `split` tactic.
//!
//! The `match` simplification (`getSimpMatchContext`, `simpMatch`, `simpMatchTarget`,
//! `simpMatchCore`, `simpMatchTargetCore`, their `pre` methods as Rust `SimpM` closures) is the
//! tactic-meta track's (the module moved from tactics). Not ported yet (the compiled originals
//! run): `withEqs` and `generalizeMatchDiscrs` (a `transform` with an `IO.Ref`).

use crate::tactic::calls;
use crate::tactic::meta::tactic::split_if::{
    SplitKind, find_split, split_if_local_decl, split_if_target,
};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::message::MessageDataApi;
use lean_types::lean::meta::r#match::match_eqs_ext::{MatchEqns, MatchEqnsApi};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::{AltParamInfoApi, MatcherInfoApi};
use lean_types::lean::meta::tactic::cases::ByCasesSubgoalApi;
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::generalize::{GeneralizeArg, GeneralizeArgApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static TRACE_SPLIT_DEBUG: LeanStatic<Name> = LeanStatic::new();
static TRACE_SPLIT_FAILURE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    TRACE_SPLIT_DEBUG.set(dotted(&["split", "debug"]));
    TRACE_SPLIT_FAILURE.set(dotted(&["split", "failure"]));
}

fn nat(n: &Nat) -> usize {
    calls::nat_to_usize(n)
}

fn fvar_of(e: &Expr) -> Option<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

fn goal_msg(g: &MVarId) -> lean_types::lean::message::MessageData {
    lean_types::lean::message::MessageData::of_goal(g.clone())
}

/// `isDiscrGenException ex`: the internal exception `generalizeMatchDiscrs` throws on failure.
pub fn is_discr_gen_exception(ex: &Exception) -> bool {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi as _;
    match ex.view() {
        ExceptionView::Internal { id, .. } => {
            *id.idx()
                == *crate::lean_globals::lean::meta::tactic::split::DISCR_GEN_EX_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}

/// `mkDiscrGenErrorMsg e`.
fn mk_discr_gen_error_msg(e: &Expr) -> lean_types::lean::message::MessageData {
    m!(
        "`split` tactic failed to generalize discriminant(s) at",
        indent_expr(e),
        "\nresulting expression was not type correct\npossible solution: generalize discriminant(s) manually before using `split`"
    )
}

/// `throwDiscrGenError e`.
fn throw_discr_gen_error<T>(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<T> {
    throw_error(m, mk_discr_gen_error_msg(e))
}

/// `throwInternalMisuseError msg`.
fn throw_internal_misuse_error<T>(
    m: &mut MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> MetaResult<T> {
    let note = crate::data::vocab::message::message_note(m!(
        "This error typically occurs when the `split` tactic's internal functions have been used in a new metaprogram"
    ));
    throw_error(m, calls::message_append(msg, note))
}

/// `generalizeMatchPropDiscrs mvarId discrs`: the non-variable proof discriminants generalized.
fn generalize_match_prop_discrs(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    discrs: &[Expr],
) -> MetaResult<(Vec<Expr>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let mut g = mvar_id.clone();
        let mut out = Vec::new();
        for discr in discrs {
            if fvar_of(discr).is_none()
                && crate::meta::infer_type::exports::is_proof(m, discr.clone())?
            {
                let arg = GeneralizeArg::mk(
                    discr.clone(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                );
                let (fvar_ids, g2) = crate::tactic::meta::tactic::generalize::generalize(
                    m,
                    &g,
                    &[arg],
                    crate::meta::basic::TransparencyMode::Instances,
                )?;
                g = g2;
                out.push(Expr::fvar(fvar_ids[0].clone()));
                continue;
            }
            out.push(discr.clone());
        }
        Ok((out, g))
    })
}

/// `substDiscrEqs mvarId fvarSubst discrEqs`.
fn subst_discr_eqs(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_subst: FVarSubst,
    discr_eqs: &[FVarId],
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let mut g = mvar_id.clone();
        let mut subst = fvar_subst;
        for f in discr_eqs {
            let e = crate::tactic::meta::tactic::fvar_subst::apply(&subst, &Expr::fvar(f.clone()));
            if let Some(f) = fvar_of(&e) {
                let (f, g2) = crate::tactic::meta::tactic::subst::heq_to_eq(m, &g, &f, true)?;
                match crate::tactic::meta::tactic::subst::subst_core_q(
                    m,
                    &g2,
                    &f,
                    false,
                    subst.clone(),
                    true,
                    false,
                )? {
                    Some((s, g3)) => {
                        g = g3;
                        subst = s;
                    }
                    None => match crate::tactic::meta::tactic::subst::subst_core_q(
                        m,
                        &g2,
                        &f,
                        true,
                        subst.clone(),
                        true,
                        false,
                    )? {
                        Some((s, g3)) => {
                            g = g3;
                            subst = s;
                        }
                        None => g = g2,
                    },
                }
            }
        }
        Ok(g)
    })
}

// ---------------------------------------------------------------------------------------------
// `generalizeMatchDiscrs` and its helpers (tactic-meta track, module handed over by tactics).

/// `withEqs lhs rhs k`: `k hs rfls` with a local `heq : lhs[i] = rhs[i]` (or `HEq`) per pair and
/// the matching reflexivity proofs.
fn with_eqs<R>(
    m: &mut MetaM<'_>,
    lhs: &[Expr],
    rhs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], &[Expr]) -> MetaResult<R>,
) -> MetaResult<R> {
    fn go<R>(
        m: &mut MetaM<'_>,
        lhs: &[Expr],
        rhs: &[Expr],
        i: usize,
        hs: Vec<Expr>,
        rfls: Vec<Expr>,
        k: Box<dyn FnOnce(&mut MetaM<'_>, &[Expr], &[Expr]) -> MetaResult<R> + '_>,
    ) -> MetaResult<R> {
        if i < lhs.len() {
            let name = calls::mk_fresh_user_name(m, names::simple("heq"))?;
            let r = rhs.get(i).cloned().unwrap_or_else(calls::default_expr);
            let ty = crate::meta::app_builder::exports::mk_eq_heq(m, lhs[i].clone(), r)?;
            m.with_local_decl(
                name,
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                move |m, h| {
                    let hty = m.infer_type(h.clone())?;
                    let rfl = if crate::data::vocab::expr::is_app_of_arity(
                        &hty,
                        &names::simple("Eq"),
                        Nat::small(3),
                    ) {
                        calls::mk_eq_refl(m, lhs[i].clone())?
                    } else {
                        calls::mk_heq_refl(m, lhs[i].clone())?
                    };
                    let (mut hs, mut rfls) = (hs, rfls);
                    hs.push(h);
                    rfls.push(rfl);
                    go(m, lhs, rhs, i + 1, hs, rfls, k)
                },
            )
        } else {
            k(m, &hs, &rfls)
        }
    }
    go(m, lhs, rhs, 0, Vec::new(), Vec::new(), Box::new(k))
}

/// `generalizeMatchDiscrs.withNewAltEqs matcherInfo eqs altEqs k`: `k altEqsNew subst` with a
/// local `h : discrVar = pattern` per `h : discr = pattern` of `altEqs`, and `subst` their
/// `h_eq.trans h_altEqNew : discr = pattern`.
fn with_new_alt_eqs(
    m: &mut MetaM<'_>,
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
    eqs: &[Expr],
    alt_eqs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], &[Expr]) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    use lean_types::lean::meta::r#match::matcher_info::DiscrInfoApi as _;
    let eqs_prime: Vec<Expr> = eqs
        .iter()
        .zip(info.discr_infos().iter())
        .filter_map(|(eq, di)| di.h_name_q().get().map(|_| eq.clone()))
        .collect();
    #[allow(clippy::too_many_arguments)]
    fn go(
        m: &mut MetaM<'_>,
        alt_eqs: &[Expr],
        eqs_prime: &[Expr],
        i: usize,
        alt_eqs_new: Vec<Expr>,
        subst: Vec<Expr>,
        k: Box<dyn FnOnce(&mut MetaM<'_>, &[Expr], &[Expr]) -> MetaResult<Expr> + '_>,
    ) -> MetaResult<Expr> {
        use crate::meta::basic::LocalDeclExt as _;
        if i >= alt_eqs.len() {
            return k(m, &alt_eqs_new, &subst);
        }
        let alt_eq_decl = m.get_fvar_local_decl(&alt_eqs[i])?;
        let eq = eqs_prime
            .get(i)
            .cloned()
            .unwrap_or_else(calls::default_expr);
        let eq_type = m.infer_type(eq.clone())?;
        let alt_eq_type = alt_eq_decl.type_().clone();
        let user_name = crate::data::vocab::local_context::user_name(&alt_eq_decl);
        let next = move |m: &mut MetaM<'_>, ty: Expr, heq: bool| -> MetaResult<Expr> {
            m.with_local_decl(
                user_name,
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                move |m, alt_eq_new| {
                    let t = if heq {
                        crate::meta::app_builder::exports::mk_heq_trans(m, eq, alt_eq_new.clone())?
                    } else {
                        crate::meta::app_builder::exports::mk_eq_trans(m, eq, alt_eq_new.clone())?
                    };
                    let (mut a, mut s) = (alt_eqs_new, subst);
                    a.push(alt_eq_new);
                    s.push(t);
                    go(m, alt_eqs, eqs_prime, i + 1, a, s, k)
                },
            )
        };
        if let (Some((_, _, discr_var)), Some((_, _, pattern))) =
            (calls::eq_q(&eq_type), calls::eq_q(&alt_eq_type))
        {
            let ty = calls::mk_eq(m, discr_var, pattern)?;
            return next(m, ty, false);
        }
        let heq4 = |e: &Expr| {
            // `(α, a, β, b)`: the last two.
            crate::data::util::recognizers::heq_q(e)
                .get()
                .map(|p| (p.snd().snd().fst().clone(), p.snd().snd().snd().clone()))
        };
        if let (Some((_, discr_var)), Some((_, pattern))) = (heq4(&eq_type), heq4(&alt_eq_type)) {
            let ty = crate::meta::app_builder::exports::mk_heq(m, discr_var, pattern)?;
            return next(m, ty, true);
        }
        throw_internal_misuse_error(
            m,
            m!(
                "Internal error in `split` tactic: Encountered unexpected auxiliary equalities created to generalize `match`-expression discriminant"
            ),
        )
    }
    go(
        m,
        alt_eqs,
        &eqs_prime,
        0,
        Vec::new(),
        Vec::new(),
        Box::new(k),
    )
}

/// What `generalizeMatchDiscrs.mkNewTarget` closes over.
struct NewTarget<'a> {
    matcher_decl_name: &'a Name,
    info: &'a lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
    arity: Nat,
    num_discr_eqs: usize,
    discrs: &'a [Expr],
    discr_vars: &'a [Expr],
    eqs: &'a [Expr],
    found: &'a std::cell::Cell<bool>,
}

/// `generalizeMatchDiscrs.mkNewTarget e`: `e` with the `match` on `discrs` matching on
/// `discrVars`, its alternatives' discriminant equations restated over them.
fn mk_new_target(m: &mut MetaM<'_>, cx: &NewTarget<'_>, e: &Expr) -> MetaResult<Expr> {
    use crate::meta::transform::Step;
    let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
        if !crate::data::vocab::expr::is_app_of_arity(e, cx.matcher_decl_name, cx.arity.clone()) {
            return Ok(Step::Continue(None));
        }
        let app: Option<MatcherApp> =
            crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, e, false)?;
        let Some(app) = app else {
            return Ok(Step::Continue(None));
        };
        for (md, d) in app.discrs().iter().zip(cx.discrs.iter()) {
            if !slean_leanobj::expr_eq::expr_eqv(md, d) {
                let (md, d) = (md.clone(), d.clone());
                trace(m, TRACE_SPLIT_DEBUG.get(), || {
                    m!("discr mismatch ", md, " != ", d)
                })?;
                return Ok(Step::Continue(None));
            }
        }
        let app = app.with_discrs(LArray::from_vec(cx.discr_vars.to_vec()));
        cx.found.set(true);
        let alt_num_params =
            crate::meta_match::match_::matcher_app::basic::exports::alt_num_params(app.clone());
        let mut alts_new = Vec::new();
        for (i, alt) in app.alts().iter().enumerate() {
            let anp = alt_num_params
                .get(i)
                .and_then(|n| n.to_small())
                .unwrap_or(0);
            let nde = cx.num_discr_eqs;
            let alt_new = crate::meta::imports::lambda_telescope_imp(
                m,
                alt.clone(),
                true,
                false,
                true,
                false,
                None,
                false,
                |m, xs, body| {
                    if xs.len() < anp || xs.len() < nde {
                        let note = crate::data::vocab::message::message_note(m!(
                            "This error typically occurs when the `match` expression has been constructed using metaprogramming."
                        ));
                        return throw_error(
                            m,
                            calls::message_append(
                                m!(
                                    "Internal error in `split` tactic: Encountered an unexpected `match` expression alternative"
                                ),
                                note,
                            ),
                        );
                    }
                    let inner = mk_new_target(m, cx, &body)?;
                    let body = calls::mk_lambda_fvars(m, &xs[anp..], inner)?;
                    let ys = &xs[..anp.saturating_sub(nde)];
                    if nde == 0 {
                        calls::mk_lambda_fvars(m, ys, body)
                    } else {
                        let alt_eqs = &xs[anp.saturating_sub(nde)..anp];
                        with_new_alt_eqs(m, cx.info, cx.eqs, alt_eqs, |m, alt_eqs_new, subst| {
                            let body = crate::data::vocab::expr2::replace_fvars(
                                &body,
                                &LArray::from_vec(alt_eqs.to_vec()),
                                &LArray::from_vec(subst.to_vec()),
                            );
                            let mut v = ys.to_vec();
                            v.extend(alt_eqs_new.iter().cloned());
                            calls::mk_lambda_fvars(m, &v, body)
                        })
                    }
                },
            )?;
            alts_new.push(alt_new);
        }
        let app = app.with_alts(LArray::from_vec(alts_new));
        Ok(Step::Done(
            crate::meta_match::match_::matcher_app::basic::exports::to_expr(app),
        ))
    };
    let e = m.instantiate_mvars(e.clone());
    crate::meta::transform::transform(
        m,
        &e,
        &mut pre,
        &mut crate::meta::transform::meta_done,
        false,
        false,
    )
}

/// `generalizeMatchDiscrs mvarId matcherDeclName motiveType discrs`: every discriminant made a
/// free variable, with the equations relating the new ones to the terms they replace.
fn generalize_match_discrs(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    matcher_decl_name: &Name,
    motive_type: &Expr,
    discrs: &[Expr],
) -> MetaResult<(Vec<FVarId>, Vec<FVarId>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        if discrs.iter().all(|d| fvar_of(d).is_some()) {
            trace(m, TRACE_SPLIT_DEBUG.get(), || {
                m!("no need to generalize discriminants, all are fvars")
            })?;
            let ids = discrs.iter().filter_map(fvar_of).collect();
            return Ok((ids, Vec::new(), mvar_id.clone()));
        }
        let info = crate::meta_match::match_::matcher_info::env_entries::get_matcher_info_core_q(
            m.env().clone(),
            matcher_decl_name.clone(),
        )
        .get()
        .cloned()
        .expect("unreachable code: a matcher's info");
        let num_discr_eqs = crate::meta_match::match_::matcher_info::exports::get_num_discr_eqs(&info)
            .to_small()
            .unwrap_or(usize::MAX);
        let arity = crate::meta_match::match_::matcher_info::exports::arity(&info);
        let (target_new, rfls) = m.forall_telescope(motive_type.clone(), false, |m, discr_vars, _| {
            with_eqs(m, discrs, discr_vars, |m, eqs, rfls| {
                let found = std::cell::Cell::new(false);
                let cx = NewTarget {
                    matcher_decl_name,
                    info: &info,
                    arity: arity.clone(),
                    num_discr_eqs,
                    discrs,
                    discr_vars,
                    eqs,
                    found: &found,
                };
                let goal_ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
                let target_new = mk_new_target(m, &cx, &goal_ty)?;
                if !found.get() {
                    return throw_internal_misuse_error(
                        m,
                        m!("Internal error in `split` tactic: Failed to find match-expression discriminants"),
                    );
                }
                let mut vs = discr_vars.to_vec();
                vs.extend(eqs.iter().cloned());
                let target_new = calls::mk_forall_fvars(m, &vs, target_new)?;
                let checked = lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::meta::check::check(
                            m,
                            &target_new,
                            crate::meta::basic::TransparencyMode::All,
                        )
                        .map(|()| None)
                    },
                    |_, ex| Ok(Some(ex)),
                )?;
                if let Some(ex) = checked {
                    let t = target_new.clone();
                    trace(m, TRACE_SPLIT_DEBUG.get(), || {
                        m!(
                            "targetNew not type correct:",
                            indent_expr(&t),
                            "\n",
                            calls::exception_to_message_data(&ex)
                        )
                    })?;
                    return Err(Exception::internal(
                        crate::lean_globals::lean::meta::tactic::split::DISCR_GEN_EX_ID.get().clone(),
                        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
                    ));
                }
                Ok((target_new, rfls.to_vec()))
            })
        })?;
        let tag = crate::tactic::meta::tactic::util::get_tag(m, mvar_id)?;
        let mvar_new =
            crate::tactic::meta::tactic::util::mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
        let new_id = match mvar_new.view() {
            ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!("a metavariable"),
        };
        trace(m, TRACE_SPLIT_DEBUG.get(), || m!("targetNew:\n", goal_msg(&new_id)))?;
        let val = crate::tactic::expr_util::mk_app_n(
            crate::tactic::expr_util::mk_app_n(mvar_new.clone(), discrs.to_vec()),
            rfls,
        );
        calls::assign(m, mvar_id, val);
        let (discrs_new, g) = crate::tactic::meta::tactic::intro::intro_np(m, &new_id, discrs.len())?;
        let (discr_eqs, g) = crate::tactic::meta::tactic::intro::intro_np(m, &g, discrs.len())?;
        Ok((discrs_new, discr_eqs, g))
    })
}

/// How `applyMatchSplitterCore` makes the discriminants variables: from the goal, the motive's
/// type and the discriminants, the new variables, the equalities relating them to the terms they
/// replace, and the new goal.
type Generalize<'g> = dyn FnMut(&mut MetaM<'_>, &MVarId, &Expr, &[Expr]) -> MetaResult<(Vec<FVarId>, Vec<FVarId>, MVarId)>
    + 'g;

/// `applyMatchSplitterCore mvarId matcherDeclName us params discrs generalize`: the goal split
/// into the cases of the splitter of `matcherDeclName`, the discriminants made variables by
/// `generalize`.
fn apply_match_splitter_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    matcher_decl_name: &Name,
    us: &[lean_types::lean::level::Level],
    params: &[Expr],
    discrs: &[Expr],
    generalize: &mut Generalize<'_>,
) -> MetaResult<List<MVarId>> {
    let info = crate::meta_match::match_::matcher_info::env_entries::get_matcher_info_core_q(
        m.env().clone(),
        matcher_decl_name.clone(),
    )
    .get()
    .cloned();
    let Some(info) = info else {
        let msg = m!(
            "Internal error in `split` tactic: `",
            crate::data::vocab::message_format::of_const_name_port(
                matcher_decl_name.clone(),
                false
            ),
            "` is not an auxiliary declaration used to encode `match`-expressions"
        );
        return throw_internal_misuse_error(m, msg);
    };
    let match_eqns: MatchEqns =
        crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
            m,
            matcher_decl_name.clone(),
        )?;
    let splitter_pre = crate::tactic::expr_util::mk_app_n(
        Expr::r#const(
            match_eqns.splitter_name().clone(),
            List::from_vec(us.to_vec()),
        ),
        params.to_vec(),
    );
    let splitter_ty = m.infer_type(splitter_pre)?;
    let motive_type = match crate::meta::meta_basic::exports::whnf_forall(m, splitter_ty)?.view() {
        ExprView::ForallE { binder_type, .. } => binder_type.clone(),
        _ => calls::default_expr(),
    };
    trace(m, TRACE_SPLIT_DEBUG.get(), || {
        m!("applyMatchSplitter\n", goal_msg(mvar_id))
    })?;
    let (discr_fvar_ids, discr_eqs, g) = generalize(m, mvar_id, &motive_type, discrs)?;
    trace(m, TRACE_SPLIT_DEBUG.get(), || {
        m!("after generalizeMatchDiscrs\n", goal_msg(&g))
    })?;
    let targets: Vec<Expr> = discr_fvar_ids
        .iter()
        .map(|f| Expr::fvar(f.clone()))
        .collect();
    let g =
        crate::tactic::meta::tactic::cases::generalize_targets_eq(m, &g, motive_type, &targets)?;
    m.with_mvar_context(&g, |m| {
        trace(m, TRACE_SPLIT_DEBUG.get(), || {
            let eqs: Vec<lean_types::lean::message::MessageData> = discr_eqs
                .iter()
                .map(|f| crate::data::vocab::message_format::of_expr_port(Expr::fvar(f.clone())))
                .collect();
            calls::message_append(
                calls::string_to_message_data("discrEqs after generalizeTargetsEq: "),
                crate::core::rt::message::of_list(List::from_vec(eqs)),
            )
        })
    })?;
    trace(m, TRACE_SPLIT_DEBUG.get(), || {
        m!("after generalize\n", goal_msg(&g))
    })?;
    let num_eqs = discrs.len();
    let (discr_fvar_ids_new, g) =
        crate::tactic::meta::tactic::intro::intro_n(m, &g, discrs.len(), List::nil(), false)?;
    trace(m, TRACE_SPLIT_DEBUG.get(), || {
        m!("after introN\n", goal_msg(&g))
    })?;
    let discrs_new: Vec<Expr> = discr_fvar_ids_new
        .iter()
        .map(|f| Expr::fvar(f.clone()))
        .collect();
    let mvar_type = crate::tactic::meta::tactic::util::get_type(m, &g)?;
    let elim_univ = m.with_mvar_context(&g, |m| {
        crate::meta::infer_type::exports::get_level(m, mvar_type.clone())
    })?;
    let mut us: Vec<_> = us.to_vec();
    match info.u_elim_pos_q().get() {
        Some(pos) => {
            let pos = nat(pos);
            if pos < us.len() {
                us[pos] = elim_univ;
            }
        }
        None => {
            if !calls::level_is_zero(&elim_univ) {
                let msg = m!(
                    "`split` tactic failed to split a match-expression: The splitter auxiliary theorem `",
                    crate::data::vocab::message_format::of_const_name_port(
                        match_eqns.splitter_name().clone(),
                        false
                    ),
                    "` can only eliminate into `Prop`"
                );
                return throw_error(m, msg);
            }
        }
    }
    let splitter = crate::tactic::expr_util::mk_app_n(
        Expr::r#const(match_eqns.splitter_name().clone(), List::from_vec(us)),
        params.to_vec(),
    );
    let num_alts = match_eqns.eqn_names().len();
    let alt_infos: Vec<_> = match_eqns
        .splitter_match_info()
        .alt_infos()
        .iter()
        .cloned()
        .collect();
    let num_discr_eqs =
        nat(&crate::meta_match::match_::matcher_info::exports::get_num_discr_eqs(&info));
    m.with_mvar_context(&g, |m| {
        let motive = calls::mk_lambda_fvars(m, &discrs_new, mvar_type.clone())?;
        let mut args = vec![motive];
        args.extend(discrs_new.iter().cloned());
        let splitter = crate::tactic::expr_util::mk_app_n(splitter, args);
        // `check` (default transparency `.all`).
        crate::meta::check::exports::check(
            m,
            splitter.clone(),
            lean_types::init::meta_types::TransparencyMode::from_repr(0),
        )?;
        trace(m, TRACE_SPLIT_DEBUG.get(), || m!("after check splitter"))?;
        let mvar_ids = crate::tactic::meta::tactic::apply::exports::apply_n(
            m,
            g.clone(),
            splitter,
            Nat::from_u64(num_alts as u64),
            true,
        )?;
        let mut out: Vec<MVarId> = Vec::new();
        for (i, mvar_id) in mvar_ids.iter().enumerate() {
            let alt_info = alt_infos.get(i).cloned().expect("an alternative's info");
            let mvar_id = if alt_info.has_unit_thunk() {
                trace(m, TRACE_SPLIT_DEBUG.get(), || {
                    m!(
                        "introducing unit param for alt ",
                        calls::string_to_message_data(&i.to_string())
                    )
                })?;
                let (unit_fvar_id, g) = crate::tactic::meta::tactic::intro::intro1(m, mvar_id)?;
                crate::tactic::meta::tactic::clear::try_clear(m, &g, &unit_fvar_id)?
            } else {
                let n = nat(alt_info.num_fields()) + nat(alt_info.num_overlaps());
                crate::tactic::meta::tactic::intro::intro_n(m, mvar_id, n, List::nil(), false)?.1
            };
            trace(m, TRACE_SPLIT_DEBUG.get(), || {
                m!("before unifyEqs\n", goal_msg(&mvar_id))
            })?;
            match crate::tactic::meta::tactic::cases::unify_eqs_q(
                m,
                num_discr_eqs + num_eqs,
                &mvar_id,
                crate::tactic::meta::tactic::fvar_subst::empty(),
                None,
            )? {
                None => {}
                Some((mvar_id, subst)) => {
                    trace(m, TRACE_SPLIT_DEBUG.get(), || {
                        m!("after unifyEqs\n", goal_msg(&mvar_id))
                    })?;
                    let mvar_id = subst_discr_eqs(m, &mvar_id, subst, &discr_eqs)?;
                    out.push(mvar_id);
                }
            }
        }
        Ok(List::from_vec(out))
    })
}

/// `applyMatchSplitter mvarId matcherDeclName us params discrs`: the goal split into the cases of
/// the splitter of `matcherDeclName`, its discriminants generalized (`generalizeMatchPropDiscrs`,
/// `generalizeMatchDiscrs`).
pub fn apply_match_splitter(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    matcher_decl_name: &Name,
    us: &[lean_types::lean::level::Level],
    params: &[Expr],
    discrs: &[Expr],
) -> MetaResult<List<MVarId>> {
    apply_match_splitter_core(
        m,
        mvar_id,
        matcher_decl_name,
        us,
        params,
        discrs,
        &mut |m, mvar_id, motive_type, discrs| {
            let (discrs, g) = generalize_match_prop_discrs(m, mvar_id, discrs)?;
            trace(m, TRACE_SPLIT_DEBUG.get(), || {
                m!("after generalizeMatchPropDiscrs\n", goal_msg(&g))
            })?;
            generalize_match_discrs(m, &g, matcher_decl_name, motive_type, &discrs)
        },
    )
}

/// `refineMatch mvarId matcherDeclName us params discrs`: the goal refined into the cases of the
/// matcher `matcherDeclName` applied to `params` and `discrs`, which need not occur in the
/// target: computed discriminants are linked to fresh variables by equalities, which specialize
/// the branches where they can, and the contradictory branches are closed.
pub fn refine_match(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    matcher_decl_name: &Name,
    us: &[lean_types::lean::level::Level],
    params: &[Expr],
    discrs: &[Expr],
) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let mvar_ids = apply_match_splitter_core(
            m,
            mvar_id,
            matcher_decl_name,
            us,
            params,
            discrs,
            &mut |m, g, motive_type, discrs| {
                m.with_mvar_context(g, |m| {
                    let mut all_vars = true;
                    for discr in discrs {
                        let Some(fvar_id) = fvar_of(discr) else {
                            all_vars = false;
                            break;
                        };
                        let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &fvar_id)?;
                        if crate::data::vocab::local_context::is_let(&decl, false) {
                            all_vars = false;
                            break;
                        }
                    }
                    if all_vars {
                        let ids = discrs.iter().filter_map(fvar_of).collect();
                        return Ok((ids, Vec::new(), g.clone()));
                    }
                    let g = crate::tactic::meta::tactic::cases::generalize_targets_eq(
                        m,
                        g,
                        motive_type.clone(),
                        discrs,
                    )?;
                    let (discr_fvar_ids, g) = crate::tactic::meta::tactic::intro::intro_n(
                        m,
                        &g,
                        discrs.len(),
                        List::nil(),
                        false,
                    )?;
                    let (discr_eqs, g) = crate::tactic::meta::tactic::intro::intro_n(
                        m,
                        &g,
                        discrs.len(),
                        List::nil(),
                        false,
                    )?;
                    Ok((
                        discr_fvar_ids.iter().cloned().collect(),
                        discr_eqs.iter().cloned().collect(),
                        g,
                    ))
                })
            },
        )?;
        // Substitution can expose contradictions in the generalized discriminant equalities (`0 =
        // n.succ`) or overlap exclusions (`0 = 0 → False`), hypotheses `Cases.unifyEqs?` does not
        // process.
        use lean_types::lean::meta::tactic::contradiction::ConfigApi as _;
        let config = lean_types::lean::meta::tactic::contradiction::Config::mk(
            false,
            false,
            Nat::from_u64(16),
            true,
        );
        let mut out = Vec::new();
        for g in mvar_ids.iter() {
            if !crate::tactic::meta::tactic::contradiction::contradiction_core(m, g, &config)? {
                out.push(g.clone());
            }
        }
        Ok(List::from_vec(out))
    })
}

/// `splitMatch mvarId e`.
pub fn split_match(m: &mut MetaM<'_>, mvar_id: &MVarId, e: &Expr) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let app: Option<MatcherApp> =
            crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, &e, false)?;
        let Some(app) = app else {
            let msg = m!(
                "Internal error in `split` tactic: Match application expected",
                indent_expr(e)
            );
            return throw_internal_misuse_error(m, msg);
        };
        let match_eqns: MatchEqns =
            crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
                m,
                app.matcher_name().clone(),
            )?;
        let levels: Vec<_> = app.matcher_levels().iter().cloned().collect();
        let params: Vec<Expr> = app.params().iter().cloned().collect();
        let discrs: Vec<Expr> = app.discrs().iter().cloned().collect();
        let mvar_ids =
            apply_match_splitter(m, mvar_id, app.matcher_name(), &levels, &params, &discrs)?;
        let mut out = Vec::new();
        for (i, g) in mvar_ids.iter().enumerate() {
            let eqn = match_eqns
                .eqn_names()
                .get(i)
                .cloned()
                .unwrap_or_else(names::anonymous);
            let g = crate::tactic::meta::tactic::split::exports::simp_match_target_core(
                m,
                g.clone(),
                app.matcher_name().clone(),
                eqn,
            )?;
            out.push(g);
        }
        Ok(List::from_vec(out))
    })
}

fn is_ite_or_dite(e: &Expr) -> bool {
    e.get_app_num_args() == 5
        && matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. }
            if calls::name_beq(decl_name, &names::simple("ite")) || calls::name_beq(decl_name, &names::simple("dite")))
}

/// `commitWhenSome? x`.
fn commit_when_some<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Option<T>>,
) -> MetaResult<Option<T>> {
    let s = m.save_state()?;
    match x(m) {
        Ok(Some(a)) => Ok(Some(a)),
        Ok(None) => {
            m.restore(&s)?;
            Ok(None)
        }
        Err(e) => {
            m.restore(&s)?;
            Err(e)
        }
    }
}

/// `splitTarget? mvarId splitIte useNewSemantics`.
pub fn split_target(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    split_ite: bool,
    use_new: bool,
) -> MetaResult<Option<List<MVarId>>> {
    commit_when_some(m, |m| {
        m.with_mvar_context(mvar_id, |m| {
            let target = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
            let target = m.instantiate_mvars(target);
            let kind = if split_ite {
                SplitKind::Both
            } else {
                SplitKind::Match
            };
            let mut bad_cases: Vec<Expr> = Vec::new();
            loop {
                let Some(e) = find_split(m, target.clone(), kind, &bad_cases)? else {
                    trace(m, TRACE_SPLIT_DEBUG.get(), || {
                        m!("did not find term to split\n", goal_msg(mvar_id))
                    })?;
                    return Ok(None);
                };
                if is_ite_or_dite(&e) {
                    return Ok(split_if_target(m, mvar_id, None, use_new)?.map(|(s1, s2)| {
                        List::from_vec(vec![s1.mvar_id().clone(), s2.mvar_id().clone()])
                    }));
                }
                match lean_obj::except::try_catch(
                    m,
                    |m| split_match(m, mvar_id, &e).map(Some),
                    |_, ex| Err(ex),
                ) {
                    Ok(r) => return Ok(r),
                    Err(ex)
                        if lean_obj::except::LeanException::is_interrupt(&ex)
                            || lean_obj::except::LeanException::is_runtime(&ex) =>
                    {
                        return Err(ex);
                    }
                    Err(ex) => {
                        if is_discr_gen_exception(&ex) {
                            trace(m, TRACE_SPLIT_FAILURE.get(), || mk_discr_gen_error_msg(&e))?;
                        } else {
                            let ex_msg = crate::env::exception::to_message_data(ex.clone());
                            trace(m, TRACE_SPLIT_FAILURE.get(), || {
                                m!(
                                    "`split` tactic failed at",
                                    indent_expr(&e),
                                    "\n",
                                    ex_msg.clone()
                                )
                            })?;
                        }
                        bad_cases.push(e);
                    }
                }
            }
        })
    })
}

/// `splitLocalDecl? mvarId fvarId`.
pub fn split_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<Option<List<MVarId>>> {
    commit_when_some(m, |m| {
        m.with_mvar_context(mvar_id, |m| {
            let ty = m.infer_type(Expr::fvar(fvar_id.clone()))?;
            let ty = m.instantiate_mvars(ty);
            let Some(e) = find_split(m, ty, SplitKind::Both, &[])? else {
                return Ok(None);
            };
            if is_ite_or_dite(&e) {
                return Ok(split_if_local_decl(m, mvar_id, fvar_id, None)?
                    .map(|(g1, g2)| List::from_vec(vec![g1, g2])));
            }
            let result = commit_when_some(m, |m| {
                let attempt = lean_obj::except::try_catch(
                    m,
                    |m| {
                        let (fvar_ids, g) = crate::tactic::meta::tactic::revert::revert(
                            m,
                            mvar_id,
                            &[fvar_id.clone()],
                            false,
                            false,
                        )?;
                        let num = fvar_ids.len();
                        let gs = split_match(m, &g, &e)?;
                        let mut out = Vec::new();
                        for g in gs.iter() {
                            out.push(crate::tactic::meta::tactic::intro::intro_np(m, g, num)?.1);
                        }
                        Ok(Some(List::from_vec(out)))
                    },
                    |_, ex| {
                        if is_discr_gen_exception(&ex) {
                            Ok(None)
                        } else {
                            Err(ex)
                        }
                    },
                )?;
                Ok(attempt)
            })?;
            if result.is_some() {
                return Ok(result);
            }
            // Generalization failed: try again on an `assert`ed copy.
            let decl = m.get_fvar_decl(fvar_id)?;
            use crate::meta::basic::LocalDeclExt;
            let is_let = matches!(
                decl.view(),
                lean_types::lean::local_context::LocalDeclView::Ldecl { nondep: false, .. }
            );
            let goal_ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
            let depends = is_let
                || calls::expr_depends_on(m, &goal_ty, fvar_id)?
                || crate::meta::basic_misc::exports::fvar_id_has_forward_deps(m, fvar_id.clone())?;
            if depends {
                let decl_ty = decl.type_().clone();
                let user_name = match decl.view() {
                    lean_types::lean::local_context::LocalDeclView::Cdecl { user_name, .. }
                    | lean_types::lean::local_context::LocalDeclView::Ldecl { user_name, .. } => {
                        user_name.clone()
                    }
                    _ => unreachable!(),
                };
                let r = lean_obj::except::try_catch(
                    m,
                    |m| {
                        let g = crate::tactic::meta::tactic::assert::assert(
                            m,
                            mvar_id,
                            user_name,
                            decl_ty,
                            Expr::fvar(fvar_id.clone()),
                        )?;
                        let gs = split_match(m, &g, &e)?;
                        let mut out = Vec::new();
                        for g in gs.iter() {
                            out.push(crate::tactic::meta::tactic::intro::intro1p(m, g)?.1);
                        }
                        Ok(Some(List::from_vec(out)))
                    },
                    |m, ex| {
                        if is_discr_gen_exception(&ex) {
                            throw_discr_gen_error(m, &e)
                        } else {
                            Err(ex)
                        }
                    },
                )?;
                return Ok(r);
            }
            throw_discr_gen_error(m, &e)
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `getSimpMatchContext`: no simp theorems, all congruence theorems, `Simp.neutralConfig` without
/// `dsimp`, with `etaStruct := .none` and `letToHave` (tactic-meta track, from tactics).
pub fn get_simp_match_context(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_dsimp(false)
        .with_eta_struct(lean_types::init::meta_types::EtaStructMode::None)
        .with_let_to_have(true);
    crate::simp::types::exports::mk_context(
        m,
        config,
        LArray::new(),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

/// `Simp.Methods`' default `post`: `fun e => return .done { expr := e }`.
pub(crate) fn default_post() -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::simp::types::{
        Result as SimpResult, ResultApi as _, Step, StepApi as _,
    };
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
        1,
        |_s, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            Ok(Step::done(SimpResult::mk(e, lean_types::Option::none(), true)).into_obj())
        },
    )
    .into_obj()
}

/// `Simp.Methods`' default `dpre`: `fun _ => return .continue`.
pub(crate) fn default_dpre() -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
        1,
        |_s, _args| Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj()),
    )
    .into_obj()
}

/// `Simp.Methods`' default `dpost`: `fun e => return .done e`.
pub(crate) fn default_dpost() -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
        1,
        |_s, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            Ok(TransformStep::done(e).into_obj())
        },
    )
    .into_obj()
}

/// `simpMatch.pre e`: a matcher application reduced (`reduceRecMatcher?`) or rewritten by its
/// equation theorems (`Simp.simpMatchCore`).
pub fn simp_match_pre(
    s: &mut lean_types::monad::MetaSimpM<'_>,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::tactic::simp::types::{
        Result as SimpResult, ResultApi as _, Step, StepApi as _,
    };
    let env = s.inner().inner().inner().env();
    if !crate::meta_match::match_::matcher_info::exports::is_matcher_app_core(env, &e) {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    let matcher =
        crate::data::vocab::expr::const_name_bang(&crate::data::vocab::expr::get_app_fn(&e));
    match crate::meta::whnf::exports::reduce_rec_matcher_q(s.inner_mut().inner_mut(), &e)?.get() {
        Some(e2) => Ok(Step::done(SimpResult::mk(
            e2.clone(),
            lean_types::Option::none(),
            true,
        ))),
        None => crate::simp::rewrite::exports::simp_match_core(s, matcher, e),
    }
}

/// `simpMatch e`: `e` simplified by `match` reduction alone (`getSimpMatchContext`, `pre`, the
/// `split` discharger).
pub fn simp_match(
    m: &mut MetaM<'_>,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::simp::types::{Methods, MethodsApi as _};
    let (post, dpre, dpost) = (default_post(), default_dpre(), default_dpost());
    let discharge = crate::tactic::meta::tactic::split_if::mk_discharge_q(m, false)?;
    let ctx = get_simp_match_context(m)?;
    let pre = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
        1,
        |s, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            simp_match_pre(s, e)
                .map(|r| r.into_obj())
                .map_err(|ex| ex.into_obj())
        },
    )
    .into_obj();
    let methods = Methods::mk(pre, post, dpre, dpost, discharge, true);
    let r = crate::simp::main::exports::main(
        m,
        e,
        ctx,
        crate::tactic::meta::tactic::split_if::default_stats(),
        methods,
    )?;
    Ok(r.fst().clone())
}

/// `simpMatchTarget mvarId`: the goal's target simplified by `simpMatch`.
pub fn simp_match_target(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(ty);
        let r = simp_match(m, target.clone())?;
        crate::simp::main::exports::apply_simp_result_to_target(m, mvar_id.clone(), &target, r)
    })
}

/// `withReducible x` at `Simp.SimpM`: `x` with the `MetaM` context's transparency `reducible`.
fn with_reducible_simp<R>(
    s: &mut lean_types::monad::MetaSimpM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaSimpM<'_>) -> R,
) -> R {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let reducible = lean_types::init::meta_types::TransparencyMode::Reducible;
    if s.inner().inner().transparency() == reducible {
        return f(s);
    }
    let meta_ctx = s.inner().inner().ctx().clone();
    let keyed = crate::meta::imports::config_with_key_set_transparency(
        reducible as u8,
        meta_ctx.keyed_config().clone(),
    );
    let meta_ctx = crate::core::rt::core_m::copy_of(&meta_ctx).with_keyed_config(keyed);
    let mut s2 = s.map_inner(|l| l.map_inner(|meta| meta.rebind(&meta_ctx)));
    f(&mut s2)
}

/// `simpMatchCore.pre matchDeclName matchEqDeclName e`: an application of the matcher reduced, or
/// rewritten by its equation theorem `matchEqDeclName` (at reducible transparency).
pub fn simp_match_core_pre(
    s: &mut lean_types::monad::MetaSimpM<'_>,
    match_decl_name: &Name,
    match_eq_decl_name: Name,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginApi as _, SimpTheorem, SimpTheoremApi as _,
    };
    use lean_types::lean::meta::tactic::simp::types::{
        Result as SimpResult, ResultApi as _, Step, StepApi as _,
    };
    if !crate::data::vocab::expr::is_app_of(&e, match_decl_name) {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    let Some(info) = crate::meta::imports::get_matcher_info_q(
        &crate::meta::basic::MetaOps::env(s.inner_mut().inner_mut()),
        match_decl_name,
    ) else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    if let Some(e2) =
        crate::meta::whnf::exports::reduce_rec_matcher_q(s.inner_mut().inner_mut(), &e)?.get()
    {
        return Ok(Step::done(SimpResult::mk(
            e2.clone(),
            lean_types::Option::none(),
            true,
        )));
    }
    let core = s.inner_mut().inner_mut().inner_mut();
    let rfl =
        crate::simp::simp_theorems::exports::is_rfl_theorem(core, match_eq_decl_name.clone())?;
    let backward_rfl = crate::simp::simp_theorems::exports::is_backward_rfl_theorem(
        core,
        match_eq_decl_name.clone(),
    )?;
    let thm = SimpTheorem::mk(
        LArray::new(),
        LArray::new(),
        Expr::r#const(match_eq_decl_name.clone(), List::nil()),
        lean_obj::Nat::small(1000),
        true,
        false,
        Origin::decl(match_eq_decl_name, true, false),
        rfl,
        backward_rfl,
    );
    let r = with_reducible_simp(s, |s| {
        crate::simp::rewrite::try_match_eq_theorem_q(s, &info, &e, &thm)
    })?;
    Ok(match r {
        None => Step::r#continue(lean_types::Option::none()),
        Some(r) => Step::done(r),
    })
}

/// `simpMatchCore matchDeclName matchEqDeclName e`: `e` simplified by `pre` alone.
fn simp_match_core(
    m: &mut MetaM<'_>,
    match_decl_name: Name,
    match_eq_decl_name: Name,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::simp::types::{Methods, MethodsApi as _};
    let (post, dpre, dpost) = (default_post(), default_dpre(), default_dpost());
    let discharge = crate::tactic::meta::tactic::split_if::mk_discharge_q(m, false)?;
    let ctx = get_simp_match_context(m)?;
    let pre =
        lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::MetaSimpFamily>(
            1,
            move |s, mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                simp_match_core_pre(s, &match_decl_name, match_eq_decl_name.clone(), e)
                    .map(|r| r.into_obj())
                    .map_err(|ex| ex.into_obj())
            },
        )
        .into_obj();
    let methods = Methods::mk(pre, post, dpre, dpost, discharge, true);
    let r = crate::simp::main::exports::main(
        m,
        e,
        ctx,
        crate::tactic::meta::tactic::split_if::default_stats(),
        methods,
    )?;
    Ok(r.fst().clone())
}

/// `simpMatchTargetCore mvarId matchDeclName matchEqDeclName`: the goal's target simplified by
/// `simpMatchCore`, the goal replaced (by `Eq.mpr`, or definitionally without a proof).
pub fn simp_match_target_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    match_decl_name: Name,
    match_eq_decl_name: Name,
) -> MetaResult<MVarId> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    m.with_mvar_context(mvar_id, |m| {
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(ty);
        let r = simp_match_core(m, match_decl_name, match_eq_decl_name, target)?;
        match r.proof_q().get() {
            Some(proof) => crate::tactic::meta::tactic::replace::exports::replace_target_eq(
                m,
                mvar_id.clone(),
                r.expr().clone(),
                proof.clone(),
            ),
            None => crate::tactic::meta::tactic::replace::exports::replace_target_def_eq(
                m,
                mvar_id.clone(),
                r.expr().clone(),
            ),
        }
    })
}

pub mod exports {
    use super::*;

    /// `withEqs lhs rhs k` (its type argument erased; `k` a Lean `MetaM` continuation).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.withEqs", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_eqs(
        m: &mut MetaM<'_>,
        lhs: LArray<Expr>,
        rhs: LArray<Expr>,
        k: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        use lean_obj::Value as _;
        crate::tactic::init_ports();
        let (lhs, rhs): (Vec<Expr>, Vec<Expr>) =
            (lhs.iter().cloned().collect(), rhs.iter().cloned().collect());
        super::with_eqs(m, &lhs, &rhs, |m, hs, rfls| {
            lean_obj::closure::Closure::cast_ref(&k)
                .call(
                    m,
                    vec![
                        LArray::from_vec(hs.to_vec()).into_obj(),
                        LArray::from_vec(rfls.to_vec()).into_obj(),
                    ],
                )
                .map_err(Exception::from_obj)
        })
    }

    /// `generalizeMatchPropDiscrs mvarId discrs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.generalizeMatchPropDiscrs",
        boxed
    )]
    pub fn generalize_match_prop_discrs(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        discrs: LArray<Expr>,
    ) -> MetaResult<lean_types::Prod<LArray<Expr>, MVarId>> {
        crate::tactic::init_ports();
        let ds: Vec<Expr> = discrs.iter().cloned().collect();
        let (out, g) = super::generalize_match_prop_discrs(m, &mvar_id, &ds)?;
        Ok(lean_types::Prod::new(LArray::from_vec(out), g))
    }

    /// `generalizeMatchDiscrs mvarId matcherDeclName motiveType discrs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.generalizeMatchDiscrs",
        boxed
    )]
    pub fn generalize_match_discrs(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        matcher_decl_name: Name,
        motive_type: Expr,
        discrs: LArray<Expr>,
    ) -> MetaResult<lean_types::Prod<LArray<FVarId>, lean_types::Prod<LArray<FVarId>, MVarId>>>
    {
        crate::tactic::init_ports();
        let ds: Vec<Expr> = discrs.iter().cloned().collect();
        let (a, b, g) =
            super::generalize_match_discrs(m, &mvar_id, &matcher_decl_name, &motive_type, &ds)?;
        Ok(lean_types::Prod::new(
            LArray::from_vec(a),
            lean_types::Prod::new(LArray::from_vec(b), g),
        ))
    }

    /// `substDiscrEqs mvarId fvarSubst discrEqs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.substDiscrEqs",
        boxed
    )]
    pub fn subst_discr_eqs(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_subst: FVarSubst,
        discr_eqs: LArray<FVarId>,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        let es: Vec<FVarId> = discr_eqs.iter().cloned().collect();
        super::subst_discr_eqs(m, &mvar_id, fvar_subst, &es)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.mkDiscrGenErrorMsg")]
    pub fn mk_discr_gen_error_msg(e: Expr) -> lean_types::lean::message::MessageData {
        super::mk_discr_gen_error_msg(&e)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.throwDiscrGenError", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn throw_discr_gen_error(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        super::throw_discr_gen_error(m, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.isDiscrGenException", boxed)]
    pub fn is_discr_gen_exception(ex: &Exception) -> bool {
        super::is_discr_gen_exception(ex)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.simpMatchCore.pre",
        boxed
    )]
    pub fn simp_match_core_pre(
        s: &mut lean_types::monad::MetaSimpM<'_>,
        match_decl_name: Name,
        match_eq_decl_name: Name,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        let match_decl_name = &match_decl_name;
        crate::tactic::init_ports();
        super::simp_match_core_pre(s, match_decl_name, match_eq_decl_name, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.simpMatchCore",
        boxed
    )]
    pub fn simp_match_core(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        match_eq_decl_name: Name,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
        crate::tactic::init_ports();
        super::simp_match_core(m, match_decl_name, match_eq_decl_name, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.simpMatchTargetCore",
        boxed
    )]
    pub fn simp_match_target_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        match_decl_name: Name,
        match_eq_decl_name: Name,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::simp_match_target_core(m, &mvar_id, match_decl_name, match_eq_decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.simpMatch.pre",
        boxed
    )]
    pub fn simp_match_pre(
        s: &mut lean_types::monad::MetaSimpM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        crate::tactic::init_ports();
        super::simp_match_pre(s, e)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.simpMatch", boxed)]
    pub fn simp_match(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
        crate::tactic::init_ports();
        super::simp_match(m, e)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.simpMatchTarget", boxed)]
    pub fn simp_match_target(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::simp_match_target(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.getSimpMatchContext", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn get_simp_match_context(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        crate::tactic::init_ports();
        super::get_simp_match_context(m)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.splitMatch", boxed)]
    pub fn split_match(m: &mut MetaM<'_>, mvar_id: MVarId, e: Expr) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::split_match(m, &mvar_id, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.applyMatchSplitter", boxed)]
    pub fn apply_match_splitter(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        matcher_decl_name: Name,
        us: LArray<lean_types::lean::level::Level>,
        params: &LArray<Expr>,
        discrs: LArray<Expr>,
    ) -> MetaResult<List<MVarId>> {
        let params = params.clone();
        crate::tactic::init_ports();
        let us: Vec<_> = us.iter().cloned().collect();
        let params: Vec<_> = params.iter().cloned().collect();
        let discrs: Vec<_> = discrs.iter().cloned().collect();
        super::apply_match_splitter(m, &mvar_id, &matcher_decl_name, &us, &params, &discrs)
    }

    #[lean_obj::lean_export("Lean.Meta.Split.refineMatch", boxed)]
    pub fn refine_match(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        matcher_decl_name: Name,
        us: LArray<lean_types::lean::level::Level>,
        params: LArray<Expr>,
        discrs: LArray<Expr>,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        let us: Vec<_> = us.iter().cloned().collect();
        let params: Vec<_> = params.iter().cloned().collect();
        let discrs: Vec<_> = discrs.iter().cloned().collect();
        super::refine_match(m, &mvar_id, &matcher_decl_name, &us, &params, &discrs)
    }

    #[lean_obj::lean_export("Lean.Meta.splitTarget?", boxed)]
    pub fn split_target_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        split_ite: bool,
        use_new: bool,
    ) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        Ok(
            match super::split_target(m, &mvar_id, split_ite, use_new)? {
                Some(gs) => lean_types::Option::some(gs),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.splitLocalDecl?", boxed)]
    pub fn split_local_decl_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        Ok(match super::split_local_decl(m, &mvar_id, &fvar_id)? {
            Some(gs) => lean_types::Option::some(gs),
            None => lean_types::Option::none(),
        })
    }
}

/// Startup code of `Lean.Meta.Tactic.Split`.
pub mod startup {
    /// `builtin_initialize discrGenExId : InternalExceptionId ← registerInternalExceptionId
    /// `discrGeneralizationFailure`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.Split.initFn._@.Lean.Meta.Tactic.Split.806046213._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_discr_gen_ex_id() -> Result<
        lean_types::lean::internal_exception_id::InternalExceptionId,
        lean_types::init::system::io_error::Error,
    > {
        crate::env::internal_exception_id::register_internal_exception_id(
            lean_obj::Shared::new(crate::core::rt::names::name(&[
                "discrGeneralizationFailure",
            ]))
            .into_inner(),
        )
    }

    /// `builtin_initialize registerTraceClass `split.debug; registerTraceClass `split.failure`:
    /// its `initFn` (each class's reference the initializer itself).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Split.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Split.3995480609._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_trace_classes() -> Result<(), lean_types::init::system::io_error::Error> {
        let r = || {
            crate::core::rt::names::hygienic_private_name(
                &["Lean", "Meta", "Tactic", "Split"],
                &["Lean", "Meta", "initFn"],
                3995480609,
                2,
            )
        };
        for c in [["split", "debug"], ["split", "failure"]] {
            crate::data::util::trace::register_trace_class(
                lean_obj::Shared::new(crate::core::rt::names::name(&c)).into_inner(),
                false,
                r(),
            )?;
        }
        Ok(())
    }
}

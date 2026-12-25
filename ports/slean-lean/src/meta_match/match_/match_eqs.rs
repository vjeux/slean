//! `Lean.Meta.Match.MatchEqs` (`Lean/Meta/Match/MatchEqs.lean`): the equation theorems,
//! splitters and congruence equations of matchers, realized on demand.

use crate::core::rt::message::{indent_expr, of_list as msg_of_list};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta_match::match_::alt_telescopes::{forall_alt_telescope, forall_alt_vars_telescope};
use crate::meta_match::match_::matcher_info::{
    get_matcher_info_core_q, get_num_discr_eqs, get_num_eqs_from_discr_infos, overlaps_is_empty,
    overlaps_overlapping,
};
use crate::meta_match::match_::named_patterns::{is_named_pattern, unfold_named_pattern};
use crate::meta_match::match_::simp_h::simp_h_q;
use crate::meta_match::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantValApi, Declaration, DefinitionSafety, DefinitionVal, DefinitionValApi,
    ReducibilityHints, TheoremVal, TheoremValApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::r#match::match_eqs_ext::{MatchEqns, MatchEqnsApi};
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, MatcherInfo, MatcherInfoApi,
};
use lean_types::lean::meta::tactic::cases::ByCasesSubgoalApi;
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::prelude::*;

names! {
    MATCH_EQS = "Meta.Match.matchEqs";
    NAT_INTERNAL_ELIM_OFFSET = "Nat.Internal.elimOffset";
    FALSE = "False";
    HEQ = "heq";
}

fn expr_list_msg(es: &[Expr]) -> lean_types::lean::message::MessageData {
    msg_of_list(list(
        es.iter().map(crate::core::rt::message::of_expr).collect(),
    ))
}

/// `mkAppDiscrEqs alt heqs numDiscrEqs`: `alt` applied to the equations of `heqs` it expects.
pub fn mk_app_discr_eqs(
    m: &mut MetaM<'_>,
    alt: &Expr,
    heqs: &[Expr],
    num_discr_eqs: usize,
) -> R<Expr> {
    let ty = infer_type(m, alt)?;
    mk_app_discr_eqs_go(m, alt, heqs, num_discr_eqs, alt.clone(), ty, 0)
}

/// `mkAppDiscrEqs.go e ty i`: the remaining equalities applied, from the `i`th.
fn mk_app_discr_eqs_go(
    m: &mut MetaM<'_>,
    alt: &Expr,
    heqs: &[Expr],
    num_discr_eqs: usize,
    e: Expr,
    ty: Expr,
    i: usize,
) -> R<Expr> {
    let (mut e, mut ty, mut i) = (e, ty, i);
    'outer: while i < num_discr_eqs {
        let ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            ..
        } = ty.view()
        else {
            return throw_error(
                m,
                m!(
                    "expecting ",
                    num_discr_eqs,
                    " equalities, but found type",
                    indent_expr(alt)
                ),
            );
        };
        let (n, d, b) = (n.clone(), d.clone(), b.clone());
        for heq in heqs {
            let t = infer_type(m, heq)?;
            if is_def_eq(m, &t, &d)? {
                e = Expr::app(e, heq.clone());
                ty = slean_leanobj::instantiate::instantiate1(&b, heq);
                i += 1;
                continue 'outer;
            }
        }
        return throw_error(
            m,
            m!(
                "Could not find equation ",
                n,
                " : ",
                d,
                " among ",
                expr_list_msg(heqs)
            ),
        );
    }
    Ok(e)
}

/// `substSomeVar mvarId`.
fn subst_some_var(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Vec<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        for local_decl in lctx_decls(m.lctx()) {
            if let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_q(m, local_decl.type_())?
                && is_fvar(&lhs)
                && !depends_on(m, &rhs, &fvar_id_of(&lhs))?
                && let Some(mvar_id) = crate::meta::meta_tactic::subst::exports::subst_q(
                    m,
                    mvar_id.clone(),
                    fvar_id_of(&lhs),
                )?
                .get()
            {
                return Ok(vec![mvar_id.clone()]);
            }
        }
        throw_error(m, m!("substSomeVar failed"))
    })
}

fn name_eq_closure(n: &Name) -> Obj {
    let n = lean_obj::Shared::new(n.clone());
    Closure::from_fn(1, move |mut args: Vec<Obj>| {
        let x = Name::from_obj(args.pop().expect("one argument"));
        Obj::boxed((x == *n.get()) as usize)
    })
    .into_obj()
}

/// `unfoldElimOffset mvarId`.
fn unfold_elim_offset(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<MVarId> {
    let target = get_mvar_type(m, mvar_id)?;
    let p = Closure::from_fn(1, |mut args: Vec<Obj>| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        Obj::boxed(is_const_of(&e, NAT_INTERNAL_ELIM_OFFSET.get()) as usize)
    });
    if crate::data::util::find_expr::find_q(&p.into_obj(), &target)
        .get()
        .is_none()
    {
        return throw_error(
            m,
            m!("goal's target does not contain `Nat.Internal.elimOffset`"),
        );
    }
    crate::meta::meta_tactic::delta::exports::delta_target(
        m,
        mvar_id.clone(),
        name_eq_closure(NAT_INTERNAL_ELIM_OFFSET.get()),
    )
}

/// `x <|> y` in `MetaM` (`Meta.orElse`): `y` from the state before `x` when `x` throws.
fn or_else<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
    y: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let s = m.save_state()?;
    let r = lean_obj::except::try_catch(m, |m| x(m).map(Ok), |_, ex| Ok(Err(ex)))?;
    match r {
        Ok(v) => Ok(v),
        Err(_) => {
            m.restore(&s)?;
            y(m)
        }
    }
}

fn whnf_core_closure() -> Obj {
    Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        crate::meta::whnf::exports::whnf_core(m, e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `proveCondEqThm.go mvarId depth`.
fn prove_cond_eq_thm_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    mvar_id: MVarId,
    depth: usize,
) -> R<()> {
    m.with_inc_rec_depth(|m| {
        trace(m, MATCH_EQS.get(), || m!("proveCondEqThm.go ", of_goal(&mvar_id)))?;
        let mvar_id = crate::meta::meta_tactic::replace::exports::modify_target_eq_lhs(m, mvar_id.clone(), whnf_core_closure())?;
        let mv = &mvar_id;
        let subgoals: Vec<MVarId> = or_else(
            m,
            |m| crate::meta::meta_tactic::refl::exports::refl(m, mv.clone(), true).map(|_| Vec::new()),
            |m| {
                or_else(
                    m,
                    |m| {
                        let cfg = Config::mk(true, true, Nat::small(16), true);
                        crate::tactic::meta::tactic::contradiction::exports::contradiction(m, mv.clone(), cfg).map(|_| Vec::new())
                    },
                    |m| {
                        or_else(
                            m,
                            |m| Ok(vec![unfold_elim_offset(m, mv)?]),
                            |m| {
                                or_else(
                                    m,
                                    |m| Ok(vec_of_array(&crate::tactic::meta::tactic::cases_on_stuck_lhs::exports::cases_on_stuck_lhs(m, mv.clone())?)),
                                    |m| {
                                        or_else(
                                            m,
                                            |m| Ok(vec_of_array(&crate::meta::split_sparse_cases_on::exports::reduce_sparse_cases_on(m, mv.clone())?)),
                                            |m| {
                                                or_else(
                                                    m,
                                                    |m| Ok(vec_of_array(&crate::meta::split_sparse_cases_on::exports::split_sparse_cases_on(m, mv.clone())?)),
                                                    |m| prove_cond_eq_thm_go_rest(m, match_decl_name, mv),
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    },
                )
            },
        )?;
        for s in subgoals {
            prove_cond_eq_thm_go(m, match_decl_name, s, depth + 1)?;
        }
        Ok(())
    })
}

/// The `simpIfTarget`, `splitIfTarget?`, `substSomeVar` and failure alternatives of
/// `proveCondEqThm.go`.
fn prove_cond_eq_thm_go_rest(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    mv: &MVarId,
) -> R<Vec<MVarId>> {
    or_else(
        m,
        |m| {
            let mvar_id2 = crate::tactic::meta::tactic::split_if::exports::simp_if_target(
                m,
                mv.clone(),
                true,
                true,
            )?;
            if mvar_id2 == *mv {
                return throw_error(m, m!("simpIf failed"));
            }
            Ok(vec![mvar_id2])
        },
        |m| {
            or_else(
                m,
                |m| match crate::tactic::meta::tactic::split_if::exports::split_if_target_q(
                    m,
                    mv.clone(),
                    lean_types::Option::none(),
                    true,
                )?
                .get()
                {
                    Some(r) => {
                        let (s1, s2) = (r.fst(), r.snd());
                        let mvar_id1 = crate::meta::meta_tactic::subst::exports::try_subst(
                            m,
                            s1.mvar_id().clone(),
                            s1.fvar_id().clone(),
                        )?;
                        Ok(vec![mvar_id1, s2.mvar_id().clone()])
                    }
                    None => throw_error(m, m!("spliIf failed")),
                },
                |m| {
                    or_else(
                        m,
                        |m| subst_some_var(m, mv),
                        |m| {
                            throw_error(
                                m,
                                m!(
                                    "failed to generate equality theorems for `match` expression `",
                                    match_decl_name,
                                    "`\n",
                                    of_goal(mv)
                                ),
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `proveCondEqThm matchDeclName type heqPos heqNum`: a proof of the conditional equation
/// theorem `type` of an alternative of `matchDeclName`.
pub fn prove_cond_eq_thm(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    ty: &Expr,
    heq_pos: &Nat,
    heq_num: usize,
) -> R<Expr> {
    // Held on v4.37: the Rust `genMatchCongrEqns` and `getEquationsFor` bodies reach the compiled
    // original.
    {
        let lctx = crate::data::vocab::local_context::mk_empty(Obj::boxed(0));
        m.with_local_context(lctx, LArray::new(), |m| {
            let ty = instantiate_mvars(m, ty.clone());
            let mvar0 =
                mk_fresh_expr_synthetic_opaque_mvar(m, ty, crate::meta_match::names::anonymous())?;
            trace(m, MATCH_EQS.get(), || {
                m!("proveCondEqThm ", of_goal(&mvar_id_of(&mvar0)))
            })?;
            let mut mvar_id = mvar_id_of(&mvar0);
            if heq_num > 0 {
                mvar_id = crate::meta::meta_tactic::intro::exports::intro_n(
                    m,
                    mvar_id,
                    heq_pos.clone(),
                    List::nil(),
                    false,
                )?
                .snd()
                .clone();
                for _ in 0..heq_num {
                    mvar_id = crate::meta::meta_tactic::subst::exports::intro_subst_eq(
                        m, mvar_id, false,
                    )?
                    .snd()
                    .clone();
                }
                trace(m, MATCH_EQS.get(), || {
                    m!("proveCondEqThm after subst", of_goal(&mvar_id))
                })?;
            }
            mvar_id = crate::meta::meta_tactic::intro::exports::intros(m, mvar_id)?
                .snd()
                .clone();
            let mv = mvar_id.clone();
            lean_obj::except::try_catch(
                m,
                |m| crate::meta::meta_tactic::refl::exports::refl(m, mv.clone(), true).map(drop),
                |m, _| {
                    let mvar_id = crate::meta::meta_tactic::delta::exports::delta_target(
                        m,
                        mv.clone(),
                        name_eq_closure(match_decl_name),
                    )?;
                    let mvar_id = crate::meta::meta_tactic::refl::exports::heq_of_eq(m, mvar_id)?;
                    prove_cond_eq_thm_go(m, match_decl_name, mvar_id, 0)
                },
            )?;
            Ok(instantiate_mvars(m, mvar0))
        })
    }
}

/// `withNewAlts numDiscrEqs discrs patterns alts k`: `k` with alternatives whose types have
/// `discrs` replaced by `patterns`.
fn with_new_alts<T>(
    m: &mut MetaM<'_>,
    num_discr_eqs: usize,
    discrs: &[Expr],
    patterns: &[Expr],
    alts: &[Expr],
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    if num_discr_eqs == 0 {
        return k(m, alts.to_vec());
    }
    with_new_alts_go(
        m,
        &larray(discrs),
        &larray(patterns),
        alts,
        0,
        Vec::new(),
        k,
    )
}

/// `withNewAlts.go discrs patterns alts k i altsNew`.
#[allow(clippy::too_many_arguments)]
fn with_new_alts_go<T>(
    m: &mut MetaM<'_>,
    discrs: &LArray<Expr>,
    patterns: &LArray<Expr>,
    alts: &[Expr],
    i: usize,
    alts_new: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    if let Some(alt) = alts.get(i) {
        let alt_local_decl = m.get_fvar_local_decl(alt)?;
        let type_new =
            crate::data::vocab::expr2::replace_fvars(alt_local_decl.type_(), discrs, patterns);
        m.with_local_decl(
            local_decl_user_name(&alt_local_decl),
            alt_local_decl.binder_info(),
            type_new,
            |m, alt_new| {
                let mut alts_new = alts_new;
                alts_new.push(alt_new);
                with_new_alts_go(m, discrs, patterns, alts, i + 1, alts_new, k)
            },
        )
    } else {
        k(m, alts_new)
    }
}

fn eta_none_config(m: &MetaM<'_>) -> crate::meta::imports::MetaConfig {
    use lean_types::lean::meta::basic::ConfigApi;
    crate::meta::imports::context_config(m.context())
        .with_eta_struct(lean_types::init::meta_types::EtaStructMode::None)
}

fn thm_decl(name: Name, level_params: List<Name>, ty: Expr, value: Expr) -> Declaration {
    let cval = lean_types::lean::declaration::ConstantVal::mk(name.clone(), level_params, ty);
    Declaration::thm_decl(TheoremVal::mk(cval, value, List::cons(name, List::nil())))
}

fn add_decl(m: &mut MetaM<'_>, decl: Declaration) -> R<()> {
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false).map(drop)
}

struct MatchDeclParts {
    params: Vec<Expr>,
    motive: Expr,
    alts: Vec<Expr>,
    discrs: Vec<Expr>,
}

fn split_matcher_args(xs: &[Expr], info: &MatcherInfo) -> MatchDeclParts {
    let num_params = small(info.num_params());
    let params = xs[..num_params.min(xs.len())].to_vec();
    let motive = xs
        .get(crate::meta_match::match_::matcher_info::get_motive_pos(
            info,
        ))
        .cloned()
        .unwrap_or_else(default_expr);
    let num_alts = crate::meta_match::match_::matcher_info::num_alts(info);
    let alts = xs[xs.len().saturating_sub(num_alts)..].to_vec();
    let first = crate::meta_match::match_::matcher_info::get_first_discr_pos(info);
    let end = crate::meta_match::match_::matcher_info::get_first_alt_pos(info);
    let discrs = xs[first.min(xs.len())..end.min(xs.len())].to_vec();
    MatchDeclParts {
        params,
        motive,
        alts,
        discrs,
    }
}

/// `mkArrow`s of `discr = pattern` for each pair, closed over `discrs ++ vars` (the `notAlt` of an
/// alternative).
fn mk_not_alt(m: &mut MetaM<'_>, discrs: &[Expr], patterns: &[Expr], vars: &[Expr]) -> R<Expr> {
    let mut not_alt = mk_const0(FALSE.get());
    for (discr, pattern) in discrs.iter().rev().zip(patterns.iter().rev()) {
        let eq = mk_eq_heq(m, discr.clone(), pattern.clone())?;
        not_alt = mk_arrow(m, eq, not_alt)?;
    }
    let mut all = discrs.to_vec();
    all.extend(vars.iter().cloned());
    mk_forall_fvars(m, &all, not_alt)
}

fn overlap_hyps(
    m: &mut MetaM<'_>,
    info: &MatcherInfo,
    i: usize,
    not_alts: &[Expr],
    patterns: &[Expr],
) -> R<Vec<Expr>> {
    let mut hs = Vec::new();
    for overlapped_by in overlaps_overlapping(info.overlaps(), &nat(i)) {
        let not_alt = not_alts
            .get(small(&overlapped_by))
            .cloned()
            .unwrap_or_else(default_expr);
        let h =
            crate::meta::basic_misc::exports::instantiate_forall(m, not_alt, &larray(patterns))?;
        if let Some(h) = simp_h_q(m, &h, patterns.len())? {
            hs.push(h);
        }
    }
    trace(m, MATCH_EQS.get(), || m!("hs: ", expr_list_msg(&hs)))?;
    Ok(hs)
}

fn concat(parts: &[&[Expr]]) -> Vec<Expr> {
    parts.iter().flat_map(|p| p.iter().cloned()).collect()
}

/// `getEquationsForImpl.go matchDeclName baseName splitterName`: the equation theorems and the
/// splitter of `matchDeclName`, registered in `matchEqnsExt`.
pub fn get_equations_for_impl_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    base_name: &Name,
    splitter_name: &Name,
) -> R<()> {
    let cfg = eta_none_config(m);
    crate::meta::imports::with_config(m, cfg, |m| {
        let const_info = crate::core::rt::monad_env::get_const_info(m, (match_decl_name).clone())?;
        let cval = crate::data::vocab::declaration::to_constant_val(&const_info);
        let us: List<lean_types::lean::level::Level> = list(
            vec_of(cval.level_params())
                .into_iter()
                .map(lean_types::lean::level::Level::param)
                .collect(),
        );
        let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
            return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
        };
        let num_discr_eqs = get_num_eqs_from_discr_infos(match_info.discr_infos());
        m.forall_telescope_reducing(cval.r#type().clone(), false, false, |m, xs, _| {
            let parts = split_matcher_args(xs, &match_info);
            let mut eqn_names = Vec::new();
            let mut not_alts: Vec<Expr> = Vec::new();
            let mut idx = 1;
            let mut splitter_alt_infos = Vec::new();
            for i in 0..parts.alts.len() {
                let alt_info = match_info
                    .alt_infos()
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| AltParamInfo::mk(Nat::small(0), Nat::small(0), false));
                let thm_name = append_index_after(
                    &Name::str(base_name.clone(), lean_obj::LString::new("eq")),
                    idx,
                );
                eqn_names.push(thm_name.clone());
                let alt_type = infer_type(m, &parts.alts[i])?;
                let (not_alt, splitter_alt_info) = forall_alt_telescope(
                    m,
                    &alt_type,
                    &alt_info,
                    num_discr_eqs,
                    &mut |m, ys, _eqs, rhs_args, _arg_mask, alt_result_type| {
                        let patterns = get_app_args(&alt_result_type);
                        let hs = overlap_hyps(m, &match_info, i, &not_alts, &patterns)?;
                        let has_unit_thunk = ys.is_empty() && hs.is_empty() && num_discr_eqs == 0;
                        let splitter_alt_info =
                            AltParamInfo::mk(nat(ys.len()), nat(hs.len()), has_unit_thunk);
                        let not_alt = mk_not_alt(m, &parts.discrs, &patterns, &ys)?;
                        with_new_alts(
                            m,
                            num_discr_eqs,
                            &parts.discrs,
                            &patterns,
                            &parts.alts,
                            &mut |m, alts| {
                                let alt = alts.get(i).cloned().unwrap_or_else(default_expr);
                                let lhs = mk_app_n(
                                    mk_const(cval.name().clone(), us.clone()),
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &patterns,
                                        &alts,
                                    ]),
                                );
                                let rhs = mk_app_n(alt, &rhs_args);
                                let thm_type = mk_eq(m, lhs, rhs)?;
                                let thm_type = mk_arrow_n(m, &hs, thm_type)?;
                                let thm_type = mk_forall_fvars(
                                    m,
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &ys,
                                        &alts,
                                    ]),
                                    thm_type,
                                )?;
                                let thm_type = unfold_named_pattern(m, &thm_type)?;
                                let thm_val = prove_cond_eq_thm(
                                    m,
                                    match_decl_name,
                                    &thm_type,
                                    &Nat::small(0),
                                    0,
                                )?;
                                add_decl(
                                    m,
                                    thm_decl(
                                        thm_name.clone(),
                                        cval.level_params().clone(),
                                        thm_type,
                                        thm_val,
                                    ),
                                )?;
                                Ok((not_alt.clone(), splitter_alt_info.clone()))
                            },
                        )
                    },
                )?;
                not_alts.push(not_alt);
                splitter_alt_infos.push(splitter_alt_info);
                idx += 1;
            }
            let splitter_match_info = match_info
                .clone()
                .with_alt_infos(LArray::from_vec(splitter_alt_infos));
            let named = Closure::from_fn(1, |mut args: Vec<Obj>| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                Obj::boxed(is_named_pattern(&e) as usize)
            });
            let needs_splitter = !overlaps_is_empty(match_info.overlaps())
                || crate::data::util::find_expr::find_q(&named.into_obj(), cval.r#type())
                    .get()
                    .is_some();
            if needs_splitter {
                crate::meta_match::match_::match_::with_mk_matcher_input(
                    m,
                    match_decl_name,
                    true,
                    |m, input| {
                        use lean_types::lean::meta::r#match::r#match::MkMatcherInputApi;
                        let input = input
                            .with_matcher_name(splitter_name.clone())
                            .with_is_splitter(lean_types::Option::some(
                                match_info.overlaps().clone(),
                            ));
                        let res = crate::meta_match::match_::match_::mk_matcher(m, &input)?;
                        use lean_types::lean::meta::r#match::basic::MatcherResultApi;
                        Closure::from_obj(res.add_matcher().clone())
                            .into_call(m, Vec::new())
                            .map(drop)
                            .map_err(Exception::from_obj)
                    },
                )?;
            } else {
                let decl = Declaration::defn_decl(DefinitionVal::mk(
                    lean_types::lean::declaration::ConstantVal::mk(
                        splitter_name.clone(),
                        cval.level_params().clone(),
                        cval.r#type().clone(),
                    ),
                    mk_const(match_decl_name.clone(), us.clone()),
                    ReducibilityHints::abbrev(),
                    DefinitionSafety::Safe,
                    List::cons(splitter_name.clone(), List::nil()),
                ));
                add_decl(m, decl.clone())?;
                crate::meta::basic_misc::exports::set_inline_attribute(
                    m,
                    splitter_name.clone(),
                    lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
                )?;
                crate::env::core_m_ops::compile_decl(m.inner_mut(), decl, false)?;
            }
            let result = MatchEqns::mk(
                LArray::from_vec(eqn_names),
                splitter_name.clone(),
                splitter_match_info,
            );
            crate::meta_match::match_::match_eqs_ext::exports::register_match_eqns(
                m.inner_mut(),
                match_decl_name.clone(),
                result,
            )?;
            Ok(())
        })
    })
}

/// `genMatchCongrEqnsImpl.go matchDeclName`: the generalized (congruence) equation theorems.
pub fn gen_match_congr_eqns_impl_go(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<()> {
    let cfg = eta_none_config(m);
    crate::meta::imports::with_config(m, cfg, |m| {
        let cfg = eta_none_config(m);
        crate::meta::imports::with_config(m, cfg, |m| {
            let const_info =
                crate::core::rt::monad_env::get_const_info(m, (match_decl_name).clone())?;
            let cval = crate::data::vocab::declaration::to_constant_val(&const_info);
            let us: List<lean_types::lean::level::Level> = list(
                vec_of(cval.level_params())
                    .into_iter()
                    .map(lean_types::lean::level::Level::param)
                    .collect(),
            );
            let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
                return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
            };
            let num_discr_eqs = get_num_discr_eqs(&match_info);
            m.forall_telescope_reducing(cval.r#type().clone(), false, false, |m, xs, _| {
                let parts = split_matcher_args(xs, &match_info);
                let mut not_alts: Vec<Expr> = Vec::new();
                let mut idx = 1;
                for i in 0..parts.alts.len() {
                    let alt_info =
                        match_info.alt_infos().get(i).cloned().unwrap_or_else(|| {
                            AltParamInfo::mk(Nat::small(0), Nat::small(0), false)
                        });
                    let thm_name = append_index_after(
                        &Name::str(match_decl_name.clone(), lean_obj::LString::new("congr_eq")),
                        idx,
                    );
                    let alt = parts.alts[i].clone();
                    let alt_type = infer_type(m, &alt)?;
                    let not_alt = forall_alt_vars_telescope(
                        m,
                        &alt_type,
                        &alt_info,
                        &mut |m, alt_vars, args, _mask, alt_result_type| {
                            let patterns =
                                m.forall_telescope(alt_result_type.clone(), false, |_, _, t| {
                                    Ok(get_app_args(&t))
                                })?;
                            let mut heqs_types = Vec::new();
                            for (discr, pattern) in parts.discrs.iter().zip(patterns.iter()) {
                                let heq_type = mk_eq_heq(m, discr.clone(), pattern.clone())?;
                                heqs_types.push((
                                    append_index_after(HEQ.get(), heqs_types.len() + 1),
                                    heq_type,
                                ));
                            }
                            with_local_decls_dnd(m, &heqs_types, &mut |m, heqs| {
                                let rhs = mk_app_discr_eqs(
                                    m,
                                    &mk_app_n(alt.clone(), &args),
                                    &heqs,
                                    num_discr_eqs,
                                )?;
                                let hs = overlap_hyps(m, &match_info, i, &not_alts, &patterns)?;
                                let not_alt = mk_not_alt(m, &parts.discrs, &patterns, &alt_vars)?;
                                let lhs = mk_app_n(
                                    mk_const(cval.name().clone(), us.clone()),
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &parts.discrs,
                                        &parts.alts,
                                    ]),
                                );
                                let thm_type =
                                    crate::meta::app_builder::exports::mk_heq(m, lhs, rhs)?;
                                let thm_type = mk_arrow_n(m, &hs, thm_type)?;
                                let thm_type = mk_forall_fvars(
                                    m,
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &parts.discrs,
                                        &parts.alts,
                                        &alt_vars,
                                        &heqs,
                                    ]),
                                    thm_type,
                                )?;
                                let thm_type = unfold_named_pattern(m, &thm_type)?;
                                let heq_pos = parts.params.len()
                                    + 1
                                    + parts.discrs.len()
                                    + parts.alts.len()
                                    + alt_vars.len();
                                let thm_val = prove_cond_eq_thm(
                                    m,
                                    match_decl_name,
                                    &thm_type,
                                    &nat(heq_pos),
                                    heqs.len(),
                                )?;
                                if !crate::env::environment::contains(
                                    m.env().clone(),
                                    thm_name.clone(),
                                    false,
                                ) {
                                    add_decl(
                                        m,
                                        thm_decl(
                                            thm_name.clone(),
                                            cval.level_params().clone(),
                                            thm_type,
                                            thm_val,
                                        ),
                                    )?;
                                }
                                Ok(not_alt)
                            })
                        },
                    )?;
                    not_alts.push(not_alt);
                    idx += 1;
                }
                Ok(())
            })
        })
    })
}

/// `withLocalDeclsDND declInfos k`.
fn with_local_decls_dnd<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    fn go<T>(
        m: &mut MetaM<'_>,
        decls: &[(Name, Expr)],
        i: usize,
        acc: Vec<Expr>,
        k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
    ) -> R<T> {
        match decls.get(i) {
            Some((n, t)) => with_local_decl_d(m, n.clone(), t.clone(), |m, x| {
                let mut acc = acc;
                acc.push(x);
                go(m, decls, i + 1, acc, k)
            }),
            None => k(m, acc),
        }
    }
    go(m, decls, 0, Vec::new(), k)
}

/// The splitter's name, `` baseName ++ `splitter `` (`base_name`: the matcher's, made private).
/// `Name.append` puts it before the macro scopes of a matcher a macro or a deriving handler named.
pub fn splitter_name(base_name: &Name) -> Name {
    name_append(base_name, &crate::data::names::name(&["splitter"]))
}

/// `getEquationsForImpl matchDeclName` (`@[export lean_get_match_equations_for]`): realizes the
/// equations and splitter of `matchDeclName` and reads them back from `matchEqnsExt`.
pub fn get_equations_for_impl(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<MatchEqns> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi};
        use lean_types::lean::meta::r#match::match_eqs_ext::{
            MatchEqnsExtState, MatchEqnsExtStateApi,
        };
        let base_name = crate::core::modifiers::mk_private_name(&m.env(), match_decl_name.clone());
        let splitter_name = splitter_name(&base_name);
        let (a, b, c) = (
            lean_obj::Shared::new(match_decl_name.clone()),
            lean_obj::Shared::new(base_name),
            lean_obj::Shared::new(splitter_name.clone()),
        );
        let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
            get_equations_for_impl_go(m, a.get(), b.get(), c.get())
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj)
        });
        crate::meta::realize::exports::realize_const(
            m,
            match_decl_name.clone(),
            splitter_name.clone(),
            realize.into_obj(),
        )?;
        let ext = crate::lean_globals::lean::meta::r#match::match_eqs_ext::MATCH_EQNS_EXT.get();
        let inst =
        crate::lean_globals::lean::meta::r#match::match_eqs_ext::INST_INHABITED_MATCH_EQNS_EXT_STATE.get();
        let mode = AsyncMode::r#async(AsyncBranch::AsyncEnv);
        let s: MatchEqnsExtState = crate::core::rt::compat::env_ext_get_state_unsafe(
            inst,
            ext,
            m.env().clone(),
            &mode,
            splitter_name,
            false,
        );
        let map: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, MatchEqns> =
            Value::from_obj(s.map().clone());
        let found = crate::data::data::persistent_hash_map::find_q(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone(),
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .clone(),
            &map,
            match_decl_name.clone(),
        );
        match found.get() {
            Some(eqns) => Ok(eqns.clone()),
            None => throw_error(
                m,
                m!(
                    "failed to retrieve match equations for `",
                    match_decl_name,
                    "` after realization"
                ),
            ),
        }
    }
}

/// `genMatchCongrEqnsImpl matchDeclName` (`@[export lean_get_congr_match_equations_for]`):
/// realizes the congruence equations of `matchDeclName` and returns their names.
pub fn gen_match_congr_eqns_impl(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<Vec<Name>> {
    let first_eqn_name = Name::str(
        match_decl_name.clone(),
        lean_obj::LString::new("congr_eq_1"),
    );
    let a = lean_obj::Shared::new(match_decl_name.clone());
    let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        gen_match_congr_eqns_impl_go(m, a.get())
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    crate::meta::realize::exports::realize_const(
        m,
        match_decl_name.clone(),
        first_eqn_name,
        realize.into_obj(),
    )?;
    let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
        return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
    };
    let base = Name::str(match_decl_name.clone(), lean_obj::LString::new("congr_eq"));
    Ok(
        (0..crate::meta_match::match_::matcher_info::num_alts(&match_info))
            .map(|i| append_index_after(&base, i + 1))
            .collect(),
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.mkAppDiscrEqs", boxed)]
    pub fn mk_app_discr_eqs(
        m: &mut MetaM<'_>,
        alt: Expr,
        heqs: LArray<Expr>,
        num_discr_eqs: Nat,
    ) -> R<Expr> {
        super::mk_app_discr_eqs(m, &alt, &vec_of_array(&heqs), small(&num_discr_eqs))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.proveCondEqThm", boxed)]
    pub fn prove_cond_eq_thm(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        ty: Expr,
        heq_pos: Nat,
        heq_num: Nat,
    ) -> R<Expr> {
        super::prove_cond_eq_thm(m, &match_decl_name, &ty, &heq_pos, small(&heq_num))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.getEquationsForImpl.go", owned_slots = [0], boxed)]
    pub fn get_equations_for_impl_go(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        base_name: Name,
        splitter_name: Name,
    ) -> R<()> {
        super::get_equations_for_impl_go(m, &match_decl_name, &base_name, &splitter_name)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.genMatchCongrEqnsImpl.go", owned_slots = [0], boxed)]
    pub fn gen_match_congr_eqns_impl_go(m: &mut MetaM<'_>, match_decl_name: Name) -> R<()> {
        super::gen_match_congr_eqns_impl_go(m, &match_decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.getEquationsForImpl", symbol = "lean_get_match_equations_for", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn get_equations_for_impl(m: &mut MetaM<'_>, match_decl_name: Name) -> R<MatchEqns> {
        super::get_equations_for_impl(m, &match_decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.genMatchCongrEqnsImpl", symbol = "lean_get_congr_match_equations_for", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn gen_match_congr_eqns_impl(m: &mut MetaM<'_>, match_decl_name: Name) -> R<LArray<Name>> {
        Ok(LArray::from_vec(super::gen_match_congr_eqns_impl(
            m,
            &match_decl_name,
        )?))
    }
}

/// The private helpers' compiled entries (Lean/Meta/Match/MatchEqs.lean).
pub mod private_entries {
    use super::*;
    use lean_types::init::prelude::NameView;

    fn nat_usize(n: &lean_obj::Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }
    fn vec_e(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }
    /// The continuation `k : Array Expr → MetaM α`, applied in the current context.
    fn call_k(m: &mut MetaM<'_>, k: Obj, xs: Vec<Expr>) -> R<Obj> {
        Closure::from_obj(k)
            .into_call(m, vec![LArray::from_vec(xs).into_obj()])
            .map_err(Value::from_obj)
    }
    /// `mkAppDiscrEqs.go alt heqs numDiscrEqs e ty i`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.mkAppDiscrEqs.go",
        boxed
    )]
    pub fn mk_app_discr_eqs_go_e(
        m: &mut MetaM<'_>,
        alt: Expr,
        heqs: LArray<Expr>,
        num_discr_eqs: lean_obj::Nat,
        e: Expr,
        ty: Expr,
        i: &lean_obj::Nat,
    ) -> R<Expr> {
        super::mk_app_discr_eqs_go(
            m,
            &alt,
            &vec_e(&heqs),
            nat_usize(&num_discr_eqs),
            e,
            ty,
            nat_usize(i),
        )
    }
    /// `withNewAlts numDiscrEqs discrs patterns alts k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.withNewAlts", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_alts_e(
        m: &mut MetaM<'_>,
        num_discr_eqs: &lean_obj::Nat,
        discrs: LArray<Expr>,
        patterns: LArray<Expr>,
        alts: LArray<Expr>,
        k: Obj,
    ) -> R<Obj> {
        super::with_new_alts(
            m,
            nat_usize(num_discr_eqs),
            &vec_e(&discrs),
            &vec_e(&patterns),
            &vec_e(&alts),
            &mut |m, xs| call_k(m, k.clone(), xs),
        )
    }
    /// `withNewAlts.go discrs patterns alts k i altsNew`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.withNewAlts.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_new_alts_go_e(
        m: &mut MetaM<'_>,
        discrs: LArray<Expr>,
        patterns: LArray<Expr>,
        alts: LArray<Expr>,
        k: Obj,
        i: lean_obj::Nat,
        alts_new: LArray<Expr>,
    ) -> R<Obj> {
        super::with_new_alts_go(
            m,
            &discrs,
            &patterns,
            &vec_e(&alts),
            nat_usize(&i),
            vec_e(&alts_new),
            &mut |m, xs| call_k(m, k.clone(), xs),
        )
    }

    /// `substSomeVar mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.substSomeVar",
        boxed
    )]
    pub fn subst_some_var(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::subst_some_var(m, &mvar_id)?))
    }
    /// `unfoldElimOffset mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.unfoldElimOffset",
        boxed
    )]
    pub fn unfold_elim_offset(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<MVarId> {
        super::unfold_elim_offset(m, &mvar_id)
    }
    /// `proveCondEqThm.go matchDeclName mvarId depth`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.proveCondEqThm.go",
        boxed
    )]
    pub fn prove_cond_eq_thm_go(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        mvar_id: MVarId,
        depth: &lean_obj::Nat,
    ) -> R<()> {
        let d = depth.to_u64().map_or(usize::MAX, |d| d as usize);
        super::prove_cond_eq_thm_go(m, &match_decl_name, mvar_id, d)
    }
    /// `isMatchEqName? env n`: the matcher of an equation (or splitter) name, through its private
    /// prefix.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.isMatchEqName?")]
    pub fn is_match_eq_name_q(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> lean_types::Option<Name> {
        let NameView::Str { pre, str } = n.view() else {
            return lean_types::Option::none();
        };
        let s = str.as_str();
        if !(crate::meta::eqns::is_eqn_reserved_name_suffix(s) || s == "splitter") {
            return lean_types::Option::none();
        }
        let Some(p) = crate::core::private_name::private_to_user_name_q(pre.clone())
            .get()
            .cloned()
        else {
            return lean_types::Option::none();
        };
        if !crate::meta_match::match_::matcher_info::is_matcher_core(&env, &p) {
            return lean_types::Option::none();
        }
        lean_types::Option::some(p)
    }
    /// `isMatchCongrEqName? env n`: the matcher of a congruence equation name.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.isMatchCongrEqName?"
    )]
    pub fn is_match_congr_eq_name_q(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> lean_types::Option<Name> {
        let NameView::Str { pre, str } = n.view() else {
            return lean_types::Option::none();
        };
        if !crate::meta_match::match_::basic::is_congr_eqn_reserved_name_suffix(str.as_str())
            || !crate::meta_match::match_::matcher_info::is_matcher_core(&env, pre)
        {
            return lean_types::Option::none();
        }
        lean_types::Option::some(pre.clone())
    }
}

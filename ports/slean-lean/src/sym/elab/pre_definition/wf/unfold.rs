//! Port of `rwFixEq`, `isForallMotive` and `splitMatchOrCasesOn` from Lean v4.37.0's
//! `src/Lean/Elab/PreDefinition/WF/Unfold.lean` (Copyright (c) 2022 Microsoft Corporation, Apache
//! 2.0): steps of the unfolding lemma of a function defined by well-founded recursion.

use crate::core::rt::message::{of_expr, of_str};
use crate::core::rt::trace::prepend_error;
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n, mk_lambda_fvars};
use crate::sym::elab::pre_definition::structural::eqns::with_context;
use crate::sym::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp;
use lean_types::lean::meta::r#match::matcher_info::MatcherInfo;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

names! {
    WF_FIX = "WellFounded.fix";
    WF_FIX_EQ = "WellFounded.fix_eq";
    NAT_FIX = "WellFounded.Nat.fix";
    NAT_FIX_EQ = "WellFounded.Nat.fix_eq";
    RW_FIX_EQ = "rwFixEq";
}

/// `e.eq?`.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = crate::data::util::recognizers::eq_q(e).get().cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

/// `rwFixEq mvarId`: the goal's `WellFounded.fix` (or `WellFounded.Nat.fix`) application on the
/// left unrolled once with its `fix_eq`.
pub fn rw_fix_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<MVarId> {
    ::lean_obj::retype_result(with_context(m, mvar_id, |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.rwFixEq Lean.Elab.PreDefinition.WF.Unfold:34:41: unreachable code has been reached",
            );
            return Err(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone(),
            );
        };
        let all =
            lean_obj::closure::Closure::from_fn(1, |_| lean_types::Boxed::new(true).into_obj());
        let delta = crate::meta::meta_tactic::delta::exports::delta_q(
            m.inner_mut(),
            lhs.clone(),
            all.into_obj(),
            false,
        )?;
        let Some(lhs2) = delta.get().cloned() else {
            return throw(m, c(of_str("rwFixEq: cannot delta-reduce "), of_expr(&lhs)));
        };
        let levels = || {
            crate::data::vocab::expr::const_levels_bang(&crate::data::vocab::expr::get_app_fn(
                &lhs2,
            ))
        };
        let h = if crate::meta::expr_match::safe::app_args_m(m, &lhs2, WF_FIX.get(), 6).is_some() {
            mk_app_n(
                Expr::r#const(WF_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else if crate::meta::expr_match::safe::app_args_m(m, &lhs2, NAT_FIX.get(), 5).is_some() {
            mk_app_n(
                Expr::r#const(NAT_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else {
            let msg = c(
                of_str("expected saturated fixed-point application in "),
                of_expr(&lhs2),
            );
            return crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                RW_FIX_EQ.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            )
            .map(lean_obj::Value::from_obj);
        };
        let f =
            crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&lhs2));
        let x = crate::data::vocab::expr::app_arg_bang(&lhs2);
        let fx_ty = m.infer_type(Expr::app(f.clone(), x.clone()))?;
        let ftype = crate::data::vocab::expr::binding_domain_bang(&fx_ty);
        let lhs_fn = crate::data::vocab::expr::app_fn_bang(&lhs);
        let f2 = m.forall_telescope_reducing_aux(ftype, Some(2), false, false, |m, ys, _| {
            let y0 = crate::sym::elab::pre_definition::util::get_bang(ys, 0);
            mk_lambda_fvars(m, ys, Expr::app(lhs_fn.clone(), y0))
        })?;
        let lhs_new = Expr::app(Expr::app(f, x), f2);
        let target_new = crate::meta::app_builder::exports::mk_eq(m, lhs_new, rhs)?;
        let mvar_new = crate::meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = crate::meta::app_builder::exports::mk_eq_trans(m, h, mvar_new.clone())?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(crate::data::vocab::expr::mvar_id_bang(&mvar_new))
    }))
}

/// `isForallMotive matcherApp`: the motive's codomain without its leading (non-dependent)
/// `∀`, when the motive is one.
pub fn is_forall_motive(m: &mut MetaM<'_>, matcher_app: &MatcherApp) -> Res<Option<Expr>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    let n = matcher_app.discrs().len();
    crate::sym::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
        m,
        matcher_app.motive().clone(),
        n,
        |m, xs, t| {
            if xs.len() == n && matches!(t.view(), lean_types::lean::expr::ExprView::ForallE { .. })
            {
                let body = crate::data::vocab::expr::binding_body_bang(&t);
                if !slean_leanobj::loose_bvars::has_loose_bvar_at(&body, &lean_obj::Nat::small(0)) {
                    return Ok(Some(mk_lambda_fvars(m, xs, body)?));
                }
            }
            Ok(None)
        },
    )
}

/// `splitMatchOrCasesOn mvarId e matcherInfo`: `Split.splitMatch`, or `cases` on the major
/// premise of a `casesOn` application.
pub fn split_match_or_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    matcher_info: &MatcherInfo,
) -> Res<lean_types::List<MVarId>> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    if {
        use crate::core::rt::core_m::CoreOps;
        let env = m.inner().env();
        crate::meta_match::match_::matcher_info::exports::is_matcher_app_core(env, e)
    } {
        return crate::tactic::meta::tactic::split::exports::split_match(
            m,
            mvar_id.clone(),
            e.clone(),
        );
    }
    let args = get_app(e).1;
    let i = matcher_info
        .num_params()
        .to_u64()
        .unwrap_or(u64::MAX)
        .saturating_add(matcher_info.num_discrs().to_u64().unwrap_or(u64::MAX));
    let discr = crate::sym::elab::pre_definition::util::get_bang(
        &args,
        usize::try_from(i).unwrap_or(usize::MAX),
    );
    if !matches!(discr.view(), lean_types::lean::expr::ExprView::Fvar { .. }) {
        return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(
            "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.splitMatchOrCasesOn Lean.Elab.PreDefinition.WF.Unfold:79:4: assertion violation: discr.isFVar\n    ",
        ));
    }
    let fvar = crate::data::vocab::expr::fvar_id_bang(&discr);
    let subgoals = crate::tactic::meta::tactic::cases::exports::mvar_cases(
        m,
        mvar_id.clone(),
        fvar,
        LArray::from_vec(Vec::new()),
        false,
        lean_types::Option::none(),
    )?;
    use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
    use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
    let ids: Vec<MVarId> = subgoals
        .iter()
        .map(|g| g.to_induction_subgoal().mvar_id().clone())
        .collect();
    Ok(ids
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, g| lean_types::List::cons(g, l)))
}

// ----- C entries (the compiled signatures' argument forms)

/// `rwFixEq mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.rwFixEq",
    boxed
)]
pub fn entry_rw_fix_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    rw_fix_eq(m, &mvar_id)
}

/// `isForallMotive matcherApp`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.isForallMotive",
    boxed
)]
pub fn entry_is_forall_motive(
    m: &mut MetaM<'_>,
    matcher_app: MatcherApp,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(is_forall_motive(
        m,
        &matcher_app,
    )?))
}

/// `splitMatchOrCasesOn mvarId e matcherInfo`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.splitMatchOrCasesOn",
    boxed
)]
pub fn entry_split_match_or_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    e: Expr,
    matcher_info: &MatcherInfo,
) -> Res<lean_types::List<MVarId>> {
    split_match_or_cases_on(m, &mvar_id, &e, matcher_info)
}

// ------------------------------------------------------------------ the unfolding theorems

names! {
    ELAB_DEFINITION_WF = "Elab.definition.wf";
    TACTIC_HYGIENIC = "tactic.hygienic";
}

/// `unfoldThmSuffix`.
const UNFOLD_THM_SUFFIX: &str = "eq_def";

/// `withOptions (tactic.hygienic.set · false) x` in `MetaM`.
pub(crate) fn without_hygiene<R>(m: &mut MetaM<'_>, x: &dyn Fn(&mut MetaM<'_>) -> R) -> R {
    crate::meta::synth_instance::with_options_unrestricted_meta(
        m,
        |o| crate::data::data::options::set_bool(o, TACTIC_HYGIENIC.get().clone(), false),
        x,
    )
}

/// The theorem `name : ∀ xs, type` proved by `value`, with the definition's universe
/// parameters, then its `defeq` attribute inferred.
fn add_unfold_theorem(
    m: &mut MetaM<'_>,
    name: &Name,
    level_params: &lean_types::List<Name>,
    xs: &[Expr],
    ty: Expr,
    main: &Expr,
) -> Res<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
    };
    let value = m.instantiate_mvars(main.clone());
    let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(m, xs, ty)?;
    let ty = crate::meta::let_to_have::let_to_have(m, ty)?;
    let value = mk_lambda_fvars(m, xs, value)?;
    let decl = Declaration::thm_decl(TheoremVal::mk(
        ConstantVal::mk(name.clone(), level_params.clone(), ty),
        value,
        lean_types::List::cons(name.clone(), lean_types::List::nil()),
    ));
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
    crate::meta::def_eq_attrib::infer_def_eq_attr(m, name.clone())?;
    Ok(())
}

/// `mkBinaryUnfoldEq preDef unaryPreDefName`: the unfolding theorem of a function of the clique,
/// a specialization (by defeq) of the unary (or binary) function's.
#[lean_obj::lean_export("Lean.Elab.WF.mkBinaryUnfoldEq", boxed)]
pub fn mk_binary_unfold_eq(
    m: &mut MetaM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    unary_pre_def_name: Name,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    let name = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.env(),
        pre_def.decl_name().clone(),
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let unary_eq_name = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.env(),
        unary_pre_def_name,
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let unary_eq_msg = crate::data::vocab::message::message_of_name(unary_eq_name.clone());
    let msg = c(
        c(
            c(
                of_str("Cannot derive "),
                crate::data::vocab::message::message_of_name(name.clone()),
            ),
            of_str(" from "),
        ),
        unary_eq_msg.clone(),
    );
    prepend_error(m, msg, |m| {
        without_hygiene(m, &|m| {
            crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
                m,
                pre_def.value().clone(),
                |m, xs, body| {
                    let us: Vec<lean_types::lean::level::Level> = pre_def
                        .level_params()
                        .iter()
                        .map(|n| lean_types::lean::level::Level::param(n.clone()))
                        .collect();
                    let lhs = mk_app_n(
                        Expr::r#const(pre_def.decl_name().clone(), lean_types::List::from_vec(us)),
                        xs,
                    );
                    let ty = crate::meta::app_builder::exports::mk_eq(m, lhs, body)?;
                    let main =
                        crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                            m,
                            ty.clone(),
                            Name::anonymous(),
                        )?;
                    let mvar_id = crate::data::vocab::expr::mvar_id_bang(&main);
                    // unfold the function
                    let mvar_id = crate::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?;
                    use lean_types::init::meta::defs::{
                        ApplyConfig, ApplyConfigApi, ApplyNewGoals,
                    };
                    let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true);
                    let mvar_ids = crate::meta::meta_tactic::apply::exports::apply_const(
                        m,
                        mvar_id.clone(),
                        unary_eq_name.clone(),
                        cfg,
                    )?;
                    use lean_types::ListApi;
                    if mvar_ids.iter().next().is_some() {
                        let msg = c(
                            c(
                                c(
                                    c(of_str("Failed to apply `"), unary_eq_msg.clone()),
                                    of_str("` to `"),
                                ),
                                {
                                    use lean_types::lean::message::{MessageData, MessageDataApi};
                                    MessageData::of_goal(mvar_id)
                                },
                            ),
                            of_str("`"),
                        );
                        return throw(m, msg);
                    }
                    add_unfold_theorem(m, &name, pre_def.level_params(), xs, ty, &main)?;
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF.get(), || {
                        c(
                            of_str("mkBinaryUnfoldEq defined "),
                            crate::data::vocab::message_format::of_const_name_port(
                                name.clone(),
                                false,
                            ),
                        )
                    })
                },
            )
        })
    })
}

/// `withoutExporting x` in `MetaM`.
pub(crate) fn without_exporting_meta<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.env();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(m);
    }
    crate::meta::imports::meta_modify_env(m, |e| crate::env::environment::set_exporting(e, false));
    let r = x(m);
    crate::meta::imports::meta_modify_env(m, |e| crate::env::environment::set_exporting(e, old));
    r
}

/// `mkUnfoldEq preDef unaryPreDefName wfPreprocessProof`: the unfolding theorem `f.eq_def` of the
/// unary (or only) function, through the preprocessing's proof, `WellFounded.fix_eq` and the
/// matcher-pushing simp of `mkUnfoldProof`.
#[lean_obj::lean_export("Lean.Elab.WF.mkUnfoldEq", boxed)]
pub fn mk_unfold_eq(
    m: &mut MetaM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    unary_pre_def_name: Name,
    wf_preprocess_proof: lean_types::lean::meta::tactic::simp::types::Result,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
    let name = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.env(),
        pre_def.decl_name().clone(),
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let msg = c(
        of_str("Cannot derive unfold equation "),
        crate::data::vocab::message::message_of_name(name.clone()),
    );
    prepend_error(m, msg, |m| {
        without_hygiene(m, &|m| {
            without_exporting_meta(m, |m| {
                crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
                    m,
                    pre_def.value().clone(),
                    |m, xs, body| {
                        let us: Vec<lean_types::lean::level::Level> = pre_def
                            .level_params()
                            .iter()
                            .map(|n| lean_types::lean::level::Level::param(n.clone()))
                            .collect();
                        let lhs = mk_app_n(
                            Expr::r#const(
                                pre_def.decl_name().clone(),
                                lean_types::List::from_vec(us),
                            ),
                            xs,
                        );
                        let ty = crate::meta::app_builder::exports::mk_eq(m, lhs, body)?;
                        let main =
                            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                                m,
                                ty.clone(),
                                Name::anonymous(),
                            )?;
                        let mvar_id = crate::data::vocab::expr::mvar_id_bang(&main);
                        let extra = crate::simp::types::exports::result_add_extra_args(
                            m,
                            wf_preprocess_proof.clone(),
                            &LArray::from_vec(xs.to_vec()),
                        )?;
                        let head = SimpResult::mk(
                            crate::data::vocab::expr::app_fn_bang(&ty),
                            lean_types::Option::none(),
                            true,
                        );
                        let proof = crate::simp::types::exports::mk_congr(m, head, extra)?;
                        let mvar_id = crate::simp::main::exports::apply_simp_result_to_target(
                            m, mvar_id, &ty, proof,
                        )?;
                        let mvar_id = if *pre_def.decl_name() != unary_pre_def_name {
                            crate::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?
                        } else {
                            mvar_id
                        };
                        let mvar_id = rw_fix_eq(m, &mvar_id)?;
                        crate::sym::elab::pre_definition::wf::unfold::entry_mk_unfold_proof(
                            m,
                            pre_def.decl_name().clone(),
                            mvar_id,
                        )?;
                        add_unfold_theorem(m, &name, pre_def.level_params(), xs, ty, &main)?;
                        crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF.get(), || {
                            c(
                                of_str("mkUnfoldEq defined "),
                                crate::data::vocab::message_format::of_const_name_port(
                                    name.clone(),
                                    false,
                                ),
                            )
                        })
                    },
                )
            })
        })
    })
}

// ------------------------------------------------------------------ the match argument pushers

names! {
    ARG_PUSHER = "_arg_pusher";
    U_NAME = "u";
    V_NAME = "v";
    ALPHA = "«α»";
    pub(crate) BETA = "«β»";
    F_NAME = "f";
    X_NAME = "x";
    REL = "rel";
    Y_NAME = "y";
    H_NAME = "h";
}

const MK_MATCH_ARG_PUSHER: &str =
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.mkMatchArgPusher";

fn nat_usize(n: &lean_obj::Nat) -> usize {
    n.to_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX)
}

/// `withLocalDeclD n type k`.
fn with_local_decl_d<R>(
    m: &mut MetaM<'_>,
    n: &Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    m.with_local_decl(
        n.clone(),
        lean_types::lean::expr::BinderInfo::Default,
        ty,
        k,
    )
}

/// `mkMatchArgPusher matcherName matcherInfo`: the (realized, private) theorem pushing an extra
/// argument `fun y h => f y` of the matcher's alternatives through the match, `matcherName` with
/// suffix `_arg_pusher`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.mkMatchArgPusher",
    boxed
)]
pub fn mk_match_arg_pusher(
    m: &mut MetaM<'_>,
    matcher_name: Name,
    matcher_info: MatcherInfo,
) -> Res<Name> {
    use crate::core::rt::core_m::CoreOps;
    let env = m.inner().env();
    let name = slean_init::core_data::init::prelude::name_append(
        crate::core::modifiers::mk_private_name(&env, matcher_name.clone()),
        ARG_PUSHER.get().clone(),
    );
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        matcher_name.clone().into_obj(),
        matcher_info.into_obj(),
        name.clone().into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let matcher_name = Name::cast_ref(&caps[0]).clone();
            let matcher_info = MatcherInfo::cast_ref(&caps[1]).clone();
            let name = Name::cast_ref(&caps[2]).clone();
            let msg = c(
                of_str("Cannot create match arg pusher for "),
                crate::data::vocab::message::message_of_name(matcher_name.clone()),
            );
            prepend_error(m, msg, |m| {
                mk_match_arg_pusher_body(m, &matcher_name, &matcher_info, &name)
            })
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|ex| ex.into_obj())
        },
    );
    crate::meta::realize::exports::realize_const(m, matcher_name, name.clone(), act.into_obj())?;
    Ok(name)
}

/// `mkMatchArgPusher`'s realization: the theorem's statement over the matcher's parameters,
/// motive, `α`, `β`, `f`, `rel`, discriminants and alternatives, proved by splitting the match
/// and `rfl`.
fn mk_match_arg_pusher_body(
    m: &mut MetaM<'_>,
    matcher_name: &Name,
    matcher_info: &MatcherInfo,
    name: &Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantValApi, Declaration, TheoremVal, TheoremValApi};
    use lean_types::lean::expr::{BinderInfo, ExprApi};
    use lean_types::lean::level::{Level, LevelApi};
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    let env = m.inner().env();
    let matcher_val = match crate::env::environment::find_q(env, matcher_name.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => crate::data::vocab::declaration::to_constant_val(&info),
        None => {
            return crate::core::rt::monad_env::throw_unknown_constant::<_, lean_obj::Obj>(
                m,
                matcher_name.clone(),
            )
            .map(|_| ());
        }
    };
    let num_params = nat_usize(matcher_info.num_params());
    let num_discrs = nat_usize(matcher_info.num_discrs());
    let num_alts = nat_usize(&crate::meta_match::match_::matcher_info::exports::num_alts(
        matcher_info,
    ));
    let alt_num_params =
        crate::meta_match::match_::matcher_info::exports::alt_num_params(matcher_info.clone());
    let level_params = matcher_val.level_params().clone();
    let matcher_ty = matcher_val.r#type().clone();
    m.forall_telescope_reducing_aux(matcher_ty, Some(num_params.saturating_add(1)), false, false, |m, xs, _| {
        let params: Vec<Expr> = xs.iter().take(num_params).cloned().collect();
        let motive_p = crate::sym::elab::pre_definition::util::get_bang(xs, num_params);
        let u = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), U_NAME.get().clone())?;
        let v = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), V_NAME.get().clone())?;
        let sort_u = Expr::sort(Level::param(u.clone()));
        with_local_decl_d(m, ALPHA.get(), sort_u, |m, alpha| {
            let beta_ty = crate::env::core_m_ops::mk_arrow(
                m.inner_mut(),
                alpha.clone(),
                Expr::sort(Level::param(v.clone())),
            )?;
            with_local_decl_d(m, BETA.get(), beta_ty, |m, beta| {
                let f_ty = Expr::forall_e(
                    X_NAME.get().clone(),
                    alpha.clone(),
                    Expr::app(beta.clone(), Expr::bvar(lean_obj::Nat::from_u64(0))),
                    BinderInfo::Default,
                );
                with_local_decl_d(m, F_NAME.get(), f_ty, |m, f| {
                    let motive_ty = m.infer_type(motive_p.clone())?;
                    let rel_type = m.forall_telescope(motive_ty, false, |m, xs, _| {
                        let body = Expr::forall_e(
                            X_NAME.get().clone(),
                            alpha.clone(),
                            Expr::sort(Level::zero()),
                            BinderInfo::Default,
                        );
                        crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(m, xs, body)
                    })?;
                    with_local_decl_d(m, REL.get(), rel_type, |m, rel| {
                        let motive_ty = m.infer_type(motive_p.clone())?;
                        let motive = m.forall_telescope(motive_ty, false, |m, xs, _| {
                            let motive_body = mk_app_n(motive_p.clone(), xs);
                            let mut rel_args: Vec<Expr> = xs.to_vec();
                            rel_args.push(Expr::bvar(lean_obj::Nat::from_u64(0)));
                            let extra_arg_type = Expr::forall_e(
                                Y_NAME.get().clone(),
                                alpha.clone(),
                                Expr::forall_e(
                                    H_NAME.get().clone(),
                                    mk_app_n(rel.clone(), &rel_args),
                                    Expr::app(beta.clone(), Expr::bvar(lean_obj::Nat::from_u64(1))),
                                    BinderInfo::Default,
                                ),
                                BinderInfo::Default,
                            );
                            let motive_body =
                                crate::env::core_m_ops::mk_arrow(m.inner_mut(), extra_arg_type, motive_body)?;
                            mk_lambda_fvars(m, xs, motive_body)
                        })?;
                        let u_elim = crate::sym::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
                            m,
                            motive.clone(),
                            num_discrs,
                            |m, _, motive_body| crate::meta::infer_type::exports::get_level(m, motive_body),
                        )?;
                        let mut us: Vec<Name> = level_params.iter().cloned().collect();
                        us.push(u.clone());
                        us.push(v.clone());
                        let matcher_levels_p: Vec<Level> =
                            level_params.iter().map(|n| Level::param(n.clone())).collect();
                        let matcher_levels: Vec<Level> = match matcher_info.u_elim_pos_q().get() {
                            None => {
                                if !crate::data::vocab::level::is_zero(&u_elim) {
                                    let msg = c(
                                        c(
                                            of_str("unexpected matcher application for "),
                                            crate::data::vocab::message_format::of_const_name_port(
                                                matcher_name.clone(),
                                                false,
                                            ),
                                        ),
                                        of_str(", motive is not a proposition"),
                                    );
                                    return throw(m, msg);
                                }
                                matcher_levels_p.clone()
                            }
                            Some(pos) => {
                                // `(matcherLevels'.toArray.set! pos uElim).toList`
                                let mut ls = matcher_levels_p.clone();
                                if let Some(slot) = ls.get_mut(nat_usize(pos)) {
                                    *slot = u_elim.clone();
                                }
                                ls
                            }
                        };
                        let lhs = Expr::r#const(
                            matcher_name.clone(),
                            lean_types::List::from_vec(matcher_levels),
                        );
                        let rhs = Expr::r#const(
                            matcher_name.clone(),
                            lean_types::List::from_vec(matcher_levels_p),
                        );
                        let lhs = Expr::app(mk_app_n(lhs, &params), motive.clone());
                        let rhs = Expr::app(mk_app_n(rhs, &params), motive_p.clone());
                        let lhs_ty = m.infer_type(lhs.clone())?;
                        m.forall_telescope_reducing_aux(lhs_ty, Some(num_discrs), false, false, |m, discrs, _| {
                            let lhs = mk_app_n(lhs.clone(), discrs);
                            let rhs = mk_app_n(rhs.clone(), discrs);
                            let lhs_ty = m.infer_type(lhs.clone())?;
                            m.forall_telescope_reducing_aux(lhs_ty, Some(num_alts), false, false, |m, alts, _| {
                                let lhs = mk_app_n(lhs.clone(), alts);
                                let mut rhs = rhs.clone();
                                for (alt, alt_np) in alts.iter().zip(alt_num_params.iter()) {
                                    let alt_ty = m.infer_type(alt.clone())?;
                                    let alt2 = m.forall_telescope_reducing_aux(
                                        alt_ty,
                                        Some(nat_usize(alt_np)),
                                        false,
                                        false,
                                        |m, ys, alt_body_type| {
                                            if !crate::data::vocab::expr::is_forall(&alt_body_type) {
                                                crate::sym::sym_m::lean_panic(&format!(
                                                    "PANIC at {MK_MATCH_ARG_PUSHER} Lean.Elab.PreDefinition.WF.Unfold:146:10: assertion violation: altBodyType.isForall\n          "
                                                ));
                                                return Err(crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                                                    .get()
                                                    .default()
                                                    .clone());
                                            }
                                            let dom = crate::data::vocab::expr::binding_domain_bang(&alt_body_type);
                                            let alt_arg = m.forall_telescope_reducing_aux(dom, Some(2), false, false, |m, ys2, _| {
                                                let y0 = crate::sym::elab::pre_definition::util::get_bang(ys2, 0);
                                                mk_lambda_fvars(m, ys2, Expr::app(f.clone(), y0))
                                            })?;
                                            let mut args: Vec<Expr> = ys.to_vec();
                                            args.push(alt_arg);
                                            mk_lambda_fvars(m, ys, mk_app_n(alt.clone(), &args))
                                        },
                                    )?;
                                    rhs = Expr::app(rhs, alt2);
                                }
                                let mut rel_args: Vec<Expr> = discrs.to_vec();
                                rel_args.push(Expr::bvar(lean_obj::Nat::from_u64(0)));
                                let extra_arg = Expr::lam(
                                    Y_NAME.get().clone(),
                                    alpha.clone(),
                                    Expr::lam(
                                        H_NAME.get().clone(),
                                        mk_app_n(rel.clone(), &rel_args),
                                        Expr::app(f.clone(), Expr::bvar(lean_obj::Nat::from_u64(1))),
                                        BinderInfo::Default,
                                    ),
                                    BinderInfo::Default,
                                );
                                let lhs = Expr::app(lhs, extra_arg);
                                let goal = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs.clone())?;
                                let value = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                                    m,
                                    goal.clone(),
                                    Name::anonymous(),
                                )?;
                                let mvar_id = crate::data::vocab::expr::mvar_id_bang(&value);
                                let mvar_ids = split_match_or_cases_on(m, &mvar_id, &rhs, matcher_info)?;
                                for g in mvar_ids.iter() {
                                    crate::meta::meta_tactic::refl::exports::refl(m, g.clone(), true)?;
                                }
                                let value = m.instantiate_mvars(value);
                                let mut all: Vec<Expr> = params.clone();
                                all.extend([motive_p.clone(), alpha.clone(), beta.clone(), f.clone(), rel.clone()]);
                                all.extend(discrs.iter().cloned());
                                all.extend(alts.iter().cloned());
                                let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(m, &all, goal)?;
                                let value = mk_lambda_fvars(m, &all, value)?;
                                let decl = Declaration::thm_decl(TheoremVal::mk(
                                    lean_types::lean::declaration::ConstantVal::mk(
                                        name.clone(),
                                        lean_types::List::from_vec(us.clone()),
                                        ty,
                                    ),
                                    value,
                                    lean_types::List::cons(name.clone(), lean_types::List::nil()),
                                ));
                                crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
                                Ok(())
                            })
                        })
                    })
                })
            })
        })
    })
}

// ----- `mkUnfoldProof`

/// `matcherPushArg`'s private name, `_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.matcherPushArg`.
fn matcher_push_arg_name() -> Name {
    use lean_types::init::prelude::NameApi as _;
    let s = |p: Name, x: &str| Name::str(p, lean_obj::LString::new(x));
    let mut p = Name::anonymous();
    for x in ["_private", "Lean", "Elab", "PreDefinition", "WF", "Unfold"] {
        p = s(p, x);
    }
    let mut p = Name::num(p, lean_obj::Nat::small(0));
    for x in ["Lean", "Elab", "WF", "matcherPushArg"] {
        p = s(p, x);
    }
    p
}

/// `mkUnfoldProof declName mvarId`: the goal simplified at transparency `all` (no `dsimp`, no eta
/// for structures, no `let`-to-`have`, a single pass) with the `matcherPushArg` simproc, a goal
/// left over closed by `rfl` (its failure prefixed with the theorem's name).
pub fn mk_unfold_proof(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    use crate::meta::basic::MetaOps as _;
    m.with_transparency(lean_types::init::meta_types::TransparencyMode::All, |m| {
        let config = {
            use lean_types::derive_config::LeanDefault as _;
            lean_types::init::meta_types::SimpConfig::lean_default()
                .with_dsimp(false)
                .with_eta_struct(lean_types::init::meta_types::EtaStructMode::None)
                .with_let_to_have(false)
                .with_single_pass(true)
        };
        let ctx = crate::simp::types::exports::mk_context(
            m,
            config,
            LArray::new(),
            crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::INST_INHABITED_SIMP_CONGR_THEOREMS_DEFAULT
                .get()
                .clone(),
            crate::lean_globals::lean::data::options::EMPTY.get().clone(),
        )?;
        let simprocs = crate::simp::simproc::simprocs_array_add(
            m.inner_mut(),
            LArray::new(),
            matcher_push_arg_name(),
            false,
        )?;
        let r = crate::simp::main::exports::simp_target(
            m,
            mvar_id.clone(),
            ctx,
            simprocs,
            lean_types::Option::none(),
            true,
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get()
                .clone(),
        )?;
        let Some(g) = r.fst().get().cloned() else {
            return Ok(());
        };
        let name = crate::data::vocab::message_format::of_const_name_port;
        let msg = crate::m!(
            "failed to finish proof for equational theorem for `",
            name(decl_name.clone(), false),
            "`"
        );
        prepend_error(m, msg, |m| {
            crate::meta::meta_tactic::refl::exports::refl(m, g, true).map(|_| ())
        })
    })
}

/// `mkUnfoldProof`, as exported.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.mkUnfoldProof",
    boxed
)]
pub fn entry_mk_unfold_proof(m: &mut MetaM<'_>, decl_name: Name, mvar_id: MVarId) -> Res<()> {
    mk_unfold_proof(m, &decl_name, &mvar_id)
}

/// `matcherPushArg` (a `builtin_simproc_decl`, which `mkUnfoldProof` adds to its
/// `SimprocsArray`), at Meta's `SimpM`.
pub mod simprocs {
    use super::*;
    use crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope;
    use lean_types::lean::expr::{BinderInfo, ExprView};
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, Step};
    use lean_types::monad::MetaSimpM;

    fn meta<'a, 'b>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
        m.inner_mut().inner_mut()
    }

    fn scontinue() -> Step {
        Step::r#continue(lean_types::Option::none())
    }

    fn is_lambda(e: &Expr) -> bool {
        matches!(e.view(), ExprView::Lam { .. })
    }

    /// `simp` with `matcherPushArg` turns `match … with alts (fun x p => f x) rest` into
    /// `f (match … with alts')` applied to `rest`, by the match's `mkMatchArgPusher` lemma.
    #[lean_obj::builtin_simproc(
        decl = "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.matcherPushArg",
        lean_src = "Lean/Elab/PreDefinition/WF/Unfold.lean:167",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.matcherPushArg",
        boxed
    )]
    pub fn matcher_push_arg(m: &mut MetaSimpM<'_>, e: Expr) -> Res<Step> {
        use lean_types::init::meta_types::TransparencyMode;
        let mm = meta(m);
        let e = crate::data::vocab::expr2::head_beta(e);
        let Some(ma) =
            crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(mm, e, true)?
                .get()
                .cloned()
        else {
            return Ok(scontinue());
        };
        // Check that the first remaining argument is of the form `(fun (x : α) p => (f x : β x))`
        let Some(f_arg) = ma.remaining().iter().next().cloned() else {
            return Ok(scontinue());
        };
        if !is_lambda(&f_arg) {
            return Ok(scontinue());
        }
        let b1 = crate::data::vocab::expr::binding_body_bang(&f_arg);
        if !is_lambda(&b1) {
            return Ok(scontinue());
        }
        let b2 = crate::data::vocab::expr::binding_body_bang(&b1);
        if !matches!(b2.view(), ExprView::App { .. }) {
            return Ok(scontinue());
        }
        if slean_leanobj::loose_bvars::has_loose_bvar_at(&b2, &lean_obj::Nat::small(0)) {
            return Ok(scontinue());
        }
        if crate::data::vocab::expr::app_arg_bang(&b2) != Expr::bvar(lean_obj::Nat::small(1)) {
            return Ok(scontinue());
        }
        if slean_leanobj::loose_bvars::has_loose_bvar_at(
            &crate::data::vocab::expr::app_fn_bang(&b2),
            &lean_obj::Nat::small(1),
        ) {
            return Ok(scontinue());
        }

        let f_expr = crate::data::vocab::expr::app_fn_bang(&b2);
        let f_expr_type = mm.infer_type(f_expr.clone())?;
        let f_expr_type = mm.with_transparency(TransparencyMode::All, |m| {
            crate::meta::meta_basic::exports::whnf_forall(m, f_expr_type)
        })?;
        if !matches!(f_expr_type.view(), ExprView::ForallE { .. }) {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.matcherPushArg Lean.Elab.PreDefinition.WF.Unfold:182:2: assertion violation: fExprType.isForall\n  ",
            );
            // `SimpM`'s `default`: `throw default`.
            use lean_types::lean::exception::ExceptionApi as _;
            return Err(lean_types::lean::exception::Exception::error(
                lean_types::init::prelude::Syntax::from_obj(lean_obj::Obj::boxed(0)),
                crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                    .get()
                    .clone(),
            ));
        }
        let alpha = crate::data::vocab::expr::binding_domain_bang(&f_expr_type);
        let beta = Expr::lam(
            crate::data::vocab::expr::binding_name_bang(&f_expr_type),
            crate::data::vocab::expr::binding_domain_bang(&f_expr_type),
            crate::data::vocab::expr::binding_body_bang(&f_expr_type),
            BinderInfo::Default,
        );

        // Check that the motive has an extra parameter (from MatcherApp.addArg)
        let Some(motive2) = is_forall_motive(mm, &ma)? else {
            return Ok(scontinue());
        };
        let rel = lambda_telescope(mm, ma.motive().clone(), |m, xs, motive_body| {
            let mba = crate::data::vocab::expr::binding_domain_bang(&motive_body);
            mk_lambda_fvars(
                m,
                xs,
                Expr::lam(
                    crate::data::vocab::expr::binding_name_bang(&mba),
                    crate::data::vocab::expr::binding_domain_bang(&mba),
                    crate::data::vocab::expr::binding_domain_bang(
                        &crate::data::vocab::expr::binding_body_bang(&mba),
                    ),
                    BinderInfo::Default,
                ),
            )
        })?;

        let arg_pusher =
            mk_match_arg_pusher(mm, ma.matcher_name().clone(), ma.to_matcher_info().clone())?;
        // Let's infer the level parameters:
        let mut args: Vec<lean_types::Option<Expr>> = Vec::new();
        let some = |x: &Expr| lean_types::Option::some(x.clone());
        args.extend(ma.params().iter().map(some));
        args.extend(
            [&motive2, &alpha, &beta, &f_expr, &rel]
                .into_iter()
                .map(some),
        );
        args.extend(ma.discrs().iter().map(some));
        args.extend(ma.alts().iter().map(some));
        let proof = mm.with_transparency(TransparencyMode::All, |m| {
            crate::meta::app_builder::exports::mk_app_opt_m(m, arg_pusher, LArray::from_vec(args))
        })?;
        let proof_type = mm.infer_type(proof.clone())?;
        let Some((_, _, rhs)) = eq_q(&proof_type) else {
            let ty = mm.infer_type(proof.clone())?;
            return throw(
                mm,
                c(
                    of_str("matcherPushArg: expected equality:"),
                    crate::core::rt::message::indent_expr(&ty),
                ),
            );
        };
        let step = SimpResult::mk(rhs, lean_types::Option::some(proof), true);
        let extra: Vec<Expr> = ma.remaining().iter().skip(1).cloned().collect();
        let step =
            crate::simp::types::exports::result_add_extra_args(mm, step, &LArray::from_vec(extra))?;
        Ok(Step::r#continue(lean_types::Option::some(step)))
    }
}

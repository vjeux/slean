//! Port of `rwFixEq`, `isForallMotive` and `splitMatchOrCasesOn` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/WF/Unfold.lean` (Copyright (c) 2022 Microsoft Corporation, Apache
//! 2.0): steps of the unfolding lemma of a function defined by well-founded recursion.

use crate::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n, mk_lambda_fvars};
use crate::elab::pre_definition::structural::eqns::with_context;
use crate::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp;
use lean_types::lean::meta::r#match::matcher_info::MatcherInfo;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{of_expr, of_str};
use slean_meta::basic::MetaOps;

crate::name! {
    WF_FIX = "WellFounded.fix",
    WF_FIX_EQ = "WellFounded.fix_eq",
    NAT_FIX = "WellFounded.Nat.fix",
    NAT_FIX_EQ = "WellFounded.Nat.fix_eq",
    RW_FIX_EQ = "rwFixEq",
}

/// `e.eq?`.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = lean_calls::lean::util::recognizers::eq_q(e)
        .get()
        .cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

/// `rwFixEq mvarId`: the goal's `WellFounded.fix` (or `WellFounded.Nat.fix`) application on the
/// left unrolled once with its `fix_eq`.
pub fn rw_fix_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<MVarId> {
    with_context(m, mvar_id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            crate::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.rwFixEq Lean.Elab.PreDefinition.WF.Unfold:34:41: unreachable code has been reached",
            );
            return Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone());
        };
        let all =
            lean_obj::closure::Closure::from_fn(1, |_| lean_types::Boxed::new(true).into_obj());
        let delta = lean_calls::lean::meta::tactic::delta::delta_q(
            m.inner_mut(),
            lhs.clone(),
            all.into_obj(),
            false,
        )?;
        let Some(lhs2) = delta.get().cloned() else {
            return throw(m, c(of_str("rwFixEq: cannot delta-reduce "), of_expr(&lhs)));
        };
        let levels = || {
            lean_calls::lean::expr::const_levels_bang(&lean_calls::lean::expr::get_app_fn(&lhs2))
        };
        let h = if slean_meta::expr_match::safe::app_args_m(m, &lhs2, WF_FIX.get(), 6).is_some() {
            mk_app_n(
                Expr::r#const(WF_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else if slean_meta::expr_match::safe::app_args_m(m, &lhs2, NAT_FIX.get(), 5).is_some() {
            mk_app_n(
                Expr::r#const(NAT_FIX_EQ.get().clone(), levels()),
                &get_app(&lhs2).1,
            )
        } else {
            let msg = c(
                of_str("expected saturated fixed-point application in "),
                of_expr(&lhs2),
            );
            return lean_calls::lean::meta::tactic::util::throw_tactic_ex(
                m,
                RW_FIX_EQ.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            );
        };
        let f = lean_calls::lean::expr::app_arg_bang(&lean_calls::lean::expr::app_fn_bang(&lhs2));
        let x = lean_calls::lean::expr::app_arg_bang(&lhs2);
        let fx_ty = m.infer_type(Expr::app(f.clone(), x.clone()))?;
        let ftype = lean_calls::lean::expr::binding_domain_bang(&fx_ty);
        let lhs_fn = lean_calls::lean::expr::app_fn_bang(&lhs);
        let f2 = m.forall_telescope_reducing_aux(ftype, Some(2), false, false, |m, ys, _| {
            let y0 = crate::elab::pre_definition::util::get_bang(ys, 0);
            mk_lambda_fvars(m, ys, Expr::app(lhs_fn.clone(), y0))
        })?;
        let lhs_new = Expr::app(Expr::app(f, x), f2);
        let target_new = lean_calls::lean::meta::app_builder::mk_eq(m, lhs_new, rhs)?;
        let mvar_new = slean_meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = lean_calls::lean::meta::app_builder::mk_eq_trans(m, h, mvar_new.clone())?;
        slean_meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(lean_calls::lean::expr::mvar_id_bang(&mvar_new))
    })
}

/// `isForallMotive matcherApp`: the motive's codomain without its leading (non-dependent)
/// `∀`, when the motive is one.
pub fn is_forall_motive(m: &mut MetaM<'_>, matcher_app: &MatcherApp) -> Res<Option<Expr>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    let n = matcher_app.discrs().len();
    crate::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
        m,
        matcher_app.motive().clone(),
        n,
        |m, xs, t| {
            if xs.len() == n && matches!(t.view(), lean_types::lean::expr::ExprView::ForallE { .. })
            {
                let body = lean_calls::lean::expr::binding_body_bang(&t);
                if !lean_calls::lean::expr::has_loose_b_var(&body, &lean_obj::Nat::small(0)) {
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
        use slean_core::rt::core_m::CoreOps;
        let env = m.inner().env();
        lean_calls::lean::meta::r#match::matcher_info::is_matcher_app_core(env, e)
    } {
        return lean_calls::lean::meta::tactic::split::split_match(m, mvar_id.clone(), e.clone());
    }
    let args = get_app(e).1;
    let i = matcher_info
        .num_params()
        .to_u64()
        .unwrap_or(u64::MAX)
        .saturating_add(matcher_info.num_discrs().to_u64().unwrap_or(u64::MAX));
    let discr = crate::elab::pre_definition::util::get_bang(
        &args,
        usize::try_from(i).unwrap_or(usize::MAX),
    );
    if !matches!(discr.view(), lean_types::lean::expr::ExprView::Fvar { .. }) {
        crate::sym_m::lean_panic(
            "PANIC at _private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.splitMatchOrCasesOn Lean.Elab.PreDefinition.WF.Unfold:79:4: assertion violation: discr.isFVar\n    ",
        );
    }
    let fvar = lean_calls::lean::expr::fvar_id_bang(&discr);
    let subgoals = lean_calls::lean::meta::tactic::cases::m_var_id_cases(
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
pub fn entry_rw_fix_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    rw_fix_eq(m, &mvar_id)
}

/// `isForallMotive matcherApp`.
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
pub fn entry_split_match_or_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    e: Expr,
    matcher_info: &MatcherInfo,
) -> Res<lean_types::List<MVarId>> {
    split_match_or_cases_on(m, &mvar_id, &e, matcher_info)
}

// ------------------------------------------------------------------ the unfolding theorems

crate::name! {
    ELAB_DEFINITION_WF = "Elab.definition.wf",
    TACTIC_HYGIENIC = "tactic.hygienic",
}

/// `unfoldThmSuffix`.
const UNFOLD_THM_SUFFIX: &str = "eq_def";

/// `withOptions (tactic.hygienic.set · false) x` in `MetaM`.
fn without_hygiene<R>(m: &mut MetaM<'_>, x: &dyn Fn(&mut MetaM<'_>) -> R) -> R {
    slean_meta::synth_instance::with_options_unrestricted_meta(
        m,
        |o| lean_calls::lean::data::options::set_bool(o, TACTIC_HYGIENIC.get().clone(), false),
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
    let ty = crate::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(m, xs, ty)?;
    let ty = lean_calls::lean::meta::let_to_have::let_to_have(m, ty)?;
    let value = mk_lambda_fvars(m, xs, value)?;
    let decl = Declaration::thm_decl(TheoremVal::mk(
        ConstantVal::mk(name.clone(), level_params.clone(), ty),
        value,
        lean_types::List::cons(name.clone(), lean_types::List::nil()),
    ));
    lean_calls::lean::add_decl::lean_add_decl(m.inner_mut(), decl, false)?;
    lean_calls::lean::def_eq_attrib::infer_def_eq_attr(m, name.clone())?;
    Ok(())
}

/// `mkBinaryUnfoldEq preDef unaryPreDefName`: the unfolding theorem of a function of the clique,
/// a specialization (by defeq) of the unary (or binary) function's.
pub fn mk_binary_unfold_eq(
    m: &mut MetaM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    unary_pre_def_name: Name,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    let name = lean_calls::lean::meta::eqns::mk_eq_like_name_for(
        m.env(),
        pre_def.decl_name().clone(),
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let unary_eq_name = lean_calls::lean::meta::eqns::mk_eq_like_name_for(
        m.env(),
        unary_pre_def_name,
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let unary_eq_msg = lean_calls::lean::message::of_name(unary_eq_name.clone());
    let msg = c(
        c(
            c(
                of_str("Cannot derive "),
                lean_calls::lean::message::of_name(name.clone()),
            ),
            of_str(" from "),
        ),
        unary_eq_msg.clone(),
    );
    let r = without_hygiene(m, &|m| {
        crate::elab::pre_definition::structural::b_rec_on::lambda_telescope(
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
                let ty = lean_calls::lean::meta::app_builder::mk_eq(m, lhs, body)?;
                let main =
                    lean_calls::lean::meta::tactic::util::mk_fresh_expr_synthetic_opaque_m_var(
                        m,
                        ty.clone(),
                        Name::anonymous(),
                    )?;
                let mvar_id = lean_calls::lean::expr::mvar_id_bang(&main);
                // unfold the function
                let mvar_id =
                    lean_calls::lean::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?;
                use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
                let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true);
                let mvar_ids = lean_calls::lean::meta::tactic::apply::apply_const(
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
                slean_core::rt::trace::trace(m, ELAB_DEFINITION_WF.get(), || {
                    c(
                        of_str("mkBinaryUnfoldEq defined "),
                        lean_calls::lean::message::of_const_name(name.clone(), false),
                    )
                })
            },
        )
    });
    r.map_err(|ex| crate::elab::pre_definition::util::prepend_error(ex, msg))
}

/// `withoutExporting x` in `MetaM`.
fn without_exporting_meta<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.env();
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || !old {
        return x(m);
    }
    slean_meta::imports::meta_modify_env(m, |e| {
        lean_calls::lean::environment::set_exporting(e, false)
    });
    let r = x(m);
    slean_meta::imports::meta_modify_env(m, |e| {
        lean_calls::lean::environment::set_exporting(e, old)
    });
    r
}

/// `mkUnfoldEq preDef unaryPreDefName wfPreprocessProof`: the unfolding theorem `f.eq_def` of the
/// unary (or only) function, through the preprocessing's proof, `WellFounded.fix_eq` and the
/// matcher-pushing simp of `mkUnfoldProof`.
pub fn mk_unfold_eq(
    m: &mut MetaM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    unary_pre_def_name: Name,
    wf_preprocess_proof: lean_types::lean::meta::tactic::simp::types::Result,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
    let name = lean_calls::lean::meta::eqns::mk_eq_like_name_for(
        m.env(),
        pre_def.decl_name().clone(),
        lean_obj::LString::new(UNFOLD_THM_SUFFIX),
    );
    let msg = c(
        of_str("Cannot derive unfold equation "),
        lean_calls::lean::message::of_name(name.clone()),
    );
    let r = without_hygiene(m, &|m| {
        without_exporting_meta(m, |m| {
            crate::elab::pre_definition::structural::b_rec_on::lambda_telescope(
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
                    let ty = lean_calls::lean::meta::app_builder::mk_eq(m, lhs, body)?;
                    let main =
                        lean_calls::lean::meta::tactic::util::mk_fresh_expr_synthetic_opaque_m_var(
                            m,
                            ty.clone(),
                            Name::anonymous(),
                        )?;
                    let mvar_id = lean_calls::lean::expr::mvar_id_bang(&main);
                    let extra = lean_calls::lean::meta::tactic::simp::types::result_add_extra_args(
                        m,
                        wf_preprocess_proof.clone(),
                        &LArray::from_vec(xs.to_vec()),
                    )?;
                    let head = SimpResult::mk(
                        lean_calls::lean::expr::app_fn_bang(&ty),
                        lean_types::Option::none(),
                        true,
                    );
                    let proof =
                        lean_calls::lean::meta::tactic::simp::types::mk_congr(m, head, extra)?;
                    let mvar_id =
                        lean_calls::lean::meta::tactic::simp::types::apply_simp_result_to_target(
                            m, mvar_id, &ty, proof,
                        )?;
                    let mvar_id = if !lean_calls::init::prelude::name_beq(
                        pre_def.decl_name(),
                        &unary_pre_def_name,
                    ) {
                        lean_calls::lean::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?
                    } else {
                        mvar_id
                    };
                    let mvar_id = rw_fix_eq(m, &mvar_id)?;
                    lean_calls::lean::elab::pre_definition::wf::unfold::mk_unfold_proof(
                        m,
                        pre_def.decl_name().clone(),
                        mvar_id,
                    )?;
                    add_unfold_theorem(m, &name, pre_def.level_params(), xs, ty, &main)?;
                    slean_core::rt::trace::trace(m, ELAB_DEFINITION_WF.get(), || {
                        c(
                            of_str("mkUnfoldEq defined "),
                            lean_calls::lean::message::of_const_name(name.clone(), false),
                        )
                    })
                },
            )
        })
    });
    r.map_err(|ex| crate::elab::pre_definition::util::prepend_error(ex, msg))
}

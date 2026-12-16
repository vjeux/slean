//! Port of `findBRecOnLHS`, `deltaRHS?`, `mkProof` (with `goUnfold` and `go`), `mkUnfoldEq` (with
//! its `doRealize`), `getUnfoldFor?` and `getStructuralRecArgPosImp?` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/Structural/Eqns.lean` (Copyright (c) 2022 Microsoft Corporation,
//! Apache 2.0): the unfolding lemma of a structurally recursive function, proved by rewriting
//! with `.brecOn.eq` and splitting the `match`es.

use crate::core::rt::message::{indent_expr, of_str};
use crate::core::rt::trace::{default_trace_result, trace, with_trace_node};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n, mk_lambda_fvars};
use crate::sym::elab::pre_definition::util::{Res, c, prepend_error, throw};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    EQNS = "Elab.definition.structural.eqns",
    X = "x",
    R = "r",
}

fn cls() -> &'static Name {
    EQNS.get()
}

fn of_goal(g: &MVarId) -> MessageData {
    MessageData::of_goal(g.clone())
}

/// `e.eq?`: the type and sides of an equation.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = crate::data::util::recognizers::eq_q(e).get().cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

/// `mvarId.withContext x`.
pub(crate) fn with_context<R>(
    m: &mut MetaM<'_>,
    g: &MVarId,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let d = crate::meta::imports::mvar_id_get_decl(m, g.clone())?;
    m.with_local_context(d.lctx().clone(), d.local_instances().clone(), x)
}

/// `findBRecOnLHS goal`: the `.brecOn` application in the equation's left side (possibly with
/// extra arguments, under projections) and the context `fun x => (x).1.2 extraArgs = rhs`.
pub fn find_brec_on_lhs(m: &mut MetaM<'_>, goal: &Expr) -> Res<(Expr, Expr)> {
    let Some((_, lhs, rhs)) = eq_q(goal) else {
        return throw(m, c(of_str("goal not an equality"), indent_expr(goal)));
    };
    find_go(m, &lhs, &mut |m, brec_on_app, x, ctx| {
        let eq = crate::meta::app_builder::exports::mk_eq(m, ctx, rhs.clone())?;
        let lam = mk_lambda_fvars(m, &[x.clone()], eq)?;
        Ok((brec_on_app.clone(), lam))
    })
}

type FindK<'k> = dyn FnMut(&mut MetaM<'_>, &Expr, &Expr, Expr) -> Res<(Expr, Expr)> + 'k;

/// `findBRecOnLHS.go e k`.
fn find_go(m: &mut MetaM<'_>, e: &Expr, k: &mut FindK<'_>) -> Res<(Expr, Expr)> {
    let (f, xs) = get_app(e);
    if let ExprView::Proj {
        type_name,
        idx,
        r#struct,
    } = f.view()
    {
        let (t, n, inner) = (type_name.clone(), idx.clone(), r#struct.clone());
        return find_go(m, &inner, &mut |m, brec_on_app, x, cc| {
            k(
                m,
                brec_on_app,
                x,
                mk_app_n(Expr::proj(t.clone(), n.clone(), cc), &xs),
            )
        });
    }
    if let ExprView::Const { decl_name, .. } = f.view() {
        use crate::core::rt::core_m::CoreOps;
        let env = m.inner().env();
        if crate::core::aux_recursor::is_b_rec_on_recursor(env, decl_name.clone()) {
            let ft = m.infer_type(f.clone())?;
            let arity = m.forall_telescope(ft, false, |_, ys, _| Ok(ys.len()))?;
            if arity <= xs.len() {
                let brec_on_app = mk_app_n(f.clone(), &xs[..arity]);
                let extra: Vec<Expr> = xs[arity..].to_vec();
                let t = m.infer_type(brec_on_app.clone())?;
                return m.with_local_decl(X.get().clone(), BinderInfo::Default, t, |m, x| {
                    let ctx = mk_app_n(x.clone(), &extra);
                    k(m, &brec_on_app, &x, ctx)
                });
            }
        }
    }
    throw(
        m,
        c(
            of_str("could not find `.brecOn` application in"),
            indent_expr(e),
        ),
    )
}

/// `deltaRHS? mvarId declName`: the goal with its right side's `declName` unfolded once.
pub fn delta_rhs_q(m: &mut MetaM<'_>, mvar_id: &MVarId, decl_name: &Name) -> Res<Option<MVarId>> {
    with_context(m, mvar_id, |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return Ok(None);
        };
        let rhs = crate::data::vocab::expr::consume_mdata(&rhs);
        let p = lean_obj::closure::Closure::from_fn_with(
            vec![decl_name.clone().into_obj()],
            1,
            |caps, args| {
                let n = Name::cast_ref(&caps[0]);
                let x = Name::from_obj(args[0].clone());
                lean_types::Boxed::new(lean_calls::init::prelude::name_beq(&x, n)).into_obj()
            },
        );
        let Some(rhs) = crate::meta::meta_tactic::delta::exports::delta_q(
            m.inner_mut(),
            rhs,
            p.into_obj(),
            false,
        )?
        .get()
        .cloned() else {
            return Ok(None);
        };
        let eq = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs)?;
        Ok(Some(
            crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                m,
                mvar_id.clone(),
                eq,
            )?,
        ))
    })
}

/// `mkProof declName type`: the proof of the unfolding equation `type`.
pub fn mk_proof(m: &mut MetaM<'_>, decl_name: &Name, ty: &Expr) -> Res<Expr> {
    let ty2 = ty.clone();
    with_trace_node(
        m,
        cls(),
        default_trace_result,
        move |_, _| Ok(c(of_str("proving:"), indent_expr(&ty2))),
        |m| {
            let r = m.with_new_mctx_depth(false, |m| -> Res<Expr> {
                let main = crate::meta::imports::mk_fresh_expr_mvar(
                    m,
                    Some(ty.clone()),
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    Name::anonymous(),
                )?;
                let id = crate::data::vocab::expr::mvar_id_bang(&main);
                let p = crate::meta::meta_tactic::intro::exports::intros(m, id)?;
                let mvar_id = p.snd().clone();
                if !slean_version::if_else_ge_4_37!({
                    lean_calls::lean::elab::pre_definition::eqns_utils::try_u_refl(m, mvar_id.clone(), LArray::new()) // lean-calls: spec 036 FR4 (v4.37 arity)
                } else {
                    lean_calls::lean::elab::pre_definition::eqns_utils::try_u_refl(m, mvar_id.clone())
                })? {
                    let g =
                        crate::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?;
                    go_unfold(m, decl_name, &g)?;
                }
                Ok(m.instantiate_mvars(main))
            });
            r.map_err(|ex| {
                let msg = c(
                    c(
                        of_str("failed to generate equational theorem for `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false,
                        ),
                    ),
                    of_str("`"),
                );
                prepend_error(ex, msg)
            })
        },
        true,
        "",
    )
}

/// `mkProof.goUnfold mvarId`: the `.brecOn` unrolled once with `.brecOn.eq`, its recursive
/// argument let-bound.
fn go_unfold(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    let g = mvar_id.clone();
    with_trace_node(
        m,
        cls(),
        default_trace_result,
        move |_, _| Ok(c(of_str("goUnfold:\n"), of_goal(&g))),
        |m| {
            let mvar_id2 = with_context(m, mvar_id, |m| {
                let goal = {
                    use lean_types::lean::metavar_context::MetavarDeclApi;
                    crate::meta::imports::mvar_id_get_decl(m, mvar_id.clone())?
                        .r#type()
                        .clone()
                };
                let (brec_on_app, context) = find_brec_on_lhs(m, &goal)?;
                let (head, brec_on_app_args) = get_app(&brec_on_app);
                let brec_on_name = crate::data::vocab::expr::const_name_bang(&head);
                let us = crate::data::vocab::expr::const_levels_bang(&head);
                let brec_on_thm_name = Name::str(brec_on_name, lean_obj::LString::new("eq"));
                use crate::core::rt::core_m::CoreOps;
                let env = m.inner().env();
                if !crate::env::environment::contains(env, brec_on_thm_name.clone(), true) {
                    let msg = c(
                        c(
                            c(
                                of_str("no theorem `"),
                                crate::data::vocab::message::message_of_name(
                                    brec_on_thm_name.clone(),
                                ),
                            ),
                            of_str("`\n"),
                        ),
                        of_goal(mvar_id),
                    );
                    return throw(m, msg);
                }
                let thm = Expr::r#const(brec_on_thm_name.clone(), us.clone());
                let eq_thm_type = m.infer_type(thm.clone())?;
                let eq_thm_type = crate::meta::basic_misc::exports::instantiate_forall(
                    m,
                    eq_thm_type,
                    &LArray::from_vec(brec_on_app_args.clone()),
                )?;
                let Some((_, _, rw_rhs)) = eq_q(&eq_thm_type) else {
                    let msg = c(
                        c(
                            c(
                                of_str("theorem `"),
                                crate::data::vocab::message::message_of_name(
                                    brec_on_thm_name.clone(),
                                ),
                            ),
                            of_str("` is not an equality\n"),
                        ),
                        of_goal(mvar_id),
                    );
                    return throw(m, msg);
                };
                let rec_arg = match get_app(&rw_rhs).1.last() {
                    Some(a) => a.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        crate::sym::elab::pre_definition::util::expr_default()
                    }
                };
                {
                    let (ra, rr) = (rec_arg.clone(), rw_rhs.clone());
                    trace(m, cls(), || {
                        c(
                            c(
                                c(
                                    of_str("abstracting"),
                                    crate::data::vocab::message_inline::inline_expr(
                                        ra.clone(),
                                        Nat::small(8),
                                    ),
                                ),
                                of_str(" from"),
                            ),
                            indent_expr(&rr),
                        )
                    })?;
                }
                let rt = m.infer_type(rec_arg.clone())?;
                let mvar_id2 = crate::meta::meta_tactic::assert::exports::define(
                    m,
                    mvar_id.clone(),
                    R.get().clone(),
                    rt,
                    rec_arg,
                )?;
                let p = crate::meta::meta_tactic::intro::exports::intro1p(m, mvar_id2)?;
                let (r, mvar_id3) = (p.fst().clone(), p.snd().clone());
                with_context(m, &mvar_id3, |m| {
                    let goal2 = Expr::app(
                        crate::data::vocab::expr::app_fn_bang(&rw_rhs),
                        Expr::fvar(r.clone()),
                    );
                    let thm_app = mk_app_n(thm.clone(), &brec_on_app_args);
                    let h = crate::meta::app_builder::exports::mk_congr_arg(
                        m,
                        context.clone(),
                        thm_app,
                    )?;
                    crate::meta::meta_tactic::replace::exports::replace_target_eq(
                        m,
                        mvar_id3.clone(),
                        Expr::app(context.clone(), goal2),
                        h,
                    )
                })
            })?;
            go(m, decl_name, &mvar_id2)
        },
        true,
        "",
    )
}

/// `mkProof.go declName mvarId`: the goal closed by `rfl` or contradiction, else stepped by
/// `whnfR` of the left side, `match` and `if` splitting, `simp` (`Simp.mkContext`'s defaults, no
/// simprocs), unfolding `declName` on the right, `cases` on a stuck left side or splitting the
/// target, each new goal in turn; no progress is an error.
fn go(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    use lean_calls::lean::elab::pre_definition::eqns_utils as eu;
    use lean_types::lean::meta::tactic::util::TacticResultCNMView;
    let g = mvar_id.clone();
    with_trace_node(
        m,
        cls(),
        default_trace_result,
        move |_, _| Ok(c(of_str("step:\n"), of_goal(&g))),
        |m| {
            let step = |m: &mut MetaM<'_>, msg: &'static str| trace(m, cls(), || of_str(msg));
            if slean_version::if_else_ge_4_37!({ eu::try_u_refl(m, mvar_id.clone(), LArray::new()) } else { eu::try_u_refl(m, mvar_id.clone()) })?
            {
                return step(m, "tryURefl succeeded");
            }
            if crate::elab::pre_definition::eqns_utils::try_contradiction(m, mvar_id.clone())? {
                return step(m, "tryContadiction succeeded");
            }
            if let Some(g) =
                crate::elab::pre_definition::eqns_utils::whnf_reducible_lhs_q(m, mvar_id.clone())?
                    .get()
                    .cloned()
            {
                step(m, "whnfReducibleLHS succeeded")?;
                return go(m, decl_name, &g);
            }
            if let Some(g) =
                crate::elab::pre_definition::eqns_utils::simp_match_q(m, mvar_id.clone())?
                    .get()
                    .cloned()
            {
                step(m, "simpMatch? succeeded")?;
                return go(m, decl_name, &g);
            }
            if let Some(g) =
                crate::elab::pre_definition::eqns_utils::simp_if_q(m, mvar_id.clone(), true)?
                    .get()
                    .cloned()
            {
                step(m, "simpIf? succeeded")?;
                return go(m, decl_name, &g);
            }
            // `Simp.mkContext`: the default configuration, no theorems, no congruence theorems
            let config = {
                use lean_types::derive_config::LeanDefault as _;
                lean_types::init::meta_types::SimpConfig::lean_default()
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
            let r = crate::simp::main::exports::simp_target_star(
                m,
                mvar_id.clone(),
                ctx,
                LArray::new(),
                lean_types::Option::none(),
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone(),
            )?;
            match r.fst().view() {
                TacticResultCNMView::Closed => step(m, "simpTargetStar closed the goal"),
                TacticResultCNMView::Modified { mvar_id: g } => {
                    let g = g.clone();
                    step(m, "simpTargetStar modified the goal")?;
                    go(m, decl_name, &g)
                }
                TacticResultCNMView::NoChange => {
                    if let Some(g) = delta_rhs_q(m, mvar_id, decl_name)? {
                        step(m, "deltaRHS? succeeded")?;
                        return go(m, decl_name, &g);
                    }
                    if let Some(gs) =
                        crate::tactic::meta::tactic::cases_on_stuck_lhs::exports::cases_on_stuck_lhs_q(
                            m,
                            mvar_id.clone(),
                        )?
                        .get()
                        .cloned()
                    {
                        step(m, "casesOnStuckLHS? succeeded")?;
                        for g in gs.iter() {
                            go(m, decl_name, g)?;
                        }
                        return Ok(());
                    }
                    if let Some(gs) = crate::tactic::meta::tactic::split::exports::split_target_q(
                        m,
                        mvar_id.clone(),
                        true,
                        true,
                    )?
                    .get()
                    .cloned()
                    {
                        step(m, "splitTarget? succeeded")?;
                        for g in gs.iter() {
                            go(m, decl_name, g)?;
                        }
                        return Ok(());
                    }
                    throw(m, c(of_str("no progress at goal\n"), of_goal(mvar_id)))
                }
                _ => unreachable!("TacticResultCNM has three constructors"),
            }
        },
        true,
        "",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `findBRecOnLHS goal`.
pub fn entry_find_brec_on_lhs(m: &mut MetaM<'_>, goal: Expr) -> Res<lean_types::Prod<Expr, Expr>> {
    let (a, b) = find_brec_on_lhs(m, &goal)?;
    Ok(lean_types::Prod::new(a, b))
}

/// `deltaRHS? mvarId declName`.
pub fn entry_delta_rhs_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    decl_name: Name,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(delta_rhs_q(
        m, &mvar_id, &decl_name,
    )?))
}

/// `mkProof declName type`.
pub fn entry_mk_proof(m: &mut MetaM<'_>, decl_name: Name, ty: Expr) -> Res<Expr> {
    mk_proof(m, &decl_name, &ty)
}

/// `mkProof.goUnfold declName mvarId`.
pub fn entry_go_unfold(m: &mut MetaM<'_>, decl_name: Name, mvar_id: MVarId) -> Res<()> {
    go_unfold(m, &decl_name, &mvar_id)
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lean.Elab.Structural.registerEqnsInfo preDef declNames recArgPos fixedParamPerms`: v4.37's
        /// compiled original (its port is held there).
        fn register_eqns_info_v437(m: &mut lean_types::monad::CoreM<'_>, pre_def0: lean_types::lean::elab::pre_definition::basic::PreDefinition, decl_names1: LArray<Name>, rec_arg_pos2: Nat, fixed_param_perms3: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Elab_Structural_registerEqnsInfo"(pre_def0, decl_names1, rec_arg_pos2, fixed_param_perms3, m..2);
    }
}

/// `registerEqnsInfo preDef declNames recArgPos fixedParamPerms`: the equation information of
/// `preDef` recorded in `eqnInfoExt`.
#[allow(unreachable_code)]
pub fn register_eqns_info(
    m: &mut lean_types::monad::CoreM<'_>,
    pre_def: &lean_types::lean::elab::pre_definition::basic::PreDefinition,
    decl_names: &LArray<Name>,
    rec_arg_pos: &Nat,
    fixed_param_perms: &lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
) -> Res<()> {
    // spec 036 FR4: `registerEqnsInfo` is held on v4.37 (its source changed): Rust callers reach the
    // compiled original.
    slean_version::if_ge_4_37! {
        return register_eqns_info_v437(
            m,
            pre_def.clone(),
            decl_names.clone(),
            rec_arg_pos.clone(),
            fixed_param_perms.clone(),
        )
        .map(drop);
    }
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::elab::pre_definition::structural::eqns::{EqnInfo, EqnInfoApi};
    crate::meta::eqns::exports::ensure_eqn_reserved_names_available(
        m,
        pre_def.decl_name().clone(),
    )?;
    let info = EqnInfo::mk(
        pre_def.decl_name().clone(),
        pre_def.level_params().clone(),
        pre_def.r#type().clone(),
        pre_def.value().clone(),
        rec_arg_pos.clone(),
        decl_names.clone(),
        fixed_param_perms.clone(),
    );
    let ext = crate::lean_globals::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let n = pre_def.decl_name().clone();
    m.modify_env(move |env| crate::core::rt::compat::map_ext_insert(ext, env, n, info, false));
    Ok(())
}

/// `registerEqnsInfo preDef declNames recArgPos fixedParamPerms`.
pub fn entry_register_eqns_info(
    m: &mut lean_types::monad::CoreM<'_>,
    pre_def: lean_types::lean::elab::pre_definition::basic::PreDefinition,
    decl_names: LArray<Name>,
    rec_arg_pos: Nat,
    fixed_param_perms: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
) -> Res<()> {
    register_eqns_info(m, &pre_def, &decl_names, &rec_arg_pos, &fixed_param_perms)
}

/// `eqnInfoExt.find? env declName`.
fn eqn_info_find(
    env: lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let ext = crate::lean_globals::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst =
        crate::lean_globals::lean::elab::pre_definition::structural::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_find(
        slean_version::if_else_ge_4_37!({ &inst } else { inst }),
        &ext,
        env,
        n.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned()
}

/// `getUnfoldFor? declName`: the unfold theorem of a structurally recursive definition.
pub fn get_unfold_for_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
) -> Res<Option<Name>> {
    use crate::core::rt::core_m::CoreOps;
    let env = m.inner().env();
    match eqn_info_find(env, decl_name) {
        Some(info) => Ok(Some(mk_unfold_eq(m, decl_name, info)?)),
        None => Ok(None),
    }
}

/// `mkUnfoldEq declName info`: the unfold theorem `info.declName.eq_def`, realized for the
/// clique's first function under the equation options of `declName` by
/// `mkUnfoldEq.doRealize`; its name.
pub fn mk_unfold_eq(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    info: lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo,
) -> Res<Name> {
    use lean_types::lean::elab::pre_definition::structural::eqns::{EqnInfo, EqnInfoApi as _};
    let name = crate::meta::eqns::mk_eq_like_name_for(&m.env(), info.decl_name(), "eq_def");
    let first = match info.decl_names().iter().next() {
        Some(n) => n.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    };
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        decl_name.clone().into_obj(),
        info.into_obj(),
        name.clone().into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let decl_name = Name::cast_ref(&caps[0]).clone();
            let info = EqnInfo::cast_ref(&caps[1]).clone();
            let name = Name::cast_ref(&caps[2]).clone();
            crate::meta::eqns::with_eqn_options_ported(m, &decl_name, &|m| {
                mk_unfold_eq_do_realize(m, &decl_name, &info, &name)
            })
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    crate::meta::realize::realize_const(m, first, name.clone(), act.into_obj())?;
    Ok(name)
}

/// `mkUnfoldEq.doRealize name` (unhygienic): `declName xs = body` over the definition's
/// parameters, proved by `mkProof` (not exported), its `defeq` attribute inferred.
fn mk_unfold_eq_do_realize(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    info: &lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo,
    name: &Name,
) -> Res<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, TheoremVal,
        TheoremValApi as _,
    };
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi as _;
    crate::sym::elab::pre_definition::wf::unfold::without_hygiene(m, &|m| {
        crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
            m,
            info.value().clone(),
            |m, xs, body| {
                let us = lean_types::List::from_vec(
                    info.level_params()
                        .iter()
                        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                        .collect(),
                );
                let lhs = mk_app_n(Expr::r#const(decl_name.clone(), us), xs);
                let ty = crate::meta::app_builder::exports::mk_eq(m, lhs, body)?;
                let value =
                    crate::meta::imports::without_exporting(m, |m| mk_proof(m, decl_name, &ty))?;
                let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                    m, xs, ty,
                )?;
                let ty = crate::meta::let_to_have::exports::let_to_have(m, ty)?;
                let value = mk_lambda_fvars(m, xs, value)?;
                let decl = Declaration::thm_decl(TheoremVal::mk(
                    ConstantVal::mk(name.clone(), info.level_params().clone(), ty),
                    value,
                    lean_types::List::cons(name.clone(), lean_types::List::nil()),
                ));
                crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
                crate::meta::def_eq_attrib::infer_def_eq_attr(m, name.clone())?;
                Ok(())
            },
        )
    })
}

/// `getStructuralRecArgPosImp? declName`: the recursive argument's position.
pub fn get_structural_rec_arg_pos_imp_q(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: &Name,
) -> Res<Option<Nat>> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi;
    let env = m.env();
    Ok(eqn_info_find(env, decl_name).map(|i| i.rec_arg_pos().clone()))
}

/// `getUnfoldFor? declName`.
pub fn entry_get_unfold_for_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Name>> {
    Ok(lean_types::Option::from_option(get_unfold_for_q(
        m, &decl_name,
    )?))
}

/// `getStructuralRecArgPosImp? declName`.
pub fn entry_get_structural_rec_arg_pos_imp_q(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Nat>> {
    Ok(lean_types::Option::from_option(
        get_structural_rec_arg_pos_imp_q(m, &decl_name)?,
    ))
}

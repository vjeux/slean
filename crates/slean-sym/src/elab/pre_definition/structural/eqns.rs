//! Port of `findBRecOnLHS`, `deltaRHS?`, `mkProof` (with `goUnfold` and `go`), `mkUnfoldEq`'s
//! `doRealize`, `getUnfoldFor?` and `getStructuralRecArgPosImp?` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/Structural/Eqns.lean` (Copyright (c) 2022 Microsoft Corporation,
//! Apache 2.0): the unfolding lemma of a structurally recursive function, proved by rewriting
//! with `.brecOn.eq` and splitting the `match`es.

use crate::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n, mk_lambda_fvars};
use crate::elab::pre_definition::util::{Res, c, prepend_error, throw};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{indent_expr, of_str};
use slean_core::rt::trace::{default_trace_result, trace, with_trace_node};
use slean_meta::basic::MetaOps;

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
    let p = lean_calls::lean::util::recognizers::eq_q(e)
        .get()
        .cloned()?;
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
    let d = slean_meta::imports::mvar_id_get_decl(m, g.clone())?;
    m.with_local_context(d.lctx().clone(), d.local_instances().clone(), x)
}

/// `findBRecOnLHS goal`: the `.brecOn` application in the equation's left side (possibly with
/// extra arguments, under projections) and the context `fun x => (x).1.2 extraArgs = rhs`.
pub fn find_brec_on_lhs(m: &mut MetaM<'_>, goal: &Expr) -> Res<(Expr, Expr)> {
    let Some((_, lhs, rhs)) = eq_q(goal) else {
        return throw(m, c(of_str("goal not an equality"), indent_expr(goal)));
    };
    find_go(m, &lhs, &mut |m, brec_on_app, x, ctx| {
        let eq = lean_calls::lean::meta::app_builder::mk_eq(m, ctx, rhs.clone())?;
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
        use slean_core::rt::core_m::CoreOps;
        let env = m.inner().env();
        if lean_calls::lean::aux_recursor::is_b_rec_on_recursor(env, decl_name.clone()) {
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
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return Ok(None);
        };
        let rhs = lean_calls::lean::expr::consume_m_data(&rhs);
        let p = lean_obj::closure::Closure::from_fn_with(
            vec![decl_name.clone().into_obj()],
            1,
            |caps, args| {
                let n = Name::cast_ref(&caps[0]);
                let x = Name::from_obj(args[0].clone());
                lean_types::Boxed::new(lean_calls::init::prelude::name_beq(&x, n)).into_obj()
            },
        );
        let Some(rhs) = lean_calls::lean::meta::tactic::delta::delta_q(
            m.inner_mut(),
            rhs,
            p.into_obj(),
            false,
        )?
        .get()
        .cloned() else {
            return Ok(None);
        };
        let eq = lean_calls::lean::meta::app_builder::mk_eq(m, lhs, rhs)?;
        Ok(Some(
            lean_calls::lean::meta::tactic::replace::replace_target_def_eq(m, mvar_id.clone(), eq)?,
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
                let main = slean_meta::imports::mk_fresh_expr_mvar(
                    m,
                    Some(ty.clone()),
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    Name::anonymous(),
                )?;
                let id = lean_calls::lean::expr::mvar_id_bang(&main);
                let p = lean_calls::lean::meta::tactic::intro::intros(m, id)?;
                let mvar_id = p.snd().clone();
                if !lean_calls::lean::elab::pre_definition::eqns_utils::try_u_refl(
                    m,
                    mvar_id.clone(),
                )? {
                    let g =
                        lean_calls::lean::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id)?;
                    go_unfold(m, decl_name, &g)?;
                }
                Ok(m.instantiate_mvars(main))
            });
            r.map_err(|ex| {
                let msg = c(
                    c(
                        of_str("failed to generate equational theorem for `"),
                        lean_calls::lean::message::of_const_name(decl_name.clone(), false),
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
                    slean_meta::imports::mvar_id_get_decl(m, mvar_id.clone())?
                        .r#type()
                        .clone()
                };
                let (brec_on_app, context) = find_brec_on_lhs(m, &goal)?;
                let (head, brec_on_app_args) = get_app(&brec_on_app);
                let brec_on_name = lean_calls::lean::expr::const_name_bang(&head);
                let us = lean_calls::lean::expr::const_levels_bang(&head);
                let brec_on_thm_name = Name::str(brec_on_name, lean_obj::LString::new("eq"));
                use slean_core::rt::core_m::CoreOps;
                let env = m.inner().env();
                if !lean_calls::lean::environment::contains(env, brec_on_thm_name.clone(), true) {
                    let msg = c(
                        c(
                            c(
                                of_str("no theorem `"),
                                lean_calls::lean::message::of_name(brec_on_thm_name.clone()),
                            ),
                            of_str("`\n"),
                        ),
                        of_goal(mvar_id),
                    );
                    return throw(m, msg);
                }
                let thm = Expr::r#const(brec_on_thm_name.clone(), us.clone());
                let eq_thm_type = m.infer_type(thm.clone())?;
                let eq_thm_type = lean_calls::lean::meta::basic::instantiate_forall(
                    m,
                    eq_thm_type,
                    &LArray::from_vec(brec_on_app_args.clone()),
                )?;
                let Some((_, _, rw_rhs)) = eq_q(&eq_thm_type) else {
                    let msg = c(
                        c(
                            c(
                                of_str("theorem `"),
                                lean_calls::lean::message::of_name(brec_on_thm_name.clone()),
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
                        crate::sym_m::lean_panic("Error: index out of bounds");
                        crate::elab::pre_definition::util::expr_default()
                    }
                };
                {
                    let (ra, rr) = (rec_arg.clone(), rw_rhs.clone());
                    trace(m, cls(), || {
                        c(
                            c(
                                c(
                                    of_str("abstracting"),
                                    lean_calls::lean::message::inline_expr(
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
                let mvar_id2 = lean_calls::lean::meta::tactic::assert::define(
                    m,
                    mvar_id.clone(),
                    R.get().clone(),
                    rt,
                    rec_arg,
                )?;
                let p = lean_calls::lean::meta::tactic::intro::intro1_p(m, mvar_id2)?;
                let (r, mvar_id3) = (p.fst().clone(), p.snd().clone());
                with_context(m, &mvar_id3, |m| {
                    let goal2 = Expr::app(
                        lean_calls::lean::expr::app_fn_bang(&rw_rhs),
                        Expr::fvar(r.clone()),
                    );
                    let thm_app = mk_app_n(thm.clone(), &brec_on_app_args);
                    let h = lean_calls::lean::meta::app_builder::mk_congr_arg(
                        m,
                        context.clone(),
                        thm_app,
                    )?;
                    lean_calls::lean::meta::tactic::replace::replace_target_eq(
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

/// `mkProof.go declName mvarId` (compiled: its `simp` call takes `Simp.mkContext`'s default
/// configuration, a closed term of the compiled module).
fn go(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    lean_calls::lean::elab::pre_definition::structural::eqns::mk_proof_go(
        m,
        decl_name.clone(),
        mvar_id.clone(),
    )
    .map(|_| ())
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

/// `registerEqnsInfo preDef declNames recArgPos fixedParamPerms`: the equation information of
/// `preDef` recorded in `eqnInfoExt`.
pub fn register_eqns_info(
    m: &mut lean_types::monad::CoreM<'_>,
    pre_def: &lean_types::lean::elab::pre_definition::basic::PreDefinition,
    decl_names: &LArray<Name>,
    rec_arg_pos: &Nat,
    fixed_param_perms: &lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::elab::pre_definition::structural::eqns::{EqnInfo, EqnInfoApi};
    use slean_core::rt::core_m::CoreOps;
    lean_calls::lean::meta::eqns::ensure_eqn_reserved_names_available(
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
    let ext = lean_calls::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let n = pre_def.decl_name().clone();
    m.modify_env(move |env| lean_calls::lean::env_extension::insert(ext, env, n, info, false));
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
    let ext = lean_calls::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst = lean_calls::lean::elab::pre_definition::structural::eqns::INST_INHABITED_EQN_INFO
        .get()
        .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    lean_calls::lean::env_extension::find_q(inst, &ext, env, n.clone(), &mode, 0)
        .get()
        .cloned()
}

/// `getUnfoldFor? declName`: the unfold theorem of a structurally recursive definition.
pub fn get_unfold_for_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
) -> Res<Option<Name>> {
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    match eqn_info_find(env, decl_name) {
        Some(info) => Ok(Some(
            lean_calls::lean::elab::pre_definition::structural::eqns::mk_unfold_eq(
                m,
                decl_name.clone(),
                info,
            )?,
        )),
        None => Ok(None),
    }
}

/// `getStructuralRecArgPosImp? declName`: the recursive argument's position.
pub fn get_structural_rec_arg_pos_imp_q(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: &Name,
) -> Res<Option<Nat>> {
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi;
    use slean_core::rt::core_m::CoreOps;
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

//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/PreDefinition/Eqns.lean` (Copyright (c) 2022 Microsoft
//! Corporation, Apache 2.0): the equation-lemma generator shared by the recursion compilers: the
//! left-hand side steps (`unfoldLHS`, `rwMatcherApp?`, `rwMatcherLHS?`), the proof loop
//! (`mkEqnProof`), the normalization of the right-hand side (`normalizeEqn`, its `simp` callbacks
//! `simpEqn` and `dsimpEqn`), the equation search (`findMatchToSplit?`, `splitMatch?`,
//! `mkEqnTypes`, `saveEqn`) and the drivers (`realizeEqns`, `mkEqns`, `getEqnsFor?`).

use crate::core::rt::message::{of_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::simp::runtime::SimpOps as _;
use crate::sym::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n};
use crate::sym::elab::pre_definition::structural::eqns::with_context;
use crate::sym::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi as _};
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::Key;

/// `e.eq?`.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = crate::data::util::recognizers::eq_q(e).get().cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

/// `unfoldLHS declName mvarId`: the goal's left side unfolded once, with the unfolding lemma
/// when there is one, else by delta.
pub fn unfold_lhs(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<MVarId> {
    with_context(m, mvar_id, |m| {
        let thm = crate::meta::eqns::exports::get_unfold_eqn_for_q(m, decl_name.clone(), true)?;
        let Some(unfold_thm) = thm.get().cloned() else {
            return crate::elab::pre_definition::eqns_utils::delta_lhs(m, mvar_id.clone());
        };
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return throw(
                m,
                c(of_str("unfoldLHS: Unexpected target "), of_expr(&target)),
            );
        };
        if !crate::data::vocab::expr::is_app_of(&lhs, decl_name) {
            return throw(m, c(of_str("unfoldLHS: Unexpected LHS "), of_expr(&lhs)));
        }
        let (head, args) = get_app(&lhs);
        let us = crate::data::vocab::expr::const_levels_bang(&head);
        let h = mk_app_n(Expr::r#const(unfold_thm, us), &args);
        let ht = m.infer_type(h.clone())?;
        let Some((_, _, lhs_new)) = eq_q(&ht) else {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.unfoldLHS Lean.Elab.PreDefinition.Eqns:78:53: unreachable code has been reached",
            );
            return Err(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone(),
            );
        };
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
    })
}

/// `lhsDependsOn type fvarId`: whether the equation's left side (or the type, when it is no
/// equation) depends on `fvarId`.
pub fn lhs_depends_on(m: &mut MetaM<'_>, ty: &Expr, fvar_id: &FVarId) -> Res<bool> {
    m.forall_telescope(ty.clone(), false, |m, _, ty| {
        let e = match crate::meta::match_util::exports::match_eq_q(m, ty.clone())?
            .get()
            .cloned()
        {
            Some(p) => p.snd().fst().clone(),
            None => ty,
        };
        crate::meta::expr_def_eq::expr_depends_on(m, &e, fvar_id)
    })
}

/// `removeUnusedEqnHypotheses declType declValue`: the hypotheses neither the equation nor the
/// proof uses dropped from both.
pub fn remove_unused_eqn_hypotheses(
    m: &mut CoreM<'_>,
    decl_type: &Expr,
    decl_value: &Expr,
) -> Res<(Expr, Expr)> {
    let mut ty = decl_type.clone();
    let mut value = decl_value.clone();
    let mut xs: Vec<Expr> = Vec::new();
    let mut lctx: LocalContext = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    loop {
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = value.view()
        else {
            break;
        };
        let (n, d, b, bi) = (
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info.clone(),
        );
        let d = slean_leanobj::instantiate::instantiate_rev(&d, &LArray::from_vec(xs.clone()));
        let fvar_id = crate::sym::elab::pre_definition::util::core_mk_fresh_fvar_id(m);
        ty = crate::data::vocab::expr::binding_body_bang(&ty);
        xs.push(Expr::fvar(fvar_id.clone()));
        lctx = crate::data::vocab::local_context::mk_local_decl(
            lctx,
            fvar_id,
            n,
            d,
            lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        );
        value = b;
    }
    let xs_arr = LArray::from_vec(xs.clone());
    let ty = slean_leanobj::instantiate::instantiate_rev(&ty, &xs_arr);
    let value = slean_leanobj::instantiate::instantiate_rev(&value, &xs_arr);
    let empty = crate::meta::imports::collect_fvars_state_default();
    let mut s = crate::data::util::collect_fvars::collect_fvars(
        crate::data::util::collect_fvars::collect_fvars(empty, ty.clone()),
        value.clone(),
    );
    let mut xs_new: Vec<Expr> = Vec::new();
    for x in xs.iter().rev() {
        let id = crate::data::vocab::expr::fvar_id_bang(x);
        if crate::sym::elab::pre_definition::util::fvar_state_contains(&s, &id) {
            use lean_types::lean::local_context::LocalDeclView;
            let d = crate::data::vocab::local_context::get_fvar_bang(lctx.clone(), x);
            let dt = match d.view() {
                LocalDeclView::Cdecl { r#type, .. } => r#type.clone(),
                LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
                LocalDeclView::_Phantom(..) => unreachable!(),
            };
            s = crate::data::util::collect_fvars::collect_fvars(s, dt);
            xs_new.push(x.clone());
        }
    }
    if xs_new.len() == xs.len() {
        return Ok((decl_type.clone(), decl_value.clone()));
    }
    xs_new.reverse();
    let xs_new = LArray::from_vec(xs_new);
    Ok((
        crate::data::vocab::local_context::binding_entries::mk_forall(
            lctx.clone(),
            &xs_new,
            &ty,
            true,
            false,
        ),
        crate::data::vocab::local_context::binding_entries::mk_lambda(
            lctx, &xs_new, &value, true, false,
        ),
    ))
}

// ----- C entries (the compiled signatures' argument forms)

/// `unfoldLHS declName mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.unfoldLHS",
    boxed
)]
pub fn entry_unfold_lhs(m: &mut MetaM<'_>, decl_name: Name, mvar_id: MVarId) -> Res<MVarId> {
    unfold_lhs(m, &decl_name, &mvar_id)
}

/// `lhsDependsOn type fvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.lhsDependsOn",
    boxed
)]
pub fn entry_lhs_depends_on(m: &mut MetaM<'_>, ty: Expr, fvar_id: FVarId) -> Res<bool> {
    lhs_depends_on(m, &ty, &fvar_id)
}

/// `removeUnusedEqnHypotheses declType declValue`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.removeUnusedEqnHypotheses",
    boxed
)]
pub fn entry_remove_unused_eqn_hypotheses(
    m: &mut CoreM<'_>,
    decl_type: Expr,
    decl_value: Expr,
) -> Res<lean_types::Prod<Expr, Expr>> {
    let (a, b) = remove_unused_eqn_hypotheses(m, &decl_type, &decl_value)?;
    Ok(lean_types::Prod::new(a, b))
}

/// `unfoldThmType declName`: the type of the unfold theorem, or `∀ xs, f xs = body` from the
/// definition's value.
pub fn unfold_thm_type(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, ConstantValApi, DefinitionValApi};
    if let Some(thm) =
        crate::meta::eqns::exports::get_unfold_eqn_for_q(m, decl_name.clone(), false)?
            .get()
            .cloned()
    {
        let env = m.inner().env();
        return match crate::env::environment::find_q(env, thm.clone(), false)
            .get()
            .cloned()
        {
            Some(info) => Ok(crate::data::vocab::declaration::ci_type(&info)),
            None => crate::core::rt::monad_env::throw_unknown_constant(m, thm),
        };
    }
    let env = m.inner().env();
    let found = crate::env::environment::find_q(env, decl_name.clone(), false)
        .get()
        .cloned();
    let Some(info) = found.filter(|i| matches!(i.view(), ConstantInfoView::DefnInfo { .. })) else {
        let msg = c(
            c(
                of_str("`"),
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            ),
            of_str("` is not a definition"),
        );
        return throw(m, msg);
    };
    let ConstantInfoView::DefnInfo { val } = info.view() else {
        unreachable!()
    };
    let us: Vec<lean_types::lean::level::Level> = val
        .to_constant_val()
        .level_params()
        .iter()
        .map(|n| lean_types::lean::level::Level::param(n.clone()))
        .collect();
    let us = us
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
    let value = val.value().clone();
    let f = Expr::r#const(decl_name.clone(), us);
    crate::meta::imports::lambda_telescope_imp(
        m,
        value,
        true,
        false,
        true,
        false,
        None,
        true,
        |m, xs, body| {
            let lhs = mk_app_n(f.clone(), xs);
            let ty = crate::meta::app_builder::exports::mk_eq(m, lhs, body)?;
            crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(m, xs, ty)
        },
    )
}

/// `unfoldThmType declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.unfoldThmType",
    boxed
)]
pub fn entry_unfold_thm_type(m: &mut MetaM<'_>, decl_name: Name) -> Res<Expr> {
    unfold_thm_type(m, &decl_name)
}

crate::name! {
    ELAB_DEFINITION = "Elab.definition",
    NAMED_PATTERN = "namedPattern",
}

/// `simpEqnType.collect e`: the equation proofs bound by `namedPattern`s in `e`.
fn simp_eqn_type_collect(e: &Expr) -> Vec<FVarId> {
    let mut out: Vec<FVarId> = Vec::new();
    let _ = crate::sym::sym_m::exists_subterm(e, &mut |s: &Expr| {
        if crate::data::vocab::expr::is_app_of_arity(
            s,
            NAMED_PATTERN.get(),
            lean_obj::Nat::small(4),
        ) {
            if let ExprView::App { arg, .. } = s.view() {
                let arg = crate::data::vocab::expr::consume_mdata(arg);
                if let ExprView::Fvar { fvar_id } = arg.view() {
                    if !out.iter().any(|f| f.key_eq(fvar_id)) {
                        out.push(fvar_id.clone());
                    }
                }
            }
        }
        false
    });
    out
}

/// `simpOverlapHyp? type`: the type of an overlap hypothesis `∀ zs, e₁ → … → eₙ → False`, each `eᵢ`
/// equating a discriminant and a pattern with variables `zs`, with the equalities `unifyDiscrEqs`
/// resolves removed (and the variables they determine). `none` when some `eᵢ` is contradictory
/// (the hypothesis holds trivially); `type` itself when it has no such form, or when resolving an
/// equality would replace a variable not in `zs`.
pub fn simp_overlap_hyp_q(m: &mut MetaM<'_>, ty: &Expr) -> Res<Option<Expr>> {
    /// `simpOverlapHyp?.hasCandidate`: some `eᵢ` is an equality `unifyDiscrEqs` considers.
    fn has_candidate(e: &Expr) -> bool {
        match e.view() {
            ExprView::ForallE {
                binder_type: d,
                body: b,
                ..
            } => {
                let is_var =
                    |e: &Expr| matches!(e.view(), ExprView::Fvar { .. } | ExprView::Bvar { .. });
                let here = match eq_q(d) {
                    Some((_, lhs, rhs)) => !is_var(&lhs) && !is_var(&rhs),
                    None => crate::data::util::recognizers::heq_q(d).get().is_some(),
                };
                here || has_candidate(b)
            }
            _ => false,
        }
    }
    let body = crate::data::vocab::expr::get_forall_body(ty);
    if !(crate::data::vocab::expr::is_const_of(&body, N_FALSE.get()) && has_candidate(ty)) {
        return Ok(Some(ty.clone()));
    }
    let outer = m.lctx().clone();
    let saved = m.save_state()?;
    let r = (|| -> Res<Option<Expr>> {
        let mvar = crate::meta::imports::mk_fresh_expr_mvar(
            m,
            Some(ty.clone()),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let (_, g) = crate::meta::meta_tactic::intro::intros(
            m,
            &crate::data::vocab::expr::mvar_id_bang(&mvar),
        )?;
        let Some(g) = unify_discr_eqs(m, &g, Some(&outer))? else {
            return Ok(None);
        };
        with_context(m, &g, |m| {
            let lctx = m.lctx().clone();
            let outer_ids = crate::data::vocab::local_context::get_fvar_ids(&outer);
            if !outer_ids
                .iter()
                .all(|id| crate::data::vocab::local_context::contains(&lctx, id))
            {
                return Ok(Some(ty.clone()));
            }
            let fvars: Vec<Expr> = crate::data::vocab::local_context::get_fvar_ids(&lctx)
                .iter()
                .filter(|id| !crate::data::vocab::local_context::contains(&outer, id))
                .map(|id| Expr::fvar(id.clone()))
                .collect();
            let f = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                m,
                &fvars,
                Expr::r#const(N_FALSE.get().clone(), lean_types::List::nil()),
            )?;
            Ok(Some(m.instantiate_mvars(f)))
        })
    })();
    // `finally saved.restore`
    m.restore(&saved)?;
    r
}

/// `simpEqnType eqnType`: `namedPattern`s and trivial hypotheses eliminated from an equation.
pub fn simp_eqn_type(m: &mut MetaM<'_>, eqn_type: &Expr) -> Res<Expr> {
    let ty0 = m.instantiate_mvars(eqn_type.clone());
    let eqn_type = eqn_type.clone();
    m.forall_telescope_reducing(ty0, false, false, move |m, ys, ty| {
        let proof_vars = simp_eqn_type_collect(&ty);
        let t0 = ty.clone();
        crate::core::rt::trace::trace(m, ELAB_DEFINITION.get(), || {
            c(of_str("simpEqnType type: "), of_expr(&t0))
        })?;
        let mut ty =
            crate::meta_match::match_::named_patterns::exports::unfold_named_pattern(m, ty)?;
        let mut eliminated: Vec<FVarId> = Vec::new();
        for y in ys.iter().rev() {
            let y_ty = m.infer_type(y.clone())?;
            let (a, b) = (y_ty.clone(), ty.clone());
            crate::core::rt::trace::trace(m, ELAB_DEFINITION.get(), || {
                c(
                    c(c(of_str(">> simpEqnType: "), of_expr(&a)), of_str(", ")),
                    of_expr(&b),
                )
            })?;
            let y_id = match y.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => unreachable!("telescope variables are free variables"),
            };
            if proof_vars.iter().any(|f| f.key_eq(&y_id)) {
                let y_ty = m.infer_type(y.clone())?;
                let eq = crate::meta::match_util::exports::match_eq_q(m, y_ty)?
                    .get()
                    .cloned();
                let hit = eq.and_then(|p| {
                    let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                    match lhs.view() {
                        ExprView::Fvar { fvar_id } => Some((fvar_id.clone(), rhs)),
                        _ => None,
                    }
                });
                let Some((fvar_id, rhs)) = hit else {
                    return throw(
                        m,
                        c(
                            of_str("unexpected hypothesis in alternative"),
                            crate::core::rt::message::indent_expr(&eqn_type),
                        ),
                    );
                };
                eliminated.push(fvar_id.clone());
                ty = crate::data::vocab::expr2::replace_fvar_id(&ty, fvar_id, &rhs);
            } else if eliminated.iter().any(|f| f.key_eq(&y_id)) {
                if crate::meta::expr_def_eq::expr_depends_on(m, &ty, &y_id)? {
                    ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                        m,
                        std::slice::from_ref(y),
                        ty,
                    )?;
                }
            } else {
                let y_ty = m.infer_type(y.clone())?;
                if let Some(p) = crate::meta::match_util::exports::match_eq_q(m, y_ty)?
                    .get()
                    .cloned()
                {
                    let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                    if m.is_def_eq(lhs.clone(), rhs.clone())? {
                        if !crate::meta::expr_def_eq::expr_depends_on(m, &ty, &y_id)? {
                            continue;
                        } else if !lhs_depends_on(m, &ty, &y_id)? {
                            let refl = crate::meta::app_builder::exports::mk_eq_refl(m, lhs)?;
                            ty = crate::data::vocab::expr2::replace_fvar(&ty, y.clone(), &refl);
                            continue;
                        }
                    }
                }
                if !crate::meta::expr_def_eq::expr_depends_on(m, &ty, &y_id)? {
                    let y_ty = m.infer_type(y.clone())?;
                    match simp_overlap_hyp_q(m, &y_ty)? {
                        None => continue,
                        Some(y_ty2) => {
                            if !eqv(&y_ty2, &y_ty) {
                                ty = crate::env::core_m_ops::mk_arrow(m.inner_mut(), y_ty2, ty)?;
                                continue;
                            }
                        }
                    }
                }
                ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                    m,
                    std::slice::from_ref(y),
                    ty,
                )?;
            }
        }
        Ok(ty)
    })
}

/// `simpEqnType eqnType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.simpEqnType",
    boxed
)]
pub fn entry_simp_eqn_type(m: &mut MetaM<'_>, eqn_type: Expr) -> Res<Expr> {
    simp_eqn_type(m, &eqn_type)
}

type FVarIdSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    use lean_obj::Value;
    slean_rt::containers::name::quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

/// `saveEqn.isIrrelevant fvarIdSet type`: `type` mentions no variable of the set, or is an
/// equation with a side that is a free variable outside it.
pub fn save_eqn_is_irrelevant(set: &FVarIdSet, ty: &Expr) -> bool {
    use slean_rt::containers::tree_set::TreeSetExt;
    let mentions = crate::sym::sym_m::exists_subterm(ty, &mut |e: &Expr| match e.view() {
        ExprView::Fvar { fvar_id } => set.contains(fvar_cmp, fvar_id),
        _ => false,
    });
    if !mentions {
        return true;
    }
    match crate::data::util::recognizers::eq_q(ty).get() {
        Some(p) => {
            let outside = |x: &Expr| match x.view() {
                ExprView::Fvar { fvar_id } => !set.contains(fvar_cmp, fvar_id),
                _ => false,
            };
            outside(p.snd().fst()) || outside(p.snd().snd())
        }
        None => false,
    }
}

/// `saveEqn.pushDecl fvarIdSet fvarIds localDecl`: the declaration after its dependencies.
pub fn save_eqn_push_decl(
    m: &mut MetaM<'_>,
    set: FVarIdSet,
    ids: Vec<FVarId>,
    decl: &lean_types::lean::local_context::LocalDecl,
) -> Res<(FVarIdSet, Vec<FVarId>)> {
    use slean_rt::containers::tree_set::TreeSetExt;
    let ty = m.instantiate_mvars(crate::data::vocab::local_context::ty(decl));
    let (set, mut ids) = save_eqn_collect_deps(m, set, ids, ty)?;
    let id = crate::data::vocab::local_context::fvar_id(decl);
    ids.push(id.clone());
    Ok((set.insert(fvar_cmp, id), ids))
}

/// `saveEqn.collectDeps fvarIdSet fvarIds type`: the free variables of `type` not yet in the
/// set, with their own dependencies first.
pub fn save_eqn_collect_deps(
    m: &mut MetaM<'_>,
    set: FVarIdSet,
    ids: Vec<FVarId>,
    ty: Expr,
) -> Res<(FVarIdSet, Vec<FVarId>)> {
    use lean_types::lean::util::collect_f_vars::StateApi;
    use slean_rt::containers::tree_set::TreeSetExt;
    let empty = crate::meta::imports::collect_fvars_state_default();
    let s = crate::data::util::collect_fvars::collect_fvars(empty, ty);
    let found: Vec<FVarId> = s.fvar_set().foldl(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    });
    let used = crate::meta::basic_misc::exports::sort_fvar_ids(m, LArray::from_vec(found))?;
    let (mut set, mut ids) = (set, ids);
    for fvar_id in used.iter() {
        if !set.contains(fvar_cmp, fvar_id) {
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
            (set, ids) = save_eqn_push_decl(m, set, ids, &decl)?;
        }
    }
    Ok((set, ids))
}

/// `saveEqn.isIrrelevant fvarIdSet type`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.saveEqn.isIrrelevant", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_save_eqn_is_irrelevant(_m: &mut MetaM<'_>, set: FVarIdSet, ty: &Expr) -> Res<bool> {
    Ok(save_eqn_is_irrelevant(&set, ty))
}

/// `saveEqn.pushDecl fvarIdSet fvarIds localDecl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.saveEqn.pushDecl",
    boxed
)]
pub fn entry_save_eqn_push_decl(
    m: &mut MetaM<'_>,
    set: FVarIdSet,
    ids: LArray<FVarId>,
    decl: &lean_types::lean::local_context::LocalDecl,
) -> Res<lean_types::Prod<FVarIdSet, LArray<FVarId>>> {
    let (s, v) = save_eqn_push_decl(m, set, ids.iter().cloned().collect(), decl)?;
    Ok(lean_types::Prod::new(s, LArray::from_vec(v)))
}

/// `saveEqn.collectDeps fvarIdSet fvarIds type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.saveEqn.collectDeps",
    boxed
)]
pub fn entry_save_eqn_collect_deps(
    m: &mut MetaM<'_>,
    set: FVarIdSet,
    ids: LArray<FVarId>,
    ty: Expr,
) -> Res<lean_types::Prod<FVarIdSet, LArray<FVarId>>> {
    let (s, v) = save_eqn_collect_deps(m, set, ids.iter().cloned().collect(), ty)?;
    Ok(lean_types::Prod::new(s, LArray::from_vec(v)))
}

crate::name! {
    ELAB_DEFINITION_EQNS = "Elab.definition.eqns",
}

/// The declarations of a local context, in order (gaps skipped).
pub(crate) fn lctx_decls_pub(
    lctx: &LocalContext,
) -> Vec<lean_types::lean::local_context::LocalDecl> {
    lctx_decls(lctx)
}

fn lctx_decls(lctx: &LocalContext) -> Vec<lean_types::lean::local_context::LocalDecl> {
    use lean_types::lean::local_context::LocalContextApi;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    lctx.decls().foldl(
        Vec::new(),
        |mut v, d: &lean_types::Option<lean_types::lean::local_context::LocalDecl>| {
            if let Some(d) = d.get() {
                v.push(d.clone());
            }
            v
        },
    )
}

/// `mvarId.getType'`: the goal's type in weak head normal form, metavariables instantiated.
fn get_type_prime(m: &mut MetaM<'_>, g: &MVarId) -> Res<Expr> {
    let ty = {
        use lean_types::lean::metavar_context::MetavarDeclApi;
        crate::meta::imports::mvar_id_get_decl(m, g.clone())?
            .r#type()
            .clone()
    };
    let ty = m.whnf(ty)?;
    Ok(m.instantiate_mvars(ty))
}

/// `saveEqn mvarId`: the goal's equation, closed over the variables it needs, pushed.
fn save_eqn(m: &mut MetaM<'_>, g: &MVarId, out: &mut Vec<Expr>) -> Res<()> {
    use lean_types::lean::util::collect_f_vars::StateApi;
    use slean_rt::containers::tree_set::TreeSetExt;
    let ty = with_context(m, g, |m| {
        let target = get_type_prime(m, g)?;
        let empty = crate::meta::imports::collect_fvars_state_default();
        let mut st = crate::data::util::collect_fvars::collect_fvars(empty, target.clone());
        let decls = lctx_decls(&m.lctx().clone());
        for decl in decls.iter().rev() {
            let id = crate::data::vocab::local_context::fvar_id(decl);
            if st.fvar_set().contains(fvar_cmp, &id) {
                let dt = m.instantiate_mvars(crate::data::vocab::local_context::ty(decl));
                st = crate::data::util::collect_fvars::collect_fvars(st, dt);
            }
        }
        let mut set: FVarIdSet = st.fvar_set().clone();
        let found: Vec<FVarId> = set.foldl(Vec::new(), |mut v, k| {
            v.push(k.clone());
            v
        });
        let sorted = crate::meta::basic_misc::exports::sort_fvar_ids(m, LArray::from_vec(found))?;
        let mut ids: Vec<FVarId> = sorted.iter().cloned().collect();
        loop {
            let mut modified = false;
            for decl in lctx_decls(&m.lctx().clone()) {
                let id = crate::data::vocab::local_context::fvar_id(&decl);
                if set.contains(fvar_cmp, &id) {
                    continue;
                }
                let dty = crate::data::vocab::local_context::ty(&decl);
                if crate::meta::infer_type::is_prop(m, &dty)? {
                    let t = m.instantiate_mvars(dty);
                    if !save_eqn_is_irrelevant(&set, &t) {
                        modified = true;
                        (set, ids) = save_eqn_push_decl(m, set, ids, &decl)?;
                    }
                }
            }
            if !modified {
                break;
            }
        }
        let xs: Vec<Expr> = ids.iter().map(|i| Expr::fvar(i.clone())).collect();
        let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
            m, &xs, target,
        )?;
        simp_eqn_type(m, &ty)
    })?;
    out.push(ty);
    Ok(())
}

crate::name! {
    BACKWARD_EQNS_NONRECURSIVE = "backward.eqns.nonrecursive",
}

/// `mkThmOrUnsafeDef thm`.
pub(crate) fn mk_thm_or_unsafe_def(
    env: &lean_types::lean::environment::LeanEnvironment,
    thm: lean_types::lean::declaration::TheoremVal,
) -> lean_types::lean::declaration::Declaration {
    use lean_types::lean::declaration::{
        Declaration, DefinitionSafety, DefinitionVal, DefinitionValApi, ReducibilityHints,
        TheoremValApi,
    };
    let cval = thm.to_constant_val().clone();
    if crate::env::environment::has_unsafe(env.clone(), cval.r#type())
        || crate::env::environment::has_unsafe(env.clone(), thm.value())
    {
        Declaration::defn_decl(DefinitionVal::mk(
            cval,
            thm.value().clone(),
            ReducibilityHints::opaque(),
            DefinitionSafety::Unsafe,
            thm.all().clone(),
        ))
    } else {
        Declaration::thm_decl(thm)
    }
}

/// `getEqnsFor? declName`: the equation theorems of a recursive definition (its clique's), of a
/// non-recursive one (fine-grained unless `backward.eqns.nonrecursive` is off, then the one
/// unfolding theorem), or none for an unknown constant.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.getEqnsFor?",
    boxed
)]
pub fn get_eqns_for_q(m: &mut MetaM<'_>, decl_name: Name) -> Res<lean_types::Option<LArray<Name>>> {
    use lean_types::lean::declaration::{ConstantInfoView, DefinitionValApi};
    if crate::meta::completion_name::exports::is_recursive_definition(
        m.core_mut(),
        decl_name.clone(),
    )? {
        let info = crate::env::environment::find_q(m.env(), decl_name.clone(), false);
        let all = match info.get().map(|ci| ci.view()) {
            Some(ConstantInfoView::DefnInfo { val }) => val.all().clone(),
            _ => {
                let msg = c(
                    c(
                        of_str("internal error: recursive definition `"),
                        crate::data::vocab::message::message_of_name(decl_name.clone()),
                    ),
                    of_str("` is not a definition"),
                );
                return throw(m, msg);
            }
        };
        let names: Vec<Name> = all.iter().cloned().collect();
        return Ok(lean_types::Option::some(mk_eqns(m, &decl_name, &names)?));
    }
    if !crate::env::environment::contains(m.env(), decl_name.clone(), true) {
        return Ok(lean_types::Option::none());
    }
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if crate::core::rt::options::get_bool(&opts, BACKWARD_EQNS_NONRECURSIVE.get(), true) {
        return Ok(lean_types::Option::some(mk_eqns(m, &decl_name, &[])?));
    }
    let eq1 = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.env(),
        decl_name.clone(),
        crate::lean_globals::lean::meta::eqns::EQN1_THM_SUFFIX
            .get()
            .clone(),
    );
    let o = crate::meta::eqns::exports::mk_simple_eq_thm(m, decl_name, eq1)?;
    Ok(match o.get() {
        Some(n) => lean_types::Option::some(LArray::from_vec(vec![n.clone()])),
        None => lean_types::Option::none(),
    })
}

crate::name! {
    BACKWARD_EQNS_DEEP_RECURSIVE_SPLIT = "backward.eqns.deepRecursiveSplit",
}

// ------------------------------------------------------------------ `rwMatcherApp?`

crate::name! {
    N_OF_NAT_OF_NAT = "OfNat.ofNat",
    N_NEG_NEG = "Neg.neg",
    N_CHAR_OF_NAT = "Char.ofNat",
    N_BIT_VEC_OF_NAT = "BitVec.ofNat",
    N_NAT = "Nat",
    N_INT = "Int",
    N_UINT8 = "UInt8",
    N_UINT16 = "UInt16",
    N_UINT32 = "UInt32",
    N_UINT64 = "UInt64",
    N_INT8 = "Int8",
    N_INT16 = "Int16",
    N_INT32 = "Int32",
    N_INT64 = "Int64",
    N_FALSE = "False",
    N_FIN = "Fin",
    N_BIT_VEC = "BitVec",
    N_CONGR_ARG = "congrArg",
    WELL_FOUNDED_FIX = "WellFounded.fix",
}

/// `Expr.eqv`, `==` on expressions.
fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `match_expr e with | head a₁ … aₙ => …`: the arguments, in order, when `e` (its annotations
/// cleaned up along the spine, as `match_expr` does) applies the constant `head` to `n` of them.
fn match_app(e: &Expr, head: &Name, n: usize) -> Option<Vec<Expr>> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (f, a) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(a);
        e = crate::data::vocab::expr2::cleanup_annotations(f);
    }
    if !crate::data::vocab::expr::is_const_of(&e, head) {
        return None;
    }
    args.reverse();
    Some(args)
}

/// `rwMatcherApp?.isNumeral n`: `n` is a `Nat` numeral.
pub fn is_numeral(n: &Expr) -> bool {
    crate::data::vocab::expr::is_raw_nat_lit(n)
        || crate::data::vocab::expr2::nat_q(n).get().is_some()
}

/// `rwMatcherApp?.isLitCandidate e`: `e` has the shape of a literal `litValue?` supports whose
/// recognition needs no evaluation of its type (a constant, or `Fin n`/`BitVec n` for a numeral
/// `n`).
pub fn is_lit_candidate(e: &Expr) -> bool {
    if let Some(a) = match_app(e, N_OF_NAT_OF_NAT.get(), 3) {
        let ty = &a[0];
        let consts = [
            N_NAT.get(),
            N_INT.get(),
            N_UINT8.get(),
            N_UINT16.get(),
            N_UINT32.get(),
            N_UINT64.get(),
            N_INT8.get(),
            N_INT16.get(),
            N_INT32.get(),
            N_INT64.get(),
        ];
        if consts.iter().any(|k| match_app(ty, k, 0).is_some()) {
            return true;
        }
        if let Some(b) = match_app(ty, N_FIN.get(), 1) {
            return is_numeral(&b[0]);
        }
        if let Some(b) = match_app(ty, N_BIT_VEC.get(), 1) {
            return is_numeral(&b[0]);
        }
        return false;
    }
    if let Some(a) = match_app(e, N_NEG_NEG.get(), 3) {
        let consts = [
            N_INT.get(),
            N_INT8.get(),
            N_INT16.get(),
            N_INT32.get(),
            N_INT64.get(),
        ];
        return consts.iter().any(|k| match_app(&a[0], k, 0).is_some());
    }
    if match_app(e, N_CHAR_OF_NAT.get(), 1).is_some() {
        return true;
    }
    if let Some(a) = match_app(e, N_BIT_VEC_OF_NAT.get(), 2) {
        return is_numeral(&a[0]);
    }
    false
}

/// `rwMatcherApp?.litValue? e`: `e` when it is a literal in its standard representation (a
/// `String` literal, or a numeral or character `normLitValue` leaves as is), two of which of a type
/// denote different values exactly when they differ structurally.
pub fn lit_value_q(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<Expr>> {
    if crate::data::vocab::expr::is_string_lit(e) {
        return Ok(Some(e.clone()));
    }
    if !is_lit_candidate(e) {
        return Ok(None);
    }
    if !crate::meta_match::match_::value::is_match_value(m, e)? {
        return Ok(None);
    }
    let n = crate::meta::lit_values::norm_lit_value(m, e)?;
    Ok(eqv(&n, e).then(|| e.clone()))
}

/// `rwMatcherApp?.hasHyp`: the local context may hold a hypothesis (a declaration, the most
/// recent first, whose type is not in a universe that is never `Prop`).
pub fn has_hyp(m: &mut MetaM<'_>) -> Res<bool> {
    let decls = lctx_decls(&m.lctx().clone());
    for decl in decls.iter().rev() {
        if crate::data::vocab::local_context::is_implementation_detail(decl) {
            continue;
        }
        let t = m.infer_type(crate::data::vocab::local_context::ty(decl))?;
        let t = m.instantiate_mvars(t);
        match t.view() {
            ExprView::Sort { u } if crate::data::vocab::level::is_never_zero(u) => continue,
            _ => return Ok(true),
        }
    }
    Ok(false)
}

/// `rwMatcherApp?.getAltLits app`: for each alternative of the matcher, the literals
/// (`litValue?`) of its patterns.
pub fn get_alt_lits(
    m: &mut MetaM<'_>,
    app: &lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
) -> Res<Vec<Vec<Option<Expr>>>> {
    use crate::sym::elab::pre_definition::util::NatExt as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let info = app.to_matcher_info();
    let mut ty = crate::meta::imports::get_const_val(m, app.matcher_name().clone())?
        .r#type()
        .clone();
    let skip = info
        .num_params()
        .to_usize()
        .unwrap_or(usize::MAX)
        .saturating_add(1)
        .saturating_add(info.num_discrs().to_usize().unwrap_or(usize::MAX));
    for _ in 0..skip {
        let b = match ty.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => return Ok(Vec::new()),
        };
        ty = b;
    }
    let num_alts = info.alt_infos().len();
    let mut alt_lits = Vec::with_capacity(num_alts);
    for _ in 0..num_alts {
        let (d, b) = match ty.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => return Ok(Vec::new()),
        };
        // The type of an alternative is `∀ fields, motive patterns`.
        let args =
            crate::data::vocab::expr::get_app_args(crate::data::vocab::expr::get_forall_body(&d));
        let mut lits = Vec::with_capacity(args.len());
        for a in args.iter() {
            lits.push(lit_value_q(m, a)?);
        }
        alt_lits.push(lits);
        ty = b;
    }
    Ok(alt_lits)
}

/// `rwMatcherApp?.isDifferent discrLits patLits`: a discriminant and its pattern are different
/// literals.
pub fn is_different(discr_lits: &[Option<Expr>], pat_lits: &[Option<Expr>]) -> bool {
    discr_lits
        .iter()
        .zip(pat_lits)
        .any(|(d, p)| matches!((d, p), (Some(d), Some(p)) if !eqv(d, p)))
}

/// `rwMatcherApp? e`: the matcher application `e` rewritten by the congruence equation of its
/// first alternative that applies (`rwMatcher`), its extra arguments applied to the result. An
/// alternative whose pattern is a literal different from its discriminant is skipped untried when
/// no hypothesis could prove them equal.
pub fn rw_matcher_app_q(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<SimpResult>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let Some(app) =
        crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, e, false)?
    else {
        return Ok(None);
    };
    let f = crate::meta_match::match_::matcher_app::basic::exports::to_expr(
        app.clone().with_remaining(LArray::new()),
    );
    let mut discr_lits = Vec::with_capacity(app.discrs().len());
    for d in app.discrs().iter() {
        discr_lits.push(lit_value_q(m, d)?);
    }
    let alt_lits = if !discr_lits.iter().any(Option::is_some) || has_hyp(m)? {
        Vec::new()
    } else {
        get_alt_lits(m, &app)?
    };
    for i in 0..app.to_matcher_info().alt_infos().len() {
        if let Some(pat_lits) = alt_lits.get(i) {
            if is_different(&discr_lits, pat_lits) {
                continue;
            }
        }
        let r = crate::meta_match::match_::rewrite::rw_matcher(m, i, &f)?;
        if !eqv(r.expr(), &f) {
            let remaining: Vec<Expr> = app.remaining().iter().cloned().collect();
            return Ok(Some(crate::simp::types::result_add_extra_args(
                m, &r, &remaining,
            )?));
        }
    }
    Ok(None)
}

/// `rwMatcherLHS? mvarId`: the goal with the matcher application on its left side rewritten by
/// `rwMatcherApp?`.
pub fn rw_matcher_lhs_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<Option<MVarId>> {
    with_context(m, mvar_id, |m| {
        let target = get_type_prime(m, mvar_id)?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return Ok(None);
        };
        let Some(r) = rw_matcher_app_q(m, &lhs)? else {
            return Ok(None);
        };
        let target_new = crate::meta::app_builder::exports::mk_eq(m, r.expr().clone(), rhs)?;
        let Some(proof) = r.proof_q().get().cloned() else {
            return Ok(Some(
                crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                    m,
                    mvar_id.clone(),
                    target_new,
                )?,
            ));
        };
        let mvar_new = crate::meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = crate::meta::app_builder::exports::mk_eq_trans(m, proof, mvar_new.clone())?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(Some(crate::data::vocab::expr::mvar_id_bang(&mvar_new)))
    })
}

// ------------------------------------------------------------------ skipping `reduceRecMatcher?`

/// `matchesAnyTerm p`: the pattern `p` (from the type of a matcher alternative, its variables
/// loose bound variables) matches any term: a variable, or a constructor of a structure with eta
/// (`hasEta`) applied to such patterns. The test is syntactic.
pub fn matches_any_term(m: &mut MetaM<'_>, p: &Expr) -> Res<bool> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    if matches!(p.view(), ExprView::Bvar { .. }) {
        return Ok(true);
    }
    let f = crate::data::vocab::expr::get_app_fn(p);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let ci = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::CtorInfo { val: ctor_val } = ci.view() else {
        return Ok(false);
    };
    if !crate::env::structure::has_eta(m.env(), ctor_val.induct().clone()) {
        return Ok(false);
    }
    let args = crate::data::vocab::expr::get_app_args(p.clone());
    let num_params = ctor_val.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    for arg in args.iter().skip(num_params) {
        if !matches_any_term(m, arg)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `skipMatcherReduction app`: `simpEqn` must not try `reduceRecMatcher?` at the matcher
/// application `app` (which unfolds the matcher and uses `whnf`, expensive with many
/// alternatives): every discriminant is a literal, a free variable that is not a let-variable, or
/// one whose patterns all match any term (`matchesAnyTerm`), and some discriminant has a pattern
/// that does not.
pub fn skip_matcher_reduction(
    m: &mut MetaM<'_>,
    app: &lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
) -> Res<bool> {
    use crate::sym::elab::pre_definition::util::NatExt as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let info = app.to_matcher_info();
    let num_discrs = info.num_discrs().to_usize().unwrap_or(usize::MAX);
    let mut ty = crate::meta::imports::get_const_val(m, app.matcher_name().clone())?
        .r#type()
        .clone();
    let skip = info
        .num_params()
        .to_usize()
        .unwrap_or(usize::MAX)
        .saturating_add(1)
        .saturating_add(num_discrs);
    for _ in 0..skip {
        let ExprView::ForallE { body, .. } = ty.view() else {
            return Ok(false);
        };
        let b = body.clone();
        ty = b;
    }
    // `any_term[j]`: all patterns for the `j`-th discriminant match any term.
    let mut any_term = vec![true; num_discrs];
    for _ in 0..info.alt_infos().len() {
        let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        else {
            return Ok(false);
        };
        let (d, b) = (binder_type.clone(), body.clone());
        // The type of an alternative is `∀ fields, motive patterns`.
        let pats =
            crate::data::vocab::expr::get_app_args(crate::data::vocab::expr::get_forall_body(&d));
        for (j, pat) in pats.iter().enumerate() {
            if !matches_any_term(m, pat)? && j < any_term.len() {
                // `anyTerm.set! j false`
                any_term[j] = false;
            }
        }
        ty = b;
    }
    for (discr, any) in app.discrs().iter().zip(any_term.iter()) {
        if !any && lit_value_q(m, discr)?.is_none() {
            let ExprView::Fvar { fvar_id } = discr.view() else {
                return Ok(false);
            };
            let decl = m.get_fvar_decl(fvar_id)?;
            if crate::data::vocab::local_context::value_q(&decl, false)
                .get()
                .is_some()
            {
                return Ok(false);
            }
        }
    }
    Ok(any_term.iter().any(|a| !a))
}

/// `unifyDiscrEqs mvarId skip`: the hypotheses `discr = pattern` and `discr ≍ pattern` a matcher
/// split leaves when a discriminant is not a variable, unified as `cases` does (`unifyEq?`, then
/// `Cases.unifyEqs?` on the new equalities): `a = b` with neither side a variable, and `a ≍ b`
/// at definitionally equal types; one that fails is kept. `none` when a hypothesis equates
/// different constructors or literals (the goal is closed). The hypotheses of `skip` are not
/// considered.
pub fn unify_discr_eqs(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    skip: Option<&LocalContext>,
) -> Res<Option<MVarId>> {
    with_context(m, mvar_id, |m| {
        for decl in lctx_decls(&m.lctx().clone()) {
            let fvar_id = crate::data::vocab::local_context::fvar_id(&decl);
            if crate::data::vocab::local_context::is_implementation_detail(&decl)
                || skip.is_some_and(|l| crate::data::vocab::local_context::contains(l, &fvar_id))
            {
                continue;
            }
            let ty = crate::data::vocab::local_context::ty(&decl);
            if let Some((_, a, b)) = eq_q(&ty) {
                if matches!(a.view(), ExprView::Fvar { .. })
                    || matches!(b.view(), ExprView::Fvar { .. })
                {
                    continue;
                }
            } else if let Some(p) = crate::data::util::recognizers::heq_q(&ty).get() {
                let (alpha, beta) = (p.fst().clone(), p.snd().snd().fst().clone());
                if !m.is_def_eq(alpha, beta)? {
                    continue;
                }
            } else {
                continue;
            }
            let saved = m.save_state()?;
            let r = (|| -> Res<Option<Option<MVarId>>> {
                let Some(r) = crate::meta::meta_tactic::unify_eq::unify_eq_q(
                    m,
                    mvar_id,
                    &fvar_id,
                    crate::meta::meta_tactic::fvar_subst::empty(),
                    &mut |_, _, _| Ok(false),
                    None,
                )?
                else {
                    // The goal is closed.
                    return Ok(None);
                };
                use lean_types::lean::meta::tactic::unify_eq::UnifyEqResultApi as _;
                let n = r.num_new_eqs().to_u64().unwrap_or(u64::MAX) as usize;
                let rs = crate::tactic::meta::tactic::cases::unify_eqs_q(
                    m,
                    n,
                    r.mvar_id(),
                    r.subst().clone(),
                    None,
                )?;
                Ok(Some(rs.map(|(g, _)| g)))
            })();
            match r {
                // The goal is closed.
                Ok(None) | Ok(Some(None)) => return Ok(None),
                // A subgoal: continue from there.
                Ok(Some(Some(g))) => return unify_discr_eqs(m, &g, skip),
                Err(ex) if crate::sym::elab::pre_definition::util::caught(&ex) => {
                    m.restore(&saved)?;
                }
                Err(ex) => return Err(ex),
            }
        }
        Ok(Some(mvar_id.clone()))
    })
}

/// `simpMatchEqn? mvarId`: `simpMatch?`, but a matcher application is rewritten with its
/// equations (`Simp.simpMatchCore`) before reducing it definitionally (`reduceRecMatcher?`), which
/// is still needed when the equations do not apply (e.g. a `[match_pattern]` definition in the
/// discriminant).
pub fn simp_match_eqn_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<Option<MVarId>> {
    use lean_types::lean::meta::tactic::simp::types::{Methods, MethodsApi as _};
    with_context(m, mvar_id, |m| {
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(ty);
        let discharge = crate::tactic::meta::tactic::split_if::mk_discharge_q(m, false)?;
        let pre = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
            1,
            |s, mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                simp_match_eqn_pre(s, e)
                    .map(|r| r.into_obj())
                    .map_err(|ex| ex.into_obj())
            },
        )
        .into_obj();
        let methods = Methods::mk(
            pre,
            crate::tactic::meta::tactic::split::default_post(),
            crate::tactic::meta::tactic::split::default_dpre(),
            crate::tactic::meta::tactic::split::default_dpost(),
            discharge,
            true,
        );
        let ctx = crate::tactic::meta::tactic::split::get_simp_match_context(m)?;
        let r = crate::simp::main::exports::main(
            m,
            target.clone(),
            ctx,
            crate::tactic::meta::tactic::split_if::default_stats(),
            methods,
        )?;
        let g = crate::simp::main::exports::apply_simp_result_to_target(
            m,
            mvar_id.clone(),
            &target,
            r.fst().clone(),
        )?;
        Ok((!g.key_eq(mvar_id)).then_some(g))
    })
}

/// `simpMatchEqn?.pre e`.
fn simp_match_eqn_pre(
    s: &mut lean_types::monad::MetaSimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::tactic::simp::types::Step> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    use lean_types::lean::meta::tactic::simp::types::{
        Result as SResult, ResultApi as _, Step, StepView,
    };
    let Some(app) = crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(
        s.inner_mut().inner_mut(),
        &e,
        false,
    )?
    else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    let step =
        crate::simp::rewrite::exports::simp_match_core(s, app.matcher_name().clone(), e.clone())?;
    if let StepView::Continue { e_q } = step.view()
        && e_q.get().is_none()
    {
        if let Some(e2) =
            crate::meta::whnf::exports::reduce_rec_matcher_q(s.inner_mut().inner_mut(), &e)?.get()
        {
            return Ok(Step::done(SResult::mk(
                e2.clone(),
                lean_types::Option::none(),
                true,
            )));
        }
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    Ok(step)
}

/// `rwLitMatcherLHS? mvarId`: `rwMatcherLHS?`, but only when a discriminant of the matcher
/// application is a literal (otherwise `rwMatcherApp?` cannot skip alternatives by comparing
/// literals, and tries them one by one).
pub fn rw_lit_matcher_lhs_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<Option<MVarId>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    with_context(m, mvar_id, |m| {
        let target = get_type_prime(m, mvar_id)?;
        let Some((_, lhs, _)) = eq_q(&target) else {
            return Ok(None);
        };
        let Some(app) =
            crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, &lhs, false)?
        else {
            return Ok(None);
        };
        let mut any_lit = false;
        for d in app.discrs().iter() {
            if lit_value_q(m, d)?.is_some() {
                any_lit = true;
                break;
            }
        }
        if !any_lit {
            return Ok(None);
        }
        rw_matcher_lhs_q(m, mvar_id)
    })
}

// ------------------------------------------------------------------ `mkEqnProof` and its `go`

/// `throwError "`rfl` failed"`.
fn rfl_failed<T>(m: &mut MetaM<'_>) -> Res<T> {
    throw(m, of_str("`rfl` failed"))
}

/// `mkEqnProof declName type`: `type` proved, under a fresh metavariable-context depth, by `rfl`
/// (`tryURefl` unfolding `declName` once) or, the left side unfolded (`unfoldLHS`), by the `go`
/// loop (`reflOrProve`); traced under `Elab.definition.eqns`.
pub fn mk_eqn_proof(m: &mut MetaM<'_>, decl_name: &Name, ty: &Expr) -> Res<Expr> {
    let ty_msg = ty.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_DEFINITION_EQNS.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            Ok(c(
                of_str("proving:"),
                crate::data::vocab::message_format::indent_expr_port(ty_msg),
            ))
        },
        |m| {
            m.with_new_mctx_depth(false, |m| {
                let main = crate::meta::imports::mk_fresh_expr_mvar(
                    m,
                    Some(ty.clone()),
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    Name::anonymous(),
                )?;
                let r = crate::meta::meta_tactic::intro::exports::intros(
                    m,
                    crate::data::vocab::expr::mvar_id_bang(&main),
                )?;
                let mvar_id = r.snd().clone();
                let names = LArray::from_vec(vec![decl_name.clone()]);
                // `rfl` before `deltaLHS`, so that no `id` checkpoint enters the proof
                crate::meta::meta_tactic::refl::refl_or_prove(
                    m,
                    &mut |m| {
                        if !crate::elab::pre_definition::eqns_utils::try_u_refl(
                            m,
                            mvar_id.clone(),
                            names.clone(),
                        )? {
                            return rfl_failed(m);
                        }
                        crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
                            of_str("proved directly by rfl")
                        })
                    },
                    &mut |m| {
                        let g = unfold_lhs(m, decl_name, &mvar_id)?;
                        mk_eqn_proof_go(m, decl_name, &g)
                    },
                )?;
                Ok(m.instantiate_mvars(main))
            })
        },
        false,
        "",
    )
}

/// `mkEqnProof.go mvarId`: the equation's goal closed by `rfl` (`reflOrProve`), contradiction,
/// splitting the `match`es and `if`s of its left-hand side, `whnfR`, `simp` (without `dsimp`),
/// `cases` on a stuck left-hand side, splitting the target or rewriting its matcher application
/// (`rwMatcherLHS?`), each new goal in turn.
pub fn mk_eqn_proof_go(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    let goal_msg = mvar_id.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_DEFINITION_EQNS.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            Ok(c(
                of_str("step:\n"),
                lean_types::lean::message::MessageData::of_goal(goal_msg),
            ))
        },
        |m| {
            crate::meta::meta_tactic::refl::refl_or_prove(
                m,
                &mut |m| {
                    if !crate::elab::pre_definition::eqns_utils::try_u_refl(
                        m,
                        mvar_id.clone(),
                        LArray::new(),
                    )? {
                        return rfl_failed(m);
                    }
                    Ok(())
                },
                &mut |m| mk_eqn_proof_step(m, decl_name, mvar_id),
            )
        },
        false,
        "",
    )
}

/// `mkEqnProof.go`'s proof, when `rfl` does not close the goal.
fn mk_eqn_proof_step(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    use lean_types::lean::meta::tactic::util::TacticResultCNMView;
    if crate::elab::pre_definition::eqns_utils::try_contradiction(m, mvar_id.clone())? {
        return Ok(());
    }
    if let Some(g) = rw_lit_matcher_lhs_q(m, mvar_id)? {
        return mk_eqn_proof_go(m, decl_name, &g);
    }
    if let Some(g) = simp_match_eqn_q(m, mvar_id)? {
        return mk_eqn_proof_go(m, decl_name, &g);
    }
    if let Some(g) = crate::elab::pre_definition::eqns_utils::simp_if_q(m, mvar_id.clone(), true)?
        .get()
        .cloned()
    {
        return mk_eqn_proof_go(m, decl_name, &g);
    }
    if let Some(g) =
        crate::elab::pre_definition::eqns_utils::whnf_reducible_lhs_q(m, mvar_id.clone())?
            .get()
            .cloned()
    {
        return mk_eqn_proof_go(m, decl_name, &g);
    }
    // `Simp.mkContext (config := { dsimp := false })`
    let config = {
        use lean_types::derive_config::LeanDefault as _;
        lean_types::init::meta_types::SimpConfig::lean_default().with_dsimp(false)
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
        TacticResultCNMView::Closed => Ok(()),
        TacticResultCNMView::Modified { mvar_id: g } => {
            let g = g.clone();
            mk_eqn_proof_go(m, decl_name, &g)
        }
        TacticResultCNMView::NoChange => {
            if let Some(gs) =
                crate::tactic::meta::tactic::cases_on_stuck_lhs::exports::cases_on_stuck_lhs_q(
                    m,
                    mvar_id.clone(),
                )?
                .get()
                .cloned()
            {
                for g in gs.iter() {
                    mk_eqn_proof_go(m, decl_name, g)?;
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
                let mut unified = Vec::new();
                for g in gs.iter() {
                    if let Some(g) = unify_discr_eqs(m, g, None)? {
                        unified.push(g);
                    }
                }
                for g in &unified {
                    mk_eqn_proof_go(m, decl_name, g)?;
                }
                return Ok(());
            }
            if let Some(g) = rw_matcher_lhs_q(m, mvar_id)? {
                return mk_eqn_proof_go(m, decl_name, &g);
            }
            throw(
                m,
                c(
                    c(
                        c(
                            of_str("failed to generate equational theorem for `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                decl_name.clone(),
                                false,
                            ),
                        ),
                        of_str("`\n"),
                    ),
                    lean_types::lean::message::MessageData::of_goal(mvar_id.clone()),
                ),
            )
        }
        _ => unreachable!("TacticResultCNM has three constructors"),
    }
}

// ------------------------------------------------------------------ `findMatchToSplit?`

/// `MatchToSplit`: a matcher splitter invocation whose arguments are well-scoped in the goal's
/// local context (dependencies on bindings inside the right side enclosed in `let`/`have`s in the
/// arguments). Only Rust handles it, so it is a Rust value; `exceptions` membership is its derived
/// `BEq` (a hash set's `contains` under the derived, compatible `Hashable`).
#[derive(Clone)]
pub struct MatchToSplit {
    pub decl_name: Name,
    pub levels: Vec<lean_types::lean::level::Level>,
    pub params: Vec<Expr>,
    pub discrs: Vec<Expr>,
}

impl MatchToSplit {
    /// The derived `BEq`: `Name.beq`, `Level.beq` and `Expr.eqv` field by field.
    fn beq(&self, o: &MatchToSplit) -> bool {
        let exprs =
            |a: &[Expr], b: &[Expr]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| eqv(x, y));
        self.decl_name.key_eq(&o.decl_name)
            && self.levels.len() == o.levels.len()
            && self
                .levels
                .iter()
                .zip(&o.levels)
                .all(|(x, y)| slean_leanobj::level::level_eq(x, y))
            && exprs(&self.params, &o.params)
            && exprs(&self.discrs, &o.discrs)
    }
}

/// `resolveLetVar e`: the chain of local `let`/`have` aliases at the head of `e` followed to an
/// ordinary variable or a value that is no variable.
pub fn resolve_let_var(m: &mut MetaM<'_>, e: &Expr) -> Res<Expr> {
    let mut e = e.clone();
    loop {
        let id = match crate::data::vocab::expr::consume_mdata(&e).view() {
            ExprView::Fvar { fvar_id } => fvar_id.clone(),
            _ => return Ok(e),
        };
        let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &id)?;
        match crate::data::vocab::local_context::value_q(&decl, true).get() {
            Some(v) => e = v.clone(),
            None => return Ok(e),
        }
    }
}

/// `mkLetFVars lets e (generalizeNondepLet := false)`.
fn close_lets(m: &mut MetaM<'_>, lets: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_let_fvars(
        m,
        &LArray::from_vec(lets.to_vec()),
        e,
        true,
        false,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `findMatchToSplit? rhs declNames exceptions`: the first eligible matcher of `rhs` whose
/// splitter invocation is not in `exceptions` (`visit`).
pub fn find_match_to_split_q(
    m: &mut MetaM<'_>,
    rhs: &Expr,
    decl_names: &[Name],
    exceptions: &[MatchToSplit],
) -> Res<Option<MatchToSplit>> {
    let outer = m.lctx().clone();
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    let deep =
        crate::core::rt::options::get_bool(&opts, BACKWARD_EQNS_DEEP_RECURSIVE_SPLIT.get(), true);
    let cx = FindCx {
        outer: &outer,
        deep,
        decl_names,
        exceptions,
    };
    find_match_to_split_visit(m, &cx, &[], rhs)
}

/// `findMatchToSplit?.visit`'s fixed arguments.
struct FindCx<'c> {
    outer: &'c LocalContext,
    deep: bool,
    decl_names: &'c [Name],
    exceptions: &'c [MatchToSplit],
}

impl FindCx<'_> {
    /// `e.hasAnyFVar (fun x => !outer.contains x)`.
    fn escapes(&self, e: &Expr) -> bool {
        crate::data::vocab::expr2::any_fvar(e, &|x| {
            !crate::data::vocab::local_context::contains(self.outer, x)
        })
    }
}

/// `findMatchToSplit?.visit outer deep lets e`: a matcher application is a candidate when it is
/// eligible (no recursive functions, deep splitting, or an alternative with a recursive call on
/// its binders), a discriminant resolves to a variable of the goal's context and, closed over the
/// enclosing `lets`, neither it nor its splitter's arguments capture an enclosing binder. Binding
/// values are searched before their bodies; `WellFounded.fix` and `.brecOn` applications are not
/// entered.
fn find_match_to_split_visit(
    m: &mut MetaM<'_>,
    cx: &FindCx<'_>,
    lets: &[Expr],
    e: &Expr,
) -> Res<Option<MatchToSplit>> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    m.check_system("findMatchToSplit")?;
    if let Some(app) =
        crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, e, false)?
    {
        let eligible = cx.decl_names.is_empty()
            || cx.deep
            || app.alts().iter().any(|alt| {
                crate::sym::sym_m::exists_subterm(alt, &mut |s: &Expr| {
                    cx.decl_names
                        .iter()
                        .any(|d| crate::data::vocab::expr::is_app_of(s, d))
                        && crate::data::vocab::expr::has_loose_bvars(s)
                })
            });
        if eligible {
            let mut has_var = false;
            for discr in app.discrs().iter() {
                let d = resolve_let_var(m, discr)?;
                if let ExprView::Fvar { fvar_id } = d.view() {
                    if crate::data::vocab::local_context::contains(cx.outer, fvar_id) {
                        has_var = true;
                        break;
                    }
                }
            }
            if has_var {
                let closed = close_lets(m, lets, e.clone())?;
                // Captures of enclosing lambdas and match alternatives prevent a split.
                if !cx.escapes(&closed) {
                    let mut params = Vec::with_capacity(app.params().len());
                    for p in app.params().iter() {
                        params.push(close_lets(m, lets, p.clone())?);
                    }
                    let mut discrs = Vec::with_capacity(app.discrs().len());
                    for d in app.discrs().iter() {
                        let resolved = resolve_let_var(m, d)?;
                        discrs.push(close_lets(m, lets, resolved)?);
                    }
                    if !params.iter().chain(&discrs).any(|e| cx.escapes(e)) {
                        let candidate = MatchToSplit {
                            decl_name: app.matcher_name().clone(),
                            levels: app.matcher_levels().iter().cloned().collect(),
                            params,
                            discrs,
                        };
                        if !cx.exceptions.iter().any(|x| x.beq(&candidate)) {
                            return Ok(Some(candidate));
                        }
                    }
                }
            }
        }
    }
    if let ExprView::Const { decl_name, .. } = crate::data::vocab::expr::get_app_fn(e).view() {
        if decl_name.key_eq(WELL_FOUNDED_FIX.get())
            || crate::core::aux_recursor::is_b_rec_on_recursor(m.env().clone(), decl_name.clone())
        {
            return Ok(None);
        }
    }
    match e.view() {
        ExprView::LetE { .. } => crate::meta::imports::lambda_telescope_imp(
            m,
            e.clone(),
            false,
            true,
            true,
            false,
            None,
            false,
            |m, xs, body| {
                let mut lets = lets.to_vec();
                for x in xs {
                    let decl = crate::sym::elab::pre_definition::util::get_fvar_local_decl(m, x)?;
                    let v = crate::data::vocab::local_context::value(&decl, true);
                    if let Some(candidate) = find_match_to_split_visit(m, cx, &lets, &v)? {
                        return Ok(Some(candidate));
                    }
                    lets.push(x.clone());
                }
                find_match_to_split_visit(m, cx, &lets, &body)
            },
        ),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let b = body.clone();
            m.with_local_decl(
                binder_name.clone(),
                binder_info.clone(),
                binder_type.clone(),
                |m, x| {
                    find_match_to_split_visit(
                        m,
                        cx,
                        lets,
                        &slean_leanobj::instantiate::instantiate1(&b, &x),
                    )
                },
            )
        }
        ExprView::App { .. } => {
            let f = crate::data::vocab::expr::get_app_fn(e);
            if !matches!(f.view(), ExprView::Const { .. }) {
                if let Some(candidate) = find_match_to_split_visit(m, cx, lets, &f)? {
                    return Ok(Some(candidate));
                }
            }
            for arg in crate::data::vocab::expr::get_app_args(e.clone()).iter() {
                if let Some(candidate) = find_match_to_split_visit(m, cx, lets, arg)? {
                    return Ok(Some(candidate));
                }
            }
            Ok(None)
        }
        ExprView::Mdata { expr, .. } => find_match_to_split_visit(m, cx, lets, &expr.clone()),
        ExprView::Proj { r#struct, .. } => {
            find_match_to_split_visit(m, cx, lets, &r#struct.clone())
        }
        _ => Ok(None),
    }
}

// ------------------------------------------------------------------ the equations' normalization

use crate::meta::have_telescope::{HaveInfo, HaveTelescopeInfo};
use crate::simp::runtime::SimpM;
use lean_types::lean::meta::tactic::simp::types::Step;
use lean_types::lean::meta::transform::TransformStep;

/// `{ expr := e }`: a definitional `Simp.Result`.
fn simp_result(e: Expr) -> SimpResult {
    SimpResult::mk(e, lean_types::Option::none(), true)
}

/// `withExistingLocalDecls decls k` seen from `SimpM` (the declarations added to the local
/// context, the class-typed ones that are no implementation detail as local instances).
fn with_existing_local_decls_simp<T>(
    s: &mut SimpM<'_>,
    decls: &[lean_types::lean::local_context::LocalDecl],
    k: impl FnOnce(&mut SimpM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let m = s.meta_m();
    let mut lctx = m.lctx().clone();
    for decl in decls {
        lctx = crate::meta::imports::local_context_add_decl(lctx, decl.clone());
    }
    let mut insts = m.local_instances().clone();
    let size = insts.len();
    for decl in decls {
        if crate::data::vocab::local_context::is_implementation_detail(decl) {
            continue;
        }
        let id = crate::data::vocab::local_context::fvar_id(decl);
        let present = insts
            .iter()
            .any(|li| crate::data::vocab::expr::is_fvar_of(li.fvar(), &id));
        if present {
            continue;
        }
        let ty = crate::data::vocab::local_context::ty(decl);
        let class_name = m.with_lctx(lctx.clone(), |m| m.is_class(ty))?;
        if let Some(class_name) = class_name {
            insts = insts.push(lean_types::lean::metavar_context::LocalInstance::mk(
                class_name,
                Expr::fvar(id),
            ));
        }
    }
    let mut ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_lctx(lctx);
    if insts.len() != size {
        ctx = ctx.with_local_instances(insts);
    }
    crate::simp::main::with_meta_ctx(s, &ctx, k)
}

/// `EqnTelescopeResult`: a simplified telescope suffix, over loose bound variables for the
/// preceding bindings; `proof`, when present, proves the original suffix equal to `expr` (else
/// the change is definitional), and `ty` is the suffix's type in that prefix.
struct EqnTelescopeResult {
    expr: Expr,
    ty: Expr,
    proof: Option<Expr>,
}

/// `e.abstract xs`.
fn abstract_xs(e: &Expr, xs: &[Expr]) -> Expr {
    slean_leanobj::abstract_::abstract_(e, &LArray::from_vec(xs.to_vec()))
}

/// The `.letE` of a telescope suffix (`let .letE n t v b nondep := e | unreachable!`).
fn let_parts(e: &Expr) -> (Name, Expr, Expr, Expr, bool) {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => (
            decl_name.clone(),
            r#type.clone(),
            value.clone(),
            body.clone(),
            nondep,
        ),
        _ => unreachable!("a telescope suffix with a binding left is a `let`"),
    }
}

/// `simpEqnTelescope info fixed used e i xs`: the suffix `e` from binding `i` simplified, an unused
/// value kept, a fixed one simplified definitionally (`Simp.dsimp`), the others by `Simp.simp`,
/// each updated value entered as a dependent local definition for the rest (with a fresh cache
/// scope, `Simp.withNewLemmas`). A value rewrite is lifted by `congrArg (fun x => body)` and
/// composed with the body's proof by transitivity.
fn simp_eqn_telescope(
    s: &mut SimpM<'_>,
    info: &HaveTelescopeInfo,
    fixed: &[bool],
    used: &[bool],
    e: &Expr,
    i: usize,
    xs: &[Expr],
) -> Res<EqnTelescopeResult> {
    let Some(hi) = info.have_info.get(i) else {
        let rb = crate::simp::types::simp(s, info.body.clone())?;
        return Ok(EqnTelescopeResult {
            expr: if eqv(rb.expr(), &info.body) {
                e.clone()
            } else {
                abstract_xs(rb.expr(), xs)
            },
            ty: abstract_xs(&info.body_type, xs),
            proof: rb.proof_q().get().map(|p| abstract_xs(p, xs)),
        });
    };
    let (n, t, v, b, nondep) = let_parts(e);
    let x = crate::data::vocab::local_context::to_expr(hi.decl.clone());
    let val = crate::data::vocab::local_context::value(&hi.decl, true);
    let flag = |a: &[bool]| a.get(i).copied().unwrap_or(false);
    let rv = if !flag(used) {
        simp_result(val.clone())
    } else if flag(fixed) {
        simp_result(crate::simp::types::dsimp(s, val.clone())?)
    } else {
        crate::simp::types::simp(s, val.clone())?
    };
    let v2 = if eqv(rv.expr(), &val) {
        v.clone()
    } else {
        abstract_xs(rv.expr(), xs)
    };
    let hv = rv.proof_q().get().map(|p| abstract_xs(p, xs));
    // `have a := 0; … match a with …`: `a` is transparent when the `match` reduces
    let decl = crate::data::vocab::local_context::set_nondep(
        crate::data::vocab::local_context::set_value(hi.decl.clone(), rv.expr().clone()),
        false,
    );
    let mut xs2 = xs.to_vec();
    xs2.push(x.clone());
    let rb = with_existing_local_decls_simp(s, &[decl], |s| {
        crate::simp::main::with_new_lemmas(s, std::slice::from_ref(&x), |s| {
            simp_eqn_telescope(s, info, fixed, used, &b, i + 1, &xs2)
        })
    })?;
    let mk_let = crate::data::vocab::expr::mk_let;
    let ty = if flag(fixed) {
        // A fixed binding may occur in the result type: the type is closed with it.
        mk_let(n.clone(), t.clone(), v2.clone(), rb.ty.clone(), false)
    } else {
        // The type does not depend on this binding: its bound-variable slot is removed.
        slean_leanobj::loose_bvars::lower_loose_bvars(&rb.ty, 1, 1)
    };
    // A changed body may need the value of `x` to typecheck: `let` until `letToHave` checks it.
    let expr = mk_let(
        n.clone(),
        t.clone(),
        v2.clone(),
        rb.expr.clone(),
        nondep && eqv(&rb.expr, &b),
    );
    let hb = rb
        .proof
        .map(|h| mk_let(n.clone(), t.clone(), v2.clone(), h, false));
    let hv = hv.map(|h| {
        mk_app_n(
            crate::data::vocab::expr::mk_const(
                N_CONGR_ARG.get().clone(),
                lean_types::List::from_vec(vec![hi.level.clone(), info.level.clone()]),
            ),
            &[
                t.clone(),
                ty.clone(),
                v.clone(),
                v2.clone(),
                Expr::lam(
                    n.clone(),
                    t.clone(),
                    b.clone(),
                    lean_types::lean::expr::BinderInfo::Default,
                ),
                h,
            ],
        )
    });
    let proof = match (hv, hb) {
        (None, hb) => hb,
        (hv, None) => hv,
        (Some(hv), Some(hb)) => Some(crate::meta::app_builder::mk_eq_trans_core(
            info.level.clone(),
            ty.clone(),
            e.clone(),
            mk_let(n, t, v2, b, nondep),
            expr.clone(),
            hv,
            hb,
        )),
    };
    Ok(EqnTelescopeResult { expr, ty, proof })
}

/// `getEqnTelescopeInfo e`: the leading `let`/`have` telescope of `e` opened once, with its
/// declarations, body, levels and the dependencies between bindings; a dependent `let` counts as a
/// dependency of the body's type.
fn get_eqn_telescope_info(m: &mut MetaM<'_>, e: &Expr) -> Res<HaveTelescopeInfo> {
    use slean_leanobj::fx::{FxHashMap, FxHashSet};
    crate::meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        false,
        true,
        true,
        false,
        None,
        false,
        |m, xs, body| {
            let mut indices: FxHashMap<FVarId, usize> = FxHashMap::default();
            for (i, x) in xs.iter().enumerate() {
                indices.insert(crate::data::vocab::expr::fvar_id_bang(x), i);
            }
            let get_deps = |e: &Expr| -> FxHashSet<usize> {
                let mut fvars = FxHashSet::default();
                crate::meta::have_telescope::collect_fvars(e, &mut fvars);
                fvars
                    .iter()
                    .filter_map(|id| indices.get(id).copied())
                    .collect()
            };
            let body_type = m.infer_type(body.clone())?;
            let level = crate::meta::infer_type::exports::get_level(m, body_type.clone())?;
            let mut info = HaveTelescopeInfo {
                have_info: Vec::with_capacity(xs.len()),
                body_deps: get_deps(&body),
                body_type_deps: get_deps(&body_type),
                body,
                body_type,
                level,
            };
            for (i, x) in xs.iter().enumerate() {
                let decl = crate::sym::elab::pre_definition::util::get_fvar_local_decl(m, x)?;
                let ty = crate::data::vocab::local_context::ty(&decl);
                let level = crate::meta::infer_type::exports::get_level(m, ty.clone())?;
                let hi = HaveInfo {
                    type_back_deps: get_deps(&ty),
                    value_back_deps: get_deps(&crate::data::vocab::local_context::value(
                        &decl, true,
                    )),
                    level,
                    decl: decl.clone(),
                };
                info.have_info.push(hi);
                if !crate::data::vocab::local_context::is_nondep(&decl) {
                    info.body_type_deps.insert(i);
                }
            }
            Ok(info)
        },
    )
}

/// `isMatcherApp e` seen from `SimpM`.
fn is_matcher_app_simp(s: &mut SimpM<'_>, e: &Expr) -> bool {
    use crate::core::rt::core_m::CoreOps as _;
    let env = s.meta_m().inner().env();
    crate::meta_match::match_::matcher_info::exports::is_matcher_app_core(env, e)
}

/// `simpEqn e` (a `Simp.Simproc`): a binding telescope simplified whole (`simpEqnTelescope`), its
/// unused bindings removed and `have`s recovered (`letToHave`), revisited when it changed; a
/// matcher application reduced (`reduceRecMatcher?`) or rewritten (`rwMatcherApp?`); else the
/// default traversal.
pub fn simp_eqn(s: &mut SimpM<'_>, e: Expr) -> Res<Step> {
    if matches!(e.view(), ExprView::LetE { .. }) {
        let info = get_eqn_telescope_info(s.meta_m(), &e)?;
        let (fixed, used) = info.compute_fixed_used(false);
        let r = simp_eqn_telescope(s, &info, &fixed, &used, &e, 0, &[])?;
        let expr = crate::meta::have_telescope::zeta_unused(s.meta_m(), &r.expr)?;
        let r = SimpResult::mk(expr, lean_types::Option::from_option(r.proof), true);
        if eqv(r.expr(), &e) {
            return Ok(Step::done(r));
        }
        let h = crate::meta::let_to_have::let_to_have(s.meta_m(), r.expr())?;
        return Ok(Step::visit(r.with_expr(h)));
    }
    if let Some(app) =
        crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(s.meta_m(), &e, false)?
    {
        if !skip_matcher_reduction(s.meta_m(), &app)?
            && let Some(e2) = crate::meta::whnf::reduce_rec_matcher_q(s.meta_m(), &e)?
        {
            return Ok(Step::visit(simp_result(e2)));
        }
        if let Some(r) = rw_matcher_app_q(s.meta_m(), &e)? {
            return Ok(Step::visit(r));
        }
    }
    Ok(Step::r#continue(lean_types::Option::none()))
}

/// `dsimpEqn e` (a `Simp.DSimproc`): `simpEqn`'s definitional counterpart, a binding telescope
/// simplified by `Simp.dsimp` alone (`visit`, under a fresh cache) and a matcher application only
/// reduced.
pub fn dsimp_eqn(s: &mut SimpM<'_>, e: Expr) -> Res<TransformStep> {
    if matches!(e.view(), ExprView::LetE { .. }) {
        let info = get_eqn_telescope_info(s.meta_m(), &e)?;
        let (_, used) = info.compute_fixed_used(false);
        let r = crate::simp::main::with_fresh_cache(s, |s| {
            dsimp_eqn_visit(s, &info, &used, &e, 0, &[])
        })?;
        let r = crate::meta::have_telescope::zeta_unused(s.meta_m(), &r)?;
        if eqv(&r, &e) {
            return Ok(TransformStep::done(r));
        }
        return Ok(TransformStep::visit(crate::meta::let_to_have::let_to_have(
            s.meta_m(),
            &r,
        )?));
    }
    if is_matcher_app_simp(s, &e) {
        if let Some(e2) = crate::meta::whnf::reduce_rec_matcher_q(s.meta_m(), &e)? {
            return Ok(TransformStep::visit(e2));
        }
    }
    Ok(TransformStep::r#continue(lean_types::Option::none()))
}

/// `dsimpEqn.visit info used e i xs`: the suffix `e` from binding `i`, its used values and body
/// simplified by `Simp.dsimp`, the preceding values available as local definitions.
fn dsimp_eqn_visit(
    s: &mut SimpM<'_>,
    info: &HaveTelescopeInfo,
    used: &[bool],
    e: &Expr,
    i: usize,
    xs: &[Expr],
) -> Res<Expr> {
    let Some(hi) = info.have_info.get(i) else {
        let b = crate::simp::types::dsimp(s, info.body.clone())?;
        return Ok(abstract_xs(&b, xs));
    };
    let (n, t, v, b, nondep) = let_parts(e);
    // the original declaration may be a `have`
    let value = crate::data::vocab::local_context::value(&hi.decl, true);
    let value2 = if used.get(i).copied().unwrap_or(false) {
        crate::simp::types::dsimp(s, value.clone())?
    } else {
        value.clone()
    };
    let v2 = if eqv(&value2, &value) {
        v
    } else {
        abstract_xs(&value2, xs)
    };
    let decl = crate::data::vocab::local_context::set_nondep(
        crate::data::vocab::local_context::set_value(hi.decl.clone(), value2),
        false,
    );
    let mut xs2 = xs.to_vec();
    xs2.push(crate::data::vocab::local_context::to_expr(decl.clone()));
    let b2 = with_existing_local_decls_simp(s, std::slice::from_ref(&decl), |s| {
        dsimp_eqn_visit(s, info, used, &b, i + 1, &xs2)
    })?;
    let keep = nondep && eqv(&b2, &b);
    Ok(crate::data::vocab::expr::mk_let(n, t, v2, b2, keep))
}

/// `normalizeEqn mvarId`: the right side of the goal's equation normalized by `Simp.main` with
/// `simpEqn` and `dsimpEqn` (`Simp.neutralConfig` with `dsimp`, no structure eta, no congruence
/// constants; the `split` discharger, not well behaved), the goal itself when it does not change.
pub fn normalize_eqn(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<MVarId> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::{Methods, MethodsApi as _};
    with_context(m, mvar_id, |m| {
        let target = get_type_prime(m, mvar_id)?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return Ok(mvar_id.clone());
        };
        let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
            .get()
            .clone()
            .with_dsimp(true)
            .with_eta_struct(lean_types::init::meta_types::EtaStructMode::None)
            .with_congr_consts(false);
        let ctx = crate::simp::types::exports::mk_context(
            m,
            config,
            LArray::new(),
            crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::INST_INHABITED_SIMP_CONGR_THEOREMS_DEFAULT
                .get()
                .clone(),
            crate::lean_globals::lean::data::options::EMPTY.get().clone(),
        )?;
        let pre = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
            1,
            |s, mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                simp_eqn(s, e)
                    .map(|r| r.into_obj())
                    .map_err(|ex| ex.into_obj())
            },
        )
        .into_obj();
        let dpre =
            lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
                1,
                |s, mut args| {
                    let e = Expr::from_obj(args.pop().expect("one argument"));
                    dsimp_eqn(s, e)
                        .map(|r| r.into_obj())
                        .map_err(|ex| ex.into_obj())
                },
            )
            .into_obj();
        let discharge = crate::tactic::meta::tactic::split_if::mk_discharge_q(m, false)?;
        // Matcher rewrites can use hypotheses introduced while descending under binders.
        let methods = Methods::mk(
            pre,
            crate::tactic::meta::tactic::split::default_post(),
            dpre,
            crate::tactic::meta::tactic::split::default_dpost(),
            discharge,
            false,
        );
        let (r, _) = crate::simp::main::main(
            m,
            rhs.clone(),
            ctx,
            crate::tactic::meta::tactic::split_if::default_stats(),
            methods,
        )?;
        if eqv(r.expr(), &rhs) {
            return Ok(mvar_id.clone());
        }
        let target2 = crate::meta::app_builder::exports::mk_eq(m, lhs, r.expr().clone())?;
        if let Some(proof) = r.proof_q().get().cloned() {
            let eq = crate::data::vocab::expr::app_fn_bang(&target);
            let h = crate::meta::app_builder::exports::mk_congr_arg(m, eq, proof)?;
            return crate::meta::meta_tactic::replace::exports::replace_target_eq(
                m,
                mvar_id.clone(),
                target2,
                h,
            );
        }
        crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
            m,
            mvar_id.clone(),
            target2,
        )
    })
}

// ------------------------------------------------------------------ the equation search

/// `splitMatch? mvarId declNames`: the goal refined (`Split.refineMatch`) at the first eligible
/// matcher of its right side whose branches all change under `normalizeEqn`, the branches
/// normalized; a candidate that fails is undone and excluded from the next attempts.
pub fn split_match_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    decl_names: &[Name],
) -> Res<Option<lean_types::List<MVarId>>> {
    with_context(m, mvar_id, |m| {
        let target = get_type_prime(m, mvar_id)?;
        let Some((_, _, rhs)) = eq_q(&target) else {
            return Ok(None);
        };
        let mut exceptions: Vec<MatchToSplit> = Vec::new();
        loop {
            let Some(candidate) = find_match_to_split_q(m, &rhs, decl_names, &exceptions)? else {
                return Ok(None);
            };
            let saved = m.save_state()?;
            let r = (|| -> Res<lean_types::List<MVarId>> {
                let branches = crate::tactic::meta::tactic::split::refine_match(
                    m,
                    mvar_id,
                    &candidate.decl_name,
                    &candidate.levels,
                    &candidate.params,
                    &candidate.discrs,
                )?;
                let branches: Vec<MVarId> = if candidate
                    .discrs
                    .iter()
                    .all(|d| matches!(d.view(), ExprView::Fvar { .. }))
                {
                    branches.iter().cloned().collect()
                } else {
                    let config = lean_types::lean::meta::tactic::contradiction::Config::mk(
                        false,
                        false,
                        lean_obj::Nat::small(16),
                        true,
                    );
                    let mut kept = Vec::new();
                    for branch in branches.iter() {
                        let Some(branch) = unify_discr_eqs(m, branch, None)? else {
                            continue;
                        };
                        if crate::tactic::meta::tactic::contradiction::contradiction_core(
                            m, &branch, &config,
                        )? {
                            continue;
                        }
                        kept.push(branch);
                    }
                    kept
                };
                let mut out = Vec::new();
                for branch in branches.iter() {
                    let normalized = normalize_eqn(m, branch)?;
                    if normalized.key_eq(branch) {
                        return throw(m, of_str("case split did not reduce the right-hand side"));
                    }
                    out.push(normalized);
                }
                Ok(lean_types::List::from_vec(out))
            })();
            match r {
                Ok(branches) => return Ok(Some(branches)),
                Err(ex) if crate::sym::elab::pre_definition::util::caught(&ex) => {
                    m.restore(&saved)?;
                    let n = candidate.decl_name.clone();
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
                        c(
                            c(
                                c(
                                    of_str("cannot split "),
                                    crate::data::vocab::message_format::of_const_name_port(
                                        n, false,
                                    ),
                                ),
                                of_str("\n"),
                            ),
                            crate::env::exception::to_message_data(ex),
                        )
                    })?;
                    exceptions.push(candidate);
                }
                Err(ex) => return Err(ex),
            }
        }
    })
}

/// `mkEqnTypes.go mvarId`: the goal split (`splitMatch?`) until no split applies, each terminal
/// goal's equation saved.
fn mk_eqn_types_go(
    m: &mut MetaM<'_>,
    decl_names: &[Name],
    g: MVarId,
    out: &mut Vec<Expr>,
) -> Res<()> {
    let g2 = g.clone();
    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
        c(
            of_str("mkEqnTypes step\n"),
            lean_types::lean::message::MessageData::of_goal(g2),
        )
    })?;
    if let Some(gs) = split_match_q(m, &g, decl_names)? {
        for g in gs.iter() {
            mk_eqn_types_go(m, decl_names, g.clone(), out)?;
        }
        return Ok(());
    }
    save_eqn(m, &g, out)
}

/// `mkEqnTypes declNames mvarId`: the equation statements of the goal, its right side normalized
/// (`normalizeEqn`) and split, private declarations visible (`withoutExporting`).
pub fn mk_eqn_types(m: &mut MetaM<'_>, decl_names: &[Name], g: MVarId) -> Res<LArray<Expr>> {
    crate::sym::elab::pre_definition::wf::unfold::without_exporting_meta(m, |m| {
        let g = normalize_eqn(m, &g)?;
        let mut out = Vec::new();
        mk_eqn_types_go(m, decl_names, g, &mut out)?;
        Ok(LArray::from_vec(out))
    })
}

// ------------------------------------------------------------------ the drivers

/// `withDeclNameForAuxNaming name x` at `MetaM` (its declaration name generator `CoreM`'s
/// `auxDeclNGen`): `x` with the generator's prefix `name` and its counter reset, the generator
/// put back afterwards; `x` itself when the prefix already is `name`.
fn with_decl_name_for_aux_naming<T>(
    m: &mut MetaM<'_>,
    name: &Name,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi as _, StateApi as _};
    let ngen = m.inner().with_state(|s| s.aux_decl_n_gen().clone());
    if ngen.name_prefix().key_eq(name) {
        return x(m);
    }
    let fresh = DeclNameGenerator::mk(
        name.clone(),
        lean_obj::Nat::small(1),
        lean_types::List::nil(),
    );
    m.inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(fresh));
    let r = x(m);
    m.inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    r
}

/// `realizeEqns declName declNames`: every equation theorem of `declName` (its clique
/// `declNames`), under its equation options and without hygiene: the statements computed here
/// (`mkEqnTypes`, the unfolding theorem's type when splitting leaves no goal), each proved
/// (`mkEqnProof`, its unused hypotheses removed) and added with its `defeq` attribute inferred.
pub fn realize_eqns(m: &mut MetaM<'_>, decl_name: &Name, decl_names: &[Name]) -> Res<()> {
    crate::meta::eqns::with_eqn_options_ported(m, decl_name, &|m| {
        crate::sym::elab::pre_definition::wf::unfold::without_hygiene(m, &|m| {
            realize_eqns_core(m, decl_name, decl_names)
        })
    })
}

fn realize_eqns_core(m: &mut MetaM<'_>, decl_name: &Name, decl_names: &[Name]) -> Res<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, DefinitionValApi, TheoremVal, TheoremValApi,
    };
    let info = crate::sym::elab::pre_definition::util::get_const_info_defn(m, decl_name)?;
    let target = unfold_thm_type(m, decl_name)?;
    let types = m.with_new_mctx_depth(false, |m| {
        m.forall_telescope(target.clone(), true, |m, _, target| {
            let goal = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                m,
                target,
                Name::anonymous(),
            )?;
            let g = crate::data::vocab::expr::mvar_id_bang(&goal);
            m.with_reducible(|m| mk_eqn_types(m, decl_names, g))
        })
    })?;
    // Splitting leaves no goals if the body eliminates an empty type.
    let types: Vec<Expr> = if types.is_empty() {
        vec![target]
    } else {
        types.iter().cloned().collect()
    };
    for (i, ty) in types.iter().enumerate() {
        let t = ty.clone();
        crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
            c(
                c(
                    c(
                        of_str("eqnType["),
                        crate::sym::elab::pre_definition::util::nat_msg(&lean_obj::Nat::from_u64(
                            i as u64,
                        )),
                    ),
                    of_str("]: "),
                ),
                of_expr(&t),
            )
        })?;
        let suffix = format!(
            "{}{}",
            crate::lean_globals::lean::meta::eqns::EQN_THM_SUFFIX_BASE_PREFIX
                .get()
                .as_str(),
            i + 1
        );
        let name = crate::meta::eqns::exports::mk_eq_like_name_for(
            m.env(),
            decl_name.clone(),
            lean_obj::LString::new(&suffix),
        );
        with_decl_name_for_aux_naming(m, &name, |m| {
            let value = mk_eqn_proof(m, decl_name, ty)?;
            let (ty2, value2) = remove_unused_eqn_hypotheses(m.inner_mut(), ty, &value)?;
            let thm = TheoremVal::mk(
                ConstantVal::mk(
                    name.clone(),
                    info.to_constant_val().level_params().clone(),
                    ty2,
                ),
                value2,
                lean_types::List::cons(name.clone(), lean_types::List::nil()),
            );
            let decl = mk_thm_or_unsafe_def(&m.env(), thm);
            crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
            crate::meta::def_eq_attrib::infer_def_eq_attr(m, name.clone())
        })?;
    }
    Ok(())
}

/// `mkEqns declName declNames`: the equation theorems of `declName`, all realized with the first
/// (`realizeConst … (realizeEqns declName declNames)`), read back by `alreadyGenerated?`.
pub fn mk_eqns(m: &mut MetaM<'_>, decl_name: &Name, decl_names: &[Name]) -> Res<LArray<Name>> {
    let d = decl_name.clone();
    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
        c(
            of_str("mkEqns: "),
            crate::data::vocab::message_format::of_const_name_port(d, false),
        )
    })?;
    let eq1 = crate::meta::eqns::exports::mk_eq_like_name_for(
        m.env(),
        decl_name.clone(),
        crate::lean_globals::lean::meta::eqns::EQN1_THM_SUFFIX
            .get()
            .clone(),
    );
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        decl_name.clone().into_obj(),
        LArray::from_vec(decl_names.to_vec()).into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let d = Name::cast_ref(&caps[0]).clone();
            let names: Vec<Name> = LArray::<Name>::cast_ref(&caps[1]).iter().cloned().collect();
            realize_eqns(m, &d, &names)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|ex| ex.into_obj())
        },
    );
    crate::meta::realize::exports::realize_const(m, decl_name.clone(), eq1, act.into_obj())?;
    match crate::meta::eqns::exports::already_generated_q(m, decl_name.clone())?
        .get()
        .cloned()
    {
        Some(names) => Ok(names),
        None => {
            let msg = c(
                c(
                    of_str("internal error: failed to generate equations for `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false,
                    ),
                ),
                of_str("`"),
            );
            throw(m, msg)
        }
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `rwMatcherApp?.isNumeral n`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.isNumeral",
    boxed
)]
pub fn entry_is_numeral(n: &Expr) -> bool {
    is_numeral(n)
}

/// `rwMatcherApp?.isLitCandidate e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.isLitCandidate",
    boxed
)]
pub fn entry_is_lit_candidate(e: &Expr) -> bool {
    is_lit_candidate(e)
}

/// `rwMatcherApp?.litValue? e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.litValue?",
    boxed
)]
pub fn entry_lit_value_q(m: &mut MetaM<'_>, e: Expr) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(lit_value_q(m, &e)?))
}

/// `rwMatcherApp?.hasHyp`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.hasHyp",
    boxed
)]
pub fn entry_has_hyp(m: &mut MetaM<'_>) -> Res<bool> {
    has_hyp(m)
}

/// `rwMatcherApp?.getAltLits app`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.getAltLits",
    boxed
)]
pub fn entry_get_alt_lits(
    m: &mut MetaM<'_>,
    app: lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
) -> Res<LArray<LArray<lean_types::Option<Expr>>>> {
    let lits = get_alt_lits(m, &app)?;
    Ok(LArray::from_vec(
        lits.into_iter()
            .map(|ls| {
                LArray::from_vec(
                    ls.into_iter()
                        .map(lean_types::Option::from_option)
                        .collect(),
                )
            })
            .collect(),
    ))
}

/// `rwMatcherApp?.isDifferent discrLits patLits`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?.isDifferent",
    boxed
)]
pub fn entry_is_different(
    discr_lits: &LArray<lean_types::Option<Expr>>,
    pat_lits: LArray<lean_types::Option<Expr>>,
) -> bool {
    let opts = |a: &LArray<lean_types::Option<Expr>>| -> Vec<Option<Expr>> {
        a.iter().map(|o| o.get().cloned()).collect()
    };
    is_different(&opts(discr_lits), &opts(&pat_lits))
}

/// `rwMatcherApp? e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherApp?",
    boxed
)]
pub fn entry_rw_matcher_app_q(m: &mut MetaM<'_>, e: Expr) -> Res<lean_types::Option<SimpResult>> {
    Ok(lean_types::Option::from_option(rw_matcher_app_q(m, &e)?))
}

/// `rwMatcherLHS? mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.rwMatcherLHS?",
    boxed
)]
pub fn entry_rw_matcher_lhs_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(rw_matcher_lhs_q(
        m, &mvar_id,
    )?))
}

/// `resolveLetVar e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.resolveLetVar",
    boxed,
    red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void),
    red_arg_boxed
)]
pub fn entry_resolve_let_var(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    resolve_let_var(m, &e)
}

/// `simpEqn e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.simpEqn",
    monad = MetaSimpM,
    boxed
)]
pub fn entry_simp_eqn(s: &mut SimpM<'_>, e: Expr) -> Res<Step> {
    simp_eqn(s, e)
}

/// `dsimpEqn e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.dsimpEqn",
    monad = MetaSimpM,
    boxed
)]
pub fn entry_dsimp_eqn(s: &mut SimpM<'_>, e: Expr) -> Res<TransformStep> {
    dsimp_eqn(s, e)
}

/// `normalizeEqn mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.normalizeEqn",
    boxed
)]
pub fn entry_normalize_eqn(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    normalize_eqn(m, &mvar_id)
}

/// `splitMatch? mvarId declNames`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.splitMatch?",
    boxed
)]
pub fn entry_split_match_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    decl_names: LArray<Name>,
) -> Res<lean_types::Option<lean_types::List<MVarId>>> {
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    Ok(lean_types::Option::from_option(split_match_q(
        m, &mvar_id, &names,
    )?))
}

/// `mkEqnTypes declNames mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqnTypes",
    boxed
)]
pub fn entry_mk_eqn_types(
    m: &mut MetaM<'_>,
    decl_names: LArray<Name>,
    g: MVarId,
) -> Res<LArray<Expr>> {
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    mk_eqn_types(m, &names, g)
}

/// `realizeEqns declName declNames`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.realizeEqns",
    boxed
)]
pub fn entry_realize_eqns(m: &mut MetaM<'_>, decl_name: Name, decl_names: LArray<Name>) -> Res<()> {
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    realize_eqns(m, &decl_name, &names)
}

/// `mkEqns declName declNames`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqns", boxed)]
pub fn entry_mk_eqns(
    m: &mut MetaM<'_>,
    decl_name: Name,
    decl_names: LArray<Name>,
) -> Res<LArray<Name>> {
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    mk_eqns(m, &decl_name, &names)
}

/// `mkEqnProof`, as exported.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqnProof",
    boxed
)]
pub fn entry_mk_eqn_proof(m: &mut MetaM<'_>, decl_name: Name, ty: Expr) -> Res<Expr> {
    mk_eqn_proof(m, &decl_name, &ty)
}

/// `mkEqnProof.go`, as exported.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqnProof.go",
    boxed
)]
pub fn entry_mk_eqn_proof_go(m: &mut MetaM<'_>, decl_name: Name, mvar_id: MVarId) -> Res<()> {
    mk_eqn_proof_go(m, &decl_name, &mvar_id)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "eqns/derived.rs"]
pub mod derived;

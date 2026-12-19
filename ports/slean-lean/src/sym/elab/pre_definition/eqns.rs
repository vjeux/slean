//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Eqns.lean` (Copyright (c) 2022 Microsoft
//! Corporation, Apache 2.0): the equation-lemma generator shared by the recursion compilers: the
//! LHS and RHS steps, the equation search (`mkEqnTypes`, `saveEqn`) and the drivers
//! (`realizeEqnTypes`, `realizeEqn`, `mkEqns`, `getEqnsFor?`). The proof loop (`mkEqnProof`, whose
//! `Simp.Config` literal needs full construction) stays compiled.

use crate::core::rt::message::{of_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n};
use crate::sym::elab::pre_definition::structural::eqns::with_context;
use crate::sym::elab::pre_definition::util::{Res, c, throw};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;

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
        let thm = crate::meta::eqns::exports::get_unfold_eqn_for_q(m, decl_name.clone(), false)?;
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
                "PANIC at _private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.unfoldLHS Lean.Elab.PreDefinition.Eqns:49:53: unreachable code has been reached",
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

/// `expand progress e`: `let`/`have` bodies instantiated and metadata dropped, with whether
/// anything was.
pub fn expand(progress: bool, e: &Expr) -> (bool, Expr) {
    let mut progress = progress;
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::LetE { value, body, .. } => {
                slean_leanobj::instantiate::instantiate1(body, value)
            }
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => return (progress, e),
        };
        progress = true;
        e = next;
    }
}

/// `expandRHS? mvarId`: the goal with `expand` applied to its right side, when it changes.
pub fn expand_rhs_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<Option<MVarId>> {
    let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
    let Some((_, lhs, rhs)) = eq_q(&target) else {
        return Ok(None);
    };
    let (true, rhs2) = expand(false, &rhs) else {
        return Ok(None);
    };
    let eq = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs2)?;
    Ok(Some(
        crate::meta::meta_tactic::replace::exports::replace_target_def_eq(m, mvar_id.clone(), eq)?,
    ))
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

/// `expand progress e`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.expand", boxed)]
pub fn entry_expand(progress: bool, e: Expr) -> lean_types::Prod<lean_types::Boxed<bool>, Expr> {
    let (p, e) = expand(progress, &e);
    lean_types::Prod::new(lean_types::Boxed::new(p), e)
}

/// `expandRHS? mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.expandRHS?",
    boxed
)]
pub fn entry_expand_rhs_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(expand_rhs_q(m, &mvar_id)?))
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

use crate::core::rt::views::ExprExt;
use crate::sym::elab::pre_definition::util::NatExt;
use slean_rt::containers::Key;

/// The children of `e`, in `Expr.forEach`/`findExt?` order.
fn expr_children(e: &Expr) -> Vec<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            vec![binder_type.clone(), body.clone()]
        }
        ExprView::Mdata { expr, .. } => vec![expr.clone()],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => vec![r#type.clone(), value.clone(), body.clone()],
        ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
        ExprView::Proj { r#struct, .. } => vec![r#struct.clone()],
        _ => Vec::new(),
    }
}

fn nat_usize(n: &lean_obj::Nat) -> usize {
    n.to_usize().unwrap_or(usize::MAX)
}

/// `shouldUseSimpMatch e`: some matcher application in `e` has a constructor application as a
/// discriminant.
pub fn should_use_simp_match(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    let env = m.inner().env();
    let mut seen = std::collections::HashSet::new();
    let mut keep = Vec::new();
    let mut todo = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        keep.push(e.clone());
        if let Some(info) =
            crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(env.clone(), &e)
                .get()
                .cloned()
        {
            let (_, args) = get_app(&e);
            let lo = nat_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(&info),
            );
            let hi = lo
                .saturating_add(nat_usize(info.num_discrs()))
                .min(args.len());
            for discr in args.get(lo.min(hi)..hi).unwrap_or(&[]) {
                if crate::meta::dec_level::exports::is_constructor_app(m, discr.clone())? {
                    return Ok(true);
                }
            }
        }
        let mut cs = expr_children(&e);
        cs.reverse();
        todo.extend(cs);
    }
    Ok(false)
}

/// `findMatchToSplit? deepRecursiveSplit env e declNames exceptionSet`: the matcher application
/// to split next.
pub fn find_match_to_split_q(
    deep_recursive_split: bool,
    env: &lean_types::lean::environment::LeanEnvironment,
    e: &Expr,
    decl_names: &[Name],
    exception_set: &dyn Fn(&Expr) -> bool,
) -> Option<Expr> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    // `FindStep`: 0 = found, 1 = visit, 2 = done.
    let step = |e: &Expr| -> u8 {
        if crate::data::vocab::expr::has_loose_bvars(e) || exception_set(e) {
            return 1;
        }
        if let Some(info) =
            crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(env.clone(), e)
                .get()
                .cloned()
        {
            let (_, args) = get_app(e);
            let lo = nat_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(&info),
            );
            let n = nat_usize(info.num_discrs());
            let mut has_fvar_discr = false;
            for i in lo..lo.saturating_add(n) {
                let discr = match args.get(i) {
                    Some(d) => d.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                            .get()
                            .default()
                            .clone()
                    }
                };
                if matches!(discr.view(), ExprView::Fvar { .. }) {
                    has_fvar_discr = true;
                    break;
                }
            }
            if !has_fvar_discr {
                return 1;
            }
            if decl_names.is_empty() || deep_recursive_split {
                return 0;
            }
            let lo = nat_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_alt_pos(&info),
            );
            let n = nat_usize(&crate::meta_match::match_::matcher_info::exports::num_alts(
                &info,
            ));
            for i in lo..lo.saturating_add(n) {
                let alt = match args.get(i) {
                    Some(a) => a.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                            .get()
                            .default()
                            .clone()
                    }
                };
                let hit = crate::sym::sym_m::exists_subterm(&alt, &mut |s: &Expr| {
                    decl_names
                        .iter()
                        .any(|d| crate::data::vocab::expr::is_app_of(s, d))
                        && crate::data::vocab::expr::has_loose_bvars(s)
                });
                if hit {
                    return 0;
                }
            }
            return 1;
        }
        match e.get_app_fn().view() {
            ExprView::Const { decl_name, .. } => {
                if decl_name.key_eq(WELL_FOUNDED_FIX.get())
                    || crate::core::aux_recursor::is_b_rec_on_recursor(
                        env.clone(),
                        decl_name.clone(),
                    )
                {
                    2
                } else {
                    1
                }
            }
            _ => 1,
        }
    };
    let mut seen = std::collections::HashSet::new();
    let mut keep = Vec::new();
    let mut todo = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        keep.push(e.clone());
        match step(&e) {
            0 => return Some(e),
            2 => continue,
            _ => {
                let mut cs = expr_children(&e);
                cs.reverse();
                todo.extend(cs);
            }
        }
    }
    None
}

crate::name! {
    WELL_FOUNDED_FIX = "WellFounded.fix",
}

/// `shouldUseSimpMatch e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.shouldUseSimpMatch",
    boxed
)]
pub fn entry_should_use_simp_match(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    should_use_simp_match(m, &e)
}

/// `findMatchToSplit? deepRecursiveSplit env e declNames exceptionSet`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.findMatchToSplit?",
    boxed
)]
pub fn entry_find_match_to_split_q(
    deep_recursive_split: bool,
    env: lean_types::lean::environment::LeanEnvironment,
    e: &Expr,
    decl_names: LArray<Name>,
    exception_set: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
) -> lean_types::Option<Expr> {
    use slean_rt::containers::HashSetExt;
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    let r = find_match_to_split_q(deep_recursive_split, &env, e, &names, &|x| {
        exception_set.contains(x)
    });
    lean_types::Option::from_option(r)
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

/// `mkEqnTypes.go mvarId`.
fn mk_eqn_types_go(
    m: &mut MetaM<'_>,
    decl_names: &LArray<Name>,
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
    if let Some(g) = expand_rhs_q(m, &g)? {
        return mk_eqn_types_go(m, decl_names, g, out);
    }
    let ty = get_type_prime(m, &g)?;
    if should_use_simp_match(m, &ty)? {
        if let Some(g) = crate::elab::pre_definition::eqns_utils::simp_match_q(m, g.clone())?
            .get()
            .cloned()
        {
            return mk_eqn_types_go(m, decl_names, g, out);
        }
    }
    if let Some(gs) =
        crate::sym::elab::pre_definition::eqns::split_match_q(m, g.clone(), decl_names.clone())?
            .get()
            .cloned()
    {
        for g in gs.iter() {
            mk_eqn_types_go(m, decl_names, g.clone(), out)?;
        }
        return Ok(());
    }
    save_eqn(m, &g, out)
}

/// `mkEqnTypes declNames mvarId`: the equation types of the goal's cases.
pub fn mk_eqn_types(m: &mut MetaM<'_>, decl_names: &LArray<Name>, g: MVarId) -> Res<LArray<Expr>> {
    let mut out = Vec::new();
    mk_eqn_types_go(m, decl_names, g, &mut out)?;
    Ok(LArray::from_vec(out))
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
    mk_eqn_types(m, &decl_names, g)
}

use lean_obj::Value as _;

// spec 036 FR4: v4.37 rewrote Lean.Elab.PreDefinition.Eqns (no EqnTypes cache; realizeEqns): held there
// (ports-compat.txt), so its compiled originals run.

// ------------------------------------------------------------------ the `realize…` drivers

lean_obj::import! {
    /// `realizeEqnTypes key` (the ported entry's boxed form), as `realizeValue`'s action.
    pap fn realize_eqn_types_pap(key: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_PreDefinition_Eqns_0__Lean_Elab_Eqns_realizeEqnTypes___boxed" / 6;
}

/// `realizeEqn declName name type`, as `realizeConst`'s action.
fn realize_eqn_pap(
    decl_name: lean_obj::Obj,
    name: lean_obj::Obj,
    ty: lean_obj::Obj,
) -> lean_obj::closure::Closure {
    {
        lean_obj::import! {
            pap fn p(decl_name: lean_obj::Obj, name: lean_obj::Obj, ty: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l___private_Lean_Elab_PreDefinition_Eqns_0__Lean_Elab_Eqns_realizeEqn___boxed" / 8;
        }
        p(decl_name, name, ty)
    }
}

crate::name! {
    BACKWARD_EQNS_NONRECURSIVE = "backward.eqns.nonrecursive",
}

/// `withEqnOptions declName x` (Lean's compiled wrapper) around the Rust action `x` over the Lean
/// values `caps` (the closure's captures, spec 003 FR13).
#[allow(dead_code)]
fn with_eqn_options<T: lean_obj::Value>(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    caps: Vec<lean_obj::Obj>,
    x: fn(&mut MetaM<'_>, &[lean_obj::Obj]) -> Res<T>,
) -> Res<T> {
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        move |m, caps, _| x(m, caps).map(|v| v.into_obj()).map_err(|e| e.into_obj()),
    );
    crate::meta::eqns::exports::with_eqn_options_e(m, decl_name.clone(), k.into_obj())
        .map(T::from_obj)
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

// spec 036 FR4: v4.37 rewrote Lean.Elab.PreDefinition.Eqns (no EqnTypes cache; realizeEqns): held there
// (ports-compat.txt), so its compiled originals run.

fn compute_eqn_types(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    decl_names: &LArray<Name>,
) -> Res<LArray<Expr>> {
    with_eqn_options(
        m,
        decl_name,
        vec![decl_name.clone().into_obj(), decl_names.clone().into_obj()],
        |m, caps| {
            let d = Name::cast_ref(&caps[0]).clone();
            let decl_names = LArray::<Name>::cast_ref(&caps[1]).clone();
            crate::sym::elab::pre_definition::wf::unfold::without_hygiene(m, &|m| {
                let target = unfold_thm_type(m, &d)?;
                m.with_new_mctx_depth(false, |m| {
                    m.forall_telescope(target, true, |m, _, target| {
                        let goal =
                            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                                m,
                                target,
                                Name::anonymous(),
                            )?;
                        let g = crate::data::vocab::expr::mvar_id_bang(&goal);
                        m.with_reducible(|m| mk_eqn_types(m, &decl_names, g))
                    })
                })
            })
        },
    )
}

/// `realizeEqnTypes key`: the equation types of `key.declName`'s clique `key.declNames`, under its
/// equation options and without hygiene.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.realizeEqnTypes",
    boxed
)]
pub fn realize_eqn_types(
    m: &mut MetaM<'_>,
    key: lean_types::lean::elab::pre_definition::eqns::EqnTypesKey,
) -> Res<lean_types::lean::elab::pre_definition::eqns::EqnTypes> {
    use lean_types::lean::elab::pre_definition::eqns::{EqnTypes, EqnTypesApi, EqnTypesKeyApi};
    let types = compute_eqn_types(m, key.decl_name(), key.decl_names())?;
    Ok(EqnTypes::mk(types))
}

/// `realizeEqn declName name type`: the equation theorem `name : type` of `declName`, proved by
/// `mkEqnProof` (its unused hypotheses removed), with its `defeq` attribute inferred.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.realizeEqn",
    boxed
)]
pub fn realize_eqn(m: &mut MetaM<'_>, decl_name: Name, name: Name, ty: Expr) -> Res<()> {
    let caps = vec![decl_name.clone().into_obj(), name.into_obj(), ty.into_obj()];
    with_eqn_options::<lean_obj::Obj>(m, &decl_name, caps, |m, caps| {
        let d = Name::cast_ref(&caps[0]).clone();
        let name = Name::cast_ref(&caps[1]).clone();
        let ty = Expr::cast_ref(&caps[2]).clone();
        crate::sym::elab::pre_definition::wf::unfold::without_hygiene(m, &|m| {
            use lean_types::lean::declaration::{
                ConstantVal, ConstantValApi, DefinitionValApi, TheoremVal, TheoremValApi,
            };
            let info = crate::sym::elab::pre_definition::util::get_const_info_defn(m, &d)?;
            let value = crate::sym::elab::pre_definition::eqns::entry_mk_eqn_proof(
                m,
                d.clone(),
                ty.clone(),
            )?;
            let (ty2, value2) = remove_unused_eqn_hypotheses(m.inner_mut(), &ty, &value)?;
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
                .map(|()| lean_obj::Obj::boxed(0))
        })
    })
    .map(|_| ())
}

/// `mkEqns declName declNames`: the equation theorems of `declName`, their types realized once
/// per clique and options (`realizeValue`), each theorem realized on demand (`realizeConst`).
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqns", boxed)]
pub fn mk_eqns(m: &mut MetaM<'_>, decl_name: Name, decl_names: LArray<Name>) -> Res<LArray<Name>> {
    let d = decl_name.clone();
    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
        c(
            of_str("mkEqns: "),
            crate::data::vocab::message_format::of_const_name_port(d, false),
        )
    })?;
    let eqn_types = {
        use lean_types::lean::elab::pre_definition::eqns::{EqnTypesApi, EqnTypesKey};
        let key = EqnTypesKey::mk(decl_name.clone(), decl_names);
        let realize = realize_eqn_types_pap(key.clone().into_obj());
        let types: lean_types::lean::elab::pre_definition::eqns::EqnTypes =
                ::lean_obj::retype(crate::meta::realize::exports::realize_value(
                    m,
                    ::lean_obj::retype(crate::lean_globals::lean::elab::pre_definition::eqns::INST_B_EQ_EQN_TYPES_KEY.get().clone()),
                    ::lean_obj::retype(crate::lean_globals::lean::elab::pre_definition::eqns::INST_HASHABLE_EQN_TYPES_KEY.get().clone()),
                    ::lean_obj::retype(crate::lean_globals::lean::elab::pre_definition::eqns::INST_TYPE_NAME_EQN_TYPES_KEY.get().clone()),
                    ::lean_obj::retype(crate::lean_globals::lean::elab::pre_definition::eqns::INST_TYPE_NAME_EQN_TYPES.get().clone()),
                    decl_name.clone(),
                    ::lean_obj::retype(key),
                    realize.into_obj(),
                )?);
        types.types().clone()
    };
    let mut thm_names = Vec::with_capacity(eqn_types.len());
    for (i, ty) in eqn_types.iter().enumerate() {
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
        thm_names.push(name.clone());
        let realize = realize_eqn_pap(
            decl_name.clone().into_obj(),
            name.clone().into_obj(),
            ty.clone().into_obj(),
        );
        crate::meta::realize::exports::realize_const(
            m,
            decl_name.clone(),
            name,
            realize.into_obj(),
        )?;
    }
    Ok(LArray::from_vec(thm_names))
}

/// `getEqnsFor? declName`: the equation theorems of a recursive definition (its clique's), of a
/// non-recursive one (fine-grained unless `backward.eqns.nonrecursive` is off, then the one
/// unfolding theorem), or none for an unknown constant.
#[allow(unreachable_code)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.getEqnsFor?",
    boxed
)]
pub fn get_eqns_for_q(m: &mut MetaM<'_>, decl_name: Name) -> Res<lean_types::Option<LArray<Name>>> {
    // spec 036 FR4: Lean.Elab.PreDefinition.Eqns was rewritten in v4.37 and is held there: Rust
    // callers reach the compiled original.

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
        let names = LArray::from_vec(all.iter().cloned().collect());
        return Ok(lean_types::Option::some(mk_eqns(m, decl_name, names)?));
    }
    if !crate::env::environment::contains(m.env(), decl_name.clone(), true) {
        return Ok(lean_types::Option::none());
    }
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if crate::core::rt::options::get_bool(&opts, BACKWARD_EQNS_NONRECURSIVE.get(), true) {
        return Ok(lean_types::Option::some(mk_eqns(
            m,
            decl_name,
            LArray::new(),
        )?));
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

/// `splitMatch? mvarId declNames`: the goal split at the first matcher application
/// `findMatchToSplit?` picks that `Split.splitMatch` can split (the ones it cannot are skipped),
/// all of it undone when there is none (`commitWhenSome?`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.splitMatch?",
    boxed
)]
pub fn split_match_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    decl_names: LArray<Name>,
) -> Res<lean_types::Option<lean_types::List<MVarId>>> {
    // v4.37 holds this port; its Rust caller (`mk_eqn_types_go`) reaches the compiled original
    // there (`if_else_ge_4_37!` at the call).
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let saved = m.save_state()?;
    let r = (|| -> Res<Option<lean_types::List<MVarId>>> {
        let target = get_type_prime(m, &mvar_id)?;
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        let mut bad: Vec<Expr> = Vec::new();
        loop {
            let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
            let deep = crate::core::rt::options::get_bool(
                &opts,
                BACKWARD_EQNS_DEEP_RECURSIVE_SPLIT.get(),
                true,
            );
            let env = m.env().clone();
            let found = find_match_to_split_q(deep, &env, &target, &names, &|x| {
                bad.iter().any(|b| slean_leanobj::expr_eq::expr_eqv(b, x))
            });
            let Some(e) = found else {
                let g = mvar_id.clone();
                crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
                    c(
                        of_str("did not find term to split\n"),
                        MessageData::of_goal(g),
                    )
                })?;
                return Ok(None);
            };
            match crate::tactic::meta::tactic::split::exports::split_match(
                m,
                mvar_id.clone(),
                e.clone(),
            ) {
                Ok(gs) => return Ok(Some(gs)),
                Err(ex) if crate::sym::elab::pre_definition::util::caught(&ex) => {
                    let e2 = e.clone();
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
                        c(
                            c(c(of_str("cannot split "), of_expr(&e2)), of_str("\n")),
                            crate::env::exception::to_message_data(ex),
                        )
                    })?;
                    bad.push(e);
                }
                Err(ex) => return Err(ex),
            }
        }
    })();
    match r {
        Ok(Some(gs)) => Ok(lean_types::Option::some(gs)),
        Ok(None) => {
            m.restore(&saved)?;
            Ok(lean_types::Option::none())
        }
        Err(ex) => {
            m.restore(&saved)?;
            Err(ex)
        }
    }
}

// ----- `mkEqnProof` and its `go` (the proof loop)

/// `mkEqnProof declName type`: `type` proved, under a fresh metavariable-context depth, by `rfl`
/// directly or, after the left-hand side is unfolded (`unfoldLHS`), by the `go` loop; traced
/// under `Elab.definition.eqns`.
pub fn mk_eqn_proof(m: &mut MetaM<'_>, decl_name: &Name, ty: &Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps as _;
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
                // `rfl` before `deltaLHS`, so that no `id` checkpoint enters the proof
                if crate::elab::pre_definition::eqns_utils::try_u_refl(m, mvar_id.clone())? {
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_EQNS.get(), || {
                        of_str("proved directly by rfl")
                    })?;
                    return Ok(m.instantiate_mvars(main));
                }
                let g = unfold_lhs(m, decl_name, &mvar_id)?;
                mk_eqn_proof_go(m, decl_name, &g)?;
                Ok(m.instantiate_mvars(main))
            })
        },
        false,
        "",
    )
}

/// `mkEqnProof.go mvarId`: the equation's goal closed by `rfl`, contradiction, splitting the
/// `match`es and `if`s of its left-hand side, `whnfR`, `simp` (without `dsimp`), `cases` on a
/// stuck left-hand side or splitting the target, each new goal in turn.
pub fn mk_eqn_proof_go(m: &mut MetaM<'_>, decl_name: &Name, mvar_id: &MVarId) -> Res<()> {
    use lean_types::lean::message::MessageDataApi as _;
    use lean_types::lean::meta::tactic::util::TacticResultCNMView;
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
            if crate::elab::pre_definition::eqns_utils::try_u_refl(m, mvar_id.clone())? {
                return Ok(());
            }
            if crate::elab::pre_definition::eqns_utils::try_contradiction(m, mvar_id.clone())? {
                return Ok(());
            }
            if let Some(g) =
                crate::elab::pre_definition::eqns_utils::simp_match_q(m, mvar_id.clone())?
                    .get()
                    .cloned()
            {
                return mk_eqn_proof_go(m, decl_name, &g);
            }
            if let Some(g) =
                crate::elab::pre_definition::eqns_utils::simp_if_q(m, mvar_id.clone(), true)?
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
                        for g in gs.iter() {
                            mk_eqn_proof_go(m, decl_name, g)?;
                        }
                        return Ok(());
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
        },
        false,
        "",
    )
}

/// `mkEqnProof`, as exported.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.mkEqnProof",
    boxed
)]
pub fn entry_mk_eqn_proof(m: &mut MetaM<'_>, decl_name: Name, ty: Expr) -> Res<Expr> {
    // v4.37 holds this port together with its Rust callers (`realizeEqn`, `mkEqns`), so it is not
    // reached there and needs no `if_ge_4_37!` dispatch.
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

/// `EqnTypesKey`'s derived `BEq` and `Hashable` (src/Lean/Elab/PreDefinition/Eqns.lean), which
/// `mkEqns` hands `realizeValue`; the `TypeName` instances are lean-derive's.
pub mod derived_entries {
    use lean_obj::Value as _;
    use lean_types::lean::elab::pre_definition::eqns::{EqnTypesKey, EqnTypesKeyApi as _};

    type NameKind = lean_types::init::prelude::kinds::Name;

    /// `instBEqEqnTypesKey.beq a b` (derived): the names and the clique's names are equal.
    pub fn eqn_types_key_beq(a: &EqnTypesKey, b: &EqnTypesKey) -> bool {
        let eq = <NameKind as lean_obj::HashEq>::lean_beq(
            a.decl_name().as_obj(),
            b.decl_name().as_obj(),
        ) && a.decl_names().len() == b.decl_names().len()
            && a.decl_names()
                .iter()
                .zip(b.decl_names().iter())
                .all(|(x, y)| <NameKind as lean_obj::HashEq>::lean_beq(x.as_obj(), y.as_obj()));
        eq
    }

    /// `instHashableEqnTypesKey.hash k` (derived): `mixHash (mixHash 0 (hash declName))
    /// (hash declNames)`, an array hashing as `foldl (mixHash · (hash ·)) 7`.
    pub fn eqn_types_key_hash(k: &EqnTypesKey) -> u64 {
        use lean_types::hash_eq::mix_hash;
        let h = mix_hash(
            0,
            <NameKind as lean_obj::HashEq>::lean_hash(k.decl_name().as_obj()),
        );
        let names = k.decl_names().iter().fold(7u64, |r, n| {
            mix_hash(r, <NameKind as lean_obj::HashEq>::lean_hash(n.as_obj()))
        });
        mix_hash(h, names)
    }

    lean_obj::import! {
        pap fn beq_pap() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_PreDefinition_Eqns_0__Lean_Elab_Eqns_instBEqEqnTypesKey_beq___boxed" / 2;
        pap fn hash_pap() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_PreDefinition_Eqns_0__Lean_Elab_Eqns_instHashableEqnTypesKey_hash___boxed" / 1;
    }

    /// `instBEqEqnTypesKey`: its `beq`.
    pub fn inst_b_eq_eqn_types_key() -> lean_obj::Obj {
        beq_pap().into_obj()
    }

    /// `instHashableEqnTypesKey`: its `hash`.
    pub fn inst_hashable_eqn_types_key() -> lean_obj::Obj {
        hash_pap().into_obj()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instImpl._@.Lean.Elab.PreDefinition.Eqns.1132255812._hygCtx._hyg.9", module = "Lean.Elab.PreDefinition.Eqns")] pub c_private_lean_elab_predefinition_eqns_0_lean_elab_eqns_instimpl_lean_elab_predefinition_eqns_1132255812_hygctx_hyg_9 "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instImpl._@.Lean.Elab.PreDefinition.Eqns.1132255812._hygCtx._hyg.9" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypes")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instTypeNameEqnTypes", module = "Lean.Elab.PreDefinition.Eqns")] pub c_private_lean_elab_predefinition_eqns_0_lean_elab_eqns_insttypenameeqntypes "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instTypeNameEqnTypes" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypes")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instImpl._@.Lean.Elab.PreDefinition.Eqns.2651471495._hygCtx._hyg.59", module = "Lean.Elab.PreDefinition.Eqns")] pub c_private_lean_elab_predefinition_eqns_0_lean_elab_eqns_instimpl_lean_elab_predefinition_eqns_2651471495_hygctx_hyg_59 "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instImpl._@.Lean.Elab.PreDefinition.Eqns.2651471495._hygCtx._hyg.59" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypesKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instTypeNameEqnTypesKey", module = "Lean.Elab.PreDefinition.Eqns")] pub c_private_lean_elab_predefinition_eqns_0_lean_elab_eqns_insttypenameeqntypeskey "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.instTypeNameEqnTypesKey" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypesKey")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "eqns/derived.rs"]
pub mod derived;

//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Intro.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `intro` for symbolic simulation (`introCore`, `intros`, `introN`),
//! with the new free variables in the hash-consing table and the hypotheses' types maximally
//! shared.
//!
//! Safe code over lean-types handles, calling slean-meta;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::meta::basic::MetaOps;
use crate::sym::alpha_share_builder::mk_fvar_s;
use crate::sym::instantiate_s::instantiate_rev_s;
use crate::sym::sym_m::fvar_id_bang;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::meta::sym::intro::IntrosResult;
use lean_types::lean::metavar_context::{DelayedMetavarAssignment, LocalInstance, MetavarDecl};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;

/// `hugeNat` (private): the bound `intros` uses for "all binders".
pub const HUGE_NAT: usize = 1000000;

/// `MetavarKind.syntheticOpaque`.
const SYNTHETIC_OPAQUE: u8 = 2;

/// `mkFreshBinderNameForTacticCore lctx binderName hygienic` (`Lean/Meta/Tactic/Intro.lean`).
fn mk_fresh_binder_name_for_tactic_core(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    binder_name: &Name,
    hygienic: bool,
) -> Res<Name> {
    if hygienic {
        crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), binder_name.clone())
    } else {
        Ok(crate::data::vocab::local_context::odb_entries::get_unused_name(lctx, binder_name))
    }
}

/// `introCore.mkValueLoop 0 type body`: `body` under the first `max` binders of `type` (the
/// goal's own binders, as lambdas and lets).
fn mk_value_loop(max: usize, ty: &Expr, body: Expr) -> Expr {
    enum B {
        Lam(Name, BinderInfo, Expr),
        Let(Name, Expr, Expr, bool),
    }
    let mut binders = Vec::new();
    let mut ty = ty.clone();
    let mut i = 0;
    while i < max {
        let next = match ty.view() {
            ExprView::Mdata { expr, .. } => Some((None, expr.clone())),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Some((
                Some(B::Lam(
                    binder_name.clone(),
                    binder_info,
                    binder_type.clone(),
                )),
                body.clone(),
            )),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => Some((
                Some(B::Let(
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    nondep,
                )),
                body.clone(),
            )),
            _ => None,
        };
        let Some((b, rest)) = next else { break };
        if let Some(b) = b {
            binders.push(b);
            i += 1;
        }
        ty = rest;
    }
    let mut e = body;
    for b in binders.into_iter().rev() {
        e = match b {
            B::Lam(n, bi, d) => Expr::lam(n, d, e, bi),
            B::Let(n, t, v, c) => Expr::let_e(n, t, v, e, c),
        };
    }
    e
}

/// `introCore.mkValueAndAssign fvars mvarId'`: `mvarId` assigned the lambdas over a delayed
/// assignment to the new goal `mvarId'`.
fn mk_value_and_assign(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    mvar_decl: &MetavarDecl,
    max: usize,
    fvars: &[Expr],
    new_mvar_id: MVarId,
) -> Res<()> {
    let aux = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        mvar_decl.lctx().clone(),
        mvar_decl.local_instances().clone(),
        mvar_decl.r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(SYNTHETIC_OPAQUE),
        Name::anonymous(),
        Nat::small(0),
    )?;
    // `mkAppBVars auxMVar fvars.size`: `auxMVar #(n-1) ... #0`.
    let mut val = aux.clone();
    for k in (0..fvars.len()).rev() {
        val = Expr::app(val, Expr::bvar(Nat::small(k)));
    }
    let val = mk_value_loop(max, mvar_decl.r#type(), val);
    let ExprView::Mvar { mvar_id: aux_id } = aux.view() else {
        unreachable!("mkFreshExprMVarAt returns a metavariable")
    };
    let aux_id = aux_id.clone();
    let assignment = DelayedMetavarAssignment::mk(LArray::from_vec(fvars.to_vec()), new_mvar_id);
    // In place: `dAssignment` (field 9) taken out of the metavariable context, not cloned.
    m.modify_mctx(|mctx| {
        crate::core::rt::fields::modify_field(
            mctx,
            9,
            |c| lean_obj::Value::as_obj(c.d_assignment()),
            |d| {
                let d = <lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    lean_types::lean::expr::MVarId,
                    DelayedMetavarAssignment,
                > as lean_obj::Value>::from_obj(d);
                lean_obj::Value::into_obj(d.insert(aux_id, assignment))
            },
        )
    });
    let id = mvar_id.clone();
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id, val));
    Ok(())
}

/// `introCore.updateLocalInsts localInsts fvar type` (`isClass?` is monadic since v4.37).
fn update_local_insts(
    s: &mut SymM<'_>,
    mut local_insts: Vec<LocalInstance>,
    fvar: &Expr,
    ty: &Expr,
) -> Res<Vec<LocalInstance>> {
    if let Some(class_name) = crate::sym::is_class::is_class_m(s.inner_mut(), ty)?.get() {
        local_insts.push(LocalInstance::mk(class_name.clone(), fvar.clone()));
    }
    Ok(local_insts)
}

/// `introCore mvarId max names hygienic` (private): introduces at most `max` leading binders,
/// named from `names` and then after their binder names; binders that end at an assigned
/// metavariable continue with the binders of its value (v4.37).
pub fn intro_core(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    max: usize,
    names: &LArray<Name>,
    hygienic: bool,
) -> Res<(Vec<FVarId>, MVarId)> {
    if max == 0 {
        return Ok((Vec::new(), mvar_id));
    }
    let mvar_decl =
        crate::meta::meta_basic::exports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    let mut lctx = mvar_decl.lctx().clone();
    let mut local_insts: Vec<LocalInstance> = mvar_decl.local_instances().iter().cloned().collect();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut ty = mvar_decl.r#type().clone();
    let mut i = 0;
    // `visit i lctx localInsts fvars type`.
    while i < max {
        match ty.view() {
            ExprView::Mdata { expr, .. } => {
                ty = expr.clone();
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let t = instantiate_rev_s(s, &binder_type, &LArray::from_vec(fvars.clone()))?;
                let fvar_id = s.inner_mut().mk_fresh_fvar_id();
                let user_name = mk_name(s, names, &lctx, &binder_name, i, hygienic)?;
                let kind = crate::data::vocab::local_context::kind_of_binder_name(&user_name);
                lctx = crate::data::vocab::local_context::mk_local_decl(
                    lctx,
                    fvar_id.clone(),
                    user_name,
                    t.clone(),
                    lean_types::lean::expr::BinderInfo::from_repr(binder_info as u8),
                    kind,
                );
                let fvar = mk_fvar_s(s, fvar_id)?;
                fvars.push(fvar.clone());
                local_insts = update_local_insts(s, local_insts, &fvar, &t)?;
                ty = body;
                i += 1;
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            } => {
                let (decl_name, r#type, value, body) = (
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    body.clone(),
                );
                let subst = LArray::from_vec(fvars.clone());
                let t = instantiate_rev_s(s, &r#type, &subst)?;
                let v = instantiate_rev_s(s, &value, &subst)?;
                let fvar_id = s.inner_mut().mk_fresh_fvar_id();
                let user_name = mk_name(s, names, &lctx, &decl_name, i, hygienic)?;
                let kind = crate::data::vocab::local_context::kind_of_binder_name(&user_name);
                lctx = crate::data::vocab::local_context::mk_let_decl(
                    lctx,
                    fvar_id.clone(),
                    user_name,
                    t.clone(),
                    v,
                    false,
                    kind,
                );
                let fvar = mk_fvar_s(s, fvar_id)?;
                fvars.push(fvar.clone());
                local_insts = update_local_insts(s, local_insts, &fvar, &t)?;
                ty = body;
                i += 1;
            }
            _ => {
                if matches!(
                    crate::data::vocab::expr::get_app_fn(&ty).view(),
                    ExprView::Mvar { .. }
                ) {
                    let t = instantiate_rev_s(s, &ty, &LArray::from_vec(fvars.clone()))?;
                    if let Some(t) =
                        crate::sym::instantiate_mvars_s::instantiate_assigned_mvar_head_s_q(s, &t)?
                    {
                        // The remaining binders come from the metavariable's value.
                        let goal = if fvars.is_empty() {
                            crate::meta::meta_tactic::calls::set_type(s.inner_mut(), &mvar_id, t);
                            mvar_id.clone()
                        } else {
                            finalize(s, &mvar_id, &mvar_decl, max, lctx, local_insts, &fvars, &t)?
                        };
                        let rest: Vec<Name> = names.iter().skip(i).cloned().collect();
                        let (more, goal) =
                            intro_core(s, goal, max - i, &LArray::from_vec(rest), hygienic)?;
                        let mut ids: Vec<FVarId> = fvars.iter().map(fvar_id_bang).collect();
                        ids.extend(more);
                        return Ok((ids, goal));
                    }
                }
                break;
            }
        }
    }
    if fvars.is_empty() {
        return Ok((Vec::new(), mvar_id));
    }
    let new_id = finalize(s, &mvar_id, &mvar_decl, max, lctx, local_insts, &fvars, &ty)?;
    Ok((fvars.iter().map(fvar_id_bang).collect(), new_id))
}

/// `introCore.finalize lctx localInsts fvars type` for nonempty `fvars`: a new goal of the
/// instantiated `type` in the extended context, `mvarId` assigned through it.
#[allow(clippy::too_many_arguments)]
fn finalize(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    mvar_decl: &MetavarDecl,
    max: usize,
    lctx: LocalContext,
    local_insts: Vec<LocalInstance>,
    fvars: &[Expr],
    ty: &Expr,
) -> Res<MVarId> {
    let ty = instantiate_rev_s(s, ty, &LArray::from_vec(fvars.to_vec()))?;
    let new_mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        s.inner_mut(),
        lctx,
        LArray::from_vec(local_insts),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(SYNTHETIC_OPAQUE),
        mvar_decl.user_name().clone(),
        Nat::small(0),
    )?;
    let ExprView::Mvar { mvar_id: new_id } = new_mvar.view() else {
        unreachable!("mkFreshExprMVarAt returns a metavariable")
    };
    let new_id = new_id.clone();
    mk_value_and_assign(
        s.inner_mut(),
        mvar_id,
        mvar_decl,
        max,
        fvars,
        new_id.clone(),
    )?;
    Ok(new_id)
}

/// `introCore.mkName lctx binderName i`.
fn mk_name(
    s: &mut SymM<'_>,
    names: &LArray<Name>,
    lctx: &LocalContext,
    binder_name: &Name,
    i: usize,
    hygienic: bool,
) -> Res<Name> {
    if let Some(n) = names.get(i) {
        return Ok(n.clone());
    }
    mk_fresh_binder_name_for_tactic_core(s.inner_mut(), lctx, binder_name, hygienic)
}

/// `intros mvarId names hygienic`: the leading binders introduced (as many as `names`, or all
/// when it is empty); `failed` when none is.
pub fn intros(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    names: &LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    let (decls, goal) = if names.is_empty() {
        intro_core(s, mvar_id, HUGE_NAT, &LArray::new(), hygienic)?
    } else {
        intro_core(s, mvar_id, names.len(), names, hygienic)?
    };
    if decls.is_empty() {
        return Ok(IntrosResult::failed());
    }
    Ok(IntrosResult::goal(LArray::from_vec(decls), goal))
}

/// `introN mvarId num hygienic`: exactly `num` binders introduced, else `failed`.
pub fn intro_n(s: &mut SymM<'_>, mvar_id: MVarId, num: usize, hygienic: bool) -> Res<IntrosResult> {
    let (decls, goal) = intro_core(s, mvar_id, num, &LArray::new(), hygienic)?;
    if decls.len() != num {
        return Ok(IntrosResult::failed());
    }
    Ok(IntrosResult::goal(LArray::from_vec(decls), goal))
}

// ----- C entries (the compiled signatures' argument forms)

/// `introCore mvarId max names hygienic`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Intro.0.Lean.Meta.Sym.introCore", boxed)]
pub fn entry_intro_core(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    max: Nat,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<lean_types::Prod<LArray<FVarId>, MVarId>> {
    use lean_types::ProdApi;
    let (decls, goal) = intro_core(
        s,
        mvar_id,
        crate::sym::loose_bvars_s::small(&max),
        &names,
        hygienic,
    )?;
    Ok(lean_types::Prod::new(LArray::from_vec(decls), goal))
}

/// `introN mvarId num hygienic`.
#[lean_obj::lean_export("Lean.Meta.Sym.introN", boxed)]
pub fn entry_intro_n(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    num: Nat,
    hygienic: bool,
) -> Res<IntrosResult> {
    intro_n(s, mvar_id, crate::sym::loose_bvars_s::small(&num), hygienic)
}

/// `intros mvarId names hygienic`.
#[lean_obj::lean_export("Lean.Meta.Sym.intros", boxed)]
pub fn entry_intros(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    intros(s, mvar_id, &names, hygienic)
}

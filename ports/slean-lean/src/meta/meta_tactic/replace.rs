//! `Lean.Meta.Tactic.Replace` (`Lean/Meta/Tactic/Replace.lean`): replacing a goal's target or a
//! hypothesis' type (by an equality proof or definitionally), `change`, the revert/intro pattern
//! (`withReverted`), `modifyTarget` and `clearValue`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::assert::{AssertAfterResult, assert_after_prime};
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::clear::try_clear;
use crate::meta::meta_tactic::intro::intro_np;
use crate::meta::meta_tactic::revert::{revert, revert_from};
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, throw_tactic_ex,
};
use lean_obj::{LString, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

static NAME_REPLACE_TARGET: LeanStatic<Name> = LeanStatic::new();
static NAME_CHANGE: LeanStatic<Name> = LeanStatic::new();
static NAME_CHANGE_LOCAL_DECL: LeanStatic<Name> = LeanStatic::new();
static NAME_MODIFY_TARGET: LeanStatic<Name> = LeanStatic::new();
static NAME_MODIFY_TARGET_EQ_LHS: LeanStatic<Name> = LeanStatic::new();
static NAME_CLEAR_VALUE: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_MPR: LeanStatic<Name> = LeanStatic::new();
static MSG_UNEXPECTED_TARGET: LeanStatic<MessageData> = LeanStatic::new();

fn simple_name(s: &str) -> Name {
    crate::meta::meta_tactic::names::simple(s)
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REPLACE_TARGET.set(simple_name("replaceTarget"));
    NAME_CHANGE.set(simple_name("change"));
    NAME_CHANGE_LOCAL_DECL.set(simple_name("changeLocalDecl"));
    NAME_MODIFY_TARGET.set(simple_name("modifyTarget"));
    NAME_MODIFY_TARGET_EQ_LHS.set(simple_name("modifyTargetEqLHS"));
    NAME_CLEAR_VALUE.set(simple_name("clear_value"));
    NAME_EQ_MPR.set(Name::str(simple_name("Eq"), LString::new("mpr")));
    MSG_UNEXPECTED_TARGET.set(m!("unexpected auxiliary target"));
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

fn mk_app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `mvarId.replaceTargetEq targetNew eqProof`: `Ctx ⊢ target` to `Ctx ⊢ targetNew`
/// (`eqProof : target = targetNew`).
pub fn replace_target_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    target_new: Expr,
    eq_proof: Expr,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REPLACE_TARGET.get())?;
        let tag = get_tag(m, mvar_id)?;
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, target_new.clone(), tag)?;
        let target = get_type(m, mvar_id)?;
        let u = calls::get_level(m, target.clone())?;
        let eq = calls::mk_eq(m, target.clone(), target_new.clone())?;
        let proof = calls::mk_expected_prop_hint(eq_proof, eq);
        let c = Expr::r#const(NAME_EQ_MPR.get().clone(), List::cons(u, List::nil()));
        let val = mk_app_n(c, vec![target, target_new, proof, g.clone()]);
        calls::assign(m, mvar_id, val);
        Ok(mvar_id_of(&g))
    })
}

/// `mvarId.replaceTargetDefEq targetNew`: `Ctx ⊢ targetNew`, definitionally equal to the target,
/// through an `id` checkpoint; `mvarId` itself when nothing changes (by `Expr.equal`, so that
/// binder names count).
pub fn replace_target_def_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    target_new: Expr,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_CHANGE.get())?;
        let target = get_type(m, mvar_id)?;
        if calls::expr_equal(&target, &target_new) {
            return Ok(mvar_id.clone());
        }
        // An accurate `Expr.equal` check needs instantiated metavariables; some tactics rely on
        // getting the same goal back to tell they made no progress.
        let target = m.instantiate_mvars(target);
        let target_new = m.instantiate_mvars(target_new);
        if calls::expr_equal(&target, &target_new) {
            calls::set_type(m, mvar_id, target);
            return Ok(mvar_id.clone());
        }
        let tag = get_tag(m, mvar_id)?;
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
        let val = calls::mk_expected_type_hint(m, g.clone(), target)?;
        calls::assign(m, mvar_id, val);
        Ok(mvar_id_of(&g))
    })
}

fn decl_user_name(d: &LocalDecl) -> Name {
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!(),
    }
}

/// `mvarId.replace fvarId val type? userName?`: asserts `h : type` (`val : type`) as soon after
/// `fvarId` as possible, then tries to clear `fvarId`.
pub fn replace(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    val: Expr,
    ty: Option<Expr>,
    user_name: Option<Name>,
) -> MetaResult<AssertAfterResult> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = match ty {
            Some(t) => t,
            None => m.infer_type(val.clone())?,
        };
        let user_name = match user_name {
            Some(n) => n,
            None => decl_user_name(&m.get_fvar_decl(fvar_id)?),
        };
        let r = assert_after_prime(m, mvar_id, fvar_id, user_name, ty, val)?;
        let g = try_clear(m, &r.mvar_id, fvar_id)?;
        Ok(AssertAfterResult { mvar_id: g, ..r })
    })
}

/// `mvarId.replaceLocalDecl fvarId typeNew eqProof` (`eqProof : type = typeNew`): a new
/// hypothesis of type `typeNew`, the old one cleared when possible.
pub fn replace_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    type_new: Expr,
    eq_proof: Expr,
) -> MetaResult<AssertAfterResult> {
    m.with_mvar_context(mvar_id, |m| {
        let pr = calls::mk_eq_mp(m, eq_proof, Expr::fvar(fvar_id.clone()))?;
        replace(m, mvar_id, fvar_id, pr, Some(type_new), None)
    })
}

/// `mvarId.replaceLocalDeclDefEq fvarId typeNew`: the hypothesis' type replaced by a
/// definitionally equal one; `mvarId` itself when nothing changes.
pub fn replace_local_decl_def_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    type_new: Expr,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
        if calls::expr_equal(&ty, &type_new) {
            return Ok(mvar_id.clone());
        }
        let ty = m.instantiate_mvars(ty);
        let type_new = m.instantiate_mvars(type_new);
        if calls::expr_equal(&ty, &type_new) {
            calls::set_fvar_type(m, mvar_id, fvar_id, ty);
            return Ok(mvar_id.clone());
        }
        let lctx_new = calls::lctx_set_type(m.lctx().clone(), fvar_id, type_new);
        let decl = calls::lctx_get(&lctx_new, fvar_id);
        m.with_lctx(lctx_new, |m| {
            // `typeNew` may now be recognized as an instance.
            m.with_local_instances(&[decl], |m| {
                let mvar_decl = m.get_mvar_decl(mvar_id)?;
                let g = calls::mk_fresh_expr_mvar(
                    m,
                    mvar_decl.r#type().clone(),
                    mvar_decl.kind(),
                    mvar_decl.user_name().clone(),
                )?;
                calls::assign(m, mvar_id, g.clone());
                Ok(mvar_id_of(&g))
            })
        })
    })
}

/// `mvarId.change targetNew checkDefEq`.
pub fn change(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    target_new: Expr,
    check_def_eq: bool,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let target = get_type(m, mvar_id)?;
        if check_def_eq && !m.is_def_eq(target.clone(), target_new.clone())? {
            let msg = m!(
                "given type",
                indent_expr(&target_new),
                "\nis not definitionally equal to",
                indent_expr(&target)
            );
            return throw_tactic_ex(m, NAME_CHANGE.get(), mvar_id, Some(&msg));
        }
        replace_target_def_eq(m, mvar_id, target_new)
    })
}

/// What a `withReverted` continuation returns: a result, the free variables to reintroduce as
/// aliases (`none`: just introduced) and the goal to reintroduce them in.
pub type Reverted<R> = (R, Vec<Option<FVarId>>, MVarId);

/// Reintroduces `aliases.len()` binders of `g`, recording `some x` entries as aliases of `x` in
/// the info tree.
fn reintroduce(m: &mut MetaM<'_>, aliases: &[Option<FVarId>], g: &MVarId) -> MetaResult<MVarId> {
    let (ys, g) = intro_np(m, g, aliases.len())?;
    m.with_mvar_context(&g, |m| {
        for (x, y) in aliases.iter().zip(ys.iter()) {
            if let Some(x) = x {
                let user_name = decl_user_name(&m.get_fvar_decl(y)?);
                calls::push_fvar_alias_info(m, y, x, user_name);
            }
        }
        Ok(())
    })?;
    Ok(g)
}

/// `mvarId.withReverted fvarIds k clearAuxDeclsInsteadOfRevert`: reverts `fvarIds` (in order;
/// dependencies too), runs `k` on the new goal and the reverted free variables, reintroduces the
/// binders `k` names; `k`'s result and the final goal.
pub fn with_reverted<R>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_ids: &[FVarId],
    k: impl FnOnce(&mut MetaM<'_>, MVarId, Vec<FVarId>) -> MetaResult<Reverted<R>>,
    clear_aux_decls_instead_of_revert: bool,
) -> MetaResult<(R, MVarId)> {
    let (xs, g) = revert(
        m,
        mvar_id,
        fvar_ids,
        true,
        clear_aux_decls_instead_of_revert,
    )?;
    let (r, aliases, g) = k(m, g, xs)?;
    let g = reintroduce(m, &aliases, &g)?;
    Ok((r, g))
}

/// `mvarId.withRevertedFrom fvarId k`: like `withReverted`, reverting every local variable from
/// `fvarId` on.
pub fn with_reverted_from<R>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    k: impl FnOnce(&mut MetaM<'_>, MVarId, Vec<FVarId>) -> MetaResult<Reverted<R>>,
) -> MetaResult<(R, MVarId)> {
    let (xs, g) = revert_from(m, mvar_id, fvar_id)?;
    let (r, aliases, g) = k(m, g, xs)?;
    let g = reintroduce(m, &aliases, &g)?;
    Ok((r, g))
}

/// `mvarId.changeLocalDecl fvarId typeNew checkDefEq`.
pub fn change_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    type_new: Expr,
    check_def_eq: bool,
) -> MetaResult<MVarId> {
    check_not_assigned(m, mvar_id, NAME_CHANGE_LOCAL_DECL.get())?;
    let ((), g) = with_reverted(
        m,
        mvar_id,
        std::slice::from_ref(fvar_id),
        |m, g, fvars| {
            m.with_mvar_context(&g, |m| {
                let check = |m: &mut MetaM<'_>, type_old: &Expr| -> MetaResult<()> {
                    if check_def_eq && !m.is_def_eq(type_new.clone(), type_old.clone())? {
                        let msg = m!(
                            "given type",
                            indent_expr(&type_new),
                            "\nis not definitionally equal to",
                            indent_expr(type_old)
                        );
                        return throw_tactic_ex(m, NAME_CHANGE_LOCAL_DECL.get(), &g, Some(&msg));
                    }
                    Ok(())
                };
                let aliases: Vec<Option<FVarId>> = fvars.iter().cloned().map(Some).collect();
                let target = get_type(m, &g)?;
                let target_new = match target.view() {
                    ExprView::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        check(m, binder_type)?;
                        Expr::forall_e(
                            binder_name.clone(),
                            type_new.clone(),
                            body.clone(),
                            binder_info,
                        )
                    }
                    ExprView::LetE {
                        decl_name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        check(m, r#type)?;
                        Expr::let_e(
                            decl_name.clone(),
                            type_new.clone(),
                            value.clone(),
                            body.clone(),
                            nondep,
                        )
                    }
                    _ => {
                        return throw_tactic_ex(
                            m,
                            NAME_CHANGE_LOCAL_DECL.get(),
                            &g,
                            Some(MSG_UNEXPECTED_TARGET.get()),
                        );
                    }
                };
                let g2 = replace_target_def_eq(m, &g, target_new)?;
                Ok(((), aliases, g2))
            })
        },
        false,
    )?;
    Ok(g)
}

/// `mvarId.modifyTarget f`.
pub fn modify_target(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<Expr>,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_MODIFY_TARGET.get())?;
        let target = get_type(m, mvar_id)?;
        let target_new = f(m, target)?;
        change(m, mvar_id, target_new, false)
    })
}

/// `mvarId.modifyTargetEqLHS f`: an equality target's left-hand side modified by `f`.
pub fn modify_target_eq_lhs(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<Expr>,
) -> MetaResult<MVarId> {
    modify_target(m, mvar_id, |m, target| {
        match calls::match_eq(m, target.clone())? {
            Some((_, lhs, rhs)) => {
                let lhs = f(m, lhs)?;
                calls::mk_eq(m, lhs, rhs)
            }
            None => {
                let msg = m!("equality expected", indent_expr(&target));
                throw_tactic_ex(m, NAME_MODIFY_TARGET_EQ_LHS.get(), mvar_id, Some(&msg))
            }
        }
    })
}

/// `mvarId.clearValue fvarId`: the local definition `fvarId` made a hypothesis, keeping the order
/// of the context; fails when the result would not be type correct.
pub fn clear_value(m: &mut MetaM<'_>, mvar_id: &MVarId, fvar_id: &FVarId) -> MetaResult<MVarId> {
    check_not_assigned(m, mvar_id, NAME_CLEAR_VALUE.get())?;
    let tag = get_tag(m, mvar_id)?;
    let ((), g) = with_reverted_from(m, mvar_id, fvar_id, |m, g2, fvars| {
        m.with_mvar_context(&g2, |m| {
            let tgt = get_type(m, &g2)?;
            let ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            } = tgt.view()
            else {
                return m.with_mvar_context(mvar_id, |m| {
                    let msg = m!(
                        "hypothesis `",
                        Expr::fvar(fvar_id.clone()),
                        "` is not a local definition."
                    );
                    throw_tactic_ex(m, NAME_CLEAR_VALUE.get(), mvar_id, Some(&msg))
                });
            };
            let tgt2 = Expr::forall_e(
                decl_name.clone(),
                r#type.clone(),
                body.clone(),
                BinderInfo::Default,
            );
            // Instantiated first: delayed-assigned metavariables assume the definitional
            // properties of their arguments (Mathlib #25053).
            let tgt2 = m.instantiate_mvars(tgt2);
            if !calls::is_type_correct(m, tgt2.clone())? {
                return m.with_mvar_context(mvar_id, |m| {
                    let msg = m!(
                        "cannot clear ",
                        Expr::fvar(fvar_id.clone()),
                        ", the resulting context is not type correct."
                    );
                    throw_tactic_ex(m, NAME_CLEAR_VALUE.get(), mvar_id, Some(&msg))
                });
            }
            let g3 = mk_fresh_expr_synthetic_opaque_mvar(m, tgt2, tag.clone())?;
            calls::assign(m, &g2, Expr::app(g3.clone(), value.clone()));
            let aliases: Vec<Option<FVarId>> = fvars.iter().cloned().map(Some).collect();
            Ok(((), aliases, mvar_id_of(&g3)))
        })
    })?;
    Ok(g)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::Prod;

    /// The continuation's result `(α × Array (Option FVarId) × MVarId)` read back.
    fn reverted_of_lean(o: Obj) -> Reverted<Obj> {
        let p = Prod::<Obj, Prod<LArray<lean_types::Option<FVarId>>, MVarId>>::from_obj(o);
        let aliases: Vec<Option<FVarId>> = p.snd().fst().iter().map(|x| x.get().cloned()).collect();
        (p.fst().clone(), aliases, p.snd().snd().clone())
    }

    fn call_k(
        k: &lean_obj::closure::Closure,
        m: &mut MetaM<'_>,
        g: MVarId,
        xs: Vec<FVarId>,
    ) -> MetaResult<Reverted<Obj>> {
        k.call(m, vec![g.into_obj(), LArray::from_vec(xs).into_obj()])
            .map(reverted_of_lean)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }

    #[lean_obj::lean_export("Lean.MVarId.withReverted", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_reverted(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_ids: LArray<FVarId>,
        k: Obj,
        clear_aux_decls_instead_of_revert: bool,
    ) -> MetaResult<Prod<Obj, MVarId>> {
        let k = lean_obj::closure::Closure::from_obj(k);
        let fvars: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        let (r, g) = super::with_reverted(
            m,
            &mvar_id,
            &fvars,
            |m, g, xs| call_k(&k, m, g, xs),
            clear_aux_decls_instead_of_revert,
        )?;
        Ok(Prod::new(r, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.withRevertedFrom", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_reverted_from(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        k: Obj,
    ) -> MetaResult<Prod<Obj, MVarId>> {
        let k = lean_obj::closure::Closure::from_obj(k);
        let (r, g) =
            super::with_reverted_from(m, &mvar_id, &fvar_id, |m, g, xs| call_k(&k, m, g, xs))?;
        Ok(Prod::new(r, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.replaceLocalDecl", boxed)]
    pub fn replace_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        type_new: Expr,
        eq_proof: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::assert::AssertAfterResult> {
        let r = super::replace_local_decl(m, &mvar_id, &fvar_id, type_new, eq_proof)?;
        Ok(crate::meta::meta_tactic::assert::assert_after_result_to_lean(r))
    }
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.MVarId.replace", boxed)]
    pub fn replace(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        val: Expr,
        ty: lean_types::Option<Expr>,
        user_name: lean_types::Option<Name>,
    ) -> MetaResult<lean_types::lean::meta::tactic::assert::AssertAfterResult> {
        super::replace(
            m,
            &mvar_id,
            &fvar_id,
            val,
            ty.get().cloned(),
            user_name.get().cloned(),
        )
        .map(crate::meta::meta_tactic::assert::assert_after_result_to_lean)
    }

    fn call_expr_fn(
        m: &mut MetaM<'_>,
        f: &lean_obj::closure::Closure,
        e: Expr,
    ) -> MetaResult<Expr> {
        f.call(m, vec![e.into_obj()])
            .map(Expr::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }

    #[lean_obj::lean_export("Lean.MVarId.modifyTarget", boxed)]
    pub fn modify_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        f: lean_obj::Obj,
    ) -> MetaResult<MVarId> {
        use lean_obj::Value;
        let f = lean_obj::closure::Closure::from_obj(f);
        super::modify_target(m, &mvar_id, |m, e| call_expr_fn(m, &f, e))
    }

    #[lean_obj::lean_export("Lean.MVarId.modifyTargetEqLHS", boxed)]
    pub fn modify_target_eq_lhs(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        f: lean_obj::Obj,
    ) -> MetaResult<MVarId> {
        use lean_obj::Value;
        let f = lean_obj::closure::Closure::from_obj(f);
        super::modify_target_eq_lhs(m, &mvar_id, |m, e| call_expr_fn(m, &f, e))
    }

    #[lean_obj::lean_export("Lean.MVarId.replaceTargetEq", boxed)]
    pub fn replace_target_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        target_new: Expr,
        eq_proof: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_target_eq(m, &mvar_id, target_new, eq_proof)
    }

    #[lean_obj::lean_export("Lean.MVarId.replaceTargetDefEq", boxed)]
    pub fn replace_target_def_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        target_new: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_target_def_eq(m, &mvar_id, target_new)
    }

    #[lean_obj::lean_export("Lean.MVarId.replaceLocalDeclDefEq", boxed)]
    pub fn replace_local_decl_def_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        type_new: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_local_decl_def_eq(m, &mvar_id, &fvar_id, type_new)
    }

    #[lean_obj::lean_export("Lean.MVarId.change", boxed)]
    pub fn change(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        target_new: Expr,
        check_def_eq: bool,
    ) -> MetaResult<MVarId> {
        super::change(m, &mvar_id, target_new, check_def_eq)
    }

    #[lean_obj::lean_export("Lean.MVarId.changeLocalDecl", boxed)]
    pub fn change_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        type_new: Expr,
        check_def_eq: bool,
    ) -> MetaResult<MVarId> {
        super::change_local_decl(m, &mvar_id, &fvar_id, type_new, check_def_eq)
    }

    #[lean_obj::lean_export("Lean.MVarId.clearValue", boxed)]
    pub fn clear_value(m: &mut MetaM<'_>, mvar_id: MVarId, fvar_id: FVarId) -> MetaResult<MVarId> {
        super::clear_value(m, &mvar_id, &fvar_id)
    }
}

//! `Lean.Meta.Tactic.Assert` (`Lean/Meta/Tactic/Assert.lean`): adding hypotheses to a goal
//! (`assert`, `note`, `define`, `assertExt`, `assertAfter`, `assertHypotheses`).

use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::fvar_subst;
use crate::meta::meta_tactic::intro::{intro_np, intro1p};
use crate::meta::meta_tactic::revert::revert_after;
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar,
};
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclKind, LocalDeclView};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::prelude::*;

static NAME_ASSERT: LeanStatic<Name> = LeanStatic::new();
static NAME_DEFINE: LeanStatic<Name> = LeanStatic::new();
static NAME_ASSERT_AFTER: LeanStatic<Name> = LeanStatic::new();
static NAME_ASSERT_HYPOTHESES: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();

fn simple_name(s: &str) -> Name {
    crate::meta::meta_tactic::names::simple(s)
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_ASSERT.set(simple_name("assert"));
    NAME_DEFINE.set(simple_name("define"));
    NAME_ASSERT_AFTER.set(simple_name("assertAfter"));
    NAME_ASSERT_HYPOTHESES.set(simple_name("assertHypotheses"));
    NAME_EQ.set(simple_name("Eq"));
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

/// `mvarId.assert name type val`: `Ctx ⊢ target` to `Ctx ⊢ type → target` (`val : type`).
pub fn assert(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    name: Name,
    ty: Expr,
    val: Expr,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_ASSERT.get())?;
        let tag = get_tag(m, mvar_id)?;
        let target = get_type(m, mvar_id)?;
        let new_type = Expr::forall_e(name, ty, target, BinderInfo::Default);
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, new_type, tag)?;
        calls::assign(m, mvar_id, Expr::app(g.clone(), val));
        Ok(mvar_id_of(&g))
    })
}

/// `g.note h v t?`: adds the hypothesis `h : t` given `v : t` (`t` inferred when absent).
pub fn note(
    m: &mut MetaM<'_>,
    g: &MVarId,
    h: Name,
    v: Expr,
    t: Option<Expr>,
) -> MetaResult<(FVarId, MVarId)> {
    let t = match t {
        Some(t) => t,
        None => m.infer_type(v.clone())?,
    };
    let g = assert(m, g, h, t, v)?;
    intro1p(m, &g)
}

/// `mvarId.define name type val`: `Ctx ⊢ target` to `Ctx ⊢ let name : type := val; target`.
pub fn define(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    name: Name,
    ty: Expr,
    val: Expr,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_DEFINE.get())?;
        let tag = get_tag(m, mvar_id)?;
        let target = get_type(m, mvar_id)?;
        let new_type = Expr::let_e(name, ty, val, target, false);
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, new_type, tag)?;
        calls::assign(m, mvar_id, g.clone());
        Ok(mvar_id_of(&g))
    })
}

/// `mvarId.assertExt name type val hName`: `Ctx ⊢ target` to
/// `Ctx ⊢ (name : type) → hName = val → target`.
pub fn assert_ext(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    name: Name,
    ty: Expr,
    val: Expr,
    h_name: Name,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_ASSERT.get())?;
        let tag = get_tag(m, mvar_id)?;
        let target = get_type(m, mvar_id)?;
        let u = calls::get_level(m, ty.clone())?;
        let eq = Expr::r#const(NAME_EQ.get().clone(), List::cons(u, List::nil()));
        let h_type = mk_app_n(
            eq,
            vec![ty.clone(), Expr::bvar(lean_obj::Nat::small(0)), val.clone()],
        );
        let new_type = Expr::forall_e(
            name,
            ty,
            Expr::forall_e(h_name, h_type, target, BinderInfo::Default),
            BinderInfo::Default,
        );
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, new_type, tag)?;
        let rfl = calls::mk_eq_refl(m, val.clone())?;
        calls::assign(m, mvar_id, mk_app_n(g.clone(), vec![val, rfl]));
        Ok(mvar_id_of(&g))
    })
}

fn mk_app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `AssertAfterResult`.
pub struct AssertAfterResult {
    pub fvar_id: FVarId,
    pub mvar_id: MVarId,
    pub subst: FVarSubst,
}

/// `mvarId.assertAfter fvarId userName type val`: the hypothesis `userName : type` right after
/// `fvarId` (`type` well-formed there; `val` may use later declarations).
pub fn assert_after(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
) -> MetaResult<AssertAfterResult> {
    check_not_assigned(m, mvar_id, NAME_ASSERT_AFTER.get())?;
    let (fvar_ids, g) = revert_after(m, mvar_id, fvar_id)?;
    let g = assert(m, &g, user_name, ty, val)?;
    let (fvar_id_new, g) = intro1p(m, &g)?;
    let (fvar_ids_new, g) = intro_np(m, &g, fvar_ids.len())?;
    let lctx = m.get_mvar_decl(&g)?.lctx().clone();
    let mut subst = fvar_subst::empty();
    for (f, f_new) in fvar_ids.iter().zip(fvar_ids_new.iter()) {
        subst = fvar_subst::insert(subst, f.clone(), Expr::fvar(f_new.clone()));
        let user_name = decl_user_name(&calls::lctx_get(&lctx, f_new));
        calls::push_fvar_alias_info(m, f_new, f, user_name);
    }
    Ok(AssertAfterResult {
        fvar_id: fvar_id_new,
        mvar_id: g,
        subst,
    })
}

fn decl_index(d: &LocalDecl) -> usize {
    match d.view() {
        LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => index
            .to_small()
            .expect("a local declaration's index is small"),
        _ => unreachable!(),
    }
}

/// `mvarId.assertAfter' fvarId userName type val`: like `assertAfter`, at the earliest point
/// after `fvarId` where `type` (metavariables instantiated) is well-formed.
pub fn assert_after_prime(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
) -> MetaResult<AssertAfterResult> {
    m.with_mvar_context(mvar_id, |m| {
        // Assigned metavariables could create false dependencies.
        let ty = m.instantiate_mvars(ty);
        let mut last = m.get_fvar_decl(fvar_id)?;
        find_max_fvar(m, &ty, &mut last)?;
        let after = last.fvar_id().clone();
        assert_after(m, mvar_id, &after, user_name, ty, val)
    })
}

/// `assertAfter'.findMaxFVar e`: the declaration of highest index among the free variables of
/// `e` and those in the local contexts of its metavariables (`e.forEach'`, which visits each
/// shared subterm once, descending only where the visitor says so).
fn find_max_fvar(m: &mut MetaM<'_>, e: &Expr, last: &mut LocalDecl) -> MetaResult<()> {
    let visit = |m: &mut MetaM<'_>, d: LocalDecl, last: &mut LocalDecl| {
        if decl_index(&d) > decl_index(last) {
            *last = d;
        }
        let _ = m;
    };
    let mut seen = lean_obj::PtrMap::<Expr, ()>::new();
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if seen.insert(e.clone(), ()).is_some() {
            continue;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                let d = m.get_fvar_decl(fvar_id)?;
                visit(m, d, last);
            }
            ExprView::Mvar { mvar_id } => {
                // A metavariable comes after every local variable of its own local context.
                let lctx = m.get_mvar_decl(mvar_id)?.lctx().clone();
                for d in calls::lctx_decls(&lctx) {
                    let d = m.get_fvar_decl(d.fvar_id())?;
                    visit(m, d, last);
                }
            }
            _ => {
                if e.has_fvar() || e.has_expr_mvar() {
                    // `forEach'` visits the children left to right.
                    let mut children = children_of(&e);
                    children.reverse();
                    stack.extend(children);
                }
            }
        }
    }
    Ok(())
}

fn children_of(e: &Expr) -> Vec<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => vec![binder_type.clone(), body.clone()],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => vec![r#type.clone(), value.clone(), body.clone()],
        ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
        ExprView::Mdata { expr, .. } => vec![expr.clone()],
        ExprView::Proj { r#struct, .. } => vec![r#struct.clone()],
        _ => Vec::new(),
    }
}

/// `Hypothesis`.
pub struct Hypothesis {
    pub user_name: Name,
    pub ty: Expr,
    pub value: Expr,
    pub binder_info: BinderInfo,
    pub kind: LocalDeclKind,
}

/// `mvarId.assertHypotheses hs`: `Ctx ⊢ target` to `Ctx, hs ⊢ target`.
pub fn assert_hypotheses(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    hs: &[Hypothesis],
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    if hs.is_empty() {
        return Ok((Vec::new(), mvar_id.clone()));
    }
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_ASSERT_HYPOTHESES.get())?;
        let tag = get_tag(m, mvar_id)?;
        let target = get_type(m, mvar_id)?;
        let target_new = hs.iter().rev().fold(target, |t, h| {
            Expr::forall_e(h.user_name.clone(), h.ty.clone(), t, h.binder_info)
        });
        let g = mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
        let val = hs
            .iter()
            .fold(g.clone(), |v, h| Expr::app(v, h.value.clone()));
        calls::assign(m, mvar_id, val);
        let (fvar_ids, g) = intro_np(m, &mvar_id_of(&g), hs.len())?;
        calls::modify_lctx(m, &g, |mut lctx| {
            for (i, h) in hs.iter().enumerate() {
                if h.kind != LocalDeclKind::Default {
                    lctx = calls::lctx_set_kind(lctx, &fvar_ids[i], h.kind);
                }
            }
            lctx
        });
        Ok((fvar_ids, g))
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

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    use lean_types::Prod;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.MVarId.assertAfter", boxed)]
    pub fn assert_after(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        user_name: Name,
        ty: Expr,
        val: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::assert::AssertAfterResult> {
        super::assert_after(m, &mvar_id, &fvar_id, user_name, ty, val)
            .map(super::assert_after_result_to_lean)
    }

    #[lean_obj::lean_export("Lean.MVarId.assertAfter'", boxed)]
    pub fn assert_after_prime(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        user_name: Name,
        ty: Expr,
        val: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::assert::AssertAfterResult> {
        super::assert_after_prime(m, &mvar_id, &fvar_id, user_name, ty, val)
            .map(super::assert_after_result_to_lean)
    }

    #[lean_obj::lean_export("Lean.MVarId.assertHypotheses", boxed)]
    pub fn assert_hypotheses(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        hs: LArray<lean_types::lean::meta::tactic::assert::Hypothesis>,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        use lean_types::lean::meta::tactic::assert::HypothesisApi;
        let hs: Vec<super::Hypothesis> = hs
            .iter()
            .map(|h| super::Hypothesis {
                user_name: h.user_name().clone(),
                ty: h.r#type().clone(),
                value: h.value().clone(),
                binder_info: h.binder_info(),
                kind: h.kind(),
            })
            .collect();
        let (fvars, g) = super::assert_hypotheses(m, &mvar_id, &hs)?;
        Ok(Prod::new(LArray::from_vec(fvars), g))
    }

    #[lean_obj::lean_export("Lean.MVarId.assert", boxed)]
    pub fn assert(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        name: Name,
        ty: Expr,
        val: Expr,
    ) -> MetaResult<MVarId> {
        super::assert(m, &mvar_id, name, ty, val)
    }

    #[lean_obj::lean_export("Lean.MVarId.note", boxed)]
    pub fn note(
        m: &mut MetaM<'_>,
        g: MVarId,
        h: Name,
        v: Expr,
        t: lean_types::Option<Expr>,
    ) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::note(m, &g, h, v, t.get().cloned())?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.define", boxed)]
    pub fn define(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        name: Name,
        ty: Expr,
        val: Expr,
    ) -> MetaResult<MVarId> {
        super::define(m, &mvar_id, name, ty, val)
    }

    #[lean_obj::lean_export("Lean.MVarId.assertExt", boxed)]
    pub fn assert_ext(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        name: Name,
        ty: Expr,
        val: Expr,
        h_name: Name,
    ) -> MetaResult<MVarId> {
        super::assert_ext(m, &mvar_id, name, ty, val, h_name)
    }
}

/// The Lean `AssertAfterResult` of a Rust one.
pub fn assert_after_result_to_lean(
    r: AssertAfterResult,
) -> lean_types::lean::meta::tactic::assert::AssertAfterResult {
    use lean_types::lean::meta::tactic::assert::AssertAfterResultApi;
    lean_types::lean::meta::tactic::assert::AssertAfterResult::mk(r.fvar_id, r.mvar_id, r.subst)
}

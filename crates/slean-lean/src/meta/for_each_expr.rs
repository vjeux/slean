//! Port of Lean v4.36.0's `src/Lean/Meta/ForEachExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `forEachExpr'` in `MetaM` (subterms visited once up to
//! alpha-equivalence, binders entered with local declarations), `setMVarUserNamesAt`,
//! `resetMVarUserNames` and `mkForallFVars'`. The monad-generic `visitLambda`/`visitForall`/
//! `visitLet`/`forEachExpr` entries stay compiled for other monads.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::metavar_context::MetavarDeclApi as _;
use slean_leanobj::fx::FxHashMap;

type R<T> = MetaResult<T>;

type Callback<'f> = dyn FnMut(&mut MetaM<'_>, &Expr) -> R<bool> + 'f;

/// `MonadCacheT Expr Unit`: expressions up to `Expr.eqv` (alpha-equivalence), by `Expr.hash`.
#[derive(Default)]
struct Cache {
    map: FxHashMap<u64, Vec<Expr>>,
}

impl Cache {
    fn contains(&self, e: &Expr) -> bool {
        self.map
            .get(&e.hash())
            .is_some_and(|v| v.iter().any(|x| slean_leanobj::expr_eq::expr_eqv(x, e)))
    }
    fn insert(&mut self, e: Expr) {
        self.map.entry(e.hash()).or_default().push(e);
    }
}

fn instantiate_rev(e: &Expr, fvars: &[Expr]) -> Expr {
    if fvars.is_empty() {
        return e.clone();
    }
    slean_leanobj::instantiate::instantiate_rev(e, &LArray::from_vec(fvars.to_vec()))
}

fn visit(m: &mut MetaM<'_>, cache: &mut Cache, f: &mut Callback<'_>, e: &Expr) -> R<()> {
    if cache.contains(e) {
        return Ok(());
    }
    if f(m, e)? {
        match e.view() {
            ExprView::ForallE { .. } => visit_binders(m, cache, f, Vec::new(), e, true)?,
            ExprView::Lam { .. } => visit_binders(m, cache, f, Vec::new(), e, false)?,
            ExprView::LetE { .. } => visit_let(m, cache, f, Vec::new(), e)?,
            ExprView::App { r#fn, arg } => {
                let (g, a) = (r#fn.clone(), arg.clone());
                visit(m, cache, f, &g)?;
                visit(m, cache, f, &a)?;
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                visit(m, cache, f, &b)?;
            }
            ExprView::Proj { r#struct, .. } => {
                let b = r#struct.clone();
                visit(m, cache, f, &b)?;
            }
            _ => {}
        }
    }
    cache.insert(e.clone());
    Ok(())
}

/// `visitForall visit e` (`forall_ = true`) and `visitLambda visit e`.
fn visit_binders(
    m: &mut MetaM<'_>,
    cache: &mut Cache,
    f: &mut Callback<'_>,
    fvars: Vec<Expr>,
    e: &Expr,
    forall_: bool,
) -> R<()> {
    let binder = match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } if forall_ => Some((
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        )),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } if !forall_ => Some((
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        )),
        _ => None,
    };
    let Some((n, d, b, c)) = binder else {
        let e2 = instantiate_rev(e, &fvars);
        return visit(m, cache, f, &e2);
    };
    let d = instantiate_rev(&d, &fvars);
    visit(m, cache, f, &d)?;
    m.with_local_decl(n, c, d, |m, x| {
        let mut fv = fvars;
        fv.push(x);
        visit_binders(m, cache, f, fv, &b, forall_)
    })
}

/// `visitLet visit e`.
fn visit_let(
    m: &mut MetaM<'_>,
    cache: &mut Cache,
    f: &mut Callback<'_>,
    fvars: Vec<Expr>,
    e: &Expr,
) -> R<()> {
    let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        ..
    } = e.view()
    else {
        let e2 = instantiate_rev(e, &fvars);
        return visit(m, cache, f, &e2);
    };
    let (n, b) = (decl_name.clone(), body.clone());
    let d = instantiate_rev(r#type, &fvars);
    let v = instantiate_rev(value, &fvars);
    visit(m, cache, f, &d)?;
    visit(m, cache, f, &v)?;
    m.with_let_decl(n, d, v, false, 0, |m, x| {
        let mut fv = fvars;
        fv.push(x);
        visit_let(m, cache, f, fv, &b)
    })
}

/// `forEachExpr' input fn` in `MetaM`.
pub fn for_each_expr_prime(m: &mut MetaM<'_>, input: &Expr, f: &mut Callback<'_>) -> R<()> {
    let mut cache = Cache::default();
    visit(m, &mut cache, f, input)
}

/// `setMVarUserNamesAt e isTarget`.
pub fn set_mvar_user_names_at(m: &mut MetaM<'_>, e: &Expr, is_target: &[Expr]) -> R<Vec<MVarId>> {
    let mut to_reset: Vec<MVarId> = Vec::new();
    let e = m.instantiate_mvars(e.clone());
    let mut cb = |m: &mut MetaM<'_>, e: &Expr| -> R<bool> {
        if matches!(e.view(), ExprView::App { .. }) {
            let args = e.get_app_args();
            for (i, arg) in args.iter().enumerate() {
                let ExprView::Mvar { mvar_id } = arg.view() else {
                    continue;
                };
                if !is_target
                    .iter()
                    .any(|t| slean_leanobj::expr_eq::expr_eqv(t, arg))
                {
                    continue;
                }
                let mvar_id = mvar_id.clone();
                if !matches!(
                    m.get_mvar_decl(&mvar_id)?.user_name().view(),
                    NameView::Anonymous
                ) {
                    continue;
                }
                let fn_type = m.infer_type(e.get_app_fn().clone())?;
                let pushed = m.forall_telescope_reducing_aux(
                    fn_type,
                    Some(i + 1),
                    false,
                    false,
                    |m, xs, _| {
                        if i < xs.len() {
                            let decl = m.get_fvar_local_decl(&xs[i])?;
                            let base = crate::data::vocab::local_context::user_name(&decl);
                            let user_name =
                                crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), base)?;
                            let id = mvar_id.clone();
                            m.modify_mctx(|mctx| {
                                crate::data::vocab::metavar_context::set_mvar_user_name_temporarily(
                                    mctx, id, user_name,
                                )
                            });
                            Ok(true)
                        } else {
                            Ok(false)
                        }
                    },
                )?;
                if pushed {
                    to_reset.push(mvar_id);
                }
            }
        }
        Ok(true)
    };
    for_each_expr_prime(m, &e, &mut cb)?;
    Ok(to_reset)
}

/// `resetMVarUserNames toReset`.
pub fn reset_mvar_user_names(m: &mut MetaM<'_>, to_reset: &[MVarId]) {
    for id in to_reset {
        let id = id.clone();
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::set_mvar_user_name_temporarily(
                mctx,
                id,
                Name::anonymous(),
            )
        });
    }
}

fn forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    crate::meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

/// `mkForallFVars' xs type`.
pub fn mk_forall_fvars_prime(m: &mut MetaM<'_>, xs: &[Expr], ty: &Expr) -> R<Expr> {
    let mut infer = false;
    for x in xs {
        if let ExprView::Mvar { mvar_id } = x.view() {
            let id = mvar_id.clone();
            if matches!(
                m.get_mvar_decl(&id)?.user_name().view(),
                NameView::Anonymous
            ) {
                infer = true;
                break;
            }
        }
    }
    if !infer {
        return forall_fvars(m, xs, ty.clone());
    }
    let mut to_reset: Vec<MVarId> = Vec::new();
    let r = (|| -> R<Expr> {
        for x in xs {
            let t = m.infer_type(x.clone())?;
            let ids = set_mvar_user_names_at(m, &t, xs)?;
            to_reset.extend(ids);
        }
        let ids = set_mvar_user_names_at(m, ty, xs)?;
        to_reset.extend(ids);
        forall_fvars(m, xs, ty.clone())
    })();
    reset_mvar_user_names(m, &to_reset);
    r
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.setMVarUserNamesAt", boxed)]
    pub fn set_mvar_user_names_at(
        m: &mut MetaM<'_>,
        e: Expr,
        is_target: LArray<Expr>,
    ) -> R<LArray<MVarId>> {
        let t: Vec<Expr> = is_target.iter().cloned().collect();
        Ok(LArray::from_vec(super::set_mvar_user_names_at(m, &e, &t)?))
    }
    #[lean_obj::lean_export("Lean.Meta.resetMVarUserNames", boxed)]
    pub fn reset_mvar_user_names(m: &mut MetaM<'_>, to_reset: &LArray<MVarId>) -> R<()> {
        let v: Vec<MVarId> = to_reset.iter().cloned().collect();
        super::reset_mvar_user_names(m, &v);
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.mkForallFVars'", boxed)]
    pub fn mk_forall_fvars_prime(m: &mut MetaM<'_>, xs: LArray<Expr>, ty: Expr) -> R<Expr> {
        let v: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_forall_fvars_prime(m, &v, &ty)
    }
}

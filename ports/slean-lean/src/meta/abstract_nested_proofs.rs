//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/AbstractNestedProofs.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `abstractNestedProofs` (every definition's
//! value goes through it), `AbstractNestedProofs.isNonTrivialProof` and `abstractProof` for
//! `MetaM` (Closure's `mkAuxTheorem` names each nested proof).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::transform::ExprStructEq;
use lean_obj::LArray;
use lean_types::lean::expr::BinderInfo;
use slean_leanobj::fx::{FxHashMap, FxHashSet};

crate::static_name! {
    N_SORRY_AX = "sorryAx";
    N_GRIND_NESTED_PROOF = "Lean.Grind.nestedProof";
}

/// `withoutExporting x` in `MetaM` (`withExporting (isExporting := false)`): the environment
/// updates (which reset the caches) are skipped when they would be no-ops.
pub fn without_exporting<T>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || !old {
        return k(m);
    }
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = k(m);
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `e.hasSorry`: some subterm is the constant `sorryAx`.
pub fn has_sorry(e: &Expr) -> bool {
    fn go(e: &Expr, seen: &mut FxHashSet<usize>) -> bool {
        if !seen.insert(e.as_obj().addr()) {
            return false;
        }
        match e.view() {
            ExprView::Const { decl_name, .. } => decl_name == N_SORRY_AX.get(),
            ExprView::App { r#fn, arg } => go(r#fn, seen) || go(arg, seen),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(binder_type, seen) || go(body, seen),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, seen) || go(value, seen) || go(body, seen),
            ExprView::Mdata { expr, .. } => go(expr, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, seen),
            _ => false,
        }
    }
    go(e, &mut FxHashSet::default())
}

/// `abstractProof proof cache postprocessType` in `MetaM`.
pub fn abstract_proof(
    m: &mut MetaM<'_>,
    proof: &Expr,
    cache: bool,
    postprocess_type: &mut dyn FnMut(&mut MetaM<'_>, Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    let ty = without_exporting(m, |m| m.infer_type(proof.clone()))?;
    let ty = crate::meta::transform::beta_reduce(m.inner_mut(), &ty)?;
    let ty = crate::meta::transform::zeta_reduce(m, &ty, true, true, true)?;
    let ty = postprocess_type(m, ty)?;
    let cache = cache && !has_sorry(proof);
    crate::meta::closure::mk_aux_theorem(m, &ty, proof, true, lean_types::Option::none(), cache)
}

/// `AbstractNestedProofs.getLambdaBody e`.
pub fn get_lambda_body(e: &Expr) -> &Expr {
    let mut e = e;
    while let ExprView::Lam { body, .. } = e.view() {
        e = body;
    }
    e
}

/// `AbstractNestedProofs.isNonTrivialProof e`.
pub fn is_non_trivial_proof(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    let orig_env = m.env();
    without_exporting(m, |m| {
        if !crate::meta::infer_type::is_proof(m, e)? {
            return Ok(false);
        }
        if crate::data::vocab::expr::is_app_of(e, N_GRIND_NESTED_PROOF.get()) {
            return Ok(false);
        }
        let body = get_lambda_body(e);
        let f = body.get_app_fn();
        Ok(!crate::data::vocab::expr2::is_atomic(f)
            || f.const_name().is_some_and(|n| {
                !crate::env::environment::contains(orig_env.clone(), n.clone(), true)
            })
            || body
                .get_app_args()
                .iter()
                .any(|a| !crate::data::vocab::expr2::is_atomic(a)))
    })
}

/// `LocalDecl.setType decl type`.
fn local_decl_set_type(d: &LocalDecl, t: Expr) -> LocalDecl {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id,
            user_name,
            bi,
            kind,
            ..
        } => LocalDecl::cdecl(
            index.clone(),
            fvar_id.clone(),
            user_name.clone(),
            t,
            bi,
            kind,
        ),
        LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            value,
            nondep,
            kind,
            ..
        } => LocalDecl::ldecl(
            index.clone(),
            fvar_id.clone(),
            user_name.clone(),
            t,
            value.clone(),
            nondep,
            kind,
        ),
        _ => unreachable!("LocalDecl: a constructor"),
    }
}

/// `lctx.modifyLocalDecl fvarId fun _ => decl`.
fn replace_local_decl(lctx: LocalContext, fvar_id: &FVarId, decl: LocalDecl) -> LocalContext {
    use lean_obj::Value as _;
    // The declaration is the closure's capture (spec 003 FR13).
    let f = lean_obj::closure::Closure::from_fn_with(vec![decl.into_obj()], 1, |caps, _| {
        caps[0].clone()
    });
    crate::data::vocab::local_context::odb_entries::modify_local_decl(
        lctx,
        fvar_id.clone(),
        f.into_obj(),
    )
}

/// `lambdaLetTelescope e k` (`lambdaTelescopeImp e true true true false none k`).
pub(crate) fn lambda_let_telescope<R>(
    m: &mut MetaM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let mut lctx = m.lctx().clone();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut cur = e.clone();
    loop {
        let n = fvars.len();
        let next = match cur.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d =
                    crate::meta::imports::instantiate_rev_range_slice(binder_type, 0, n, &fvars);
                let id = m.mk_fresh_fvar_id();
                lctx = crate::meta::imports::local_context_mk_local_decl(
                    lctx,
                    id.clone(),
                    binder_name.clone(),
                    d,
                    binder_info,
                    0,
                );
                fvars.push(Expr::fvar(id));
                body.clone()
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = crate::meta::imports::instantiate_rev_range_slice(r#type, 0, n, &fvars);
                let v = crate::meta::imports::instantiate_rev_range_slice(value, 0, n, &fvars);
                let id = m.mk_fresh_fvar_id();
                lctx = crate::data::vocab::local_context::mk_let_decl(
                    lctx,
                    id.clone(),
                    decl_name.clone(),
                    t,
                    v,
                    nondep,
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                );
                fvars.push(Expr::fvar(id));
                body.clone()
            }
            _ => break,
        };
        cur = next;
    }
    let body = crate::meta::imports::instantiate_rev_range_slice(&cur, 0, fvars.len(), &fvars);
    m.with_lctx(lctx, |m| {
        m.with_new_local_instances(&fvars, 0, |m| k(m, &fvars, body))
    })
}

struct Visitor {
    cache_flag: bool,
    cache: FxHashMap<ExprStructEq, Expr>,
}

impl Visitor {
    /// `visitBinders xs k`: the binders' types and values visited, then `k` in that context.
    fn visit_binders<R>(
        &mut self,
        m: &mut MetaM<'_>,
        xs: &[Expr],
        k: impl FnOnce(&mut MetaM<'_>, &mut Self) -> MetaResult<R>,
    ) -> MetaResult<R> {
        use crate::meta::basic::LocalDeclExt as _;
        let local_insts = m.local_instances().clone();
        let mut lctx = m.lctx().clone();
        for x in xs {
            let id = x.fvar_id().clone();
            let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &id)?;
            let ty = self.visit(m, decl.type_())?;
            let mut decl = local_decl_set_type(&decl, ty);
            let value = crate::data::vocab::local_context::value_q(&decl, true);
            if let Some(v) = lean_types::OptionApi::get(&value).cloned() {
                let v = self.visit(m, &v)?;
                decl = crate::data::vocab::local_context::set_value(decl, v);
            }
            lctx = replace_local_decl(lctx, &id, decl);
        }
        m.with_local_context(lctx, local_insts, |m| k(m, self))
    }

    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        m.check_system("abstract nested proofs")?;
        if crate::data::vocab::expr2::is_atomic(e) {
            return Ok(e.clone());
        }
        let key = ExprStructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = if crate::data::vocab::expr::is_app_of_arity(
            e,
            &crate::core::rt::names::name(&["PSigma", "mk"]),
            Nat::small(4),
        ) || crate::data::vocab::expr::is_app_of_arity(
            e,
            &crate::core::rt::names::name(&["PProd", "mk"]),
            Nat::small(4),
        ) {
            let f = e.get_app_fn().clone();
            let args = e.get_app_args();
            let mut out = f;
            for a in &args {
                let a2 = self.visit(m, a)?;
                out = Expr::app(out, a2);
            }
            out
        } else if is_non_trivial_proof(m, e)? && !has_sorry(e) {
            let flag = self.cache_flag;
            abstract_proof(m, e, flag, &mut |m, t| self.visit(m, &t))?
        } else {
            match e.view() {
                ExprView::Lam { .. } | ExprView::LetE { .. } => {
                    lambda_let_telescope(m, e, |m, xs, b| {
                        self.visit_binders(m, xs, |m, this| {
                            let b = this.visit(m, &b)?;
                            crate::meta::imports::mk_lambda_fvars(
                                m,
                                &LArray::from_vec(xs.to_vec()),
                                b,
                                false,
                                false,
                                false,
                                false,
                                BinderInfo::Implicit,
                            )
                        })
                    })?
                }
                ExprView::ForallE { .. } => m.forall_telescope(e.clone(), false, |m, xs, b| {
                    self.visit_binders(m, xs, |m, this| {
                        let b = this.visit(m, &b)?;
                        crate::meta::imports::mk_forall_fvars(
                            m,
                            &LArray::from_vec(xs.to_vec()),
                            b,
                            false,
                            true,
                            true,
                            BinderInfo::Implicit,
                        )
                    })
                })?,
                ExprView::Mdata { expr, .. } => {
                    let b = self.visit(m, expr)?;
                    e.update_mdata(b)
                }
                ExprView::Proj { r#struct, .. } => {
                    let b = self.visit(m, r#struct)?;
                    e.update_proj(b)
                }
                ExprView::App { .. } => {
                    let f = self.visit(m, e.get_app_fn())?;
                    let mut out = f;
                    for a in e.get_app_args().iter() {
                        let a = self.visit(m, a)?;
                        out = Expr::app(out, a);
                    }
                    out
                }
                _ => e.clone(),
            }
        };
        self.cache.insert(key, r.clone());
        Ok(r)
    }
}

/// `abstractNestedProofs e cache`.
pub fn abstract_nested_proofs(m: &mut MetaM<'_>, e: &Expr, cache: bool) -> MetaResult<Expr> {
    if crate::meta::infer_type::is_proof(m, e)? {
        return Ok(e.clone());
    }
    let mut v = Visitor {
        cache_flag: cache,
        cache: FxHashMap::default(),
    };
    v.visit(m, e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.abstractNestedProofs`.
    #[lean_obj::lean_export("Lean.Meta.abstractNestedProofs", boxed)]
    pub fn abstract_nested_proofs(m: &mut MetaM<'_>, e: Expr, cache: bool) -> MetaResult<Expr> {
        super::abstract_nested_proofs(m, &e, cache)
    }

    /// `Lean.Meta.AbstractNestedProofs.isNonTrivialProof`.
    #[lean_obj::lean_export("Lean.Meta.AbstractNestedProofs.isNonTrivialProof", boxed)]
    pub fn is_non_trivial_proof(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_non_trivial_proof(m, &e)
    }
}

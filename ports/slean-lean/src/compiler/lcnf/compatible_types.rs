//! Port of `Lean.Compiler.LCNF.CompatibleTypes` (`src/Lean/Compiler/LCNF/CompatibleTypes.lean`,
//! Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API: the LCNF type linter's
//! compatibility check (`◾` compatible with everything, type formers eta-expanded).

use crate::compiler::lcnf::infer_type::{empty_lctx, infer_type_in, with_local_decl};
use crate::compiler::lcnf::types::is_erased;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

fn beq(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn head_beta(e: &Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e.clone())
}

fn levels_eqv(us: &lean_types::List<Level>, vs: &lean_types::List<Level>) -> bool {
    let us: Vec<Level> = us.iter().cloned().collect();
    let vs: Vec<Level> = vs.iter().cloned().collect();
    us.len() == vs.len()
        && us
            .iter()
            .zip(vs.iter())
            .all(|(u, v)| crate::data::vocab::level::is_equiv(u, v))
}

/// `compatibleTypesQuick a b`: `true` only when the types are compatible (incomplete: no eta).
pub fn compatible_types_quick(a: &Expr, b: &Expr) -> bool {
    if is_erased(a) || is_erased(b) {
        return true;
    }
    let a2 = head_beta(a);
    let b2 = head_beta(b);
    if !beq(a, &a2) || !beq(b, &b2) {
        return compatible_types_quick(&a2, &b2);
    }
    if beq(a, b) {
        return true;
    }
    match (a.view(), b.view()) {
        (ExprView::App { r#fn: f, arg: x }, ExprView::App { r#fn: g, arg: y }) => {
            compatible_types_quick(f, g) && compatible_types_quick(x, y)
        }
        (
            ExprView::ForallE {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        )
        | (
            ExprView::Lam {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => compatible_types_quick(d1, d2) && compatible_types_quick(b1, b2),
        (ExprView::Sort { u }, ExprView::Sort { u: v }) => {
            crate::data::vocab::level::is_equiv(u, v)
        }
        (
            ExprView::Const { decl_name: n, us },
            ExprView::Const {
                decl_name: n2,
                us: vs,
            },
        ) => *n == *n2 && levels_eqv(us, vs),
        _ => false,
    }
}

/// `compatibleTypesFull.etaExpand? e`.
fn eta_expand_q(m: &mut CompilerM<'_>, lctx: &LocalContext, e: &Expr) -> Res<Option<Expr>> {
    let t = head_beta(&infer_type_in(m, lctx, e)?);
    Ok(match t.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            binder_info,
            ..
        } => Some(Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            Expr::app(e.clone(), Expr::bvar(lean_obj::Nat::small(0))),
            binder_info,
        )),
        _ => None,
    })
}

/// `compatibleTypesFull a b` (InferTypeM): the complete check, eta-expanding type formers.
pub fn compatible_types_full(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    a: &Expr,
    b: &Expr,
) -> Res<bool> {
    if is_erased(a) || is_erased(b) {
        return Ok(true);
    }
    let a2 = head_beta(a);
    let b2 = head_beta(b);
    if !beq(a, &a2) || !beq(b, &b2) {
        return compatible_types_full(m, lctx, &a2, &b2);
    }
    if beq(a, b) {
        return Ok(true);
    }
    match (a.view(), b.view()) {
        (ExprView::App { r#fn: f, arg: x }, ExprView::App { r#fn: g, arg: y }) => {
            Ok(compatible_types_full(m, lctx, f, g)? && compatible_types_full(m, lctx, x, y)?)
        }
        (
            ExprView::ForallE {
                binder_name: n,
                binder_type: d1,
                body: b1,
                binder_info: bi,
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        )
        | (
            ExprView::Lam {
                binder_name: n,
                binder_type: d1,
                body: b1,
                binder_info: bi,
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => {
            if !compatible_types_full(m, lctx, d1, d2)? {
                return Ok(false);
            }
            let (b1, b2) = (b1.clone(), b2.clone());
            with_local_decl(m, lctx, n.clone(), d1.clone(), bi, move |m, lctx, x| {
                compatible_types_full(
                    m,
                    lctx,
                    &slean_leanobj::instantiate::instantiate1(&b1, &x),
                    &slean_leanobj::instantiate::instantiate1(&b2, &x),
                )
            })
        }
        (ExprView::Sort { u }, ExprView::Sort { u: v }) => {
            Ok(crate::data::vocab::level::is_equiv(u, v))
        }
        (
            ExprView::Const { decl_name: n, us },
            ExprView::Const {
                decl_name: n2,
                us: vs,
            },
        ) => Ok(*n == *n2 && levels_eqv(us, vs)),
        (ExprView::Mdata { expr, .. }, _) => compatible_types_full(m, lctx, expr, b),
        (_, ExprView::Mdata { expr, .. }) => compatible_types_full(m, lctx, a, expr),
        _ => {
            if matches!(a.view(), ExprView::Lam { .. }) {
                let Some(b) = eta_expand_q(m, lctx, b)? else {
                    return Ok(false);
                };
                compatible_types_full(m, lctx, a, &b)
            } else if matches!(b.view(), ExprView::Lam { .. }) {
                let Some(a) = eta_expand_q(m, lctx, a)? else {
                    return Ok(false);
                };
                compatible_types_full(m, lctx, &a, b)
            } else {
                Ok(false)
            }
        }
    }
}

/// `compatibleTypes a b` (InferTypeM).
pub fn compatible_types(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    a: &Expr,
    b: &Expr,
) -> Res<bool> {
    if compatible_types_quick(a, b) {
        return Ok(true);
    }
    compatible_types_full(m, lctx, a, b)
}

/// Port entries of `Lean.Compiler.LCNF.CompatibleTypes`.
pub mod entries {
    use super::*;

    /// `compatibleTypesQuick`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.compatibleTypesQuick", boxed)]
    pub fn compatible_types_quick(a: Expr, b: Expr) -> bool {
        super::compatible_types_quick(&a, &b)
    }
    /// `InferType.Pure.compatibleTypesFull a b` (the handle's reader is the local context).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.compatibleTypesFull", owned_slots = [0], boxed)]
    pub fn compatible_types_full(
        r: &mut lean_types::monad::LcnfInferTypeM<'_>,
        a: Expr,
        b: Expr,
    ) -> Res<bool> {
        let l = r.ctx().clone();
        super::compatible_types_full(r.inner_mut(), &l, &a, &b)
    }
    /// `compatibleTypesFull.etaExpand? e`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.CompatibleTypes.0.Lean.Compiler.LCNF.InferType.Pure.compatibleTypesFull.etaExpand?",
        boxed
    )]
    pub fn eta_expand_q(
        r: &mut lean_types::monad::LcnfInferTypeM<'_>,
        e: Expr,
    ) -> Res<lean_types::Option<Expr>> {
        let l = r.ctx().clone();
        Ok(lean_types::Option::from_option(super::eta_expand_q(
            r.inner_mut(),
            &l,
            &e,
        )?))
    }
    /// `InferType.Pure.compatibleTypes a b`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.compatibleTypes", boxed)]
    pub fn compatible_types(
        r: &mut lean_types::monad::LcnfInferTypeM<'_>,
        a: Expr,
        b: Expr,
    ) -> Res<bool> {
        let l = r.ctx().clone();
        super::compatible_types(r.inner_mut(), &l, &a, &b)
    }
    #[allow(dead_code)]
    fn _e() -> LocalContext {
        empty_lctx()
    }
}

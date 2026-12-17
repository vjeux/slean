//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Let.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `dsimp` on a `let`/`have` telescope, types and values included.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::d_simp::d_simp_m::{Res, dsimp, meta, sym, with_let_decl_s};
use crate::sym::instantiate_s::instantiate_rev_beta_s;
use lean_obj::LArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `BinderInfo.implicit` (`mkLetFVars`' default `binderInfoForMVars`).
const IMPLICIT: u8 = 1;

/// `dsimpLet e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpLet", boxed)]
pub fn dsimp_let(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    go(d, e, Vec::new(), false)
}

/// The simplified term of a result, `e` when unchanged.
fn result_expr(e: &Expr, r: &DResult) -> (Expr, bool) {
    match r.view() {
        ResultView::Rfl { .. } => (e.clone(), false),
        ResultView::Step { e_prime, .. } => (e_prime.clone(), true),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `dsimpLet.go e fvars modified`.
fn go(d: &mut DSimpM<'_>, e: Expr, mut fvars: Vec<Expr>, modified: bool) -> Res<DResult> {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let (n, b) = (decl_name.clone(), body.clone());
            let subst = LArray::from_vec(fvars.clone());
            let t = instantiate_rev_beta_s(sym(d), r#type, &subst)?;
            let v = instantiate_rev_beta_s(sym(d), value, &subst)?;
            let rt = dsimp(d, t.clone())?;
            let rv = dsimp(d, v.clone())?;
            let (t2, ct) = result_expr(&t, &rt);
            let (v2, cv) = result_expr(&v, &rv);
            let modified = modified || ct || cv;
            with_let_decl_s(d, n, t2, v2, nondep, |d, x| {
                fvars.push(x);
                go(d, b, fvars, modified)
            })
        }
        _ => {
            let xs = LArray::from_vec(fvars);
            let body = instantiate_rev_beta_s(sym(d), &e, &xs)?;
            let r = dsimp(d, body)?;
            let e2 = match r.view() {
                ResultView::Rfl { .. } => {
                    if !modified {
                        return Ok(DResult::rfl(false));
                    }
                    e.clone()
                }
                ResultView::Step { e_prime, .. } => e_prime.clone(),
                ResultView::_Phantom(..) => unreachable!(),
            };
            // `mkLetFVars (generalizeNondepLet := false) (usedLetOnly := false) fvars e`.
            let r = crate::meta::binding::exports::mk_let_fvars(
                meta(d),
                &xs,
                e2,
                false,
                false,
                lean_types::lean::expr::BinderInfo::from_repr(IMPLICIT),
            )?;
            Ok(DResult::step(r, false))
        }
    }
}

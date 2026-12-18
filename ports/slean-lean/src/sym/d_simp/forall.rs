//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/DSimp/Forall.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `dsimp` on a `∀` telescope, binder types included.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::sym::abstract_s::mk_forall_fvars_s;
use crate::sym::d_simp::d_simp_m::{Res, dsimp, sym, with_local_decl_s};
use crate::sym::instantiate_s::instantiate_rev_beta_s;
use lean_obj::LArray;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `dsimpForall e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.dsimpForall", boxed)]
pub fn dsimp_forall(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    go(d, e, Vec::new(), false)
}

/// `dsimpForall.go e fvars modified`.
fn go(d: &mut DSimpM<'_>, e: Expr, mut fvars: Vec<Expr>, modified: bool) -> Res<DResult> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, b) = (binder_name.clone(), body.clone());
            let dom =
                instantiate_rev_beta_s(sym(d), binder_type, &LArray::from_vec(fvars.clone()))?;
            match dsimp(d, dom.clone())?.view() {
                ResultView::Rfl { .. } => with_local_decl_s(d, n, binder_info, dom, |d, x| {
                    fvars.push(x);
                    go(d, b, fvars, modified)
                }),
                ResultView::Step { e_prime, .. } => {
                    let dom2 = e_prime.clone();
                    with_local_decl_s(d, n, binder_info, dom2, |d, x| {
                        fvars.push(x);
                        go(d, b, fvars, true)
                    })
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        _ => {
            let xs = LArray::from_vec(fvars);
            let body = instantiate_rev_beta_s(sym(d), &e, &xs)?;
            match dsimp(d, body)?.view() {
                ResultView::Rfl { .. } => {
                    if modified {
                        Ok(DResult::step(mk_forall_fvars_s(sym(d), &xs, &e)?, false))
                    } else {
                        Ok(DResult::rfl(false))
                    }
                }
                ResultView::Step { e_prime, .. } => {
                    let e2 = e_prime.clone();
                    Ok(DResult::step(mk_forall_fvars_s(sym(d), &xs, &e2)?, false))
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
    }
}

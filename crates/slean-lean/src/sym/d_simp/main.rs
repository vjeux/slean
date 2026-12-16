//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Main.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the definitional simplifier's main loop (`dsimpImpl`, the
//! `lean_sym_dsimp` export behind `dsimp`) and its structural step (`dsimpStep`).
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::core::rt::core_m::CoreOps;
use crate::sym::alpha_share_builder::update_mdata_s;
use crate::sym::d_simp::d_simp_m::{
    Res, core, dsimp, get_config, post, pre, throw_error, with_inc_rec_depth,
};
use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `DSimp.Cache`.
type Cache = PersistentHashMap<ExprPtr, DResult>;

/// `dsimpStep e`: the structural step, on `e`'s children.
pub fn dsimp_step(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    match e.view() {
        ExprView::Lit { .. }
        | ExprView::Sort { .. }
        | ExprView::Bvar { .. }
        | ExprView::Const { .. }
        | ExprView::Fvar { .. } => Ok(DResult::rfl(false)),
        // v4.37 replaces an assigned metavariable head (spec 036 FR4).
        ExprView::Mvar { .. } => slean_version::if_else_ge_4_37!({{
            let s = crate::sym::d_simp::d_simp_m::sym(d);
            match crate::sym::v437::instantiate_assigned_mvar_head_s_q(s, e.clone())?.get() {
                Some(e2) => Ok(DResult::step(e2.clone(), false)),
                None => Ok(DResult::rfl(false)),
            }
        }} else {
            Ok(DResult::rfl(false))
        }),
        ExprView::Proj { .. } => {
            let msg = crate::m!(
                "unexpected kernel projection term during simplification",
                crate::core::rt::message::indent_expr(&e),
                "\npre-process and fold them as projection applications"
            );
            throw_error(d, msg)
        }
        ExprView::Mdata { expr, .. } => {
            let b = expr.clone();
            match dsimp(d, b)?.view() {
                ResultView::Rfl { .. } => Ok(DResult::rfl(false)),
                ResultView::Step { e_prime, .. } => {
                    let b2 = e_prime.clone();
                    Ok(DResult::step(
                        update_mdata_s(crate::sym::d_simp::d_simp_m::sym(d), &e, b2)?,
                        false,
                    ))
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        ExprView::Lam { .. } => crate::sym::d_simp::lambda::dsimp_lambda(d, e),
        ExprView::ForallE { .. } => crate::sym::d_simp::forall::dsimp_forall(d, e),
        ExprView::LetE { .. } => crate::sym::d_simp::r#let::dsimp_let(d, e),
        ExprView::App { .. } => crate::sym::d_simp::app::dsimp_app_args(d, e),
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `cacheResult e r`.
fn cache_result(d: &mut DSimpM<'_>, e: &Expr, r: DResult) -> DResult {
    let key = ExprPtr::mk(e.clone());
    // v4.37 caches the results of terms with metavariables in `transientCache` (spec 036 FR4).
    let transient =
        slean_version::if_else_ge_4_37!({ crate::data::vocab::expr::has_mvar(e) } else { false });
    d.inner_mut().state().update(|st| {
        if transient {
            slean_version::if_else_ge_4_37!({{
                let c = Cache::from_obj(st.transient_cache().clone()).insert(key, r.clone());
                st.with_transient_cache(c.into_obj())
            }} else {
                unreachable!()
            })
        } else {
            let c = Cache::from_obj(st.cache().clone()).insert(key, r.clone());
            st.with_cache(c.into_obj())
        }
    });
    r
}

/// `dsimp e₂` after a non-final step to `e₂`: `e₂`'s own result, marked as a step.
fn continue_with(d: &mut DSimpM<'_>, e2: Expr) -> Res<DResult> {
    Ok(match dsimp(d, e2.clone())?.view() {
        ResultView::Rfl { done } => DResult::step(e2, done),
        ResultView::Step { e_prime, done } => DResult::step(e_prime.clone(), done),
        ResultView::_Phantom(..) => unreachable!(),
    })
}

/// `dsimpImpl e₁` (`@[export lean_sym_dsimp]`): `pre`, then (unless it is final) the
/// structural step and `post`, each non-final step simplified again; cached by `e₁`'s
/// address, within the step budget.
pub fn dsimp_impl(d: &mut DSimpM<'_>, e1: Expr) -> Res<DResult> {
    with_inc_rec_depth(d, |d| {
        let num_steps = d.inner().with_state(|st| st.num_steps().clone());
        let max_steps = get_config(d)?.max_steps().clone();
        if num_steps >= max_steps {
            return throw_error(
                d,
                crate::m!("`dsimp` failed: maximum number of steps exceeded"),
            );
        }
        let key = ExprPtr::mk(e1.clone());
        // v4.37 looks a term with metavariables up in `transientCache` (spec 036 FR4).
        let transient = slean_version::if_else_ge_4_37!({ crate::data::vocab::expr::has_mvar(&e1) } else { false });
        if let Some(r) = d.inner().with_state(|st| {
            let c = if transient {
                slean_version::if_else_ge_4_37!({ st.transient_cache() } else { st.cache() })
            } else {
                st.cache()
            };
            Cache::cast_ref(c).find(&key).cloned()
        }) {
            return Ok(r);
        }
        let num_steps = num_steps.add(&Nat::small(1));
        if num_steps.modulo(&Nat::small(1000)).is_zero() {
            core(d).check_system("dsimp")?;
        }
        d.inner_mut()
            .state()
            .update(|st| st.with_num_steps(num_steps));
        let r = pre(d, e1.clone())?;
        let r = match r.view() {
            ResultView::Rfl { done: true } | ResultView::Step { done: true, .. } => r.clone(),
            ResultView::Step {
                e_prime,
                done: false,
            } => continue_with(d, e_prime.clone())?,
            ResultView::Rfl { done: false } => {
                // `(dsimpStep >> post) e₁` (`DSimproc.andThen`).
                let r = dsimp_step(d, e1.clone())?;
                let r = match r.view() {
                    ResultView::Rfl { done: true } | ResultView::Step { done: true, .. } => {
                        r.clone()
                    }
                    ResultView::Rfl { done: false } => post(d, e1.clone())?,
                    ResultView::Step {
                        e_prime,
                        done: false,
                    } => {
                        let e2 = e_prime.clone();
                        match post(d, e2.clone())?.view() {
                            ResultView::Rfl { done } => DResult::step(e2, done),
                            ResultView::Step { e_prime, done } => {
                                DResult::step(e_prime.clone(), done)
                            }
                            ResultView::_Phantom(..) => unreachable!(),
                        }
                    }
                    ResultView::_Phantom(..) => unreachable!(),
                };
                match r.view() {
                    ResultView::Rfl { .. } | ResultView::Step { done: true, .. } => r.clone(),
                    ResultView::Step {
                        e_prime,
                        done: false,
                    } => continue_with(d, e_prime.clone())?,
                    ResultView::_Phantom(..) => unreachable!(),
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        };
        Ok(cache_result(d, &e1, r))
    })
}

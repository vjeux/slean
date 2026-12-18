//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/Simp/Main.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the structural simplifier's main loop (`simpImpl`, the
//! `lean_sym_simp` export behind `simp`), its structural step (`simpStep`) and its cache
//! (`cacheResult`).
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::name;
use crate::sym::alpha_share_builder::mk_mdata_s;
use crate::sym::simp::result::mk_eq_trans_result;
use crate::sym::simp::simp_m::{
    Cache, Res, core, get_config, mk_rfl_result_cd, post, pre, result_is_context_dependent,
    result_with_context_dependent, simp, sym, throw_error, with_inc_rec_depth,
};
use lean_obj::{Nat, Value};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

name! {
    SIMP_DEBUG_CACHE = "sym.simp.debug.cache",
}

/// `simpStep e`: the structural step, on `e`'s children.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Main.0.Lean.Meta.Sym.Simp.simpStep",
    boxed
)]
pub fn simp_step(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    match e.view() {
        ExprView::Lit { .. }
        | ExprView::Sort { .. }
        | ExprView::Bvar { .. }
        | ExprView::Const { .. }
        | ExprView::Fvar { .. }
        | ExprView::Mvar { .. } => Ok(SResult::rfl(false, false)),
        ExprView::Proj { .. } => {
            let msg = crate::m!(
                "unexpected kernel projection term during simplification",
                crate::core::rt::message::indent_expr(&e),
                "\npre-process and fold them as projection applications"
            );
            throw_error(d, msg)
        }
        ExprView::Mdata { data_0, expr } => {
            let (m, b) = (data_0.clone(), expr.clone());
            let r = simp(d, b)?;
            match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => Ok(mk_rfl_result_cd(context_dependent)),
                ResultView::Step {
                    e_prime: b2,
                    proof: h,
                    context_dependent,
                    ..
                } => {
                    let e2 = mk_mdata_s(sym(d), m, b2.clone())?;
                    Ok(SResult::step(e2, h.clone(), false, context_dependent))
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        ExprView::Lam { .. } => crate::sym::simp::lambda::simp_lambda(d, e),
        ExprView::ForallE { .. } => crate::sym::simp::forall::simp_forall(d, e),
        ExprView::LetE { .. } => crate::sym::simp::have::simp_let(d, e),
        ExprView::App { .. } => crate::sym::simp::app::simp_app_args(d, &e),
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `cacheResult e r` (private): `r` cached as `e`'s final result, in the transient cache when it
/// is context-dependent.
pub fn cache_result(d: &mut SimpM<'_>, e: &Expr, r: SResult) -> SResult {
    let key = ExprPtr::mk(e.clone());
    let cd = result_is_context_dependent(&r);
    d.inner_mut().state().update(|st| {
        if cd {
            let c = Cache::from_obj(st.transient_cache().clone()).insert(key, r.clone());
            st.with_transient_cache(c.into_obj())
        } else {
            let c = Cache::from_obj(st.persistent_cache().clone()).insert(key, r.clone());
            st.with_persistent_cache(c.into_obj())
        }
    });
    r
}

/// `cacheResult e r` (the compiled signature's argument forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Main.0.Lean.Meta.Sym.Simp.cacheResult",
    boxed
)]
pub fn entry_cache_result(d: &mut SimpM<'_>, e: Expr, r: SResult) -> Res<SResult> {
    Ok(cache_result(d, &e, r))
}

lean_obj::import! {
    /// `ST.Prim.Ref.take`.
    fn st_ref_take(r: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put(r: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_put";
}

/// `cacheResult._redArg e r` (private): [`cache_result`] on the `SimpM` state reference alone.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Main.0.Lean.Meta.Sym.Simp.cacheResult._redArg",
    world,
    boxed
)]
pub fn cache_result_red_arg(
    e: lean_obj::Obj,
    r: lean_obj::Obj,
    st: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    let key = ExprPtr::mk(Expr::from_obj(e));
    let r = SResult::from_obj(r);
    let s = State::from_obj(st_ref_take(st));
    let s = if result_is_context_dependent(&r) {
        let c = Cache::from_obj(s.transient_cache().clone()).insert(key, r.clone());
        s.with_transient_cache(c.into_obj())
    } else {
        let c = Cache::from_obj(s.persistent_cache().clone()).insert(key, r.clone());
        s.with_persistent_cache(c.into_obj())
    };
    let _ = st_ref_put(st, s.into_obj());
    lean_obj::closure::est_out(Ok(r.into_obj()))
}

/// `(simpStep >> post) e₁` (`Simproc.andThen`).
fn simp_step_then_post(d: &mut SimpM<'_>, e1: Expr) -> Res<SResult> {
    let r = simp_step(d, e1.clone())?;
    match r.view() {
        ResultView::Step { done: true, .. } | ResultView::Rfl { done: true, .. } => Ok(r.clone()),
        ResultView::Rfl {
            done: false,
            context_dependent: cd1,
        } => {
            let r2 = post(d, e1)?;
            Ok(if cd1 && !result_is_context_dependent(&r2) {
                result_with_context_dependent(r2)
            } else {
                r2
            })
        }
        ResultView::Step {
            e_prime: e2,
            proof: h1,
            done: false,
            context_dependent: cd1,
        } => {
            let (e2, h1) = (e2.clone(), h1.clone());
            let r2 = post(d, e2.clone())?;
            mk_eq_trans_result(sym(d), &e1, e2, h1, &r2, cd1)
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpImpl e₁` (`@[export lean_sym_simp]`): `pre`, then (unless it is final) the structural
/// step and `post`, each non-final step simplified again and chained by `Eq.trans`; cached by
/// `e₁`'s address (persistent or transient), within the step budget.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Simp.Main.0.Lean.Meta.Sym.Simp.simpImpl", symbol = "lean_sym_simp", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8], boxed)]
pub fn simp_impl(d: &mut SimpM<'_>, e1: Expr) -> Res<SResult> {
    with_inc_rec_depth(d, |d| {
        let num_steps = d.inner().with_state(|st| st.num_steps().clone());
        let max_steps = get_config(d)?.max_steps().clone();
        if num_steps >= max_steps {
            return throw_error(
                d,
                crate::m!("`simp` failed: maximum number of steps exceeded"),
            );
        }
        let key = ExprPtr::mk(e1.clone());
        if let Some(r) = d
            .inner()
            .with_state(|st| Cache::cast_ref(st.persistent_cache()).find(&key).cloned())
        {
            trace_cache_hit(d, "persistent cache hit: ", &e1)?;
            return Ok(r);
        }
        if let Some(r) = d
            .inner()
            .with_state(|st| Cache::cast_ref(st.transient_cache()).find(&key).cloned())
        {
            trace_cache_hit(d, "transient cache hit: ", &e1)?;
            return Ok(r);
        }
        let num_steps = num_steps.add(&Nat::small(1));
        if num_steps.modulo(&Nat::small(1000)).is_zero() {
            core(d).check_system("simp")?;
        }
        d.inner_mut()
            .state()
            .update(|st| st.with_num_steps(num_steps));
        let r1 = pre(d, e1.clone())?;
        match r1.view() {
            ResultView::Rfl { done: true, .. } | ResultView::Step { done: true, .. } => {
                Ok(cache_result(d, &e1, r1.clone()))
            }
            ResultView::Step {
                e_prime: e2,
                proof: h1,
                done: false,
                context_dependent: cd1,
            } => {
                let (e2, h1) = (e2.clone(), h1.clone());
                let r2 = simp(d, e2.clone())?;
                let r = mk_eq_trans_result(sym(d), &e1, e2, h1, &r2, cd1)?;
                Ok(cache_result(d, &e1, r))
            }
            ResultView::Rfl {
                done: false,
                context_dependent: cd1,
            } => {
                let r2 = simp_step_then_post(d, e1.clone())?;
                let r2 = if cd1 && !result_is_context_dependent(&r2) {
                    result_with_context_dependent(r2)
                } else {
                    r2
                };
                match r2.view() {
                    ResultView::Rfl { .. } | ResultView::Step { done: true, .. } => {
                        Ok(cache_result(d, &e1, r2.clone()))
                    }
                    ResultView::Step {
                        e_prime: e2,
                        proof: h1,
                        done: false,
                        context_dependent: cd2,
                    } => {
                        let (e2, h1) = (e2.clone(), h1.clone());
                        let r3 = simp(d, e2.clone())?;
                        let r = mk_eq_trans_result(sym(d), &e1, e2, h1, &r3, cd2)?;
                        Ok(cache_result(d, &e1, r))
                    }
                    ResultView::_Phantom(..) => unreachable!(),
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `trace[sym.simp.debug.cache] "<msg>{e}"`.
fn trace_cache_hit(d: &mut SimpM<'_>, msg: &str, e: &Expr) -> Res<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(core(d), SIMP_DEBUG_CACHE.get()) {
        let md = crate::m!(msg.to_string(), e.clone());
        crate::core::rt::trace::add_trace(
            crate::sym::simp::simp_m::meta(d),
            SIMP_DEBUG_CACHE.get(),
            md,
        )?;
    }
    Ok(())
}

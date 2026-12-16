//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Main.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the structural simplifier's main loop (`simpImpl`, the
//! `lean_sym_simp` export behind `simp`) and its structural step (`simpStep`).
//!
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::alpha_share_builder::mk_mdata_s;
use crate::infer_type::mk_eq_refl;
use crate::name;
use crate::simp::result::mk_eq_trans_result;
use crate::simp::simp_m::{
    Cache, Res, cache_result, core, get_config, mk_rfl_result_cd, post, pre,
    result_is_context_dependent, result_with_context_dependent, simp, sym, throw_error,
    with_inc_rec_depth,
};
use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Value};
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::views::ExprExt;

name! {
    OF_NAT = "OfNat.ofNat",
    OF_SCIENTIFIC = "OfScientific.ofScientific",
    SIMP_DEBUG_CACHE = "sym.simp.debug.cache",
}

/// `e.isRawNatLit`.
fn is_raw_nat_lit(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. }))
}

/// `e.getArg! i` (`default` after the panic).
fn get_arg_bang(e: &Expr, i: usize) -> Expr {
    let args = e.get_app_args();
    match args.get(i) {
        Some(a) => a.clone(),
        None => {
            crate::sym_m::lean_panic("Error: index out of bounds");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `isLitApp e`: a numeral application whose arguments are not visited (`OfNat.ofNat _ n _`,
/// `Char.ofNat n`, `OfScientific.ofScientific _ _ m _ e` with raw literals).
pub fn is_lit_app(e: &Expr) -> bool {
    (slean_data::vocab::expr::is_app_of_arity(e, OF_NAT.get(), Nat::small(3))
        && is_raw_nat_lit(&get_arg_bang(e, 1)))
        || slean_data::vocab::expr::is_char_lit(e)
        || (slean_data::vocab::expr::is_app_of_arity(e, OF_SCIENTIFIC.get(), Nat::small(5))
            && is_raw_nat_lit(&get_arg_bang(e, 2))
            && is_raw_nat_lit(&get_arg_bang(e, 4)))
}

/// `simpStep e`: the structural step, on `e`'s children.
pub fn simp_step(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    match e.view() {
        // v4.36 folds an orphan raw `Nat` literal into its numeral; v4.35 leaves every literal as it is
        // (spec 036 FR4).
        ExprView::Lit { a0 } => {
            if slean_version::if_else_ge_4_36!({ true } else { false })
                && let LiteralView::NatVal { val } = a0.view()
            {
                let lit = slean_data::vocab::expr::mk_nat_lit(val.clone());
                let e2 = crate::sym_m::share(sym(d), lit)?;
                let h = mk_eq_refl(sym(d), e2.clone())?;
                return Ok(SResult::step(e2, h, false, false));
            }
            Ok(SResult::rfl(false, false))
        }
        ExprView::Sort { .. }
        | ExprView::Bvar { .. }
        | ExprView::Const { .. }
        | ExprView::Fvar { .. } => Ok(SResult::rfl(false, false)),
        // v4.37 replaces an assigned metavariable head (spec 036 FR4).
        ExprView::Mvar { .. } => slean_version::if_else_ge_4_37!({{
            match crate::v437::instantiate_assigned_mvar_head_s_q(sym(d), e.clone())?.get() {
                Some(e2) => {
                    let e2 = e2.clone();
                    let h = mk_eq_refl(sym(d), e2.clone())?;
                    Ok(SResult::step(e2, h, false, false))
                }
                None => Ok(SResult::rfl(false, false)),
            }
        }} else {
            Ok(SResult::rfl(false, false))
        }),
        ExprView::Proj { .. } => {
            let msg = slean_core::m!(
                "unexpected kernel projection term during simplification",
                slean_core::rt::message::indent_expr(&e),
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
        ExprView::Lam { .. } => crate::simp::lambda::simp_lambda(d, e),
        ExprView::ForallE { .. } => crate::simp::forall::simp_forall(d, e),
        ExprView::LetE { .. } => crate::simp::have::simp_let(d, e),
        ExprView::App { .. } => {
            // v4.35 visits a numeral application's arguments too (spec 036 FR4).
            if slean_version::if_else_ge_4_36!({ is_lit_app(&e) } else { false }) {
                Ok(SResult::rfl(false, false))
            } else {
                crate::simp::app::simp_app_args(d, &e)
            }
        }
        ExprView::_Phantom(..) => unreachable!(),
    }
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
pub fn simp_impl(d: &mut SimpM<'_>, e1: Expr) -> Res<SResult> {
    with_inc_rec_depth(d, |d| {
        let num_steps = d.inner().with_state(|st| st.num_steps().clone());
        let max_steps = get_config(d)?.max_steps().clone();
        if num_steps >= max_steps {
            return throw_error(
                d,
                slean_core::m!("`simp` failed: maximum number of steps exceeded"),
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
    if slean_core::rt::trace::is_tracing_enabled_for(core(d), SIMP_DEBUG_CACHE.get()) {
        let md = slean_core::m!(msg.to_string(), e.clone());
        slean_core::rt::trace::add_trace(crate::simp::simp_m::meta(d), SIMP_DEBUG_CACHE.get(), md)?;
    }
    Ok(())
}

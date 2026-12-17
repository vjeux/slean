//! Port of `shortCircuitPass`'s body from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/ShortCircuit.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the hypotheses simplified with `shortCircuitProc` as the post-procedure. The
//! compiled pass passes the default simproc closure (`fun _ => return .rfl`, the `pre` of
//! `{ post := shortCircuitProc }`) to its body (`shortCircuitPass._lam_1`).

use crate::sym::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{PreProcessM, SimpFamily};

type Res<T> = Result<T, Exception>;

/// `{ post := shortCircuitProc }`, with `pre` the default simproc closure.
fn short_circuit_methods(pre: Obj) -> Methods {
    let post = Closure::from_monadic_fn::<SimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        crate::sym::bv_decide::normalize::procs::short_circuit_proc(d, &e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    Methods::mk(pre, post.into_obj())
}

/// `shortCircuitPass.run'` with `pre` the default simproc closure.
pub fn short_circuit_run(m: &mut PreProcessM<'_>, pre: Obj) -> Res<bool> {
    let cfg = m.ctx().config().clone();
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let methods = short_circuit_methods(pre);
    let g = m.with_state(|s| target_mvar_id(s.target()));
    with_mvar_context(m, &g, |m| map_simp_hyps(m, &methods, &config))
}

/// `shortCircuitPass._lam_1 f`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_short_circuit_run(m: &mut PreProcessM<'_>, pre: Obj) -> Res<Obj> {
    Ok(Obj::boxed(short_circuit_run(m, pre)? as usize))
}

/// `shortCircuitPass._lam_0`: `Sym.Simp.Methods`' default `pre`/`post`, `fun _ => return .rfl`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass._lam_0",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn short_circuit_pass_lam_0(
    _m: &mut lean_types::monad::SimpM<'_>,
    _e: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as _};
    Ok(lean_obj::Value::into_obj(SResult::rfl(false, false)))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_shortcircuitpass_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass___lam__0___boxed" / 11;
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_shortcircuitpass_lam_1_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass___lam__1___boxed" / 13;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.ShortCircuit")] pub c_l_lean_meta_tactic_bvdecide_normalize_shortcircuitpass "Lean.Meta.Tactic.BVDecide.Normalize.shortCircuitPass" = {
        let v1170_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_shortcircuitpass_lam_0_boxed_0());
        let v1173_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_shortcircuitpass_lam_1_boxed_1(v1170_x_1.clone()));
        let v1172_x_1 = s("shortCircuitPass");
        let v1173_x_2 = f_l_lean_name_mkstr1(v1172_x_1.clone());
        ctor(0, [v1173_x_2.clone(), v1173_x_1.clone()], 0).finish()
    } }
}

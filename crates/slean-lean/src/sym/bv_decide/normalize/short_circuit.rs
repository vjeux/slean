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
pub fn entry_short_circuit_run(m: &mut PreProcessM<'_>, pre: Obj) -> Res<Obj> {
    Ok(Obj::boxed(short_circuit_run(m, pre)? as usize))
}

/// `shortCircuitPass._lam_0`: `Sym.Simp.Methods`' default `pre`/`post`, `fun _ => return .rfl`.
pub fn short_circuit_pass_lam_0(
    _m: &mut lean_types::monad::SimpM<'_>,
    _e: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as _};
    Ok(lean_obj::Value::into_obj(SResult::rfl(false, false)))
}

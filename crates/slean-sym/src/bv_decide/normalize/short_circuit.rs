//! Port of `shortCircuitPass`'s body from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/ShortCircuit.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the hypotheses simplified with `shortCircuitProc` as the post-procedure. The
//! compiled pass passes the post-procedure's closure to its body (`shortCircuitPass._lam_1`).

use crate::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as R, ResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{PreProcessM, SimpFamily};

type Res<T> = Result<T, Exception>;

/// `{ post := f }`: `Sym.Simp.Methods` with the default `pre` (`fun _ => return .rfl`).
pub(crate) fn post_methods(post: Obj) -> Methods {
    let pre =
        Closure::from_monadic_fn::<SimpFamily>(1, |_d, _args| Ok(R::rfl(false, false).into_obj()));
    Methods::mk(pre.into_obj(), post)
}

/// `shortCircuitPass.run'` with `post` the `shortCircuitProc` closure.
pub fn short_circuit_run(m: &mut PreProcessM<'_>, post: Obj) -> Res<bool> {
    let cfg = m.ctx().config().clone();
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let methods = post_methods(post);
    let g = m.with_state(|s| target_mvar_id(s.target()));
    with_mvar_context(m, &g, |m| map_simp_hyps(m, &methods, &config))
}

/// `shortCircuitPass._lam_1 f`.
pub fn entry_short_circuit_run(m: &mut PreProcessM<'_>, post: Obj) -> Res<Obj> {
    Ok(Obj::boxed(short_circuit_run(m, post)? as usize))
}

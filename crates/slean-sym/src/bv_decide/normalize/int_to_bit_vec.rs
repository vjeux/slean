//! Port of `intToBitVecPass`'s body from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/IntToBitVec.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the hypotheses simplified with the `Int`-to-`BitVec` lemmas. The compiled pass
//! passes the default simproc closure (`fun _ => return .rfl`) to its body
//! (`intToBitVecPass._lam_1`), which builds `{}` from it.

use crate::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::{Nat, Obj};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::PreProcessM;

type Res<T> = Result<T, Exception>;

/// `intToBitVecPass.run'` with `rfl` the default simproc closure.
pub fn int_to_bit_vec_run(m: &mut PreProcessM<'_>, rfl: Obj) -> Res<bool> {
    let cfg = m.ctx().config().clone();
    let g = m.with_state(|s| target_mvar_id(s.target()));
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let methods = lean_calls::lean::meta::tactic::bv_decide::normalize::int_to_bit_vec::add_int_to_bit_vec_lemmas(
        m,
        g.clone(),
        Methods::mk(rfl.clone(), rfl),
    )?;
    with_mvar_context(m, &g, |m| map_simp_hyps(m, &methods, &config))
}

/// `intToBitVecPass._lam_1 f`.
pub fn entry_int_to_bit_vec_run(m: &mut PreProcessM<'_>, rfl: Obj) -> Res<Obj> {
    Ok(Obj::boxed(int_to_bit_vec_run(m, rfl)? as usize))
}

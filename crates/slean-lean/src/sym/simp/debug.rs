//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Debug.lean` (Copyright (c) 2026 Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the debugging and test helpers that build a `Sym.simp`
//! simproc or method set from declaration names.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::simp::theorems::{mk_theorem_from_decl, theorems_insert};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::simp::simp_m::{
    Methods, MethodsApi, Result as SResult, ResultApi,
};
use lean_types::lean::meta::sym::simp::theorems::Theorems;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    /// `thms.rewrite d` as a `Simproc` (the closure the compiled `mkSimprocFor` builds).
    pap fn rewrite_pap(thms: Obj, d: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_Theorems_rewrite___boxed" / 13;
    /// `dischargeNone` as a `Discharger`.
    pap fn discharge_none_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
    /// `fun _ => return .rfl`, `Methods.pre`'s default.
    pap fn rfl_simproc_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_mkMethods___lam__0___boxed" / 11;
}

/// `mkSimprocFor declNames d`: the simproc rewriting with the declarations' theorems, `d`
/// discharging their hypotheses.
pub fn mk_simproc_for(m: &mut MetaM<'_>, decl_names: &LArray<Name>, d: Obj) -> Res<Obj> {
    let mut thms: Theorems =
        crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
            .get()
            .clone();
    for decl_name in decl_names.iter() {
        thms = theorems_insert(thms, mk_theorem_from_decl(m, decl_name)?);
    }
    Ok(rewrite_pap(thms.into_obj(), d).into_obj())
}

/// `mkMethods declNames`: `{ post := ← mkSimprocFor declNames }` (`pre` its default, `dischargeNone`
/// the discharger).
pub fn mk_methods(m: &mut MetaM<'_>, decl_names: &LArray<Name>) -> Res<Methods> {
    let post = mk_simproc_for(m, decl_names, discharge_none_pap().into_obj())?;
    Ok(Methods::mk(rfl_simproc_pap().into_obj(), post))
}

/// `mkSimprocFor declNames d`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkSimprocFor", boxed)]
pub fn entry_mk_simproc_for(m: &mut MetaM<'_>, decl_names: &LArray<Name>, d: Obj) -> Res<Obj> {
    mk_simproc_for(m, decl_names, d)
}

/// `mkMethods declNames`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkMethods", boxed)]
pub fn entry_mk_methods(m: &mut MetaM<'_>, decl_names: &LArray<Name>) -> Res<Methods> {
    mk_methods(m, decl_names)
}

/// `mkMethods._lam_0 e`: `return .rfl` (the default `pre`), as the `SimpM` action's result.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Sym.mkMethods._lam_0", world, boxed)]
pub fn entry_mk_methods_lam_0(
    _e: &Obj,
    _y0: &Obj,
    _y1: &Obj,
    _y2: &Obj,
    _y3: &Obj,
    _y4: &Obj,
    _y5: &Obj,
    _y6: &Obj,
    _y7: &Obj,
    _y8: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(SResult::rfl(false, false).into_obj()))
}

/// `simpGoalUsing declNames mvarId`: in a fresh `SymM` run, the goal (after `preprocessMVar`)
/// simplified with the declarations' theorems (`simpGoal` at the default configuration); `none`
/// when it is closed.
pub fn simp_goal_using(
    m: &mut MetaM<'_>,
    decl_names: &LArray<Name>,
    mvar_id: lean_types::lean::expr::MVarId,
) -> Res<Option<lean_types::lean::expr::MVarId>> {
    use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi};
    crate::sym::sym_m::sym_m_run(m, |s| {
        let methods = mk_methods(s.inner_mut(), decl_names)?;
        let mvar_id = crate::sym::util::preprocess_mvar(s, mvar_id)?;
        let config = Config::mk(lean_obj::Nat::from_u64(100_000), lean_obj::Nat::from_u64(2));
        let r = crate::sym::simp::goal::simp_goal(s, &mvar_id, &methods, config)?;
        let o = crate::sym::simp::goal::simp_goal_result_to_option(s.inner_mut().inner_mut(), &r)?;
        Ok(o.get().cloned())
    })
}

/// `simpGoalUsing declNames mvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.simpGoalUsing", boxed)]
pub fn entry_simp_goal_using(
    m: &mut MetaM<'_>,
    decl_names: LArray<Name>,
    mvar_id: lean_types::lean::expr::MVarId,
) -> Res<lean_types::Option<lean_types::lean::expr::MVarId>> {
    simp_goal_using(m, &decl_names, mvar_id).map(lean_types::Option::from_option)
}

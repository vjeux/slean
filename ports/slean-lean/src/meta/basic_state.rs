//! Port of part of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the state helpers of `MetaM` (the cache and its parts,
//! the diagnostics counters, the postponed universe constraints), the cache keys and the
//! configuration keys.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::CoreOps as _;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::basic::{
    Cache, CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, Diagnostics, DiagnosticsApi as _,
    InfoCacheKey, InfoCacheKeyApi as _, PostponedEntry, State, StateApi as _,
};
use lean_types::prelude::*;
use slean_meta_arena::Counted;
use slean_rt::containers::PersistentHashMapExt as _;

type Counter = PersistentHashMap<Name, Nat>;

/// `(← read).configKey` (`Context.configKey`: the keyed configuration's key).
fn config_key(m: &MetaM<'_>) -> u64 {
    m.ctx().keyed_config().key()
}

/// `modifyCache f`.
pub fn modify_cache(m: &mut MetaM<'_>, f: impl FnOnce(Cache) -> Cache) {
    m.state().update(|s: State| s.update_cache(f));
}

/// `resetSynthInstanceCache`: the environment's cached synthesis results go, then the cache's.
pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) {
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .synth_instance()
        .clone();
    modify_cache(m, |c| c.with_synth_instance(empty));
}

/// `modifyDiag f`: only when diagnostics are enabled.
pub fn modify_diag(m: &mut MetaM<'_>, f: impl FnOnce(Diagnostics) -> Diagnostics) {
    if !m.inner().is_diagnostics_enabled() {
        return;
    }
    m.state().update(|s: State| s.update_diag(f));
}

/// `counter.insert declName (counter.find? declName + 1, or 1)`.
fn bump(counter: &Obj, decl_name: Name) -> Obj {
    let c: Counter = Value::from_obj(counter.clone());
    let n = match c.find(&decl_name) {
        Some(n) => n.add(&Nat::small(1)),
        None => Nat::small(1),
    };
    c.insert(decl_name, n).into_obj()
}

/// `recordUnfold declName`.
pub fn record_unfold(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.unfold_counter(), decl_name);
        d.with_unfold_counter(c)
    });
}

/// `recordUnfoldAxiom declName`.
pub fn record_unfold_axiom(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.unfold_axiom_counter(), decl_name);
        d.with_unfold_axiom_counter(c)
    });
}

/// `recordDefEqHeuristic declName`.
fn record_def_eq_heuristic(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.heuristic_counter(), decl_name);
        d.with_heuristic_counter(c)
    });
}

/// Adds what a native question counted to Meta's counters.
pub(crate) fn record_counts(m: &mut MetaM<'_>, counts: Vec<(Counted, Name, u64)>) {
    for (what, n, count) in counts {
        for _ in 0..count {
            match what {
                Counted::Unfold => record_unfold(m, n.clone()),
                Counted::DefEqHeuristic => record_def_eq_heuristic(m, n.clone()),
            }
        }
    }
}

/// `recordSynthPendingFailure ty`: with diagnostics on, the type's message (with its full context,
/// since type class resolution changes metavariable and local contexts) recorded once. `shown` is
/// what the message prints: `ty`, or for a failure the native engine met, `ty` as the search's
/// metavariable context instantiated it then (spec 023 FR105).
pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr, shown: &Expr) -> MetaResult<()> {
    use lean_types::lean::message::MessageData;
    if !m.inner().is_diagnostics_enabled() {
        return Ok(());
    }
    let failures: PersistentHashMap<Expr, MessageData> = {
        use lean_types::lean::meta::basic::StateApi as _;
        let d = m.state().diag().clone();
        Value::from_obj(d.synth_pending_failures().clone())
    };
    if failures.contains(&ty) {
        return Ok(());
    }
    let msg = crate::core::rt::trace::TraceM::add_message_context(
        m,
        crate::m!(crate::core::rt::message::of_expr(shown)),
    )?;
    modify_diag(m, |d| {
        let f: PersistentHashMap<Expr, MessageData> =
            Value::from_obj(d.synth_pending_failures().clone());
        d.with_synth_pending_failures(f.insert(ty, msg).into_obj())
    });
    Ok(())
}

/// `recordInstance declName`.
pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.instance_counter(), decl_name);
        d.with_instance_counter(c)
    });
}

/// `setPostponed postponed`.
pub fn set_postponed(m: &mut MetaM<'_>, postponed: PersistentArray<PostponedEntry>) {
    m.state().update(|s: State| s.with_postponed(postponed));
}

/// `mkInfoCacheKey expr nargs?`.
pub fn mk_info_cache_key(
    m: &MetaM<'_>,
    expr: Expr,
    nargs_q: lean_types::Option<Nat>,
) -> InfoCacheKey {
    InfoCacheKey::mk(config_key(m), expr, nargs_q)
}

// ---------------------------------------------------------------------------------------------
// Saved states

use lean_types::lean::meta::basic::SavedState;

/// `saveState`: `{ core := ← Core.saveState, meta := ← get }`.
pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<SavedState> {
    let core = crate::env::core_m_ops::save_state(m.core_mut())?;
    let meta = m.with_state(|s: &State| s.clone());
    Ok(SavedState::mk(core, meta))
}

/// `SavedState.restore b`: the core state, then the metavariable context, zeta-delta set and
/// postponed constraints. The cache stays.
pub fn saved_state_restore(m: &mut MetaM<'_>, b: &SavedState) -> MetaResult<()> {
    crate::env::core_m_ops::saved_state_restore(m.core_mut(), b.core())?;
    let bm = b.meta().clone();
    m.state().update(|s: State| {
        s.with_mctx(bm.mctx().clone())
            .with_zeta_delta_f_var_ids(bm.zeta_delta_f_var_ids().clone())
            .with_postponed(bm.postponed().clone())
    });
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Configuration keys

use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::basic::{Config, ConfigWithKey};

/// `Config.toKey c`: the configuration's flags packed into a `UInt64`.
pub fn config_to_key(c: &Config) -> u64 {
    let b = |v: bool| v as u64;
    let key = (c.transparency() as u64)
        | (b(c.fo_approx()) << 3)
        | (b(c.ctx_approx()) << 4)
        | (b(c.quasi_pattern_approx()) << 5)
        | (b(c.const_approx()) << 6)
        | (b(c.is_def_eq_stuck_ex()) << 7)
        | (b(c.unification_hints()) << 8)
        | (b(c.proof_irrelevance()) << 9)
        | (b(c.assign_synthetic_opaque()) << 10)
        | (b(c.offset_cnstrs()) << 11)
        | (b(c.iota()) << 12)
        | (b(c.beta()) << 13)
        | (b(c.zeta()) << 14)
        | (b(c.zeta_delta()) << 15)
        | (b(c.univ_approx()) << 16)
        | ((c.eta_struct() as u64) << 17)
        | ((c.proj() as u64) << 19)
        | (b(c.zeta_have()) << 21)
        | (b(c.zeta_unused()) << 22)
        | b(c.can_unfold_predicate_config()) << 23;
    // v4.37's `stringLitToCtor` (Lean/Meta/Basic.lean:248 there).
    key
}

/// `c.setTransparency transparency` on a keyed configuration: the low three bits of the key.
pub fn config_with_key_set_transparency(
    transparency: TransparencyMode,
    c: &ConfigWithKey,
) -> ConfigWithKey {
    ConfigWithKey::mk(
        c.config().clone().with_transparency(transparency),
        ((c.key() >> 3) << 3) | transparency as u64,
    )
}

/// The compiled entries.
pub mod exports {

    pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<()> {
        super::record_synth_pending_failure(m, ty.clone(), &ty)
    }

    #[lean_obj::lean_export("Lean.Meta.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<SavedState> {
        super::save_state(m)
    }
    #[lean_obj::lean_export("Lean.Meta.SavedState.restore", boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn saved_state_restore(m: &mut MetaM<'_>, b: &SavedState) -> MetaResult<()> {
        super::saved_state_restore(m, b)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.Config.toKey", boxed)]
    pub fn config_to_key(c: &Config) -> u64 {
        super::config_to_key(c)
    }
    /// `{ config := c }`, the key its default `c.toKey`.
    #[lean_obj::lean_export("Lean.Meta.Config.toConfigWithKey")]
    pub fn config_to_config_with_key(c: Config) -> ConfigWithKey {
        let k = super::config_to_key(&c);
        ConfigWithKey::mk(c, k)
    }
    #[lean_obj::lean_export("Lean.Meta.ConfigWithKey.setTransparency", boxed, repr(x0 = u8))]
    pub fn config_with_key_set_transparency(
        transparency: TransparencyMode,
        c: ConfigWithKey,
    ) -> ConfigWithKey {
        super::config_with_key_set_transparency(transparency, &c)
    }
    #[lean_obj::lean_export("Lean.Meta.Context.config", boxed)]
    pub fn context_config(c: &lean_types::lean::meta::basic::Context) -> Config {
        c.keyed_config().config().clone()
    }
    pub fn param_info_is_implicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::Implicit
    }
    #[lean_obj::lean_export("Lean.Meta.ParamInfo.isInstImplicit", boxed)]
    pub fn param_info_is_inst_implicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::InstImplicit
    }
    #[lean_obj::lean_export("Lean.Meta.ParamInfo.isExplicit", boxed)]
    pub fn param_info_is_explicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::Default
    }
    #[lean_obj::lean_export("Lean.Meta.AbstractMVarsResult.numMVars", boxed)]
    pub fn abstract_mvars_result_num_mvars(
        r: &lean_types::lean::meta::basic::AbstractMVarsResult,
    ) -> Nat {
        use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
        Nat::from_u64(r.mvars().len() as u64)
    }
    use super::*;

    fn apply(f: &Obj, x: Obj) -> Obj {
        Closure::from_obj(f.clone()).into_apply(vec![x])
    }

    pub fn modify_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| Cache::from_obj(apply(&f, c.into_obj())));
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.resetSynthInstanceCache", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_synth_instance_cache(m);
        Ok(())
    }
    pub fn record_unfold(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_unfold(m, decl_name);
        Ok(())
    }
    pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_instance(m, decl_name);
        Ok(())
    }
    pub fn set_postponed(
        m: &mut MetaM<'_>,
        postponed: PersistentArray<PostponedEntry>,
    ) -> MetaResult<()> {
        super::set_postponed(m, postponed);
        Ok(())
    }
}

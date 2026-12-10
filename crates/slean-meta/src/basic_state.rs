//! Port of part of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the state helpers of `MetaM` (the cache and its parts,
//! the diagnostics counters, the postponed universe constraints) and the cache keys.

#![forbid(unsafe_code)]

use crate::basic::MetaM;
use crate::imports::MetaResult;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::basic::{
    Cache, CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, DefEqCacheKey,
    DefEqCacheKeyApi as _, Diagnostics, DiagnosticsApi as _, ExprConfigCacheKey,
    ExprConfigCacheKeyApi as _, InfoCacheKey, InfoCacheKeyApi as _, PostponedEntry, State,
    StateApi as _,
};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps as _;

type Counter = PersistentHashMap<Name, Nat>;

/// `(← read).configKey` (`Context.configKey`: the keyed configuration's key).
fn config_key(m: &MetaM<'_>) -> u64 {
    m.ctx().keyed_config().key()
}

/// `{}` at any `PersistentHashMap` (the empty map does not depend on its key type).
fn empty_phash_map() -> Obj {
    Counter::empty().into_obj()
}

/// `modifyCache f`.
pub fn modify_cache(m: &mut MetaM<'_>, f: impl FnOnce(Cache) -> Cache) {
    m.state().update(|s: State| {
        let c = s.cache().clone();
        s.with_cache(f(c))
    });
}

/// `resetCache`: `modifyCache fun _ => {}`.
pub fn reset_cache(m: &mut MetaM<'_>) {
    let empty = lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    modify_cache(m, |_| empty);
}

/// `modifyDefEqPermCache fun _ => {}` (`resetDefEqPermCaches`).
pub fn reset_def_eq_perm_caches(m: &mut MetaM<'_>) {
    modify_cache(m, |c| {
        c.with_def_eq_perm(Value::from_obj(empty_phash_map()))
    });
}

/// `resetSynthInstanceCache`: the environment's cached synthesis results go, then the cache's.
pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    m.inner_mut().state().update(|s| {
        let env = lean_types::lean::core_m::StateApi::env(&s)
            .clone()
            .with_synth_cache_raw_q(lean_types::Option::none());
        s.with_env(env)
    });
    modify_cache(m, |c| {
        c.with_synth_instance(Value::from_obj(empty_phash_map()))
    });
}

/// `modifyDiag f`: only when diagnostics are enabled.
pub fn modify_diag(m: &mut MetaM<'_>, f: impl FnOnce(Diagnostics) -> Diagnostics) {
    if !m.inner().is_diagnostics_enabled() {
        return;
    }
    m.state().update(|s: State| {
        let d = s.diag().clone();
        s.with_diag(f(d))
    });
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

/// `resetUnfoldAxiom`.
pub fn reset_unfold_axiom(m: &mut MetaM<'_>) {
    modify_diag(m, |d| {
        d.with_unfold_axiom_counter(Counter::empty().into_obj())
    });
}

/// `recordDefEqHeuristic declName`.
pub fn record_def_eq_heuristic(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.heuristic_counter(), decl_name);
        d.with_heuristic_counter(c)
    });
}

/// `recordInstance declName`.
pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.instance_counter(), decl_name);
        d.with_instance_counter(c)
    });
}

/// `getPostponed`.
pub fn get_postponed(m: &MetaM<'_>) -> PersistentArray<PostponedEntry> {
    m.with_state(|s: &State| s.postponed().clone())
}

/// `setPostponed postponed`.
pub fn set_postponed(m: &mut MetaM<'_>, postponed: PersistentArray<PostponedEntry>) {
    m.state().update(|s: State| s.with_postponed(postponed));
}

/// `mkExprConfigCacheKey expr`.
pub fn mk_expr_config_cache_key(m: &MetaM<'_>, expr: Expr) -> ExprConfigCacheKey {
    ExprConfigCacheKey::mk(expr, config_key(m))
}

/// `mkDefEqCacheKey lhs rhs`: the pair ordered by `Expr.quickLt`.
pub fn mk_def_eq_cache_key(m: &MetaM<'_>, lhs: Expr, rhs: Expr) -> DefEqCacheKey {
    let key = config_key(m);
    if lean_calls::lean::expr::quick_lt(&lhs, &rhs) {
        DefEqCacheKey::mk(lhs, rhs, key)
    } else {
        DefEqCacheKey::mk(rhs, lhs, key)
    }
}

/// `mkInfoCacheKey expr nargs?`.
pub fn mk_info_cache_key(
    m: &MetaM<'_>,
    expr: Expr,
    nargs_q: lean_types::Option<Nat>,
) -> InfoCacheKey {
    InfoCacheKey::mk(config_key(m), expr, nargs_q)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    fn apply(f: &Obj, x: Obj) -> Obj {
        Closure::from_obj(f.clone()).apply(vec![x])
    }

    pub fn modify_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| Cache::from_obj(apply(&f, c.into_obj())));
        Ok(())
    }
    pub fn reset_cache(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_cache(m);
        Ok(())
    }
    pub fn modify_infer_type_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| {
            let ic = c.infer_type().clone();
            c.with_infer_type(Value::from_obj(apply(&f, ic.into_obj())))
        });
        Ok(())
    }
    pub fn modify_def_eq_transient_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| {
            let t = c.def_eq_trans().clone();
            c.with_def_eq_trans(Value::from_obj(apply(&f, t.into_obj())))
        });
        Ok(())
    }
    pub fn modify_def_eq_perm_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| {
            let p = c.def_eq_perm().clone();
            c.with_def_eq_perm(Value::from_obj(apply(&f, p.into_obj())))
        });
        Ok(())
    }
    pub fn reset_def_eq_perm_caches(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_def_eq_perm_caches(m);
        Ok(())
    }
    pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_synth_instance_cache(m);
        Ok(())
    }
    pub fn modify_diag(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_diag(m, |d| Diagnostics::from_obj(apply(&f, d.into_obj())));
        Ok(())
    }
    pub fn record_unfold(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_unfold(m, decl_name);
        Ok(())
    }
    pub fn record_unfold_axiom(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_unfold_axiom(m, decl_name);
        Ok(())
    }
    pub fn reset_unfold_axiom(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_unfold_axiom(m);
        Ok(())
    }
    pub fn record_def_eq_heuristic(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_def_eq_heuristic(m, decl_name);
        Ok(())
    }
    pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_instance(m, decl_name);
        Ok(())
    }
    pub fn get_postponed(m: &mut MetaM<'_>) -> MetaResult<PersistentArray<PostponedEntry>> {
        Ok(super::get_postponed(m))
    }
    pub fn set_postponed(
        m: &mut MetaM<'_>,
        postponed: PersistentArray<PostponedEntry>,
    ) -> MetaResult<()> {
        super::set_postponed(m, postponed);
        Ok(())
    }
    pub fn modify_postponed(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        let p = super::get_postponed(m);
        super::set_postponed(m, Value::from_obj(apply(&f, p.into_obj())));
        Ok(())
    }
    pub fn mk_expr_config_cache_key(
        m: &mut MetaM<'_>,
        expr: Expr,
    ) -> MetaResult<ExprConfigCacheKey> {
        Ok(super::mk_expr_config_cache_key(m, expr))
    }
    pub fn mk_def_eq_cache_key(
        m: &mut MetaM<'_>,
        lhs: Expr,
        rhs: Expr,
    ) -> MetaResult<DefEqCacheKey> {
        Ok(super::mk_def_eq_cache_key(m, lhs, rhs))
    }
    pub fn mk_info_cache_key(
        m: &mut MetaM<'_>,
        expr: Expr,
        nargs_q: lean_types::Option<Nat>,
    ) -> MetaResult<InfoCacheKey> {
        Ok(super::mk_info_cache_key(m, expr, nargs_q))
    }
}

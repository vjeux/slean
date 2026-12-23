//! The entries of `src/Lean/Meta/SynthInstance.lean` (Lean v4.36.0, Leonardo de Moura and Daniel
//! Selsam, Apache 2.0), and Meta's cache of type class resolution. A query is prepared, looked up,
//! searched for and its answer applied in one place, `slean-meta-arena`'s `synth` (spec 023 FR83): each
//! entry here is a question to it.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::{self as lean, MetaResult};
use lean_obj::except::catch_internal_id;

use crate::core::rt::trace::{option_trace_result, with_trace_node};
use crate::meta::imports::{AbstractMVarsResult, PreprocessKind};
#[allow(unused_imports)]
use lean_obj::except::{LeanException, try_catch, try_catch_runtime};
use lean_types::lean::meta::basic::SynthInstanceCacheKey;

use lean_types::lean::meta::basic::SynthInstanceCacheEntry;

use crate::core::rt::core_m::{CoreM, CoreOps};
use crate::core::rt::imports as core_lean;
use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::trace::TraceM;
use crate::core::rt::views::*;
use crate::m;

names! {
    pub(crate) C_SYNTH = "Meta.synthInstance";
    pub(crate) C_CACHE = "Meta.synthInstance.cache";
    pub(crate) C_SYNTH_PENDING = "Meta.synthPending";
}

/// `SynthInstance.getMaxHeartbeats opts`: `synthInstance.maxHeartbeats.get opts * 1000`.
pub fn get_max_heartbeats(opts: &Options) -> Nat {
    let v = crate::core::rt::options::nat_of(opts, lean::synth_instance_max_heartbeats_option());
    v.mul(&Nat::small(1000))
}

/// `throwError msg` in `MetaM`.
pub fn throw_error<T>(m: &mut MetaM<'_>, msg: MessageData) -> MetaResult<T> {
    let r = m.inner().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

// ---------------------------------------------------------------------------------------------
// The entry points: `synthInstanceCore?` (preprocessing, the cache with its recorded
// dependencies, the search) and its wrappers. The cache helpers run Lean's compiled code.

/// The raw lookup of `getRecordedOption` (Lean/CoreM.lean), with its `recordOptionAccess`.
pub(crate) fn get_recorded_option_raw(
    c: &mut CoreM<'_>,
    name: &Name,
) -> MetaResult<lean_types::Option<DataValue>> {
    let raw = core_lean::options_find(c.options(), name);
    lean::record_option_access(c, name.clone(), &raw)?;
    Ok(raw)
}

/// `synthInstanceCore? type maxResultSize?`: one question to the arena, in the trace node of its own that
/// it has here, whose time `trace.profiler` shows.
pub fn synth_instance_core(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Option<Expr>> {
    let max_result_size = max_result_size.map(|n| n.saturating_usize());
    with_trace_node(
        m,
        C_SYNTH.get(),
        option_trace_result,
        |m, _| Ok(m!(m.instantiate_mvars(ty.clone()))),
        |m| crate::meta::arena::synth_instance(m, &ty, max_result_size),
        true,
        "",
    )
}

/// `synthInstance? type maxResultSize?`: under `profileitM Exception "typeclass inference"`
/// (decl `type.getAppFn.constName?.getD .anonymous`) when the profiler is on.
pub fn synth_instance_opt(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Option<Expr>> {
    let opts = m.options().clone();
    if !lean::get_profiler(&opts) {
        return synth_instance_core(m, ty, max_result_size);
    }
    let decl = ty
        .get_app_fn()
        .const_name()
        .cloned()
        .unwrap_or_else(Name::anonymous);
    lean::profileit_meta(m, "typeclass inference", &opts, decl, move |m| {
        synth_instance_core(m, ty.clone(), max_result_size.clone())
    })
}

/// `catchInternalId isDefEqStuckExceptionId x h`.
fn catch_def_eq_stuck<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    h: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let id = lean::is_def_eq_stuck_exception_id();
    catch_internal_id(m, id, x, |m, _| h(m))
}

/// `trySynthInstance type maxResultSize?`: `some r`, `none`, or `undef` when stuck.
pub fn try_synth_instance(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<crate::meta::basic::LOption<Expr>> {
    use crate::meta::basic::LOption;
    catch_def_eq_stuck(
        m,
        |m| {
            Ok(match synth_instance_opt(m, ty, max_result_size)? {
                Some(e) => LOption::Some(e),
                None => LOption::None,
            })
        },
        |_| Ok(LOption::Undef),
    )
}

/// `throwFailedToSynthesize type`.
pub fn throw_failed_to_synthesize<T>(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<T> {
    let diag = lean::use_diagnostic_msg();
    throw_error(m, m!("failed to synthesize", indent_expr(ty), diag))
}

/// `synthInstance type maxResultSize?`.
pub fn synth_instance(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Expr> {
    catch_def_eq_stuck(
        m,
        |m| match synth_instance_opt(m, ty.clone(), max_result_size)? {
            Some(e) => Ok(e),
            None => throw_failed_to_synthesize(m, &ty),
        },
        |m| throw_failed_to_synthesize(m, &ty),
    )
}

/// `Core.withOptionsUnrestricted f x` seen from `MetaM`.
pub fn with_options_unrestricted_meta<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(Options) -> Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R,
) -> R {
    let options = f(m.options().clone());
    let flags = core_lean::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if core_lean::kernel_is_diagnostics_enabled(&m.env()) != diag {
        m.inner_mut()
            .modify_env(|env| core_lean::kernel_enable_diag(env, diag));
    }
    let max_rec_depth = crate::core::rt::options::max_rec_depth(&options);
    let ctx = m.inner().ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(max_rec_depth);
    let cctx = lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags);
    m.with_inner(|c| c.rebind(&cctx), |m| k(m))
}

/// `synthPendingImp mvarId`: a pending instance-implicit metavariable synthesized by type class
/// resolution, under `maxSynthPendingDepth`.
pub fn synth_pending(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
    crate::meta::arena::synth_pending_native(m, &Expr::mvar(mvar_id))
}

/// The ported entry points with the signatures of their compiled declarations, for the generated
/// exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `SynthInstance.getInstances type`: the global and local instances that may unify with `type`,
    /// tried last first.
    pub fn get_instances(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<LArray<lean_types::lean::meta::synth_instance::Instance>> {
        crate::meta::arena::get_instances(m, &ty)
    }

    use super::*;
    use lean_types::lean::data::l_option::LOption as LeanLOption;

    /// `synthInstance? type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstance?", boxed)]
    pub fn synth_instance_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        synth_instance_opt(m, ty, max_result_size.get().cloned())
            .map(lean_types::Option::from_option)
    }

    /// `trySynthInstance type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.trySynthInstance", boxed)]
    pub fn try_synth_instance(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<LeanLOption<Expr>> {
        use crate::meta::basic::LOption;
        Ok(
            match super::try_synth_instance(m, ty, max_result_size.get().cloned())? {
                LOption::None => LeanLOption::none(),
                LOption::Undef => LeanLOption::undef(),
                LOption::Some(e) => LeanLOption::some(e),
            },
        )
    }

    /// `synthInstance type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstance", boxed)]
    pub fn synth_instance(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<Expr> {
        super::synth_instance(m, ty, max_result_size.get().cloned())
    }

    /// `synthPendingImp mvarId` (`@[export lean_synth_pending]`).
    #[lean_obj::lean_export("_private.Lean.Meta.SynthInstance.0.Lean.Meta.synthPendingImp", symbol = "lean_synth_pending", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn synth_pending_imp(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        super::synth_pending(m, mvar_id)
    }
}

// ---------------------------------------------------------------------------------------------
// Meta's cache (`SynthInstanceCache`): which entry holds, and the ones an answer makes.

pub mod cache {
    use super::*;
    use lean_obj::closure::Closure;
    use slean_rt::containers::PersistentHashMapExt;

    use lean_types::lean::core_m::RecordedDeps;

    /// `o.find? n == o'.find? n` on options (`DataValue`'s `BEq`).
    fn same_option(a: &Options, b: &Options, n: &Name) -> bool {
        let x = crate::data::data::options::find_q(a, n);
        let y = crate::data::data::options::find_q(b, n);
        match (x.get(), y.get()) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                let beq = Closure::from_obj(
                    crate::lean_globals::lean::data::kv_map::INST_B_EQ_DATA_VALUE
                        .get()
                        .clone()
                        .into_obj(),
                );
                let r = beq.into_apply2(x.clone().into_obj(), y.clone().into_obj());
                r.unbox() == Some(1)
            }
            _ => false,
        }
    }

    /// `validOptionAccesses opts log`.
    fn valid_option_accesses(opts: &Options, log: &RecordedDeps) -> bool {
        log.options()
            .iter()
            .all(|n| same_option(opts, log.base(), n))
    }

    /// `validEnvDeps env deps`.
    fn valid_env_deps(env: &Environment, deps: &RecordedDeps) -> bool {
        (*deps.base_tracked_gen() == lean::environment_tracked_gen(env)
            && deps.base_change_log_pos() == env.decl_change_log().size())
            || (deps
                .ext_gens()
                .iter()
                .all(|d| crate::env::environment::env_ext_get_gen_at(env, d.fst()) == *d.snd())
                && crate::env::environment::check_decl_change_log(
                    env.clone(),
                    deps.base_change_log_pos(),
                    deps.base_const_gen().clone(),
                ))
    }

    pub(crate) type Cache = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        SynthInstanceCacheKey,
        List<SynthInstanceCacheEntry>,
    >;

    /// `SynthInstanceCache.insertEntry c key entry`: `entry` first, then the entries of `key` that
    /// recorded other option lookups or answers.
    pub(crate) fn insert_entry(
        c: Cache,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) -> Cache {
        c.alter(key, |entries| {
            let mut kept = vec![entry.clone()];
            if let Some(es) = entries {
                for e in es.iter() {
                    if !same_names(e.deps().options(), entry.deps().options())
                        || !same_options(e.deps().base(), entry.deps().base())
                    {
                        kept.push(e.clone());
                    }
                }
            }
            Some(List::from_vec(kept))
        })
    }

    fn same_names(a: &LArray<Name>, b: &LArray<Name>) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
    }

    /// `a == b` on options (`instBEqOptions`).
    fn same_options(a: &Options, b: &Options) -> bool {
        let beq = Closure::from_obj(
            crate::lean_globals::lean::data::options::INST_B_EQ
                .get()
                .clone()
                .into_obj(),
        );
        beq.into_apply2(a.clone().into_obj(), b.clone().into_obj())
            .unbox()
            == Some(1)
    }

    /// `modifyThe Core.State fun s => { s with env := s.env.setSynthCache (…insertEntry …) }`.
    pub(crate) fn insert_persistent(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) {
        m.inner_mut().state().update(|s| {
            let env = s.env().clone();
            let c = crate::meta::cache_keys::exports::environment_synth_cache(&env);
            let env = crate::meta::cache_keys::exports::environment_set_synth_cache(
                env,
                insert_entry(c, key, entry),
            );
            s.with_env(env)
        });
    }

    /// `modifyCache fun c => { c with synthInstance := c.synthInstance.insertEntry key entry }`.
    pub(crate) fn insert_transient(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) {
        crate::meta::imports::modify_meta_cache_field(
            m,
            crate::meta::imports::CACHE_SYNTH_INSTANCE,
            |c| insert_entry(c, key, entry),
        );
    }

    /// An entry of Meta's cache, and which tier has it.
    pub(crate) struct Found {
        pub(crate) entry: SynthInstanceCacheEntry,
        pub(crate) persistent: bool,
    }

    /// `findCachedResult? key`'s entry: the one for `key` whose recorded dependencies hold in `env` and
    /// `opts`, from `transient` or else from `env`'s persistent tier.
    pub(crate) fn find_entry(
        transient: &Cache,
        env: &Environment,
        opts: &Options,
        key: &SynthInstanceCacheKey,
    ) -> Option<Found> {
        let find = |c: &Cache| -> Option<SynthInstanceCacheEntry> {
            c.find(key)?
                .iter()
                .find(|e| valid_option_accesses(opts, e.deps()) && valid_env_deps(env, e.deps()))
                .cloned()
        };
        if let Some(entry) = find(transient) {
            return Some(Found {
                entry,
                persistent: false,
            });
        }
        let env_cache = crate::meta::cache_keys::exports::environment_synth_cache(env);
        find(&env_cache).map(|entry| Found {
            entry,
            persistent: true,
        })
    }

    /// The entry as it's put back when the environment moved on since its dependencies were looked at.
    pub(crate) fn stamped(
        entry: &SynthInstanceCacheEntry,
        env: &Environment,
    ) -> Option<SynthInstanceCacheEntry> {
        let tracked = lean::environment_tracked_gen(env);
        let pos = env.decl_change_log().size().clone();
        let deps = entry.deps();
        if *deps.base_tracked_gen() == tracked && *deps.base_change_log_pos() == pos {
            return None;
        }
        let deps = deps
            .clone()
            .with_base_tracked_gen(tracked)
            .with_base_change_log_pos(pos);
        Some(entry.clone().with_deps(deps))
    }

    fn closed_abst(r: &AbstractMVarsResult) -> bool {
        r.mvars().len() == 0 && r.param_names().len() == 0
    }

    /// The entries `cacheResult` inserts from its parts: the raw key's entry (its key and
    /// `cacheValue?`), and, when the key is normalized, the normalized key's (its key and the value
    /// abstracted like it), each with whether it is persisted. A normalized query whose raw key
    /// names variables Meta never saw (the native engine's) has no raw entry.
    pub(crate) fn cache_entries_of(
        log: RecordedDeps,
        raw: Option<(
            SynthInstanceCacheKey,
            lean_types::Option<AbstractMVarsResult>,
        )>,
        norm: Option<(
            SynthInstanceCacheKey,
            lean_types::Option<AbstractMVarsResult>,
        )>,
        kind: u8,
    ) -> Vec<(SynthInstanceCacheKey, SynthInstanceCacheEntry, bool)> {
        let mut out = Vec::with_capacity(2);
        // Sorted names, and `base` restricted to them.
        let mut names: Vec<Name> = log.options().iter().cloned().collect();
        sort_quick_lt(&mut names);
        let mut base = crate::data::data::options::get_empty(Obj::boxed(0));
        for n in &names {
            if let Some(v) = crate::data::data::options::find_q(log.base(), n).get() {
                base = crate::data::data::options::insert(base, n.clone(), v.clone());
            }
        }
        let deps = log.with_options(LArray::from_vec(names)).with_base(base);
        let closed = |v: &lean_types::Option<AbstractMVarsResult>| match v.get() {
            None => true,
            Some(r) => closed_abst(r) && !r.expr().has_fvar(),
        };
        match norm {
            Some((cache_key, value)) => {
                if let Some((raw_key, raw_value)) = raw {
                    out.push((
                        raw_key,
                        SynthInstanceCacheEntry::mk(deps.clone(), raw_value),
                        false,
                    ));
                }
                if !value.get().is_some_and(|r| r.expr().has_fvar()) {
                    let persist = closed(&value);
                    out.push((cache_key, SynthInstanceCacheEntry::mk(deps, value), persist));
                }
            }
            None => {
                if let Some((cache_key, value)) = raw {
                    let persist = kind == PreprocessKind::NoMVars as u8
                        && cache_key.local_insts().len() == 0
                        && !cache_key.r#type().has_fvar()
                        && closed(&value);
                    out.push((cache_key, SynthInstanceCacheEntry::mk(deps, value), persist));
                }
            }
        }
        out
    }

    /// `names.qsort Name.quickLt`: the recorded names are distinct and `Name.quickLt` orders distinct
    /// names totally, so any sort gives Lean's order.
    fn sort_quick_lt(names: &mut [Name]) {
        names.sort_by(|a, b| {
            if crate::data::data::name::quick_lt(a, b) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::quick_lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
    }
}

/// `panicCacheHitDiffers msg` (private, `@[noinline]`, SynthInstance.lean:1197): `panic! msg` in
/// `BaseIO`, Lean's panic message at the declaration and position the compiled code names.
pub(crate) fn panic_cache_hit_differs(msg: &str) {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at _private.Lean.Meta.SynthInstance.0.Lean.Meta.panicCacheHitDiffers Lean.Meta.SynthInstance:1198:9: {msg}"
    );
    let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
        LString::new(&text),
    );
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM___lam__1" / 2;
        pap fn p_l_statet_bind_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM", module = "Lean.Meta.SynthInstance")] pub c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm "Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM" = {
        let v1132_x_1 = obj(p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_1_0());
        let v1131_x_1 = obj(p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_0_boxed_0());
        let v1130_x_1 = c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11();
        let v1131_x_2 = obj(p_l_statet_get_3(boxed(0), boxed(0), v1130_x_1.clone()));
        let v1131_x_3 = c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11();
        let v1132_x_2 = obj(p_l_statet_bind_7(boxed(0), boxed(0), v1131_x_3.clone(), boxed(0), boxed(0), v1131_x_2.clone(), v1131_x_1.clone()));
        ctor(0, [v1132_x_2.clone(), v1132_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11 "Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM._closed_11" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v1129_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v1129_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v1129_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v1129_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v1140_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v1140_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v1129_x_5 = ctor(0, [v1140_x_2.clone(), v1140_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v1129_x_5.clone(), v1129_x_4.clone(), v1129_x_3.clone(), v1129_x_2.clone(), v1129_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
}

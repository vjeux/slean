//! The calls `Lean.Meta.Basic`'s runtime and the type class port make into compiled Lean, over
//! lean-types and lean-obj's handles: thin forwarders to IR's generated `import!` glue
//! (`lean-calls`, SAFETY.md tier 2), with the conversions ported code wants. A call whose glue
//! has not landed yet stops with `todo!` naming the Lean declaration.

use lean_calls::lean as lc;
use lean_types::monad::{CoreM, MetaM, TermM};
use slean_core::rt::imports as core_lean;
use slean_core::rt::views::*;

pub use lean_types::lean::data::l_option::LOption as LeanLOption;
pub use lean_types::lean::elab::term::term_elab_m::TermSavedState;
pub use lean_types::lean::meta::basic::{
    AbstractMVarsResult, Config as MetaConfig, ConfigWithKey, Context as MetaContext,
    SavedState as MetaSavedState, SynthInstanceCacheEntry, SynthInstanceCacheKey,
};
pub use lean_types::lean::meta::instances::InstanceEntry;
pub use lean_types::lean::meta::synth_instance::{
    PreprocessKind, PreprocessResult, SynthNormContext,
};

pub type MetaResult<T> = Result<T, Exception>;

// ---------------------------------------------------------------------------------------------
// Lean.Meta.Basic and the functions MetaM's runtime calls.

/// `Lean.Meta.whnf e` (`@[extern "lean_whnf"]`).
pub fn whnf(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    lc::meta::basic::whnf(m, e)
}

/// `Lean.Meta.whnfR e`.
pub fn whnf_r(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    lc::meta::basic::whnf_r(m, e)
}

/// `Lean.Meta.whnfD e`.
pub fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    lc::meta::basic::whnf_d(m, e)
}

/// `Lean.Meta.inferType e` (`@[extern "lean_infer_type"]`).
pub fn infer_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    lc::meta::basic::infer_type(m, e)
}

/// `Lean.Meta.isExprDefEq a b`.
pub fn is_expr_def_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
    lc::meta::basic::is_expr_def_eq(m, a, b)
}

/// `Lean.Meta.mkFreshLevelMVar`.
pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> MetaResult<Level> {
    lc::meta::basic::mk_fresh_level_m_var(m)
}

/// `Lean.Meta.saveState`.
pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<MetaSavedState> {
    lc::meta::basic::save_state(m)
}

/// `Lean.Meta.SavedState.restore s`.
pub fn saved_state_restore(m: &mut MetaM<'_>, s: MetaSavedState) -> MetaResult<()> {
    lc::meta::basic::restore(m, s).map(drop)
}

/// `Lean.FVarId.getDecl id`.
pub fn fvar_id_get_decl(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<LocalDecl> {
    lc::meta::basic::f_var_id_get_decl(m, id)
}

/// `Lean.MVarId.getDecl id`.
pub fn mvar_id_get_decl(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<MetavarDecl> {
    lc::meta::basic::m_var_id_get_decl(m, id)
}

/// `isClassQuickConst? n` (private in Lean/Meta/Basic.lean).
pub fn is_class_quick_const_q(m: &mut MetaM<'_>, n: Name) -> MetaResult<LeanLOption<Name>> {
    lc::meta::basic::is_class_quick_const_q(m, n)
}

/// `Lean.instantiateMVarsCore mctx e`: the instantiated expression and the updated context.
pub fn instantiate_mvars_core(mctx: MetavarContext, e: Expr) -> Prod<Expr, MetavarContext> {
    lc::metavar_context::instantiate_m_vars_core(mctx, e)
}

/// `Lean.MetavarContext.getExprAssignmentCore? mctx id`.
pub fn metavar_context_get_expr_assignment_core_q(
    mctx: &MetavarContext,
    id: &MVarId,
) -> lean_types::Option<Expr> {
    lc::metavar_context::get_expr_assignment_core_q(mctx, id)
}

/// `Lean.MetavarContext.incDepth mctx allowLevelAssignments`.
pub fn metavar_context_inc_depth(mctx: MetavarContext, allow: bool) -> MetavarContext {
    lc::metavar_context::inc_depth(mctx, allow)
}

/// `Lean.MetavarContext.getLevelDepth mctx id`.
pub fn metavar_context_get_level_depth(mctx: &MetavarContext, id: LevelMVarId) -> Nat {
    lc::metavar_context::get_level_depth(mctx, id)
}

/// `Lean.MetavarContext.getDecl mctx id`.
pub fn metavar_context_get_decl(mctx: &MetavarContext, id: MVarId) -> MetavarDecl {
    lc::metavar_context::get_decl(mctx, id)
}

/// `Lean.LocalDecl.isImplementationDetail d`.
pub fn local_decl_is_implementation_detail(d: &LocalDecl) -> bool {
    lc::local_context::is_implementation_detail(d)
}

/// `Lean.LocalContext.mkLocalDecl lctx fvarId userName type bi kind`.
pub fn local_context_mk_local_decl(
    lctx: LocalContext,
    id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
    kind: u8,
) -> LocalContext {
    lc::local_context::mk_local_decl(lctx, id, user_name, ty, bi as u8, kind)
}

/// `Lean.LocalContext.mkLetDecl lctx fvarId userName type value nondep kind`.
pub fn local_context_mk_let_decl(
    lctx: LocalContext,
    id: FVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
) -> LocalContext {
    lc::local_context::mk_let_decl(lctx, id, user_name, ty, val, nondep, kind)
}

/// `Lean.LocalContext.addDecl lctx decl`.
pub fn local_context_add_decl(lctx: LocalContext, d: LocalDecl) -> LocalContext {
    lc::local_context::add_decl(lctx, d)
}

/// `Lean.isClass env n`.
pub fn is_class(env: &Environment, n: &Name) -> bool {
    lean_calls::lean::class::is_class(env.clone(), n)
}

/// `Lean.Meta.ConfigWithKey.setTransparency mode cfg`.
pub fn config_with_key_set_transparency(mode: u8, cfg: ConfigWithKey) -> ConfigWithKey {
    lc::meta::basic::config_with_key_set_transparency(mode, cfg)
}

/// `Lean.Meta.Context.config ctx`.
pub fn context_config(ctx: &MetaContext) -> MetaConfig {
    lc::meta::basic::config(ctx)
}

/// `Lean.Meta.Config.toConfigWithKey cfg`.
pub fn config_to_config_with_key(cfg: MetaConfig) -> ConfigWithKey {
    lc::meta::basic::to_config_with_key(cfg)
}

/// `Lean.Expr.instantiateRevRange e beginIdx endIdx subst`.
pub fn expr_instantiate_rev_range(
    e: &Expr,
    begin: usize,
    end: usize,
    subst: &LArray<Expr>,
) -> Expr {
    lc::expr::instantiate_rev_range(e, &Nat::small(begin), &Nat::small(end), subst)
}

/// `Lean.Expr.cleanupAnnotations e`.
pub fn expr_cleanup_annotations(e: Expr) -> Expr {
    lc::expr::cleanup_annotations(e)
}

/// `Lean.Expr.instantiateRev e subst`.
pub fn expr_instantiate_rev(e: &Expr, subst: &LArray<Expr>) -> Expr {
    lc::expr::instantiate_rev(e, subst)
}

/// `Lean.Expr.betaRev f revArgs useZeta preserveMData`.
pub fn expr_beta_rev(f: Expr, rev: &LArray<Expr>, use_zeta: bool, preserve_mdata: bool) -> Expr {
    lc::expr::beta_rev(f, rev, use_zeta, preserve_mdata)
}

/// `Lean.Expr.hasLooseBVar e i`.
pub fn expr_has_loose_bvar(e: &Expr, i: usize) -> bool {
    lc::expr::has_loose_b_var(e, &Nat::small(i))
}

/// `Lean.Expr.containsFVar e id`.
pub fn expr_contains_fvar(e: &Expr, id: &FVarId) -> bool {
    lc::expr::contains_f_var(e, id)
}

/// `Lean.mkAppN f args`.
pub fn mk_app_n(f: Expr, args: &LArray<Expr>) -> Expr {
    lc::expr::mk_app_n(f, args)
}

/// `Lean.Expr.dbgToString e`.
pub fn expr_dbg_to_string(e: &Expr) -> LString {
    lc::expr::dbg_to_string(e)
}

/// `Lean.Meta.mkFreshExprMVar type? kind userName`.
pub fn mk_fresh_expr_mvar(
    m: &mut MetaM<'_>,
    ty: Option<Expr>,
    kind: MetavarKind,
    user_name: Name,
) -> MetaResult<Expr> {
    lc::meta::basic::mk_fresh_expr_m_var(
        m,
        lean_types::Option::from_option(ty),
        kind as u8,
        user_name,
    )
}

/// `Lean.Meta.mkFreshExprMVarAt lctx localInsts type kind userName numScopeArgs`.
pub fn mk_fresh_expr_mvar_at(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    kind: MetavarKind,
    user_name: Name,
    num_scope_args: usize,
) -> MetaResult<Expr> {
    lc::meta::basic::mk_fresh_expr_m_var_at(
        m,
        lctx,
        local_insts,
        ty,
        kind as u8,
        user_name,
        Nat::small(num_scope_args),
    )
}

/// `Lean.Meta.mkForallFVars xs e usedOnly usedLetOnly generalizeNondepLet binderInfoForMVars`.
pub fn mk_forall_fvars(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    generalize_nondep_let: bool,
    binder_info_for_mvars: BinderInfo,
) -> MetaResult<Expr> {
    lc::meta::basic::mk_forall_f_vars(
        m,
        xs,
        e,
        used_only,
        used_let_only,
        generalize_nondep_let,
        binder_info_for_mvars as u8,
    )
}

/// `Lean.Meta.mkLambdaFVars xs e usedOnly usedLetOnly etaReduce generalizeNondepLet
/// binderInfoForMVars`.
#[allow(clippy::too_many_arguments)]
pub fn mk_lambda_fvars(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    eta_reduce: bool,
    generalize_nondep_let: bool,
    binder_info_for_mvars: BinderInfo,
) -> MetaResult<Expr> {
    lc::meta::basic::mk_lambda_f_vars(
        m,
        xs,
        e,
        used_only,
        used_let_only,
        eta_reduce,
        generalize_nondep_let,
        binder_info_for_mvars as u8,
    )
}

/// `Lean.Meta.abstractMVars e levels`.
pub fn abstract_mvars(m: &mut MetaM<'_>, e: Expr, levels: bool) -> MetaResult<AbstractMVarsResult> {
    lc::meta::abstract_m_vars::abstract_m_vars(m, e, levels)
}

/// `Lean.Meta.openAbstractMVarsResult a`: the new metavariables, their binder infos, the value.
pub fn open_abstract_mvars_result(
    m: &mut MetaM<'_>,
    a: AbstractMVarsResult,
) -> MetaResult<Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Expr>>> {
    lc::meta::abstract_m_vars::open_abstract_m_vars_result(m, a)
}

/// `Lean.Meta.recordInstance declName`.
pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
    lc::meta::basic::record_instance(m, decl_name).map(drop)
}

/// `Lean.Meta.getGlobalInstancesIndex`.
pub fn get_global_instances_index(
    c: &mut CoreM<'_>,
) -> MetaResult<lean_types::lean::meta::discr_tree::types::DiscrTree<InstanceEntry>> {
    lc::meta::instances::get_global_instances_index(c)
}

/// `Lean.Meta.getErasedInstances` (a `PHashSet Name`).
pub fn get_erased_instances(c: &mut CoreM<'_>) -> MetaResult<Obj> {
    lc::meta::instances::get_erased_instances(c)
}

/// `Lean.Meta.DiscrTree.getUnify d e`.
pub fn discr_tree_get_unify(
    m: &mut MetaM<'_>,
    d: lean_types::lean::meta::discr_tree::types::DiscrTree<InstanceEntry>,
    e: Expr,
) -> MetaResult<LArray<InstanceEntry>> {
    lc::meta::discr_tree::main::get_unify(m, d, e)
}

/// `Lean.Environment.contains env n skipRealize`.
pub fn environment_contains(env: &Environment, n: &Name, skip_realize: bool) -> bool {
    lc::environment::contains(env.clone(), n.clone(), skip_realize)
}

/// `Lean.Elab.Term.saveState`.
pub fn term_save_state(m: &mut TermM<'_>) -> MetaResult<TermSavedState> {
    lc::elab::term::term_elab_m::save_state(m)
}

/// `Lean.Elab.Term.SavedState.restore s restoreInfo`.
pub fn term_saved_state_restore(
    m: &mut TermM<'_>,
    s: TermSavedState,
    restore_info: bool,
) -> MetaResult<()> {
    lc::elab::term::term_elab_m::restore(m, s, restore_info).map(drop)
}

// ---------------------------------------------------------------------------------------------
// Lean.Meta.SynthInstance's callees.

pub use lean_calls::lean::meta::synth_instance::{
    apply_abstract_result_q, apply_cached_abstract_result_q, cache_value_q, find_cached_result_q,
    get_max_heartbeats, normalize_context_q, panic_cache_hit_differs, preprocess,
    preprocess_out_param,
};

/// `insertCacheEntry key entry persist` (private in Lean/Meta/SynthInstance.lean).
pub fn insert_cache_entry(
    m: &mut MetaM<'_>,
    key: SynthInstanceCacheKey,
    entry: SynthInstanceCacheEntry,
    persist: bool,
) -> MetaResult<()> {
    lc::meta::synth_instance::insert_cache_entry(m, key, entry, persist).map(drop)
}

/// `cacheResult cacheKey rawKey norm? log kind abstResult? result?` (private).
#[allow(clippy::too_many_arguments)]
pub fn cache_result(
    m: &mut MetaM<'_>,
    cache_key: SynthInstanceCacheKey,
    raw_key: SynthInstanceCacheKey,
    norm: &lean_types::Option<SynthNormContext>,
    log: lean_types::lean::core_m::RecordedDeps,
    kind: u8,
    abst: &lean_types::Option<AbstractMVarsResult>,
    result: lean_types::Option<Expr>,
) -> MetaResult<()> {
    lc::meta::synth_instance::cache_result(m, cache_key, raw_key, norm, log, kind, abst, result)
        .map(drop)
}

/// `RecordedDeps.mergeInto child parent` (private).
pub fn recorded_deps_merge_into(
    child: &lean_types::lean::core_m::RecordedDeps,
    parent: lean_types::lean::core_m::RecordedDeps,
) -> lean_types::lean::core_m::RecordedDeps {
    lc::meta::synth_instance::merge_into(child, parent)
}

/// `recordOptionAccess name value` (private in Lean/CoreM.lean).
pub fn record_option_access(
    c: &mut CoreM<'_>,
    name: Name,
    value: &lean_types::Option<DataValue>,
) -> MetaResult<()> {
    lc::core_m::record_option_access(c, name, value).map(drop)
}

/// `recordExtGenAccess ext`.
pub fn record_ext_gen_access(
    c: &mut CoreM<'_>,
    ext: lean_types::lean::environment::EnvExtension<Obj>,
) -> MetaResult<()> {
    lc::core_m::record_ext_gen_access(c, ext).map(drop)
}

/// `Lean.Environment.trackedGen env`.
pub fn environment_tracked_gen(env: &Environment) -> Nat {
    lc::environment::tracked_gen(env)
}

/// `Lean.Environment.markRecordingStart env`.
pub fn environment_mark_recording_start(env: Environment) -> Environment {
    lc::environment::mark_recording_start(env)
}

pub use slean_core::rt::imports::environment_set_recording_deps;

/// `Lean.MetavarContext`'s `assign`: `mctx` with `id := val` (`lean_assign_mvar`).
pub fn metavar_context_assign(mctx: MetavarContext, id: MVarId, val: Expr) -> MetavarContext {
    lc::metavar_context::assign_exp(mctx, id, val)
}

/// `mvarId.markInstanceTyped`.
pub fn mvar_id_mark_instance_typed(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<()> {
    use lean_containers::PersistentHashMapExt;
    // `modifyMCtx fun mctx => { mctx with instanceTypedMVars := mctx.instanceTypedMVars.insert mvarId () }`.
    crate::basic::MetaOps::modify_mctx(m, |mctx| {
        let set = mctx.instance_typed_m_vars().clone();
        mctx.with_instance_typed_m_vars(set.insert(id, Obj::boxed(0)))
    });
    Ok(())
}

/// `erased.contains n` on a `PHashSet Name`.
pub fn name_set_contains(set: &Obj, n: &Name) -> bool {
    use lean_containers::PersistentHashSetExt;
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::cast_ref(set)
        .contains(n)
}

/// `Lean.getProfiler opts` (`profiler` option).
pub fn get_profiler(opts: &Options) -> bool {
    lc::util::profile::get_profiler(opts.clone())
}

/// `profileitM Exception category opts x decl` in `MetaM`: `x` timed under `category` when the
/// profiler is on (Lean's `profileitIOUnsafe` over the action applied to the handle's context).
pub fn profileit_meta<T: Value>(
    m: &mut MetaM<'_>,
    category: &str,
    opts: &Options,
    decl: Name,
    x: impl Fn(&mut MetaM<'_>) -> MetaResult<Option<T>> + 'static,
) -> MetaResult<Option<T>> {
    use lean_obj::closure::Closure;
    use lean_types::monad::MetaFamily;
    let action = Closure::from_monadic_fn::<MetaFamily>(0, move |m, _| match x(m) {
        Ok(v) => Ok(lean_types::Option::from_option(v).into_obj()),
        Err(e) => Err(e.into_obj()),
    });
    // The action applied to the handle's context arguments: an `EIO Exception (Option T)`.
    let n = <MetaM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn(n + 1, move |mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(action.apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_types::Option<T>, Exception> =
        lc::util::profile::profileit_io_unsafe(&LString::new(category), opts, eio, decl);
    r.map(|o| o.get().cloned())
}

/// `synthInstance.maxHeartbeats`'s name.
pub fn synth_instance_max_heartbeats_name() -> Name {
    lc::meta::synth_instance::MAX_HEARTBEATS
        .get()
        .name()
        .clone()
}

/// `synthInstance.maxSize`'s name and default.
pub fn synth_instance_max_size_option() -> (Name, usize) {
    core_lean::nat_option(lc::meta::synth_instance::MAX_SIZE.get())
}

/// `backward.synthInstance.canonInstances`'s name and default.
pub fn canon_instances_option() -> (Name, bool) {
    core_lean::bool_option(lc::meta::synth_instance::CANON_INSTANCES.get())
}

/// `debug.synthInstance.checkCacheHits`'s name and default.
pub fn check_cache_hits_option() -> (Name, bool) {
    core_lean::bool_option(lc::meta::synth_instance::CHECK_CACHE_HITS.get())
}

/// `Lean.useDiagnosticMsg`.
pub fn use_diagnostic_msg() -> MessageData {
    lc::core_m::USE_DIAGNOSTIC_MSG.get().clone()
}

/// `Lean.crossEmoji`.
pub fn cross_emoji() -> LString {
    lc::util::trace::CROSS_EMOJI.get().clone()
}

/// `instanceExtension.ext.toEnvExtension`.
pub fn instance_extension_env_extension() -> lean_types::lean::environment::EnvExtension<Obj> {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let se = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        lc::meta::instances::INSTANCE_EXTENSION.get(),
    );
    let ext = se.ext().to_env_extension();
    lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(ext.as_obj()).clone()
}

/// `synthInstanceConfig` (private in Lean/Meta/SynthInstance.lean).
pub fn synth_instance_config() -> MetaConfig {
    lc::meta::synth_instance::SYNTH_INSTANCE_CONFIG
        .get()
        .clone()
}

/// `isDefEqStuckExceptionId`'s index.
pub fn is_def_eq_stuck_exception_id() -> usize {
    // `InternalExceptionId` has one field, its index, so it is represented by it.
    lc::meta::basic::IS_DEF_EQ_STUCK_EXCEPTION_ID
        .get()
        .as_obj()
        .unbox()
        .expect("isDefEqStuckExceptionId is a small index")
}

/// `maxSynthPendingDepth`'s name and default.
pub fn max_synth_pending_depth_option() -> (Name, usize) {
    core_lean::nat_option(lc::meta::basic::MAX_SYNTH_PENDING_DEPTH.get())
}

/// `Lean.Meta.recordSynthPendingFailure type`.
pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<()> {
    lc::meta::basic::record_synth_pending_failure(m, ty).map(drop)
}

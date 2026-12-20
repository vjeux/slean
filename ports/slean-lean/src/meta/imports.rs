//! The calls `Lean.Meta.Basic`'s runtime and the type class port make into compiled Lean, over
//! lean-types and lean-obj's handles: thin forwarders to IR's `import!` glue
//! (SAFETY.md tier 2), with the conversions ported code wants. A call whose glue
//! has not landed yet stops with `todo!` naming the Lean declaration.

use crate::core::rt::imports as core_lean;
use crate::core::rt::views::*;
use lean_types::monad::{CoreM, MetaM, TermM};

pub use lean_types::lean::data::l_option::LOption as LeanLOption;
pub use lean_types::lean::elab::term::term_elab_m::TermSavedState;
pub use lean_types::lean::meta::basic::{
    AbstractMVarsResult, Config as MetaConfig, ConfigWithKey, Context as MetaContext,
    SavedState as MetaSavedState, SynthInstanceCacheKey,
};

pub use lean_types::lean::meta::basic::SynthInstanceCacheEntry;
pub use lean_types::lean::meta::synth_instance::SynthNormContext;

pub use lean_types::lean::meta::instances::InstanceEntry;
pub use lean_types::lean::meta::synth_instance::{PreprocessKind, PreprocessResult};

pub type MetaResult<T> = Result<T, Exception>;

// ---------------------------------------------------------------------------------------------
// Lean.Meta.Basic and the functions MetaM's runtime calls.

/// `Lean.Meta.whnf e` (`@[extern "lean_whnf"]`).
pub fn whnf(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::whnf::whnf_imp(m, e)
}

/// `Lean.Meta.whnfR e`.
pub fn whnf_r(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::whnf_r(m, e)
}

/// `Lean.Meta.whnfD e`.
pub fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::whnf_d(m, e)
}

/// `Lean.Meta.inferType e` (`@[extern "lean_infer_type"]`).
pub fn infer_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::infer_type::infer_type_imp(m, e)
}

/// `Lean.Meta.isExprDefEq a b`.
pub fn is_expr_def_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
    crate::meta::meta_basic::is_expr_def_eq(m, a, b)
}

/// `Lean.Meta.mkFreshLevelMVar`.
pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> MetaResult<Level> {
    crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)
}

/// `Lean.Meta.saveState`.
pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<MetaSavedState> {
    // slean-meta's port, called directly
    crate::meta::basic_state::save_state(m)
}

/// `Lean.Meta.SavedState.restore s`.
pub fn saved_state_restore(m: &mut MetaM<'_>, s: MetaSavedState) -> MetaResult<()> {
    // slean-meta's port, called directly
    crate::meta::basic_state::saved_state_restore(m, &s)
}

/// `Lean.FVarId.getDecl id`.
pub fn fvar_id_get_decl(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<LocalDecl> {
    crate::meta::meta_basic::exports::fvar_id_get_decl(m, id)
}

/// `Lean.MVarId.getDecl id`.
pub fn mvar_id_get_decl(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<MetavarDecl> {
    crate::meta::meta_basic::exports::mvar_id_get_decl(m, id)
}

/// `isClassQuickConst? n` (private in Lean/Meta/Basic.lean).
pub fn is_class_quick_const_q(m: &mut MetaM<'_>, n: Name) -> MetaResult<LeanLOption<Name>> {
    crate::meta::basic_misc::exports::is_class_quick_const_q(m, n)
}

/// `Lean.instantiateMVarsCore mctx e`: the instantiated expression and the updated context.
pub fn instantiate_mvars_core(mctx: MetavarContext, e: Expr) -> Prod<Expr, MetavarContext> {
    crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e)
}

/// `Lean.MetavarContext.getExprAssignmentCore? mctx id`.
pub fn metavar_context_get_expr_assignment_core_q(
    mctx: &MetavarContext,
    id: &MVarId,
) -> lean_types::Option<Expr> {
    crate::data::vocab::metavar_context::get_expr_assignment_core_q(mctx, id)
}

/// `Lean.MetavarContext.incDepth mctx allowLevelAssignments`.
pub fn metavar_context_inc_depth(mctx: MetavarContext, allow: bool) -> MetavarContext {
    crate::data::vocab::metavar_context::inc_depth(mctx, allow)
}

/// `Lean.MetavarContext.getLevelDepth mctx id`.
pub fn metavar_context_get_level_depth(mctx: &MetavarContext, id: LevelMVarId) -> Nat {
    crate::data::vocab::metavar_context::get_level_depth(mctx, id)
}

/// `Lean.MetavarContext.getDecl mctx id`.
pub fn metavar_context_get_decl(mctx: &MetavarContext, id: MVarId) -> MetavarDecl {
    crate::data::vocab::metavar_context::mctx_get_decl(mctx, id)
}

/// `Lean.LocalDecl.isImplementationDetail d`.
pub fn local_decl_is_implementation_detail(d: &LocalDecl) -> bool {
    crate::data::vocab::local_context::is_implementation_detail(d)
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
    crate::data::vocab::local_context::mk_local_decl(
        lctx,
        id,
        user_name,
        ty,
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    )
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
    crate::data::vocab::local_context::mk_let_decl(
        lctx,
        id,
        user_name,
        ty,
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(kind),
    )
}

/// `Lean.LocalContext.addDecl lctx decl`.
pub fn local_context_add_decl(lctx: LocalContext, d: LocalDecl) -> LocalContext {
    crate::data::vocab::local_context::add_decl(lctx, d)
}

/// `Lean.isClass env n`.
pub fn is_class(env: &Environment, n: &Name) -> bool {
    crate::env::class::is_class(env.clone(), n)
}

/// `Lean.Meta.ConfigWithKey.setTransparency mode cfg`.
pub fn config_with_key_set_transparency(mode: u8, cfg: ConfigWithKey) -> ConfigWithKey {
    // slean-meta's port, called directly
    crate::meta::basic_state::config_with_key_set_transparency(
        lean_types::init::meta_types::TransparencyMode::from_repr(mode),
        &cfg,
    )
}

/// `Lean.Meta.Context.config ctx`.
pub fn context_config(ctx: &MetaContext) -> MetaConfig {
    ctx.keyed_config().config().clone()
}

/// `Lean.Meta.Config.toConfigWithKey cfg`.
pub fn config_to_config_with_key(cfg: MetaConfig) -> ConfigWithKey {
    // slean-meta's port, called directly
    crate::meta::basic_state::exports::config_to_config_with_key(cfg)
}

/// `Lean.Expr.instantiateRevRange e beginIdx endIdx subst`.
pub fn expr_instantiate_rev_range(
    e: &Expr,
    begin: usize,
    end: usize,
    subst: &LArray<Expr>,
) -> Expr {
    instantiate_rev_range_slice(e, begin, end, subst.as_slice())
}

/// `e.instantiateRevRange begin end subst` over a slice: slean-leanobj's instantiation, which
/// the extern `lean_expr_instantiate_rev_range` runs, called in place (no array, no `Nat`s); an
/// invalid range takes the extern and its panic.
pub fn instantiate_rev_range_slice(e: &Expr, begin: usize, end: usize, subst: &[Expr]) -> Expr {
    if begin <= end && end <= subst.len() {
        slean_leanobj::instantiate::instantiate_core(e, &subst[begin..end], true)
    } else {
        slean_leanobj::instantiate::instantiate_rev_range(
            e,
            &Nat::small(begin),
            &Nat::small(end),
            &LArray::from_vec(subst.to_vec()),
        )
    }
}

/// `Lean.Expr.cleanupAnnotations e`.
pub fn expr_cleanup_annotations(e: Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e)
}

/// `Lean.Expr.instantiateLevelParams e ps us`, through Lean's entry point (v4.37's compiled code
/// borrows the lists; slean-env's version-neutral call).
pub fn instantiate_level_params_call(
    e: &Expr,
    ps: &lean_types::List<Name>,
    us: &lean_types::List<lean_types::lean::level::Level>,
) -> Expr {
    crate::env::environment::instantiate_level_params_call(e, ps, us)
}

/// `{} : CollectFVars.State` (`instInhabitedState`'s default).
pub fn collect_fvars_state_default() -> lean_types::lean::util::collect_f_vars::State {
    {
        use lean_types::init::prelude::InhabitedApi as _;
        crate::lean_globals::lean::util::collect_f_vars::INST_INHABITED_STATE
            .get()
            .default()
            .clone()
    }
}

/// `Lean.Expr.isTrue e` (direct Rust call).
pub fn expr_is_true(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_true(e.clone())
}

/// `Lean.privatePrefix? n` (direct Rust call).
pub fn private_prefix_q(n: &Name) -> lean_types::Option<Name> {
    crate::core::private_name::private_prefix_q(n)
}

/// `Lean.isHasNotBit? e` (direct Rust call).
pub fn is_has_not_bit_q(e: &Expr) -> lean_types::Option<Expr> {
    crate::meta::small_utils::exports::is_has_not_bit_q(e)
}

/// `Lean.Expr.isFalse e` (direct Rust call).
pub fn expr_is_false(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_false(e.clone())
}

/// `Lean.Expr.instantiateRev e subst`.
pub fn expr_instantiate_rev(e: &Expr, subst: &LArray<Expr>) -> Expr {
    slean_leanobj::instantiate::instantiate_rev(e, subst)
}

/// `Lean.Expr.betaRev f revArgs useZeta preserveMData`.
pub fn expr_beta_rev(f: Expr, rev: &LArray<Expr>, use_zeta: bool, preserve_mdata: bool) -> Expr {
    crate::data::vocab::expr2::beta_rev(f, rev, use_zeta, preserve_mdata)
}

/// `Lean.Expr.hasLooseBVar e i`.
pub fn expr_has_loose_bvar(e: &Expr, i: usize) -> bool {
    slean_leanobj::loose_bvars::has_loose_bvar_at(e, &Nat::small(i))
}

/// `Lean.Expr.containsFVar e id`.
pub fn expr_contains_fvar(e: &Expr, id: &FVarId) -> bool {
    crate::data::vocab::expr2::contains_fvar(e, id)
}

/// `Lean.mkAppN f args`.
pub fn mk_app_n(f: Expr, args: &LArray<Expr>) -> Expr {
    crate::data::vocab::expr::mk_app_n(f, args)
}

/// `Lean.Expr.dbgToString e`.
pub fn expr_dbg_to_string(e: &Expr) -> LString {
    slean_leanobj::print::dbg_to_string(e)
}

/// `Lean.Meta.mkFreshExprMVar type? kind userName`.
pub fn mk_fresh_expr_mvar(
    m: &mut MetaM<'_>,
    ty: Option<Expr>,
    kind: MetavarKind,
    user_name: Name,
) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        lean_types::Option::from_option(ty),
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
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
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        lctx,
        local_insts,
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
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
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        xs,
        e,
        used_only,
        used_let_only,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(binder_info_for_mvars as u8),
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
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        xs,
        e,
        used_only,
        used_let_only,
        eta_reduce,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(binder_info_for_mvars as u8),
    )
}

/// `Lean.Meta.abstractMVars e levels`.
pub fn abstract_mvars(m: &mut MetaM<'_>, e: Expr, levels: bool) -> MetaResult<AbstractMVarsResult> {
    crate::meta::abstract_mvars::abstract_mvars(m, e, levels)
}

/// `Lean.Meta.openAbstractMVarsResult a`: the new metavariables, their binder infos, the value.
pub fn open_abstract_mvars_result(
    m: &mut MetaM<'_>,
    a: AbstractMVarsResult,
) -> MetaResult<Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Expr>>> {
    crate::meta::abstract_mvars::open_abstract_mvars_result(m, &a)
}

/// `Lean.Meta.recordInstance declName`.
pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
    crate::meta::basic_state::exports::record_instance(m, decl_name).map(drop)
}

/// `Lean.Meta.getGlobalInstancesIndex`.
pub fn get_global_instances_index(
    c: &mut CoreM<'_>,
) -> MetaResult<lean_types::lean::meta::discr_tree::types::DiscrTree<InstanceEntry>> {
    crate::meta::instances::exports::get_global_instances_index(c)
}

/// `Lean.Meta.getErasedInstances` (a `PHashSet Name`).
pub fn get_erased_instances(c: &mut CoreM<'_>) -> MetaResult<Obj> {
    crate::meta::instances::exports::get_erased_instances(c)
}

/// `Lean.Environment.contains env n skipRealize`: slean-env's native lookup.
pub fn environment_contains(env: &Environment, n: &Name, skip_realize: bool) -> bool {
    crate::env::environment::contains_name(env, n, skip_realize)
}

/// `Lean.Elab.Term.saveState`.
pub fn term_save_state(m: &mut TermM<'_>) -> MetaResult<TermSavedState> {
    crate::elab::term::term_elab_m::save_state(m)
}

/// `Lean.Elab.Term.SavedState.restore s restoreInfo`.
pub fn term_saved_state_restore(
    m: &mut TermM<'_>,
    s: TermSavedState,
    restore_info: bool,
) -> MetaResult<()> {
    crate::elab::term::term_elab_m::saved_state_restore(m, s, restore_info).map(drop)
}

// ---------------------------------------------------------------------------------------------
// Lean.Meta.SynthInstance's callees.

/// `recordOptionAccess name value` (private in Lean/CoreM.lean).
pub fn record_option_access(
    c: &mut CoreM<'_>,
    name: Name,
    value: &lean_types::Option<DataValue>,
) -> MetaResult<()> {
    crate::env::core_m_ops::record_option_access(c, name, value).map(drop)
}

/// `recordExtGenAccess ext`.
pub fn record_ext_gen_access(
    c: &mut CoreM<'_>,
    ext: lean_types::lean::environment::EnvExtension<Obj>,
) -> MetaResult<()> {
    crate::env::core_m_ops::record_ext_gen_access(c, ext).map(drop)
}

/// `Lean.Environment.trackedGen env`.
pub fn environment_tracked_gen(env: &Environment) -> Nat {
    crate::env::environment::tracked_gen(env)
}

/// `Lean.Environment.markRecordingStart env`.
pub fn environment_mark_recording_start(env: Environment) -> Environment {
    crate::env::environment::mark_recording_start(env)
}

pub use crate::core::rt::imports::environment_set_recording_deps;

/// `Lean.MetavarContext`'s `assign`: `mctx` with `id := val` (`lean_assign_mvar`).
pub fn metavar_context_assign(mctx: MetavarContext, id: MVarId, val: Expr) -> MetavarContext {
    crate::data::vocab::metavar_context::assign_exp(mctx, id, val)
}

/// `mvarId.markInstanceTyped`.
pub fn mvar_id_mark_instance_typed(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<()> {
    {
        use slean_rt::containers::PersistentHashMapExt;
        crate::meta::basic::MetaOps::modify_mctx(m, |mctx| {
            let set = mctx.instance_typed_m_vars().clone();
            mctx.with_instance_typed_m_vars(set.insert(id, Obj::boxed(0)))
        });
    };
    Ok(())
}

/// `erased.contains n` on a `PHashSet Name`.
pub fn name_set_contains(set: &Obj, n: &Name) -> bool {
    use slean_rt::containers::PersistentHashSetExt;
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::cast_ref(set)
        .contains(n)
}

/// `Lean.getProfiler opts` (`profiler` option).
pub fn get_profiler(opts: &Options) -> bool {
    crate::data::util::profile::get_profiler(opts.clone())
}

thread_local! {
    /// The actions of this thread's `profileit_meta` calls in progress, innermost last: the Lean
    /// closure `profileitIOUnsafe` applies (on this thread, before it returns) takes its action
    /// from here, so it captures no Lean value (spec 003 FR13).
    static PROFILE_ACTIONS_META: std::cell::RefCell<
        Vec<Box<dyn Fn(&mut MetaM<'_>) -> Result<lean_obj::Obj, lean_obj::Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// `profileitM Exception category opts x decl` in `MetaM`: `x` timed under `category` when the
/// profiler is on (Lean's `profileitIOUnsafe` over the action applied to the handle's context).
/// With the profiler off, `lean_profileit` only applies the action, so `x` runs directly.
pub fn profileit_meta<T: Value>(
    m: &mut MetaM<'_>,
    category: &str,
    opts: &Options,
    decl: Name,
    x: impl Fn(&mut MetaM<'_>) -> MetaResult<Option<T>> + 'static,
) -> MetaResult<Option<T>> {
    use lean_obj::closure::Closure;
    use lean_types::monad::MetaFamily;
    if !get_profiler(opts) {
        return x(m);
    }
    let depth = PROFILE_ACTIONS_META.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |m| match x(m) {
            Ok(v) => Ok(lean_types::Option::from_option(v).into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len()
    });
    let action = Closure::from_monadic_fn::<MetaFamily>(0, |m, _| {
        let f = PROFILE_ACTIONS_META
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_meta: the action of this thread's profileitIOUnsafe call");
        f(m)
    });
    // The action applied to the handle's context arguments: an `EIO Exception (Option T)`.
    let n = <MetaM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).clone().apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_types::Option<T>, Exception> = ::lean_obj::retype_result(
        crate::data::util::profile::profileit_io_unsafe(&LString::new(category), opts, eio, decl),
    );
    // The action is gone once applied; drop it if it was not.
    PROFILE_ACTIONS_META.with(|s| s.borrow_mut().truncate(depth - 1));
    r.map(|o| o.get().cloned())
}

/// `synthInstance.maxHeartbeats`'s name.
pub fn synth_instance_max_heartbeats_name() -> Name {
    crate::lean_globals::lean::meta::synth_instance::MAX_HEARTBEATS
        .get()
        .name()
        .clone()
}

/// `synthInstance.maxSize`'s name and default.
pub fn synth_instance_max_size_option() -> (Name, usize) {
    core_lean::nat_option(crate::lean_globals::lean::meta::synth_instance::MAX_SIZE.get())
}

/// `backward.synthInstance.canonInstances`'s name and default.
pub fn canon_instances_option() -> (Name, bool) {
    core_lean::bool_option(crate::lean_globals::lean::meta::synth_instance::CANON_INSTANCES.get())
}

/// `debug.synthInstance.checkCacheHits`'s name and default.
pub fn check_cache_hits_option() -> (Name, bool) {
    core_lean::bool_option(crate::lean_globals::lean::meta::synth_instance::CHECK_CACHE_HITS.get())
}

/// `Lean.useDiagnosticMsg`.
pub fn use_diagnostic_msg() -> MessageData {
    crate::lean_globals::lean::core_m::USE_DIAGNOSTIC_MSG
        .get()
        .clone()
}

/// `Lean.crossEmoji`.
pub fn cross_emoji() -> LString {
    crate::lean_globals::lean::util::trace::CROSS_EMOJI
        .get()
        .clone()
}

/// `instanceExtension.ext.toEnvExtension`.
pub fn instance_extension_env_extension() -> lean_types::lean::environment::EnvExtension<Obj> {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let se = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION.get(),
    );
    let ext = se.ext().to_env_extension();
    lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(ext.as_obj()).clone()
}

/// `synthInstanceConfig` (private in Lean/Meta/SynthInstance.lean): the own constant.
pub fn synth_instance_config() -> MetaConfig {
    crate::meta::synth_instance_startup::synth_instance_config()
}

/// `isDefEqStuckExceptionId`'s index.
pub fn is_def_eq_stuck_exception_id() -> usize {
    // `InternalExceptionId` has one field, its index, so it is represented by it.
    crate::lean_globals::lean::meta::basic::IS_DEF_EQ_STUCK_EXCEPTION_ID
        .get()
        .as_obj()
        .unbox()
        .expect("isDefEqStuckExceptionId is a small index")
}

/// `maxSynthPendingDepth`'s name and default.
pub fn max_synth_pending_depth_option() -> (Name, usize) {
    core_lean::nat_option(crate::lean_globals::lean::meta::basic::MAX_SYNTH_PENDING_DEPTH.get())
}

/// `Lean.Meta.recordSynthPendingFailure type`.
pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<()> {
    crate::meta::basic_state::exports::record_synth_pending_failure(m, ty).map(drop)
}

// ---------------------------------------------------------------------------------------------
// The Meta core's helpers (InferType, WHNF).

/// `throwError msg` in `MetaM`: the message with its context, at the current reference.
pub fn throw_error_meta<T>(
    m: &mut MetaM<'_>,
    msg: crate::core::rt::message::MessageData,
) -> MetaResult<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.inner().ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `mkAppRange f i j args`.
pub fn mk_app_range(f: Expr, i: usize, j: usize, args: &[Expr]) -> Expr {
    crate::data::vocab::expr::mk_app_range(
        f,
        Nat::small(i),
        &Nat::small(j),
        &LArray::from_vec(args.to_vec()),
    )
}

/// `getConstVal c` in `MetaM` (MonadEnv.lean): `(← getEnv).findConstVal? c`, else
/// `throwUnknownConstant c` (slean-core's, with MetaM's message context). It replaces the
/// compiled specialization `getConstVal._at_.inferConstType.spec_0`, which the all-Rust binary
/// lacks. The name is taken owned; [`get_const_val_ref`] borrows it.
pub fn get_const_val(
    m: &mut MetaM<'_>,
    c: Name,
) -> MetaResult<lean_types::lean::declaration::ConstantVal> {
    get_const_val_ref(m, &c)
}

/// [`get_const_val`] with the name borrowed (a new reference only for the error).
pub fn get_const_val_ref(
    m: &mut MetaM<'_>,
    c: &Name,
) -> MetaResult<lean_types::lean::declaration::ConstantVal> {
    use crate::core::rt::core_m::CoreOps as _;
    // `findConstVal?` through slean-env's native lookup (borrowed, no `Option` object)
    match m
        .inner()
        .with_env_ref(|env| crate::env::environment::find_const_val_info(env, c, false))
    {
        Some(v) => Ok(v),
        None => crate::core::rt::monad_env::throw_unknown_constant(m, c.clone()),
    }
}

/// `mkAuxDeclName kind` in `MetaM` (CoreM.lean): a name unique in the environment from Core's
/// declaration name generator (`DeclNameGenerator.mkUniqueName`), the generator advanced. It
/// replaces the compiled specialization `mkAuxDeclName._at_.wrapInstance.go.spec_1`.
pub fn mk_aux_decl_name(m: &mut MetaM<'_>, kind: Name) -> MetaResult<Name> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().env().clone();
    let ngen = m.inner().with_state(|s| s.aux_decl_n_gen().clone());
    let p = crate::env::core_m_ops::mk_unique_name(env, ngen, kind);
    let (n, ngen) = (p.fst().clone(), p.snd().clone());
    m.inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    Ok(n)
}

/// `instantiateTypeLevelParams c us`.
pub fn instantiate_type_level_params(
    m: &mut MetaM<'_>,
    c: lean_types::lean::declaration::ConstantVal,
    us: List<Level>,
) -> MetaResult<Expr> {
    // slean-env's port, called directly: its C entry stays pending while compiled callers remain.
    crate::env::core_m_ops::instantiate_type_level_params(m.inner_mut(), c, us)
}

/// `matchConstStructure e`: the structure, its universe levels and its one constructor, when `e`
/// is the constant of a structure-like inductive type.
pub fn match_const_structure(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<
    Option<(
        lean_types::lean::declaration::InductiveVal,
        List<Level>,
        lean_types::lean::declaration::ConstructorVal,
    )>,
> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::ConstantInfoView;
    let ExprView::Const { decl_name, us } = e.view() else {
        return Ok(None);
    };
    let env = m.env();
    let Some(info) = environment_find_q(&env, decl_name) else {
        return Ok(None);
    };
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(None);
    };
    let mut ctors = val.ctors().iter();
    let (Some(ctor), None) = (ctors.next(), ctors.next()) else {
        return Ok(None);
    };
    let Some(cinfo) = environment_find_q(&env, ctor) else {
        unreachable!("the constructor of an inductive type is declared")
    };
    match cinfo.view() {
        ConstantInfoView::CtorInfo { val: cval } => {
            Ok(Some((val.clone(), us.clone(), cval.clone())))
        }
        _ => Ok(None),
    }
}

/// `env.find? n`: slean-env's native lookup (the imported constants' `map₁`, then the
/// asynchronous constants and `map₂`), borrowed, with no `Option` object and no call through the
/// compiled `findAsyncCore?`/`AsyncConstantInfo.toConstantInfo` (perf/OPPORTUNITIES.md: 2.3 G
/// self on core/simp against slean-env's 0.56 G for the same lookups).
pub fn environment_find_q(
    env: &Environment,
    n: &Name,
) -> Option<lean_types::lean::declaration::ConstantInfo> {
    crate::env::environment::find(env, n, false)
}

/// `mvarId.assign val`.
pub fn mvar_id_assign(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<()> {
    use crate::meta::basic::MetaOps;
    m.modify_mctx(|mctx| metavar_context_assign(mctx, id, val));
    Ok(())
}

/// `mctx.findDecl? mvarId`.
pub fn metavar_context_find_decl_q(mctx: &MetavarContext, id: &MVarId) -> Option<MetavarDecl> {
    crate::meta::meta_basic::mctx_find_decl(mctx, id).cloned()
}

/// `fvarId.throwUnknown`.
pub fn fvar_id_throw_unknown<T: Value>(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<T> {
    crate::meta::basic_misc::fvar_id_throw_unknown(m.inner_mut(), &id)
}

/// `Core.checkInterrupted`.
pub fn core_check_interrupted(c: &mut CoreM<'_>) -> MetaResult<()> {
    crate::core::rt::imports::core_check_interrupted(c)
}

/// `ProjReductionKind.yesWithDelta`.
pub const PROJ_YES_WITH_DELTA: lean_types::lean::meta::basic::ProjReductionKind =
    lean_types::lean::meta::basic::ProjReductionKind::YesWithDelta;
/// `EtaStructMode.all`.
pub const ETA_STRUCT_ALL: lean_types::init::meta_types::EtaStructMode =
    lean_types::init::meta_types::EtaStructMode::All;

/// `withConfig (fun _ => cfg) x`.
pub fn with_config<R>(
    m: &mut MetaM<'_>,
    cfg: MetaConfig,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::MetaOps;
    let ctx = crate::core::rt::core_m::copy_of(m.context())
        .with_keyed_config(config_to_config_with_key(cfg));
    m.with_meta_ctx(&ctx, k)
}

/// `withAtLeastTransparency mode x`.
pub fn with_at_least_transparency<R>(
    m: &mut MetaM<'_>,
    mode: lean_types::init::meta_types::TransparencyMode,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::MetaOps;
    if transparency_lt(m.transparency(), mode) {
        m.with_transparency(mode, k)
    } else {
        k(m)
    }
}

/// `instantiateLevelMVars u`.
pub fn instantiate_level_mvars(m: &mut MetaM<'_>, u: Level) -> Level {
    use crate::meta::basic::MetaOps;
    // A level without metavariables is itself and the context stays as it is (the walk returns it
    // unchanged): no call, no context reference, no result pair.
    if !u.has_mvar() {
        return u;
    }
    let r = lean_types::externs::lean::metavar_context::instantiate_level_m_vars_imp(m.mctx(), u);
    let (mctx, u) = (r.fst().clone(), r.snd().clone());
    m.set_mctx(mctx);
    u
}

/// `TransparencyMode.lt a b`.
pub fn transparency_lt(
    a: lean_types::init::meta_types::TransparencyMode,
    b: lean_types::init::meta_types::TransparencyMode,
) -> bool {
    use lean_types::init::meta_types::TransparencyMode as T;
    match (a, b) {
        (_, T::None) => false,
        (T::None, _) => true,
        (_, T::Reducible) => false,
        (T::Reducible, _) => true,
        (_, T::Instances) => false,
        (T::Instances, _) => true,
        (_, T::Implicit) => false,
        (T::Implicit, _) => true,
        (T::Default, T::All) => true,
        _ => false,
    }
}

/// `lambdaTelescopeImp e consumeLambda consumeLet preserveNondepLet nondepLetOnly maxFVars? k
/// cleanupAnnotations`.
#[allow(clippy::too_many_arguments)]
pub fn lambda_telescope_imp<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    consume_lambda: bool,
    consume_let: bool,
    preserve_nondep_let: bool,
    nondep_let_only: bool,
    max_fvars: Option<usize>,
    cleanup: bool,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::MetaOps;
    let mut lctx = m.lctx().clone();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut e = e;
    let mut consume_lambda = consume_lambda;
    let mut consume_let = consume_let;
    loop {
        let lt = max_fvars.is_none_or(|n| fvars.len() < n);
        match e.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } if lt && consume_lambda => {
                let d = instantiate_rev_range_slice(binder_type, 0, fvars.len(), &fvars);
                let d = if cleanup {
                    expr_cleanup_annotations(d)
                } else {
                    d
                };
                let id = m.mk_fresh_fvar_id();
                lctx = local_context_mk_local_decl(
                    lctx,
                    id.clone(),
                    binder_name.clone(),
                    d,
                    binder_info,
                    0,
                );
                fvars.push(Expr::fvar(id));
                consume_lambda = true;
                let b = body.clone();
                e = b;
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } if lt && consume_let && !(!nondep && nondep_let_only) => {
                let t = instantiate_rev_range_slice(r#type, 0, fvars.len(), &fvars);
                let t = if cleanup {
                    expr_cleanup_annotations(t)
                } else {
                    t
                };
                let v = instantiate_rev_range_slice(value, 0, fvars.len(), &fvars);
                let id = m.mk_fresh_fvar_id();
                lctx = local_context_mk_let_decl(
                    lctx,
                    id.clone(),
                    decl_name.clone(),
                    t,
                    v,
                    nondep && preserve_nondep_let,
                    0,
                );
                fvars.push(Expr::fvar(id));
                consume_let = true;
                let b = body.clone();
                e = b;
            }
            _ => {
                let e = instantiate_rev_range_slice(&e, 0, fvars.len(), &fvars);
                return m.with_lctx(lctx, |m| {
                    m.with_new_local_instances(&fvars, 0, |m| k(m, &fvars, e))
                });
            }
        }
    }
}

/// `lambdaLetTelescope e k` (`cleanupAnnotations := false`, `preserveNondepLet := true`).
pub fn lambda_let_telescope<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    lambda_telescope_imp(m, e, true, true, true, false, None, false, k)
}

/// `fvarId.getDecl`.
pub fn get_local_decl(m: &mut MetaM<'_>, id: &FVarId) -> MetaResult<LocalDecl> {
    // `lctx.find? fvarId` read in place (see `meta_basic::fvar_id_find_decl_q`)
    match crate::meta::meta_basic::fvar_id_find_decl_q(m, id) {
        Some(d) => Ok(d),
        None => fvar_id_throw_unknown(m, id.clone()),
    }
}

/// `s.contains fvarId` on an `FVarIdSet` (`Std.TreeSet FVarId` ordered by `Name.quickCmp`).
pub fn fvar_id_set_contains(
    s: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    id: &FVarId,
) -> bool {
    use slean_rt::containers::TreeSetExt;
    s.contains(
        |a, b| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
        id,
    )
}

/// `c.withCanUnfoldAtMatcherPred`.
pub fn config_with_key_with_can_unfold_at_matcher_pred(
    c: &lean_types::lean::meta::basic::ConfigWithKey,
) -> lean_types::lean::meta::basic::ConfigWithKey {
    lean_types::lean::meta::basic::ConfigWithKey::mk(
        c.config().clone().with_can_unfold_predicate_config(true),
        c.key() | (1u64 << 23),
    )
}

/// `throwUnknownConstant constName`.
pub fn throw_unknown_constant<T: Value>(m: &mut MetaM<'_>, c: Name) -> MetaResult<T> {
    // slean-core's throwUnknownConstant, whose message context is MetaM's (the metavariable and
    // local contexts included), not CoreM's (spec 027). It no longer runs the compiled
    // `getConstInfo` specialization on the missing name.
    crate::core::rt::monad_env::throw_unknown_constant(m, c)
}

/// `e.instantiateLevelParams ps us`.
pub fn expr_instantiate_level_params(e: &Expr, ps: &List<Name>, us: &List<Level>) -> Expr {
    crate::meta::level_params::instantiate(e, ps.clone(), us.clone())
}

/// `panic! msg` in `MetaM` at `decl` (`mod:line:col`): Lean's message on stderr, then the
/// default action, which throws the default exception.
pub fn panic_meta<T>(
    _m: &mut MetaM<'_>,
    decl: &str,
    module: &str,
    line: usize,
    col: usize,
    msg: &str,
) -> MetaResult<T> {
    let text = format!("PANIC at {decl} {module}:{line}:{col}: {msg}");
    let _: Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        lean_obj::LString::new(&text),
    );
    Err(lean_types::lean::exception::Exception::error(
        lean_types::init::prelude::Syntax::missing(),
        crate::core::rt::message::of_format(lean_types::init::data::format::basic::Format::nil()),
    ))
}

/// `Meta.Cache` field indices.
pub const CACHE_INFER_TYPE: usize = 0;
pub const CACHE_FUN_INFO: usize = 1;
pub const CACHE_SYNTH_INSTANCE: usize = 2;
pub const CACHE_WHNF: usize = 3;
pub const CACHE_DEF_EQ_TRANS: usize = 4;
pub const CACHE_DEF_EQ_PERM: usize = 5;
/// `Meta.Cache.unfold`. The replay memos (spec 027 FR12) do not log its writes: an entry is a pure
/// function of its key and the environment (`deltaBetaCached`), so a replay that skips one changes
/// no result.
pub const CACHE_UNFOLD: usize = 6;

/// `modifyCache fun c => { c with <field i> := f c.<field i> }`: each level moved out of its
/// parent, so that exclusive objects are updated in place as Lean's compiled code updates them.
pub fn modify_meta_cache_field<T: Value>(m: &mut MetaM<'_>, i: usize, f: impl FnOnce(T) -> T) {
    // spec 027 FR12: the replay memos replay a call only when each cache write it made is one of
    // its recorded events.
    crate::meta::whnf_memo::note_write(i);
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Meta.State: a constructor");
            let mut c = sm.take(1);
            {
                let mut cm = c.make_mut().expect("Meta.Cache: a constructor");
                let field = T::from_obj(cm.take(i));
                cm.set(i, f(field).into_obj());
            }
            sm.set(1, c);
        }
        lean_types::lean::meta::basic::State::from_obj(o)
    });
}

/// `MetavarContext` field indices.
pub const MCTX_L_ASSIGNMENT: usize = 7;

/// `modifyMCtx fun mctx => { mctx with <field i> := f mctx.<field i> }`: each level moved out
/// of its parent, so that exclusive objects are updated in place.
pub fn modify_mctx_field<T: Value>(m: &mut MetaM<'_>, i: usize, f: impl FnOnce(T) -> T) {
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Meta.State: a constructor");
            let mut c = sm.take(0);
            {
                let mut cm = c.make_mut().expect("MetavarContext: a constructor");
                let field = T::from_obj(cm.take(i));
                cm.set(i, f(field).into_obj());
            }
            sm.set(0, c);
        }
        lean_types::lean::meta::basic::State::from_obj(o)
    });
}

/// `assignLevelMVar mvarId val`.
pub fn assign_level_mvar(m: &mut MetaM<'_>, id: lean_types::lean::level::LevelMVarId, val: Level) {
    use slean_rt::containers::PersistentHashMapExt;
    modify_mctx_field(
        m,
        MCTX_L_ASSIGNMENT,
        |la: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            lean_types::lean::level::LevelMVarId,
            Level,
        >| { la.insert(id, val) },
    );
}

/// Whether `Match.Extension.getMatcherInfo? env declName` may find something: it answers `none`
/// for a name whose last component (macro scopes erased) does not start with `match_`, without
/// reading the environment. `true` (look it up) for a name with macro scopes.
pub fn may_be_matcher_name(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    // `n.hasMacroScopes`: the first string component, below the numeric ones, is `_hyg`.
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Num { pre, .. } => cur = pre,
            NameView::Str { str, .. } => {
                if str.as_str() == "_hyg" {
                    return true;
                }
                break;
            }
            _ => break,
        }
    }
    match n.view() {
        NameView::Str { str, .. } => str.as_str().starts_with("match_"),
        _ => false,
    }
}

/// `Match.Extension.getMatcherInfo? env declName` (`getMatcherInfoCore?`).
pub fn get_matcher_info_q(
    env: &Environment,
    n: &Name,
) -> Option<lean_types::lean::meta::r#match::matcher_info::MatcherInfo> {
    if !may_be_matcher_name(n) {
        return None;
    }
    crate::meta_match::match_::matcher_info::env_entries::extension_get_matcher_info_q(
        env.clone(),
        n.clone(),
    )
    .get()
    .cloned()
}

/// `isMatcherCore env declName`.
pub fn is_matcher_core(env: &Environment, n: &Name) -> bool {
    may_be_matcher_name(n)
        && crate::meta_match::match_::matcher_info::exports::is_matcher_core(env.clone(), n.clone())
}

/// `modifyEnv f` in `MetaM`: the Core and Meta caches are reset, as `MonadEnv MetaM` does.
/// `withExporting (isExporting := e) x` (Lean/Environment.lean): outside a `module` file, or
/// when the flag already has the value, `x` runs with no `modifyEnv` at all (each one would
/// reset `Meta.State.cache`); otherwise the flag is set, and restored after `x`, error or not.
pub fn with_exporting<T>(
    m: &mut MetaM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || old == is_exporting {
        return x(m);
    }
    meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    meta_modify_env(m, |env| crate::env::environment::set_exporting(env, old));
    r
}

/// `withoutExporting x` (`when := true`): `withExporting (isExporting := false) x`.
pub fn without_exporting<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    with_exporting(m, false, x)
}

pub fn meta_modify_env(m: &mut MetaM<'_>, f: impl FnOnce(Environment) -> Environment) {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::basic::StateApi as _;
    m.inner_mut().modify_env(f);
    let cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| s.with_cache(cache));
}

/// `evalConst α constName (checkMeta := checkMeta)` at `MetaM` (Lean.Eval's generic
/// `[MonadEnv m] [MonadError m] [MonadOptions m]` form): `ofExcept` of the environment's
/// `evalConst` at the current options, its error string thrown as a message.
pub fn eval_const_meta(
    m: &mut MetaM<'_>,
    const_name: Name,
    check_meta: bool,
) -> MetaResult<lean_obj::Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::prelude::ExceptView;
    let env = m.inner().env().clone();
    let opts = m.inner().options().clone();
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
        env.clone(),
        const_name.clone(),
    ) {
        if crate::data::data::options::meta_restrict_get(&opts) {
            let msg = crate::m!(
                "Cannot evaluate `",
                crate::data::vocab::message_format::of_const_name_port(const_name, false),
                "`: code generation is disabled by `meta.restrict`"
            );
            let msg = crate::meta::specializations::add_message_context_full(m, msg.into_obj())
                .map(lean_types::lean::message::MessageData::from_obj)
                .unwrap_or_else(|_| {
                    crate::m!("Cannot evaluate: code generation is disabled by `meta.restrict`")
                });
            return Err(Exception::error(m.inner().ref_(), msg));
        }
        return Err(Exception::internal(
            crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
                .get()
                .clone(),
            crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
        ));
    }
    // `Environment.evalConst α env opts constName checkMeta`.
    if check_meta {
        let r = crate::compiler_ir::compiler::ir::meta::eval_check_meta(
            env.clone(),
            const_name.clone(),
        );
        if let ExceptView::Error { a0 } = r.view() {
            let msg = crate::core::rt::message::of_str(a0.as_str());
            return throw_error_meta(m, msg);
        }
    }
    let r = lean_types::externs::lean::environment::eval_const_core::<lean_obj::Obj>(
        &env,
        &opts,
        &const_name,
    );
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::core::rt::message::of_str(a0.as_str());
            throw_error_meta(m, msg)
        }
    }
}

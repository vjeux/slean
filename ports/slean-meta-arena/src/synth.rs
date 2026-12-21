//! Port of `src/Lean/Meta/SynthInstance.lean`'s tabled resolution (`SynthInstance.main`, Lean
//! v4.36.0, Leonardo de Moura and Daniel Selsam, Apache 2.0) on slean-term's arena, with the Meta
//! steps it takes (`src/Lean/Meta/Basic.lean`'s telescopes and `isClass?`,
//! `src/Lean/MetavarContext.lean`'s `mkBinding`, `src/Lean/Meta/AbstractMVars.lean`; Copyright (c)
//! 2019 Microsoft Corporation, Apache 2.0): type class resolution whose terms are [`ExprId`]s and
//! whose metavariable contexts are [`MCtx`] snapshots, so that a query allocates no Lean objects
//! and its table keys compare by id.
//!
//! The engine is Lean's, step for step: the same generator, consumer and resume stacks, the same
//! table of goals keyed by `mkTableKey`, the same order of candidate instances (last first), the
//! same answers and the same wake-ups; every fresh name (metavariables, free variables of
//! telescopes and of `abstractMVars`) is taken from the question's name generator in Lean's
//! order. Traces are the Obj engine's: a query with a `trace.Meta.synthInstance` class on never
//! comes here, nor one with diagnostics on (`recordInstance`).
//!
//! What the engine needs from whoever decoded the question beyond [`ArenaCtx`] is
//! [`SynthHost`]: the instance index's candidates, the erased instances, the heartbeat budget.

use crate::Checker;
use crate::ctx::FOREIGN_FVAR;
use crate::{ArenaCtx, Config, MCtx, MVarKind, Snap, Transparency, decline, eqv_key_of, inst};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelView, NameId, Terms as _};
use slean_term::{NameView, TermsMut as _};

/// `AbstractMVarsResult`: an answer with its universe metavariables abstracted as parameters
/// (`paramNames`) and its expression metavariables as the leading `fun`s of `expr` (`numMVars` of
/// them).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AbstractResult {
    /// `paramNames`: `_abstMVar.<i>`.
    pub param_names: Vec<NameId>,
    /// `mvars.size`
    pub num_mvars: usize,
    /// `mvars`: the metavariables abstracted.
    pub mvars: Vec<ExprId>,
    /// `expr`
    pub expr: ExprId,
}

/// An entry of the instance index (`InstanceEntry`) as `getInstances` reads it.
#[derive(Clone, Debug)]
pub struct InstanceEntry {
    /// The instance's constant.
    pub name: NameId,
    /// Its number of universe parameters (`getInstances` instantiates them with fresh universe
    /// metavariables).
    pub num_levels: u32,
    /// `priority`
    pub priority: u32,
    /// `synthOrder`
    pub synth_order: std::rc::Rc<[u32]>,
}

/// A global candidate of `getInstances` as the instance index gives it: its constant, its number
/// of universe parameters and its `synthOrder`.
#[derive(Clone, Debug)]
pub struct GlobalInstance {
    /// The instance's constant.
    pub name: NameId,
    /// Its number of universe parameters.
    pub num_levels: u32,
    /// `synthOrder`: the order in which its instance-implicit arguments are resolved.
    pub synth_order: std::rc::Rc<[u32]>,
}

/// `Instance`: a candidate and the order in which its instance-implicit arguments are
/// synthesized (their positions among its arguments).
#[derive(Clone, Debug)]
pub struct Instance {
    /// The candidate ([`Instance::make`]).
    pub val: InstanceVal,
    /// `synthOrder`
    pub synth_order: std::rc::Rc<[u32]>,
}

/// A candidate of `getInstances`.
#[derive(Clone, Copy, Debug)]
pub enum InstanceVal {
    /// A local instance's free variable.
    Local(ExprId),
    /// A global instance's constant at fresh universe metavariables. v4.36 makes them when
    /// `getInstances` finds the candidate, and the names they take count; here their names are
    /// taken then (the generator's `prefix`, indices `base..base + num_levels`, at `depth`) and
    /// the metavariables made when the resolution tries the candidate: most candidates are never
    /// tried, and nothing outside a try reads them.
    Global {
        /// The instance.
        name: NameId,
        /// The generator's prefix the names were taken under.
        prefix: NameId,
        /// The first name's index.
        base: u64,
        /// The instance's universe parameters, one metavariable (and name) each.
        num_levels: u32,
        /// The metavariable context's depth then.
        depth: u32,
    },
}

impl Instance {
    /// The candidate's term: a global one's universe metavariables made under the names
    /// `getInstances` took for them.
    pub fn make<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>) -> ExprId {
        match self.val {
            InstanceVal::Local(e) => e,
            InstanceVal::Global {
                name,
                prefix,
                base,
                num_levels,
                depth,
            } => {
                let ls: Vec<LevelId> = (0..u64::from(num_levels))
                    .map(|j| {
                        chk.ctx.mctx_mut().mk_reserved_level_mvar_in(
                            &mut chk.st,
                            prefix,
                            base + j,
                            depth,
                        )
                    })
                    .collect();
                let ls = chk.st.intern_levels(&ls);
                chk.st.mk_const(name, ls)
            }
        }
    }
}

/// Outcome of a traced `apply` / `tryResolve` step (`option_trace_result`: `✅️` / `❌️` / `💥️`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthTraceOutcome {
    /// Step succeeded (`✅️`).
    Ok,
    /// Step returned `None` (`❌️`).
    Fail,
    /// Step threw `isDefEqStuck` (`💥️`).
    Stuck,
}

/// One trace event recorded during native type class resolution when `trace.Meta.synthInstance*`
/// is enabled (spec 023 FR36), replayed into Lean's `TraceState` by `slean-lean::meta::synth_shadow`.
#[derive(Clone, Debug)]
pub enum SynthTraceEvent {
    /// `trace[Meta.synthInstance.instances] #[inst_0, inst_1, ...]`
    Instances(Vec<ExprId>),
    /// `withTraceNode' `Meta.synthInstance` (`no instances for {key}` / `new goal {key}`).
    SubgoalEnter {
        /// Normalized table key (`_tc.<i>` free variables).
        key: ExprId,
        /// `true` for `"new goal {key}"`, `false` for `"no instances for {key}"`.
        has_instances: bool,
    },
    /// Matching exit of [`SynthTraceEvent::SubgoalEnter`].
    SubgoalExit,
    /// `withTraceNode `Meta.synthInstance.apply` (`apply {inst} to {ty}`).
    ApplyEnter {
        /// Instance term being applied.
        inst: ExprId,
        /// Goal type (instantiated after `try_resolve`).
        ty: ExprId,
    },
    /// Matching exit of [`SynthTraceEvent::ApplyEnter`].
    ApplyExit {
        /// Outcome of `try_resolve` / `consume` (`option_trace_result`).
        outcome: SynthTraceOutcome,
    },
    /// `withTraceNode `Meta.synthInstance.tryResolve` (`{mvar_ty} ≟ {inst_ty}`).
    TryResolveEnter {
        /// Telescope local binders `(fvar_id, user_name, binder_type)` opened by
        /// `forall_telescope_reducing`.
        binders: Vec<(u32, NameId, ExprId)>,
        /// Goal type body (instantiated post-`is_def_eq`).
        mvar_ty: ExprId,
        /// Instance target type body (instantiated post-`is_def_eq`).
        inst_ty: ExprId,
    },
    /// Matching exit of [`SynthTraceEvent::TryResolveEnter`].
    TryResolveExit {
        /// Outcome of `try_resolve` (`option_trace_result`).
        outcome: SynthTraceOutcome,
    },
    /// `trace[Meta.synthInstance] "skip answer containing metavariables {expr}"`.
    SkipMVarAnswer(ExprId),
    /// `trace[Meta.synthInstance.answer] "{cross} {ty}\n(size: {size} ≥ {max})"`.
    AnswerTooBig {
        /// Instantiated goal type.
        ty: ExprId,
        /// Consumer answer size.
        size: usize,
        /// Configured `maxResultSize`.
        max: usize,
    },
    /// `withTraceNode `Meta.synthInstance.answer` (`{ty}`).
    AnswerEnter {
        /// Instantiated goal type.
        ty: ExprId,
    },
    /// Matching exit of [`SynthTraceEvent::AnswerEnter`].
    AnswerExit,
    /// `trace[Meta.synthInstance.newAnswer] "size: {size}, val: {val}"`.
    NewAnswer {
        /// Consumer node size before `+ 1`.
        size: usize,
        /// Instantiated answer value.
        val: ExprId,
    },
    /// `trace[Meta.synthInstance.unusedArgs]` message.
    UnusedArgs {
        /// Original goal type.
        ty: ExprId,
        /// Reduced goal type with unused arguments dropped.
        reduced: ExprId,
        /// Lambda transformer from `reduced` to `ty`.
        transformer: ExprId,
    },
    /// `withTraceNode `Meta.synthInstance.resume` (`propagating {a} to subgoal {s} of {g}`).
    ResumeEnter {
        /// Answer result type.
        answer_ty: ExprId,
        /// Subgoal type.
        subgoal_ty: ExprId,
        /// Parent consumer goal type.
        goal_ty: ExprId,
    },
    /// `trace[Meta.synthInstance.resume] "size: {size}"`.
    ResumeSize {
        /// Combined `c.size + answer.size`.
        size: usize,
    },
    /// `withTraceNode `Meta.synthInstance` for a nested `synthInstance?` call.
    NestedEnter {
        /// Instantiated goal type.
        ty: ExprId,
    },
    /// `trace[Meta.synthInstance] "result {val}"` inside a nested `synthInstance?` call.
    NestedResult {
        /// Synthesized instance (or `None` when not found).
        val: Option<ExprId>,
        /// Whether the result came from the cache (`" (cached)"`).
        cached: bool,
    },
    /// Matching exit of [`SynthTraceEvent::NestedEnter`].
    NestedExit {
        /// Outcome of the nested `synthInstance?` call.
        outcome: SynthTraceOutcome,
    },
    /// Matching exit of [`SynthTraceEvent::ResumeEnter`].
    ResumeExit,
    /// `trace[Meta.synthInstance.cache] "cached: {ty}"` or `"new: {ty}"` of a nested query.
    Cache {
        /// The query's type, preprocessed.
        ty: ExprId,
        /// Whether the cache holds its answer.
        cached: bool,
    },
    /// `assignOutParams`' `trace[Meta.synthInstance]`: the answer's type is not the query's.
    ResultMismatch {
        /// The answer's type.
        result_ty: ExprId,
        /// The query's type.
        ty: ExprId,
    },
    /// `trace[Meta.synthPending] "synthPending {mvar}"`.
    SynthPending(ExprId),
    /// `trace[Meta.synthPending] "too many nested synthPending invocations"`.
    SynthPendingTooDeep,
}

/// What type class resolution needs from whoever decoded the question, beyond [`ArenaCtx`].
pub trait SynthHost: ArenaCtx {
    /// `SynthInstance.checkSystem`: an interrupt, or the query's heartbeat budget
    /// (`synthInstance.maxHeartbeats`), its native steps counted deterministically.
    fn check_system(chk: &mut Checker<'_, Self>) -> R<()>;

    /// `synthInstance.canonInstances`, read as `getRecordedOption` reads it.
    fn canon_instances(chk: &mut Checker<'_, Self>) -> bool;

    /// The key `getInstances`' memos keep `ty`'s candidates under (`None`: not kept): the type
    /// up to what `getUnify` reads of it.
    fn instances_key(chk: &mut Checker<'_, Self>, ty: ExprId) -> Option<ExprId>;

    /// The global instance index's candidates for `ty` (`getUnify` of the instance discrimination
    /// tree, in its order), kept under `key` ([`SynthHost::instances_key`]).
    fn global_instances(
        chk: &mut Checker<'_, Self>,
        ty: ExprId,
        key: Option<ExprId>,
    ) -> R<Vec<InstanceEntry>>;

    /// Whether `getInstances` leaves the instance `name` out: erased (`getErasedInstances`), or
    /// not visible to an environment that is exporting.
    fn instance_hidden(chk: &mut Checker<'_, Self>, name: NameId) -> bool;

    /// `getInstances`' global candidates (sorted, the hidden ones left out) for the types of the
    /// key `key` ([`SynthHost::instances_key`]), kept while they hold (`None`: none kept, as while
    /// exporting).
    fn instances_memo_get(
        chk: &mut Checker<'_, Self>,
        key: ExprId,
    ) -> Option<std::rc::Rc<[GlobalInstance]>>;

    /// Keeps `getInstances`' global candidates for the types of the key `key`.
    fn instances_memo_put(
        chk: &mut Checker<'_, Self>,
        key: ExprId,
        v: std::rc::Rc<[GlobalInstance]>,
    );

    /// `getInstances` on a goal whose telescope's body `ty` is not a class: Lean's `type class
    /// instance expected`, kept by the host, as [`crate::lean_exception`]'s error.
    fn not_a_class(chk: &mut Checker<'_, Self>, ty: ExprId) -> Box<slean_kernel::KernelError>;

    /// `withCurrHeartbeats` around a search: `maxHeartbeats` and `synthInstance.maxHeartbeats`
    /// count from now. The count they had, for [`SynthHost::end_heartbeats`].
    fn start_heartbeats(chk: &mut Checker<'_, Self>) -> u64;

    /// The search [`SynthHost::start_heartbeats`] opened ended: its enclosing count again.
    fn end_heartbeats(chk: &mut Checker<'_, Self>, outer: u64);

    /// `SynthInstance.main`'s handler for the search of `goal`, which ended with `e`: at a limit (a
    /// runtime exception), Lean's `failed to synthesize` error naming `goal`, no runtime exception
    /// to what is around the search, kept by the host as [`crate::lean_exception`]'s error; else
    /// `e`.
    fn search_threw(
        chk: &mut Checker<'_, Self>,
        goal: ExprId,
        e: Box<slean_kernel::KernelError>,
    ) -> Box<slean_kernel::KernelError>;

    /// The question's local context (the decoded free variables in scope), the one new
    /// metavariables of the ambient context get.
    fn scope(chk: &mut Checker<'_, Self>) -> std::rc::Rc<[u32]>;

    /// Makes `scope` the local context new metavariables get ([`SynthHost::scope`]), returning
    /// the one before: a resolution runs in its metavariable's context (`mvarId.withContext`).
    fn set_scope(chk: &mut Checker<'_, Self>, scope: std::rc::Rc<[u32]>) -> std::rc::Rc<[u32]>;

    /// The user-facing name of metavariable `m` (`MetavarDecl.userName`), anonymous when unknown.
    fn mvar_user_name(chk: &mut Checker<'_, Self>, m: ExprId) -> NameId;

    /// Whether the metavariable's depth is the context's (`MetavarDecl.depth == mctx.depth`):
    /// `mkTableKey` and `abstractMVars` turn only those into variables.
    fn mvar_at_depth(chk: &mut Checker<'_, Self>, m: ExprId) -> bool;

    /// The same for universe metavariables (`getLevelDepth`).
    fn level_mvar_at_depth(chk: &mut Checker<'_, Self>, l: LevelId) -> bool;

    /// `getOutLevelParamPositions? env c`: the universe parameters of class `c` that only output
    /// parameters use.
    fn out_level_param_positions(chk: &mut Checker<'_, Self>, c: NameId) -> Option<Vec<u32>>;

    /// `synthInstance.maxSize`: a nested resolution's `maxResultSize`.
    fn max_result_size(chk: &mut Checker<'_, Self>) -> usize;

    /// Records a tried global instance declaration when `diagnostics` is enabled.
    fn record_instance(_chk: &mut Checker<'_, Self>, _name: NameId) {}

    /// `recordSynthPendingFailure type` (with `diagnostics` on): `synthPending` met
    /// `maxSynthPendingDepth` on a metavariable of class type `ty`. Lean's message keeps the
    /// metavariable context of that moment, so the host records `ty` as it instantiates then.
    fn record_synth_pending_failure(_chk: &mut Checker<'_, Self>, _ty: ExprId) {}

    /// Whether `trace.Meta.synthInstance*` event recording is enabled for this query (false on
    /// normal runs: single predicted branch, zero tracing allocations).
    fn tracing(_chk: &Checker<'_, Self>) -> bool {
        false
    }

    /// Appends a [`SynthTraceEvent`] and returns its index (used when [`SynthHost::tracing`] is
    /// true).
    fn trace_push(_chk: &mut Checker<'_, Self>, _ev: SynthTraceEvent) -> usize {
        0
    }

    /// Patches an earlier [`SynthTraceEvent`] in place (e.g. post-body header fields for
    /// `withTraceNode`).
    fn trace_patch(
        _chk: &mut Checker<'_, Self>,
        _idx: usize,
        _f: impl FnOnce(&mut SynthTraceEvent),
    ) {
    }

    /// Whether a nested resolution may run now: `false` while the instance index is held by the
    /// lookup it is nested in (`getUnify`'s reduction, through smart unfolding's `synthPending`),
    /// whose question then declines.
    fn nested_ready(_chk: &mut Checker<'_, Self>) -> bool {
        true
    }

    /// The nested resolutions' cache (`Meta.Cache.synthInstance` for the queries `synthPending`
    /// runs): their raw key ([`NestedKey`]) to the search's answer.
    fn nested_cache<'c>(
        chk: &'c mut Checker<'_, Self>,
        tier: NestedTier,
    ) -> &'c mut FxHashMap<NestedKey, (Option<AbstractResult>, u8)>;

    /// Records a resolution's answer in [`SynthHost::nested_cache`] (a question the engine declines
    /// drops the answers it recorded: Lean answers it, filling its own cache).
    fn nested_insert(
        chk: &mut Checker<'_, Self>,
        tier: NestedTier,
        key: NestedKey,
        v: (Option<AbstractResult>, u8),
    );

    /// `findCachedResult?` in Meta's resolution cache for a nested query of kind `kind` whose key
    /// `key` mentions the question's variables only: the entry for its raw key, else, for a query
    /// without metavariables, for its `SynthNorm` key (whose entries outlive the declaration that
    /// made them), as its value and the reads it rests on; `None` where Meta's cache has none (or
    /// the host no such cache).
    fn lean_cache_find(
        _chk: &mut Checker<'_, Self>,
        _key: ExprId,
        _kind: PreprocessKind,
    ) -> R<Option<(Option<AbstractResult>, u8)>> {
        Ok(None)
    }

    /// `cacheResult` for the answer `r` (resting on the reads `reads`) of such a query, missing from
    /// Meta's cache: Meta's cache gets it with the question's answer.
    fn lean_cache_add(
        _chk: &mut Checker<'_, Self>,
        _key: ExprId,
        _r: &Option<AbstractResult>,
        _reads: u8,
    ) {
    }
}

// ---------------------------------------------------------------------------------------------
// Meta steps on the arena.

fn mctx<'c, C: ArenaCtx>(chk: &'c mut Checker<'_, C>) -> &'c mut MCtx {
    chk.ctx.mctx_mut()
}

/// `MetavarContext` snapshot of the question (`getMCtx`).
fn snapshot<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> Snap {
    chk.ctx.mctx_mut().snapshot()
}

/// `mkFreshExprMVar ty .natural .anonymous` in the local context `scope`.
fn mk_fresh_expr_mvar<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    scope: std::rc::Rc<[u32]>,
) -> ExprId {
    chk.ctx
        .mctx_mut()
        .mk_fresh_aux_mvar(&mut chk.st, ty, scope, 0)
}

/// `mkFreshLevelMVar`
fn mk_fresh_level_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> LevelId {
    chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st)
}

/// `e.headBeta`
fn head_beta<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if chk.st.expr(e).kind() != slean_term::ExprKind::App
        || chk.st.expr(chk.st.app_head(e)).kind() != slean_term::ExprKind::Lam
    {
        return e;
    }
    let (f, args) = crate::app_spine_small(&chk.st, e);
    crate::beta_rev(chk, f, &args, false)
}

/// `isClassQuick? e`: `Some(Some c)`, `Some(None)` (`.none`) or `None` (`.undef`).
fn is_class_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Option<NameId>> {
    let quick_const = |chk: &mut Checker<'_, C>, n: NameId| -> Option<Option<NameId>> {
        if C::is_class(chk, n) {
            return Some(Some(n));
        }
        match chk.find_or_load_const(n) {
            // `getConstTemp?`'s `getDefInfoTemp`: a definition may unfold at `default` and `all`,
            // below them only a reducible one.
            Some(c) if matches!(*c, slean_term::decl::ConstantInfo::Defn(_)) => {
                let t = chk.ctx.config().transparency;
                if matches!(t, Transparency::Default | Transparency::All) || C::is_reducible(chk, n)
                {
                    None
                } else {
                    Some(None)
                }
            }
            _ => Some(None),
        }
    };
    match chk.st.expr_view(e) {
        ExprView::BVar(_)
        | ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::FVar(_)
        | ExprView::Sort(_)
        | ExprView::Lam(..) => Some(None),
        ExprView::Let(..) | ExprView::Proj(..) => None,
        ExprView::Pi(_, _, b, _) => is_class_quick(chk, b),
        ExprView::MData(_, x) => is_class_quick(chk, x),
        ExprView::Const(n, _) => quick_const(chk, n),
        ExprView::MVar(_) => {
            crate::ensure_mvar(chk, e);
            match chk.ctx.mctx().value(e) {
                Some(v) => is_class_quick(chk, v),
                None => Some(None),
            }
        }
        ExprView::App(..) => {
            let f = chk.st.app_head(e);
            match chk.st.expr_view(f) {
                ExprView::Const(n, _) => quick_const(chk, n),
                ExprView::Lam(..) => None,
                ExprView::MVar(_) => {
                    crate::ensure_mvar(chk, f);
                    let Some(v) = chk.ctx.mctx().value(f) else {
                        return Some(None);
                    };
                    let vf = chk.st.app_head(v);
                    match chk.st.expr_view(vf) {
                        ExprView::Const(n, _) => quick_const(chk, n),
                        _ => None,
                    }
                }
                _ => Some(None),
            }
        }
    }
}

/// `isClass? type` (its exceptions are `none`), for any checker context: the free variables of
/// `isClassExpensive?`'s telescope take their names as Lean's do (its local instances are not
/// kept: nothing in it reads them).
pub fn is_class<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<NameId>> {
    match is_class_quick(chk, ty) {
        Some(r) => Ok(r),
        None => {
            // `isClassExpensive?`: at reducible, the telescope of `whnf`s, its body's head.
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Reducible;
            let r = C::with_config(chk, cfg, |chk| {
                telescope_reducing(chk, ty, true, |chk, _, body| {
                    let f = chk.st.app_head(body);
                    Ok(match chk.st.expr_view(f) {
                        ExprView::Const(c, _) if C::is_class(chk, c) => Some(c),
                        _ => None,
                    })
                })
            });
            match r {
                Ok(c) => Ok(c),
                // `try … catch _ => return none`; a step outside the engine's subset declines.
                Err(e) if is_decline(&e) && !crate::caught(chk, &e) => Err(e),
                Err(_) => Ok(None),
            }
        }
    }
}

fn is_decline(e: &slean_kernel::KernelError) -> bool {
    matches!(e.failure, slean_kernel::Failure::Decline)
}

/// `withNewLocalInstancesImp fvars j`: each of `fvars[j..]` whose type is a class becomes a
/// local instance in [`ArenaCtx::local_instances`] (returning the length before, to restore on
/// scope exit).
pub fn with_new_local_instances<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    fvars: &[ExprId],
    j: usize,
) -> R<usize> {
    let before = C::local_instances(chk).len();
    for &x in &fvars[j..] {
        let ty = chk.local_decl(x).expect("a telescope's variable").ty;
        if let Some(c) = is_class(chk, ty)? {
            // `isImplementationDetail` names (`_`-prefixed internal ones) are never a binder's.
            C::local_instances(chk).push((c, x));
        }
    }
    Ok(before)
}

/// `forallTelescopeReducing type k (whnfType)`: the type and the body reduced with `whnf` to
/// find more binders; `k` gets the fresh free variables and the body, with the binders whose
/// types are classes as local instances.
pub fn forall_telescope_reducing<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    whnf_type: bool,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    telescope_reducing(chk, ty, whnf_type, k)
}

/// `forallTelescopeReducingAux type none k (cleanupAnnotations := false) whnfType`.
pub(crate) fn telescope_reducing<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    whnf_type: bool,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    let t = chk.whnf(ty)?;
    if !matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
        return k(chk, &[], if whnf_type { t } else { ty });
    }
    telescope(chk, t, true, whnf_type, k)
}

/// `forallTelescope type k`.
pub fn forall_telescope<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    telescope(chk, ty, false, false, k)
}

/// `forallTelescopeReducingAuxAux reducing none type k (cleanupAnnotations := false)
/// whnfTypeIfReducing`.
fn telescope<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    reducing: bool,
    whnf_type: bool,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    let before = C::local_instances(chk).len();
    let r = (|| {
        let mut fvars: Vec<ExprId> = Vec::new();
        let mut j = 0;
        let mut t = ty;
        loop {
            if let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
                let d = chk.instantiate_rev(d, &fvars[j..]);
                // `mkFreshFVarId`, its name's index noted (a local hypothesis's origin: `simp`'s
                // congruence hypotheses).
                let x = crate::fresh_local(chk, n, d, bi, None);
                fvars.push(x);
                t = b;
                continue;
            }
            let body = chk.instantiate_rev(t, &fvars[j..]);
            with_new_local_instances(chk, &fvars, j)?;
            if reducing {
                let w = chk.whnf(body)?;
                if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                    j = fvars.len();
                    t = w;
                    continue;
                }
                break k(chk, &fvars, if whnf_type { w } else { body });
            }
            break k(chk, &fvars, body);
        }
    })();
    C::local_instances(chk).truncate(before);
    r
}

/// `withLocalDecl name .default type k`.
fn with_local_decl<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    name: NameId,
    ty: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<T>,
) -> R<T> {
    // `mkFreshFVarId`
    let x = crate::fresh_local(chk, name, ty, BinderInfo::Default, None);
    let before = C::local_instances(chk).len();
    let r = with_new_local_instances(chk, &[x], 0).and_then(|_| k(chk, x));
    C::local_instances(chk).truncate(before);
    r
}

/// `elimMVarDeps xs e` for the metavariables type class resolution makes (none of them has one
/// of `xs` in its local context: they are made outside the telescopes): the assigned ones
/// instantiated ([`crate::elim_inst`]).
fn elim_mvar_deps<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    crate::elim_inst(chk, e)
}

/// `mkBinding isLambda lctx xs e (usedOnly := false) (usedLetOnly := true) etaReduce
/// (generalizeNondepLet := true)`, `xs` the checker's own variables.
fn mk_binding<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lambda: bool,
    xs: &[ExprId],
    e: ExprId,
    eta_reduce: bool,
) -> R<ExprId> {
    let e = elim_mvar_deps(chk, e);
    let mut r = chk.abstract_fvars(e, xs);
    for i in (0..xs.len()).rev() {
        let Some(decl) = chk.local_decl(xs[i]) else {
            return decline("mkBinding: a variable the checker does not declare");
        };
        if let Some(value) = decl.value {
            // A `let` variable: nondependent ones are generalized, the others kept when used.
            let _ = value;
            return decline("mkBinding: a let variable");
        }
        let ty = head_beta(chk, decl.ty);
        let ty = elim_mvar_deps(chk, ty);
        let ty = chk.abstract_fvars(ty, &xs[..i]);
        r = if lambda {
            mk_lambda_eta(chk, decl.name, decl.bi, ty, r, eta_reduce)
        } else {
            chk.st.mk_pi(decl.name, ty, r, decl.bi)
        };
    }
    Ok(r)
}

/// `mkLambda' x bi t b etaReduce`.
fn mk_lambda_eta<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    x: NameId,
    bi: BinderInfo,
    t: ExprId,
    b: ExprId,
    eta_reduce: bool,
) -> ExprId {
    if eta_reduce
        && let ExprView::App(f, a) = chk.st.expr_view(b)
        && matches!(chk.st.expr_view(a), ExprView::BVar(0))
        && !chk.has_loose_bvar(f, 0)
    {
        return chk.lower_loose_bvars(f, 1, 1);
    }
    chk.st.mk_lam(x, t, b, bi)
}

/// `mkForallFVars xs e` (type class resolution's flags: not `usedOnly`, `usedLetOnly`, eta).
pub fn mk_forall_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(e);
    }
    mk_binding(chk, false, xs, e, false)
}

/// `mkLambdaFVars xs e (etaReduce := eta_reduce)`.
pub fn mk_lambda_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
    eta_reduce: bool,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(e);
    }
    mk_binding(chk, true, xs, e, eta_reduce)
}

/// `abstractMVars e (levels := true)`: the metavariables at the context's depth abstracted, each
/// expression one a fresh free variable (its name taken from the generator) bound by a leading
/// `fun`, each universe one a parameter `_abstMVar.<i>`.
pub fn abstract_mvars<C: SynthHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<AbstractResult> {
    let e = inst(chk, e);
    let abst = chk.st.mk_name_str(NameId::ANONYMOUS, "_abstMVar");
    let x = chk.st.mk_name_str(NameId::ANONYMOUS, "x");
    let mut s = Abst {
        abst,
        x,
        param_names: Vec::new(),
        fvars: Vec::new(),
        mvars: Vec::new(),
        lmap: FxHashMap::default(),
        emap: FxHashMap::default(),
    };
    let e = s.expr(chk, e)?;
    let expr = mk_lambda_fvars(chk, &s.fvars, e, false)?;
    Ok(AbstractResult {
        param_names: s.param_names,
        num_mvars: s.fvars.len(),
        mvars: s.mvars,
        expr,
    })
}

struct Abst {
    abst: NameId,
    x: NameId,
    param_names: Vec<NameId>,
    fvars: Vec<ExprId>,
    /// The metavariables abstracted, in order (`mvars`).
    mvars: Vec<ExprId>,
    lmap: FxHashMap<LevelId, LevelId>,
    emap: FxHashMap<ExprId, ExprId>,
}

impl Abst {
    fn level<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, u: LevelId) -> LevelId {
        if !chk.st.level(u).has_mvar() {
            return u;
        }
        match chk.st.level_view(u) {
            LevelView::Succ(v) => {
                let v = self.level(chk, v);
                chk.st.mk_succ(v)
            }
            // `updateMax!`/`updateIMax!`: `mkLevelMax'`, and `simpLevelMax'` when neither side
            // changed (the node kept unless a simplification applies).
            LevelView::Max(v, w) => {
                let (v, w) = (self.level(chk, v), self.level(chk, w));
                crate::level::mk_level_max_prime(chk, v, w)
            }
            LevelView::IMax(v, w) => {
                let (v, w) = (self.level(chk, v), self.level(chk, w));
                crate::level::mk_level_imax_prime(chk, v, w)
            }
            LevelView::MVar(_) => {
                if !C::level_mvar_at_depth(chk, u) {
                    return u;
                }
                if let Some(&p) = self.lmap.get(&u) {
                    return p;
                }
                let n = chk.st.mk_name_num(self.abst, self.param_names.len() as u64);
                let p = chk.st.mk_param(n);
                self.param_names.push(n);
                self.lmap.insert(u, p);
                p
            }
            _ => u,
        }
    }

    fn expr<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
        if !chk.st.expr(e).has_mvar() {
            return Ok(e);
        }
        Ok(match chk.st.expr_view(e) {
            ExprView::Sort(u) => {
                let u = self.level(chk, u);
                chk.st.mk_sort(u)
            }
            ExprView::Const(c, ls) => {
                let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
                let us: Vec<LevelId> = us.into_iter().map(|u| self.level(chk, u)).collect();
                let ls = chk.st.intern_levels(&us);
                chk.st.mk_const(c, ls)
            }
            ExprView::Proj(n, i, x) => {
                let x = self.expr(chk, x)?;
                chk.st.mk_proj(n, i, x)
            }
            ExprView::App(f, a) => {
                let (f, a) = (self.expr(chk, f)?, self.expr(chk, a)?);
                chk.st.mk_app(f, a)
            }
            ExprView::MData(m, x) => {
                let x = self.expr(chk, x)?;
                chk.st.mk_mdata(m, x)
            }
            ExprView::Lam(n, d, b, bi) => {
                let (d, b) = (self.expr(chk, d)?, self.expr(chk, b)?);
                chk.st.mk_lam(n, d, b, bi)
            }
            ExprView::Pi(n, d, b, bi) => {
                let (d, b) = (self.expr(chk, d)?, self.expr(chk, b)?);
                chk.st.mk_pi(n, d, b, bi)
            }
            ExprView::Let(n, t, v, b, nd) => {
                let (t, v, b) = (self.expr(chk, t)?, self.expr(chk, v)?, self.expr(chk, b)?);
                chk.st.mk_let(n, t, v, b, nd)
            }
            ExprView::MVar(_) => {
                if !C::mvar_at_depth(chk, e) {
                    return Ok(e);
                }
                if let Some(&x) = self.emap.get(&e) {
                    return Ok(x);
                }
                crate::ensure_mvar(chk, e);
                let Some(ty) = chk.ctx.mctx().decl(e).map(|d| d.ty) else {
                    return decline("abstractMVars: a metavariable without a declaration");
                };
                let ty = inst(chk, ty);
                let ty = self.expr(chk, ty)?;
                let user = C::mvar_user_name(chk, e);
                let name = if user == NameId::ANONYMOUS {
                    // `(`x).appendIndexAfter fvars.size`
                    append_index_after(chk, self.x, self.fvars.len() as u64)
                } else {
                    user
                };
                // `mkFreshFVarId`
                let x = crate::fresh_local(chk, name, ty, BinderInfo::Default, None);
                self.emap.insert(e, x);
                self.fvars.push(x);
                self.mvars.push(e);
                x
            }
            _ => e,
        })
    }
}

/// `n.appendIndexAfter idx`: `x` and 3 give `x_3`.
fn append_index_after<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: NameId, idx: u64) -> NameId {
    match chk.st.name_view(n) {
        NameView::Str(p, s) => {
            let s = format!("{}_{idx}", chk.st.str(s));
            chk.st.mk_name_str(p, &s)
        }
        _ => {
            let s = format!("_{idx}");
            chk.st.mk_name_str(n, &s)
        }
    }
}

/// `openAbstractMVarsResult a`'s value: fresh universe metavariables for the parameters, then
/// `lambdaMetaTelescope e (some numMVars)`: a fresh natural metavariable for each abstracted one.
pub fn open_abstract_mvars_result<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    a: &AbstractResult,
) -> R<ExprId> {
    let us: Vec<LevelId> = a
        .param_names
        .iter()
        .map(|_| mk_fresh_level_mvar(chk))
        .collect();
    let mut e = chk.instantiate_level_params(a.expr, &a.param_names, &us);
    let scope = C::scope(chk);
    let mut mvars: Vec<ExprId> = Vec::new();
    while mvars.len() < a.num_mvars {
        let ExprView::Lam(_, d, b, _) = chk.st.expr_view(e) else {
            break;
        };
        let d = chk.instantiate_rev(d, &mvars);
        let m = mk_fresh_expr_mvar(chk, d, scope.clone());
        mvars.push(m);
        e = b;
    }
    Ok(chk.instantiate_rev(e, &mvars))
}

/// `getInstances type`: the candidates, tried last first.
pub fn get_instances<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Vec<Instance>> {
    // The local instances before the telescope adds its own (Lean reads them first).
    let locals: Vec<(NameId, ExprId)> = C::local_instances(chk).clone();
    // A class (an inductive type) applied: the telescope opens nothing and `whnf` leaves it as
    // it is, so `isClass?` is its head.
    let quick = {
        let h = chk.st.app_head(ty);
        match chk.st.expr_view(h) {
            ExprView::Const(c, _)
                if C::is_class(chk, c)
                    && matches!(
                        chk.find_or_load_const(c).as_deref(),
                        Some(slean_term::decl::ConstantInfo::Induct(_))
                    ) =>
            {
                Some(c)
            }
            _ => None,
        }
    };
    if let Some(class_name) = quick {
        return instances_of(chk, ty, class_name, locals);
    }
    forall_telescope_reducing(chk, ty, false, move |chk, _, ty| {
        let Some(class_name) = is_class(chk, ty)? else {
            return Err(C::not_a_class(chk, ty));
        };
        instances_of(chk, ty, class_name, locals)
    })
}

/// `getInstances`' candidates once the class is known: the global ones by priority, then the
/// local ones of the class.
fn instances_of<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    class_name: NameId,
    locals: Vec<(NameId, ExprId)>,
) -> R<Vec<Instance>> {
    {
        let key = C::instances_key(chk, ty);
        let kept = key.and_then(|k| C::instances_memo_get(chk, k));
        let globals = match kept {
            Some(g) => g,
            None => {
                let mut entries = C::global_instances(chk, ty, key)?;
                // `insertionSort fun e₁ e₂ => e₁.priority < e₂.priority`: stable.
                for i in 1..entries.len() {
                    let mut j = i;
                    while j > 0 && entries[j].priority < entries[j - 1].priority {
                        entries.swap(j, j - 1);
                        j -= 1;
                    }
                }
                let mut g = Vec::with_capacity(entries.len());
                for e in entries {
                    if C::instance_hidden(chk, e.name) {
                        continue;
                    }
                    g.push(GlobalInstance {
                        name: e.name,
                        num_levels: e.num_levels,
                        synth_order: e.synth_order,
                    });
                }
                let g: std::rc::Rc<[GlobalInstance]> = g.into();
                if let Some(k) = key {
                    C::instances_memo_put(chk, k, g.clone());
                }
                g
            }
        };
        // `e.val.updateConst! (← us.mapM (fun _ => mkFreshLevelMVar))`, for each candidate now:
        // the names now, the metavariables when the candidate is tried ([`Instance::make`]).
        let mut out: Vec<Instance> = Vec::with_capacity(globals.len());
        let (prefix, depth) = (chk.ctx.mctx().ngen.prefix, chk.ctx.mctx().depth);
        for g in globals.iter() {
            let base = chk.ctx.mctx_mut().reserve_names(g.num_levels);
            out.push(Instance {
                val: InstanceVal::Global {
                    name: g.name,
                    prefix,
                    base,
                    num_levels: g.num_levels,
                    depth,
                },
                synth_order: g.synth_order.clone(),
            });
        }
        for (cls, fvar) in locals {
            if cls != class_name {
                continue;
            }
            let fvar_ty = crate::infer::infer_type(chk, fvar)?;
            let synth_order = forall_telescope_reducing(chk, fvar_ty, false, |chk, xs, _| {
                let mut order = Vec::new();
                for (i, &x) in xs.iter().enumerate() {
                    if chk
                        .local_decl(x)
                        .is_some_and(|d| d.bi == BinderInfo::InstImplicit)
                    {
                        order.push(i as u32);
                    }
                }
                Ok(order.into())
            })?;
            out.push(Instance {
                val: InstanceVal::Local(fvar),
                synth_order,
            });
        }
        if C::tracing(chk) {
            let vals: Vec<ExprId> = out.iter().map(|i| i.make(chk)).collect();
            C::trace_push(chk, SynthTraceEvent::Instances(vals));
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------------------------
// `mkTableKey`: assignable metavariables become `_tc.<i>` free variables (universe metavariables
// `_tc.<i>` parameters), numbered in order of appearance.

/// `mkTableKey`'s free variables `_tc.<i>`: ids with bit 30 set, which no local context reaches
/// (the checker numbers its own from 0, Meta's decoded ones have bit 31 set). A key is only ever
/// compared, never given to the checker.
pub const TC_FVAR: u32 = 1 << 30;

struct TableKey {
    tc: NameId,
    next_idx: u64,
    lmap: FxHashMap<LevelId, LevelId>,
    emap: FxHashMap<ExprId, ExprId>,
    /// `normExpr`'s results for this key's shared subterms (Lean's `normExpr` is a tree walk;
    /// each shared subterm normalized once gives the same key, its variables numbered at their
    /// first appearance either way), with the visits Lean's walk makes in each.
    memo: FxHashMap<ExprId, (ExprId, u64)>,
    /// The visits of nodes with metavariables Lean's tree walk makes (spec 001 FR5).
    visits: u64,
}

impl TableKey {
    fn level<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, u: LevelId) -> LevelId {
        if !chk.st.level(u).has_mvar() {
            return u;
        }
        match chk.st.level_view(u) {
            LevelView::Succ(a) => {
                let a = self.level(chk, a);
                chk.st.mk_succ(a)
            }
            // `updateMax!`/`updateIMax!` (`mkLevelMax'`; `simpLevelMax'` when unchanged).
            LevelView::Max(a, b) => {
                let (a, b) = (self.level(chk, a), self.level(chk, b));
                crate::level::mk_level_max_prime(chk, a, b)
            }
            LevelView::IMax(a, b) => {
                let (a, b) = (self.level(chk, a), self.level(chk, b));
                crate::level::mk_level_imax_prime(chk, a, b)
            }
            LevelView::MVar(_) => {
                if !C::level_mvar_at_depth(chk, u) {
                    return u;
                }
                if let Some(&v) = self.lmap.get(&u) {
                    return v;
                }
                let n = chk.st.mk_name_num(self.tc, self.next_idx);
                self.next_idx += 1;
                let v = chk.st.mk_param(n);
                self.lmap.insert(u, v);
                v
            }
            _ => u,
        }
    }

    fn expr<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
        if !chk.st.expr(e).has_mvar() {
            return e;
        }
        if let Some(&(r, v)) = self.memo.get(&e) {
            self.visits += v;
            return r;
        }
        let before = self.visits;
        self.visits += 1;
        let r = match chk.st.expr_view(e) {
            ExprView::Const(c, ls) => {
                let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
                let us: Vec<LevelId> = us.into_iter().map(|u| self.level(chk, u)).collect();
                let ls = chk.st.intern_levels(&us);
                chk.st.mk_const(c, ls)
            }
            ExprView::Sort(u) => {
                let u = self.level(chk, u);
                chk.st.mk_sort(u)
            }
            ExprView::App(f, a) => {
                let (f, a) = (self.expr(chk, f), self.expr(chk, a));
                chk.st.mk_app(f, a)
            }
            ExprView::Let(x, t, v, b, nondep) => {
                let (t, v, b) = (self.expr(chk, t), self.expr(chk, v), self.expr(chk, b));
                chk.st.mk_let(x, t, v, b, nondep)
            }
            ExprView::Pi(x, d, b, bi) => {
                let (d, b) = (self.expr(chk, d), self.expr(chk, b));
                chk.st.mk_pi(x, d, b, bi)
            }
            ExprView::Lam(x, d, b, bi) => {
                let (d, b) = (self.expr(chk, d), self.expr(chk, b));
                chk.st.mk_lam(x, d, b, bi)
            }
            ExprView::MData(m, b) => {
                let b = self.expr(chk, b);
                chk.st.mk_mdata(m, b)
            }
            ExprView::Proj(s, i, b) => {
                let b = self.expr(chk, b);
                chk.st.mk_proj(s, i, b)
            }
            ExprView::MVar(_) => {
                if !C::mvar_at_depth(chk, e) {
                    e
                } else if let Some(&v) = self.emap.get(&e) {
                    v
                } else {
                    let i = self.next_idx;
                    self.next_idx += 1;
                    let v = chk.st.mk_fvar(FVarId(TC_FVAR | i as u32));
                    self.emap.insert(e, v);
                    v
                }
            }
            _ => e,
        };
        self.memo.insert(e, (r, self.visits - before));
        r
    }
}

/// `mkTableKey e` (`e` has no assigned metavariables).
pub fn mk_table_key<C: SynthHost>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let tc = chk.st.mk_name_str(NameId::ANONYMOUS, "_tc");
    let mut s = TableKey {
        tc,
        next_idx: 0,
        lmap: FxHashMap::default(),
        emap: FxHashMap::default(),
        memo: FxHashMap::default(),
        visits: 0,
    };
    let k = s.expr(chk, e);
    // spec 001 FR5: Lean's `normExpr` runs in `StateM`, a `(result, state)` pair per visit of a
    // node with metavariables, which this walk does not allocate (as the port's `mkTableKey`).
    chk.ctx.charge_heartbeats(s.visits);
    k
}

// ---------------------------------------------------------------------------------------------
// Goals.

/// `getSubgoals lctx localInsts xs inst`: the instance applied to fresh metavariables (one per
/// argument, abstracted over `xs` and made in the local context `scope` the resolution started
/// from), its type's body, and the metavariables of its instance-implicit arguments in synthesis
/// order.
fn get_subgoals<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    scope: &std::rc::Rc<[u32]>,
    xs: &[ExprId],
    inst: &Instance,
) -> R<(Vec<ExprId>, ExprId, ExprId)> {
    let mut inst_val = inst.make(chk);
    let mut inst_type = crate::infer::infer_type(chk, inst_val)?;
    let mut mvars: Vec<ExprId> = Vec::new();
    let mut subst: Vec<ExprId> = Vec::new();
    loop {
        if let ExprView::Pi(_, d, b, _) = chk.st.expr_view(inst_type) {
            let d = chk.instantiate_rev(d, &subst);
            let t = mk_forall_fvars(chk, xs, d)?;
            let mvar = mk_fresh_expr_mvar(chk, t, scope.clone());
            let applied = chk.st.mk_apps(mvar, xs);
            subst.push(applied);
            inst_val = chk.st.mk_app(inst_val, applied);
            inst_type = b;
            mvars.push(mvar);
        } else {
            let t = chk.instantiate_rev(inst_type, &subst);
            inst_type = chk.whnf(t)?;
            inst_val = chk.instantiate_rev(inst_val, &subst);
            subst.clear();
            if !matches!(chk.st.expr_view(inst_type), ExprView::Pi(..)) {
                break;
            }
        }
    }
    let inst_val = chk.instantiate_rev(inst_val, &subst);
    let inst_type_body = chk.instantiate_rev(inst_type, &subst);
    let subgoals = inst
        .synth_order
        .iter()
        .map(|&i| mvars[i as usize])
        .collect();
    Ok((subgoals, inst_val, inst_type_body))
}

/// `tryResolve mvar inst`: the metavariable context and the subgoals when `inst` applies.
fn try_resolve<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    mvar: ExprId,
    instance: &Instance,
) -> R<Option<(Snap, Vec<ExprId>)>> {
    if let InstanceVal::Global { name, .. } = instance.val {
        C::record_instance(chk, name);
    }
    let mvar_type = crate::infer::infer_type(chk, mvar)?;
    let scope = C::scope(chk);
    forall_telescope_reducing(chk, mvar_type, false, |chk, xs, mvar_type_body| {
        let (subgoals, inst_val, inst_type_body) = get_subgoals(chk, &scope, xs, instance)?;
        for &g in &subgoals {
            mctx(chk).mark_instance_typed(g);
        }
        let tr_pos = if C::tracing(chk) {
            let binders: Vec<(u32, NameId, ExprId)> = xs
                .iter()
                .filter_map(|&x| {
                    let ExprView::FVar(slean_term::FVarId(id)) = chk.st.expr_view(x) else {
                        return None;
                    };
                    let d = chk.local_decl(x)?;
                    Some((id, d.name, d.ty))
                })
                .collect();
            Some(C::trace_push(
                chk,
                SynthTraceEvent::TryResolveEnter {
                    binders,
                    mvar_ty: mvar_type_body,
                    inst_ty: inst_type_body,
                },
            ))
        } else {
            None
        };
        let res = (|| -> R<Option<(Snap, Vec<ExprId>)>> {
            if crate::defeq::is_def_eq(chk, mvar_type_body, inst_type_body)? {
                let inst_val = mk_lambda_fvars(chk, xs, inst_val, true)?;
                let t = inst(chk, mvar_type_body);
                if !chk.st.expr(t).has_expr_mvar() {
                    assign(chk, mvar, inst_val);
                } else if !crate::defeq::is_def_eq(chk, mvar, inst_val)? {
                    return Ok(None);
                }
                return Ok(Some((snapshot(chk), subgoals)));
            }
            Ok(None)
        })();
        if let Some(pos) = tr_pos {
            let a = inst(chk, mvar_type_body);
            let b = inst(chk, inst_type_body);
            C::trace_patch(chk, pos, |ev| {
                if let SynthTraceEvent::TryResolveEnter {
                    mvar_ty, inst_ty, ..
                } = ev
                {
                    *mvar_ty = a;
                    *inst_ty = b;
                }
            });
            let outcome = match &res {
                Ok(Some(_)) => SynthTraceOutcome::Ok,
                Ok(None) => SynthTraceOutcome::Fail,
                Err(_) => SynthTraceOutcome::Stuck,
            };
            C::trace_push(chk, SynthTraceEvent::TryResolveExit { outcome });
        }
        res
    })
}

/// `mvarId.assign val`.
fn assign<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: ExprId, val: ExprId) {
    mctx(chk).assign(mvar, val);
}

/// `hasUnusedArguments type`.
fn has_unused_arguments<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, _, b, _) => !chk.has_loose_bvar(b, 0) || has_unused_arguments(chk, b),
        _ => false,
    }
}

/// The free variables of `e` (`collectFVars`), added to `used`.
fn collect_fvars<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, used: &mut FxHashSet<ExprId>) {
    used.extend(fvars_in_order(chk, e));
}

// ---------------------------------------------------------------------------------------------
// Tables.

struct GeneratorNode {
    mvar: ExprId,
    key: ExprId,
    mctx: Snap,
    instances: Vec<Instance>,
    curr_instance_idx: usize,
    type_has_mvars: bool,
}

#[derive(Clone)]
struct ConsumerNode {
    mvar: ExprId,
    key: ExprId,
    mctx: Snap,
    /// `subgoals : List Expr`, first first.
    subgoals: Vec<ExprId>,
    size: usize,
}

#[derive(Clone)]
enum Waiter {
    ConsumerNode(ConsumerNode),
    Root,
}

#[derive(Clone)]
struct Answer {
    result: AbstractResult,
    result_type: ExprId,
    size: usize,
}

struct TableEntry {
    waiters: Vec<Waiter>,
    answers: Vec<Answer>,
}

/// `SynthInstance.State` and the loop over it.
struct Synth {
    max_result_size: usize,
    result: Option<AbstractResult>,
    generator_stack: Vec<GeneratorNode>,
    resume_stack: Vec<(ConsumerNode, Answer)>,
    /// `tableEntries`, by the keys' [`eqv_key_of`] (Lean's `HashMap Expr` compares them with
    /// `Expr.eqv`).
    table: FxHashMap<ExprId, TableEntry>,
    redf: NameId,
}

/// `withMCtx mctx k`: switches the version-tree cursor to `mctx` and runs `k` (without walking
/// back to the root after `k`, so DFS steps stay O(1) and consecutive calls on the same `Snap`
/// keep `InstMemo` warm; [`main`] restores the initial snapshot once on exit).
fn with_mctx<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    mctx: &Snap,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    chk.ctx.mctx_mut().switch_to(mctx);
    k(chk)
}

impl Synth {
    /// `mkGeneratorNode? key mvar`.
    fn mk_generator_node<C: SynthHost>(
        chk: &mut Checker<'_, C>,
        key: ExprId,
        mvar: ExprId,
    ) -> R<Option<GeneratorNode>> {
        let t = crate::infer::infer_type(chk, mvar)?;
        let mvar_type = inst(chk, t);
        let instances = get_instances(chk, mvar_type)?;
        if instances.is_empty() {
            return Ok(None);
        }
        let n = instances.len();
        Ok(Some(GeneratorNode {
            mvar,
            key,
            mctx: snapshot(chk),
            instances,
            type_has_mvars: chk.st.expr(mvar_type).has_mvar(),
            curr_instance_idx: n,
        }))
    }

    /// `newSubgoal mctx key mvar waiter`.
    fn new_subgoal<C: SynthHost>(
        &mut self,
        chk: &mut Checker<'_, C>,
        mctx: &Snap,
        key: ExprId,
        mvar: ExprId,
        waiter: Waiter,
    ) -> R<()> {
        with_mctx(chk, mctx, |chk| {
            crate::trace(|| format!("new goal {}", chk.pp(key)));
            let tr_pos = C::tracing(chk).then(|| {
                C::trace_push(
                    chk,
                    SynthTraceEvent::SubgoalEnter {
                        key,
                        has_instances: false,
                    },
                )
            });
            let node_res = Self::mk_generator_node(chk, key, mvar);
            match node_res {
                Ok(Some(node)) => {
                    if let Some(pos) = tr_pos {
                        C::trace_patch(chk, pos, |ev| {
                            if let SynthTraceEvent::SubgoalEnter { has_instances, .. } = ev {
                                *has_instances = true;
                            }
                        });
                        C::trace_push(chk, SynthTraceEvent::SubgoalExit);
                    }
                    self.generator_stack.push(node);
                    let k = eqv_key_of(&mut chk.st, key);
                    self.table.insert(
                        k,
                        TableEntry {
                            waiters: vec![waiter],
                            answers: Vec::new(),
                        },
                    );
                    Ok(())
                }
                Ok(None) => {
                    if tr_pos.is_some() {
                        C::trace_push(chk, SynthTraceEvent::SubgoalExit);
                    }
                    Ok(())
                }
                Err(e) => {
                    if tr_pos.is_some() {
                        C::trace_push(chk, SynthTraceEvent::SubgoalExit);
                    }
                    Err(e)
                }
            }
        })
    }

    /// `mkTableKeyFor mctx mvar`.
    fn mk_table_key_for<C: SynthHost>(
        chk: &mut Checker<'_, C>,
        mctx: &Snap,
        mvar: ExprId,
    ) -> R<ExprId> {
        with_mctx(chk, mctx, |chk| {
            let t = crate::infer::infer_type(chk, mvar)?;
            let t = inst(chk, t);
            Ok(mk_table_key(chk, t))
        })
    }

    /// `tryAnswer mctx mvar answer`.
    fn try_answer<C: SynthHost>(
        chk: &mut Checker<'_, C>,
        mctx: &Snap,
        mvar: ExprId,
        answer: &Answer,
    ) -> R<Option<Snap>> {
        with_mctx(chk, mctx, |chk| {
            let val = open_abstract_mvars_result(chk, &answer.result)?;
            if crate::defeq::is_def_eq(chk, mvar, val)? {
                Ok(Some(snapshot(chk)))
            } else {
                Ok(None)
            }
        })
    }

    /// `wakeUp answer waiter`.
    fn wake_up<C: SynthHost>(
        &mut self,
        chk: &mut Checker<'_, C>,
        answer: &Answer,
        waiter: &Waiter,
    ) -> R<()> {
        match waiter {
            Waiter::Root => {
                if answer.result.num_mvars == 0 {
                    self.result = Some(answer.result.clone());
                } else {
                    // Lean opens the answer for its trace message (`skip answer containing
                    // metavariables`), taking fresh names: the same names here.
                    let answer_expr = open_abstract_mvars_result(chk, &answer.result)?;
                    if C::tracing(chk) {
                        C::trace_push(chk, SynthTraceEvent::SkipMVarAnswer(answer_expr));
                    }
                }
            }
            Waiter::ConsumerNode(c) => self.resume_stack.push((c.clone(), answer.clone())),
        }
        Ok(())
    }

    /// `mkAnswer cNode` (in the consumer's metavariable context).
    fn mk_answer<C: SynthHost>(chk: &mut Checker<'_, C>, c: &ConsumerNode) -> R<Answer> {
        let val = inst(chk, c.mvar);
        if C::tracing(chk) {
            C::trace_push(chk, SynthTraceEvent::NewAnswer { size: c.size, val });
        }
        let result = abstract_mvars(chk, val)?;
        let result_type = crate::infer::infer_type(chk, result.expr)?;
        Ok(Answer {
            result,
            result_type,
            size: c.size + 1,
        })
    }

    /// `addAnswer cNode`.
    fn add_answer<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, c: &ConsumerNode) -> R<()> {
        if c.size >= self.max_result_size {
            if C::tracing(chk) {
                let max = self.max_result_size;
                with_mctx(chk, &c.mctx, |chk| {
                    let t = crate::infer::infer_type(chk, c.mvar)?;
                    let ty = inst(chk, t);
                    C::trace_push(
                        chk,
                        SynthTraceEvent::AnswerTooBig {
                            ty,
                            size: c.size,
                            max,
                        },
                    );
                    Ok(())
                })?;
            }
            return Ok(());
        }
        with_mctx(chk, &c.mctx, |chk| {
            let tr_pos = if C::tracing(chk) {
                let t = crate::infer::infer_type(chk, c.mvar)?;
                let ty = inst(chk, t);
                Some(C::trace_push(chk, SynthTraceEvent::AnswerEnter { ty }))
            } else {
                None
            };
            let res = (|| -> R<()> {
                let answer = Self::mk_answer(chk, c)?;
                // `isNewAnswer`: answers compare by their types' `Expr.eqv` too.
                let k = eqv_key_of(&mut chk.st, c.key);
                let ty = eqv_key_of(&mut chk.st, answer.result_type);
                let old_types: Vec<ExprId> = self
                    .table
                    .get(&k)
                    .expect("invalid key at synthInstance")
                    .answers
                    .iter()
                    .map(|a| a.result_type)
                    .collect();
                let mut is_new = true;
                for t in old_types {
                    if eqv_key_of(&mut chk.st, t) == ty {
                        is_new = false;
                        break;
                    }
                }
                let entry = self
                    .table
                    .get_mut(&k)
                    .expect("invalid key at synthInstance");
                crate::trace(|| {
                    format!(
                        "answer {} for {}",
                        chk.pp(answer.result.expr),
                        chk.pp(c.key)
                    )
                });
                if is_new {
                    entry.answers.push(answer.clone());
                    let waiters = entry.waiters.clone();
                    for w in &waiters {
                        self.wake_up(chk, &answer, w)?;
                    }
                }
                Ok(())
            })();
            if tr_pos.is_some() {
                C::trace_push(chk, SynthTraceEvent::AnswerExit);
            }
            res
        })
    }

    /// `removeUnusedArguments? mctx mvar`: the type without its unused arguments and the
    /// transformer from its instances to the original type's.
    fn remove_unused_arguments<C: SynthHost>(
        &self,
        chk: &mut Checker<'_, C>,
        mctx: &Snap,
        mvar: ExprId,
    ) -> R<Option<(ExprId, ExprId)>> {
        let redf = self.redf;
        with_mctx(chk, mctx, |chk| {
            let t = crate::infer::infer_type(chk, mvar)?;
            let mvar_type = inst(chk, t);
            if !has_unused_arguments(chk, mvar_type) {
                return Ok(None);
            }
            forall_telescope(chk, mvar_type, |chk, xs, body| {
                // lean4#15639: the free variables of `body` collected once, then each retained
                // binder's type added walking the binders backwards.
                let mut used = FxHashSet::default();
                collect_fvars(chk, body, &mut used);
                let mut ys: Vec<ExprId> = Vec::new();
                for &x in xs.iter().rev() {
                    if used.contains(&x) {
                        ys.push(x);
                        let xt = crate::infer::infer_type(chk, x)?;
                        collect_fvars(chk, xt, &mut used);
                    }
                }
                ys.reverse();
                let mvar_type2 = mk_forall_fvars(chk, &ys, body)?;
                let xs = xs.to_vec();
                with_local_decl(chk, redf, mvar_type2, |chk, f| {
                    let fy = chk.st.mk_apps(f, &ys);
                    let inner = mk_lambda_fvars(chk, &xs, fy, true)?;
                    let transformer = mk_lambda_fvars(chk, &[f], inner, true)?;
                    if C::tracing(chk) {
                        C::trace_push(
                            chk,
                            SynthTraceEvent::UnusedArgs {
                                ty: mvar_type,
                                reduced: mvar_type2,
                                transformer,
                            },
                        );
                    }
                    Ok(Some((mvar_type2, transformer)))
                })
            })
        })
    }

    /// `consume cNode`.
    fn consume<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, c: ConsumerNode) -> R<()> {
        let subgoals: Vec<ExprId> = with_mctx(chk, &c.mctx, |chk| {
            Ok(c.subgoals
                .iter()
                .copied()
                .filter(|&g| chk.ctx.mctx().value(g).is_none())
                .collect())
        })?;
        let c = ConsumerNode { subgoals, ..c };
        let Some(&mvar) = c.subgoals.first() else {
            return self.add_answer(chk, &c);
        };
        let waiter = Waiter::ConsumerNode(c.clone());
        let key = Self::mk_table_key_for(chk, &c.mctx, mvar)?;
        let k = eqv_key_of(&mut chk.st, key);
        if let Some(entry) = self.table.get_mut(&k) {
            for a in &entry.answers {
                self.resume_stack.push((c.clone(), a.clone()));
            }
            entry.waiters.push(waiter);
            return Ok(());
        }
        let Some((mvar_type2, transformer)) = self.remove_unused_arguments(chk, &c.mctx, mvar)?
        else {
            let mctx = c.mctx.clone();
            return self.new_subgoal(chk, &mctx, key, mvar, waiter);
        };
        let key2 = with_mctx(chk, &c.mctx, |chk| Ok(mk_table_key(chk, mvar_type2)))?;
        let k2 = eqv_key_of(&mut chk.st, key2);
        if let Some(entry2) = self.table.get(&k2) {
            let answers = entry2.answers.clone();
            let mut answers2 = Vec::with_capacity(answers.len());
            for a in &answers {
                let a2 = with_mctx(chk, &c.mctx, |chk| {
                    let e = inst(chk, a.result.expr);
                    let tr = crate::beta_rev(chk, transformer, &[e], false);
                    let tr_type = crate::infer::infer_type(chk, tr)?;
                    // `{ a with result.expr := tr, resultType := trType }`.
                    Ok(Answer {
                        result: AbstractResult {
                            expr: tr,
                            ..a.result.clone()
                        },
                        result_type: tr_type,
                        size: a.size,
                    })
                })?;
                answers2.push(a2);
            }
            for a in answers2 {
                self.resume_stack.push((c.clone(), a));
            }
            self.table
                .get_mut(&k2)
                .expect("found above")
                .waiters
                .push(waiter);
            return Ok(());
        }
        let (mctx2, mvar2) = with_mctx(chk, &c.mctx, |chk| {
            let scope = C::scope(chk);
            let mvar2 = mk_fresh_expr_mvar(chk, mvar_type2, scope);
            Ok((snapshot(chk), mvar2))
        })?;
        let mut subgoals = vec![mvar2];
        subgoals.extend(c.subgoals.iter().copied());
        let w = Waiter::ConsumerNode(ConsumerNode {
            mctx: mctx2.clone(),
            subgoals,
            ..c
        });
        self.new_subgoal(chk, &mctx2, key2, mvar2, w)
    }

    /// `generate`: the next instance of the node on top of the generator stack.
    fn generate<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>) -> R<()> {
        let top = self.generator_stack.len() - 1;
        if self.generator_stack[top].curr_instance_idx == 0 {
            self.generator_stack.pop();
            return Ok(());
        }
        let g = &self.generator_stack[top];
        let key = g.key;
        let idx = g.curr_instance_idx - 1;
        let inst = g.instances[idx].clone();
        let mvar = g.mvar;
        let type_has_mvars = g.type_has_mvars;
        // `getRecordedOption backward.synthInstance.canonInstances`
        chk.ctx
            .note_recorded_read(crate::RecordedRead::CanonInstances);
        let k = eqv_key_of(&mut chk.st, key);
        if C::canon_instances(chk)
            && !type_has_mvars
            && let Some(entry) = self.table.get(&k)
            && entry.answers.iter().any(|a| a.result.num_mvars == 0)
        {
            self.generator_stack.pop();
            return Ok(());
        }
        self.generator_stack[top].curr_instance_idx = idx;
        crate::trace(|| {
            // A global candidate's universe metavariables are not made before it is tried.
            let cand = match inst.val {
                InstanceVal::Local(e) => chk.pp(e),
                InstanceVal::Global { name, .. } => chk.st.name_to_string(name),
            };
            format!(
                "apply {} to goal {} (ngen {})",
                cand,
                chk.pp(key),
                chk.ctx.mctx().ngen.idx
            )
        });
        let g_mctx = self.generator_stack[top].mctx.clone();
        let tr_pos = if C::tracing(chk) {
            with_mctx(chk, &g_mctx, |chk| {
                let inst_e = inst.make(chk);
                let t = crate::infer::infer_type(chk, mvar)?;
                let ty = crate::inst(chk, t);
                Ok(Some(C::trace_push(
                    chk,
                    SynthTraceEvent::ApplyEnter { inst: inst_e, ty },
                )))
            })?
        } else {
            None
        };
        let mut applied_ok = false;
        let step_res = (|| -> R<()> {
            let resolved = with_mctx(chk, &g_mctx, |chk| try_resolve(chk, mvar, &inst))?;
            crate::trace(|| {
                format!(
                    "  tryResolve {} (ngen {})",
                    resolved.is_some(),
                    chk.ctx.mctx().ngen.idx
                )
            });
            if let Some((mctx, subgoals)) = resolved {
                applied_ok = true;
                if let Some(pos) = tr_pos {
                    let ty = with_mctx(chk, &mctx, |chk| {
                        let t = crate::infer::infer_type(chk, mvar)?;
                        Ok(crate::inst(chk, t))
                    })?;
                    C::trace_patch(chk, pos, |ev| {
                        if let SynthTraceEvent::ApplyEnter { ty: old_ty, .. } = ev {
                            *old_ty = ty;
                        }
                    });
                }
                self.consume(
                    chk,
                    ConsumerNode {
                        key,
                        mvar,
                        subgoals,
                        mctx,
                        size: 0,
                    },
                )?;
            }
            Ok(())
        })();
        if tr_pos.is_some() {
            let outcome = match (&step_res, applied_ok) {
                (Err(_), _) => SynthTraceOutcome::Stuck,
                (Ok(()), true) => SynthTraceOutcome::Ok,
                (Ok(()), false) => SynthTraceOutcome::Fail,
            };
            C::trace_push(chk, SynthTraceEvent::ApplyExit { outcome });
        }
        step_res
    }

    /// `resume`: the answer on top of the resume stack solves its consumer's next subgoal.
    fn resume<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>) -> R<()> {
        let (c, answer) = self.resume_stack.pop().expect("resume stack");
        let Some(&mvar) = c.subgoals.first() else {
            panic!("resume found no remaining subgoals");
        };
        let rest: Vec<ExprId> = c.subgoals[1..].to_vec();
        let Some(mctx) = Self::try_answer(chk, &c.mctx, mvar, &answer)? else {
            return Ok(());
        };
        let tracing = C::tracing(chk);
        if tracing {
            let (answer_ty, subgoal_ty, goal_ty) = with_mctx(chk, &mctx, |chk| {
                let goal = crate::infer::infer_type(chk, c.mvar)?;
                let subgoal = crate::infer::infer_type(chk, mvar)?;
                Ok((
                    inst(chk, answer.result_type),
                    inst(chk, subgoal),
                    inst(chk, goal),
                ))
            })?;
            C::trace_push(
                chk,
                SynthTraceEvent::ResumeEnter {
                    answer_ty,
                    subgoal_ty,
                    goal_ty,
                },
            );
            C::trace_push(
                chk,
                SynthTraceEvent::ResumeSize {
                    size: c.size + answer.size,
                },
            );
        }
        let res = self.consume(
            chk,
            ConsumerNode {
                key: c.key,
                mvar: c.mvar,
                subgoals: rest,
                mctx,
                size: c.size + answer.size,
            },
        );
        if tracing {
            C::trace_push(chk, SynthTraceEvent::ResumeExit);
        }
        res
    }

    /// `step`.
    fn step<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>) -> R<bool> {
        C::check_system(chk)?;
        if !self.resume_stack.is_empty() {
            self.resume(chk)?;
            Ok(true)
        } else if !self.generator_stack.is_empty() {
            self.generate(chk)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// `synth`.
    fn synth<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>) -> R<Option<AbstractResult>> {
        loop {
            if !self.step(chk)? {
                return Ok(None);
            }
            if let Some(r) = &self.result {
                return Ok(Some(r.clone()));
            }
        }
    }
}

/// `SynthInstance.main type maxResultSize`: the abstracted instance of `ty`, if the search finds
/// one without metavariables. The caller is at the new metavariable context depth Lean's
/// `synthInstance?` runs `main` at (`withNewMCtxDepth (allowLevelAssignments := true)`).
pub fn main<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    max_result_size: usize,
) -> R<Option<AbstractResult>> {
    // `withCurrHeartbeats`: each search, a nested one too, has a budget of its own.
    let outer = C::start_heartbeats(chk);
    let scope = C::scope(chk);
    let mvar = mk_fresh_expr_mvar(chk, ty, scope);
    let key = mk_table_key(chk, ty);
    let redf = chk.st.mk_name_str(NameId::ANONYMOUS, "redf");
    let mut s = Synth {
        max_result_size,
        result: None,
        generator_stack: Vec::new(),
        resume_stack: Vec::new(),
        table: FxHashMap::default(),
        redf,
    };
    let initial = snapshot(chk);
    let r = (|| {
        s.new_subgoal(chk, &initial, key, mvar, Waiter::Root)?;
        s.synth(chk)
    })();
    chk.ctx.mctx_mut().switch_to(&initial);
    C::end_heartbeats(chk, outer);
    r.map_err(|e| C::search_threw(chk, ty, e))
}

/// [`main`] for a question asked from outside, through the cache of the resolutions nested in
/// questions ([`SynthHost::nested_cache`], [`synth_instance`]): Lean's `synthInstance?` keeps every
/// query's answer in one cache, the outermost queries' and the nested ones', so a question finds
/// what a nested query of an earlier question found (its answer, binders included) and the nested
/// queries after it find its answer. `key_ty` is the question's type before `preprocessOutParam`,
/// `ty` after it.
pub fn main_cached<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    key_ty: ExprId,
    ty: ExprId,
    max_result_size: usize,
) -> R<Option<AbstractResult>> {
    // The native cache's key: the question's key type preprocessed as a nested query's is. Lean
    // computed the question's key before it (its telescope took the generator's names there):
    // this one takes none.
    let idx = mctx(chk).ngen.idx;
    let (_, key, _) = preprocess(chk, key_ty)?;
    mctx(chk).ngen.idx = idx;
    // Only an answer without metavariables holds for later questions ([`synth_instance`]).
    let insts = C::local_instances(chk).clone();
    if chk.st.expr(key).has_mvar() || mentions_checker_fvar(chk, key, &insts) {
        return main(chk, ty, max_result_size);
    }
    let nkey = NestedKey {
        local_insts: insts,
        ty: eqv_key_of(&mut chk.st, key),
        synth_pending_depth: chk.ctx.config().synth_pending_depth,
        max_result_size,
        fvars: Vec::new(),
    };
    // Meta's cache was asked first (the question is one it does not hold): the answer only goes
    // in, as Meta's does.
    let r = main(chk, ty, max_result_size)?;
    let reads = chk.ctx.recorded_reads();
    C::nested_insert(chk, NestedTier::Closed, nkey, (r.clone(), reads));
    Ok(r)
}

// ---------------------------------------------------------------------------------------------
// `synthInstance?` and `synthPending` for a resolution nested in this one (an instance-typed
// metavariable `isDefEq` is stuck on): the query preprocessed, resolved at a new metavariable
// context depth (whose assignments are dropped after, as `withNewMCtxDepth` restores the
// context), and its answer opened at the current depth.

/// `PreprocessKind`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PreprocessKind {
    /// The type has no metavariable.
    NoMVars,
    /// It has metavariables, none in an output parameter.
    MVarsNoOutputParams,
    /// It has metavariables in output parameters.
    MVarsOutputParams,
}

/// `preprocess`'s `keyExprWildcard` (`mkFVar { name := `__wild__ }`): a free variable id no
/// context reaches, given to Lean as that one.
pub const WILD_FVAR: u32 = (1 << 29) - 1;

/// `preprocess type`: the type with its body in weak head normal form, the cache key's type (the
/// output parameters, and the universe parameters only they use, replaced by wildcards) and the
/// kind.
fn preprocess<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
) -> R<(ExprId, ExprId, PreprocessKind)> {
    forall_telescope_reducing(chk, ty, false, |chk, xs, body| {
        let body = chk.whnf(body)?;
        let xs = xs.to_vec();
        let ty = mk_forall_fvars(chk, &xs, body)?;
        if !chk.st.expr(ty).has_mvar() {
            return Ok((ty, ty, PreprocessKind::NoMVars));
        }
        let (f, args) = crate::app_spine_small(&chk.st, body);
        let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
            return Ok((ty, ty, PreprocessKind::MVarsNoOutputParams));
        };
        if args.is_empty() {
            // `typeBody.isConst`
            return Ok((ty, ty, PreprocessKind::MVarsNoOutputParams));
        }
        let Some(out) = C::out_param_positions(chk, c) else {
            return Ok((ty, ty, PreprocessKind::MVarsNoOutputParams));
        };
        let out_levels = C::out_level_param_positions(chk, c).unwrap_or_default();
        if out.is_empty() && out_levels.is_empty() {
            return Ok((ty, ty, PreprocessKind::MVarsNoOutputParams));
        }
        let head = if out_levels.is_empty() {
            f
        } else {
            let wild = chk.st.mk_name_str(NameId::ANONYMOUS, "__wild__");
            let wild = chk.st.mk_param(wild);
            let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
            let us: Vec<LevelId> = us
                .into_iter()
                .enumerate()
                .map(|(i, u)| {
                    if out_levels.contains(&(i as u32)) {
                        wild
                    } else {
                        u
                    }
                })
                .collect();
            let ls = chk.st.intern_levels(&us);
            chk.st.mk_const(c, ls)
        };
        let wild = chk.st.mk_fvar(FVarId(WILD_FVAR));
        let args: Vec<ExprId> = args
            .iter()
            .enumerate()
            .map(|(i, &a)| if out.contains(&(i as u32)) { wild } else { a })
            .collect();
        let key_body = chk.st.mk_apps(head, &args);
        let key = mk_forall_fvars(chk, &xs, key_body)?;
        Ok((ty, key, PreprocessKind::MVarsOutputParams))
    })
}

/// `preprocessOutParam type`: the output parameters (and the universe parameters only they use)
/// replaced by fresh metavariables.
fn preprocess_out_param<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<ExprId> {
    forall_telescope(chk, ty, |chk, xs, body| {
        let (f, mut args) = crate::app_spine_small(&chk.st, body);
        let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
            return Ok(ty);
        };
        if args.is_empty() {
            return Ok(ty);
        }
        let Some(out) = C::out_param_positions(chk, c) else {
            return Ok(ty);
        };
        let out_levels = C::out_level_param_positions(chk, c).unwrap_or_default();
        if out.is_empty() && out_levels.is_empty() {
            return Ok(ty);
        }
        let xs = xs.to_vec();
        let f = if out_levels.is_empty() {
            f
        } else {
            let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
            let us: Vec<LevelId> = us
                .into_iter()
                .enumerate()
                .map(|(i, u)| {
                    if out_levels.contains(&(i as u32)) {
                        mk_fresh_level_mvar(chk)
                    } else {
                        u
                    }
                })
                .collect();
            let ls = chk.st.intern_levels(&us);
            chk.st.mk_const(c, ls)
        };
        if out.is_empty() {
            let e = chk.st.mk_apps(f, &args);
            return mk_forall_fvars(chk, &xs, e);
        }
        // `preprocessArgs (← inferType c) 0 args`: an out-param's metavariable is made inside the
        // telescope (`mkFreshExprMVar d`).
        let mut t = crate::infer::infer_type(chk, f)?;
        let scope = C::scope(chk);
        let mut inner = Vec::new();
        for i in 0..args.len() {
            let w = chk.whnf(t)?;
            let ExprView::Pi(_, d, b, _) = chk.st.expr_view(w) else {
                return decline("preprocessOutParam: insufficient number of arguments");
            };
            if out.contains(&(i as u32)) {
                let m = mk_fresh_expr_mvar(chk, d, scope.clone());
                inner.push((m, d));
                args[i] = m;
            }
            t = chk.instantiate_rev(b, &[args[i]]);
        }
        // `mkForallFVars xs`: `elimMVarDeps` replaces each of them, in order, with `?n xs`, `?n :
        // ∀ xs, d` a new metavariable (`elimMVar`, assigning the first `?n xs`): an out-param a
        // goal's binders bind can be assigned a term mentioning them.
        if !xs.is_empty() {
            for (m, d) in inner {
                let nty = mk_forall_fvars(chk, &xs, d)?;
                let n = mk_fresh_expr_mvar(chk, nty, scope.clone());
                let v = chk.st.mk_apps(n, &xs);
                mctx(chk).assign(m, v);
            }
        }
        let e = chk.st.mk_apps(f, &args);
        mk_forall_fvars(chk, &xs, e)
    })
}

/// `checkMayHaveSideEffects result`: whether `check` could assign something (a metavariable in
/// `result`, or in the types and values of its free variables, transitively).
fn check_may_have_side_effects<C: SynthHost>(chk: &mut Checker<'_, C>, r: ExprId) -> bool {
    if chk.st.expr(r).has_mvar() {
        return true;
    }
    let mut seen = FxHashSet::default();
    collect_fvars(chk, r, &mut seen);
    let mut todo: Vec<ExprId> = seen.iter().copied().collect();
    while let Some(x) = todo.pop() {
        let Some(d) = chk.local_decl(x) else {
            continue;
        };
        // A nondependent `let`'s value is not the variable's (`LocalDecl.value?`).
        let value = d.value.filter(|_| !C::is_nondep_let(chk, x));
        for e in [Some(d.ty), value].into_iter().flatten() {
            let e = inst(chk, e);
            if chk.st.expr(e).has_mvar() {
                return true;
            }
            let mut more = FxHashSet::default();
            collect_fvars(chk, e, &mut more);
            for y in more {
                if seen.insert(y) {
                    todo.push(y);
                }
            }
        }
    }
    false
}

/// `assignOutParams type result`: `isDefEq type (inferType result)` at default transparency,
/// synthetic opaque metavariables assignable.
fn assign_out_params<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId, r: ExprId) -> R<bool> {
    let rt = crate::infer::infer_type(chk, r)?;
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    cfg.assign_synthetic_opaque = true;
    let eq = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, ty, rt))?;
    if !eq && C::tracing(chk) {
        let (result_ty, ty) = (inst(chk, rt), inst(chk, ty));
        C::trace_push(chk, SynthTraceEvent::ResultMismatch { result_ty, ty });
    }
    Ok(eq)
}

/// `applyAbstractResult? type abstResult?`
fn apply_abstract_result<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    a: Option<AbstractResult>,
) -> R<Option<ExprId>> {
    let Some(a) = a else {
        return Ok(None);
    };
    let r = open_abstract_mvars_result(chk, &a)?;
    if !assign_out_params(chk, ty, r)? {
        return Ok(None);
    }
    let r = inst(chk, r);
    if check_may_have_side_effects(chk, r) && !crate::check::check(chk, r, Transparency::All)? {
        // A type error in `check result` throws a Lean exception in `applyAbstractResult?`.
        return decline("synthInstance?: check of an answer with metavariables failed");
    }
    Ok(Some(r))
}

/// `applyCachedAbstractResult? type abstResult?`: an answer without metavariables or universe
/// parameters is the instance itself, not checked again (`check` could assign the metavariables of
/// its variables' types, which Lean's cache hit does not).
fn apply_cached_abstract_result<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    a: Option<AbstractResult>,
) -> R<Option<ExprId>> {
    match a {
        Some(a) if a.num_mvars == 0 && a.param_names.is_empty() => {
            Ok(assign_out_params(chk, ty, a.expr)?.then_some(a.expr))
        }
        a => apply_abstract_result(chk, ty, a),
    }
}

/// `cacheValue? kind abstResult? result?`: what the cache keeps for the search result `a`, whose
/// application to the query gave `result`: a closed answer as applied (`None` where its type is
/// not the query's).
fn cache_value(
    kind: PreprocessKind,
    a: Option<AbstractResult>,
    result: Option<ExprId>,
) -> Option<AbstractResult> {
    let a = a?;
    if a.num_mvars != 0 || !a.param_names.is_empty() || kind == PreprocessKind::MVarsOutputParams {
        return Some(a);
    }
    result.map(|expr| AbstractResult {
        param_names: Vec::new(),
        num_mvars: 0,
        mvars: Vec::new(),
        expr,
    })
}

/// `synthInstance? type` for a nested resolution.
pub fn synth_instance<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<ExprId>> {
    if !C::nested_ready(chk) {
        return decline("synthInstance?: nested in a lookup of the instance index");
    }
    let tracing = C::tracing(chk);
    let ty = inst(chk, ty);
    let enter_idx = if tracing {
        Some(C::trace_push(chk, SynthTraceEvent::NestedEnter { ty }))
    } else {
        None
    };
    let r = synth_instance_inner(chk, ty, tracing);
    if let Some(ei) = enter_idx {
        let ty_after = inst(chk, ty);
        C::trace_patch(chk, ei, |ev| {
            *ev = SynthTraceEvent::NestedEnter { ty: ty_after };
        });
        let outcome = match &r {
            Ok(Some(_)) => SynthTraceOutcome::Ok,
            Ok(None) => SynthTraceOutcome::Fail,
            Err(e) if crate::is_stuck(e) => SynthTraceOutcome::Stuck,
            Err(_) => SynthTraceOutcome::Fail,
        };
        C::trace_push(chk, SynthTraceEvent::NestedExit { outcome });
    }
    r
}

fn synth_instance_inner<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    tracing: bool,
) -> R<Option<ExprId>> {
    let (ty, key, kind) = preprocess(chk, ty)?;
    // `getRecordedOption synthInstance.maxSize`, by the enclosing search.
    chk.ctx.note_recorded_read(crate::RecordedRead::MaxSize);
    let max = C::max_result_size(chk);
    // `findCachedResult?` with the raw key: the local instances, the key type (output parameters
    // erased), `synthPendingDepth` and `maxResultSize`.
    let insts = C::local_instances(chk).clone();
    // A variable of the checker's own is keyed by its declaration (a later telescope reuses its
    // id); one without a declaration is no key.
    let fvars = checker_fvar_decls(chk, key, &insts);
    let cached = fvars.is_some();
    let fvars = fvars.unwrap_or_default();
    // A key without metavariables has an answer without them: it holds for the questions after
    // this one too, or for this question's when it mentions the checker's variables. Another (an
    // outer metavariable in it, which an answer can mention) holds for this resolution only.
    let tier = if chk.st.expr(key).has_mvar() {
        NestedTier::Open
    } else if fvars.is_empty() {
        NestedTier::Closed
    } else {
        NestedTier::Telescope
    };
    let nkey = NestedKey {
        local_insts: insts,
        // The cache's keys compare their types with `Expr.eqv`.
        ty: eqv_key_of(&mut chk.st, key),
        synth_pending_depth: chk.ctx.config().synth_pending_depth,
        max_result_size: max,
        fvars,
    };
    // A kept answer brings the reads it rests on to the enclosing search (`findCachedResult?`
    // merges the entry's dependencies), and a new one records its own.
    let kept = cached
        .then(|| C::nested_cache(chk, tier).get(&nkey).cloned())
        .flatten();
    // Meta's cache, which keeps the answers of Lean's queries for the questions and the
    // declarations after: under every query's raw key, and a query without metavariables'
    // `SynthNorm` key in its persistent tier (which names variables by position: the search's own
    // variables too), for a query the kept answers above do not hold.
    let hit = match kept {
        Some(hit) => Some(hit),
        None => {
            let hit = C::lean_cache_find(chk, key, kind)?;
            if cached && let Some(hit) = &hit {
                C::nested_insert(chk, tier, nkey.clone(), hit.clone());
            }
            hit
        }
    };
    if tracing {
        let cached = hit.is_some();
        C::trace_push(chk, SynthTraceEvent::Cache { ty, cached });
    }
    if let Some((r, reads)) = hit {
        chk.ctx.set_recorded_reads(chk.ctx.recorded_reads() | reads);
        let out = apply_cached_abstract_result(chk, ty, r)?;
        if tracing {
            C::trace_push(
                chk,
                SynthTraceEvent::NestedResult {
                    val: out,
                    cached: true,
                },
            );
        }
        return Ok(out);
    }
    let outer_reads = chk.ctx.recorded_reads();
    chk.ctx.set_recorded_reads(0);
    // `withNewMCtxDepth (allowLevelAssignments := true)`: a deeper context, restored after. The
    // context so far is frozen meanwhile ([`MCtx::freeze`]): the search's snapshots copy only what
    // it assigns.
    let frozen = mctx(chk).freeze();
    let depth = chk.ctx.mctx().depth;
    mctx(chk).depth = depth + 1;
    let r = (|| {
        let t = if kind == PreprocessKind::MVarsNoOutputParams {
            ty
        } else {
            preprocess_out_param(chk, ty)?
        };
        main(chk, t, max)
    })();
    // The state before moved back in (the search's dropped, its metavariables with it): no copy.
    mctx(chk).thaw(frozen);
    mctx(chk).depth = depth;
    let r = r.and_then(|a| Ok((apply_abstract_result(chk, ty, a.clone())?, a)));
    // `cacheResult`'s dependencies are read once the answer is applied, and an answer whose
    // application throws is not kept: its reads are the enclosing query's either way (`finally`).
    let reads = chk.ctx.recorded_reads();
    chk.ctx.set_recorded_reads(outer_reads | reads);
    let (out, a) = r?;
    if tracing {
        C::trace_push(
            chk,
            SynthTraceEvent::NestedResult {
                val: out,
                cached: false,
            },
        );
    }
    let value = cache_value(kind, a, out);
    if cached {
        C::nested_insert(chk, tier, nkey, (value.clone(), reads));
    }
    C::lean_cache_add(chk, key, &value, reads);
    Ok(out)
}

/// `synthPendingImp m`: a resolution of the metavariable's class type, assigned to it.
/// `synthInstance?`'s configuration from `outer`: `synthInstanceConfig` (the whole configuration
/// replaced) and `withInTypeClassResolution`.
pub fn synth_instance_config(outer: Config) -> Config {
    let mut cfg = outer.with_meta_defaults();
    cfg.is_def_eq_stuck_ex = true;
    cfg.transparency = Transparency::Instances;
    cfg.fo_approx = true;
    cfg.ctx_approx = true;
    cfg.const_approx = false;
    cfg.config_univ_approx = false;
    cfg.in_type_class_resolution = true;
    cfg
}

/// `synthPending m`: resolves the instance a synthetic metavariable `m` stands for, whether it
/// was assigned.
pub fn synth_pending<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    synth_mvar(chk, m, true)
}

/// `synthesizeInstMVarCore m` (the elaborator's `mkInstMVar`, `synthesizeAppInstMVars` and
/// `synthesizeSyntheticMVars`): [`synth_pending`] at the current `synthPendingDepth`, without
/// `withIncSynthPending` or its bound (spec 023 FR34). Its search may still resolve instances
/// pending in its unifications (`synthPending`, at depth 1): run one level deeper, a search that
/// needs one (`Algebra.to_smulCommClass`'s `Algebra` instance) failed, and a later instance that
/// needs none answered instead.
pub fn synth_inst_mvar<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    synth_mvar(chk, m, false)
}

/// `synthesizeInstMVarCore`'s `trySynthInstance` on the type of the instance metavariable `m`,
/// already assigned: the answer, which the caller unifies with `m`'s value. No metavariable is made
/// for it (Lean's `mvarCounter` counts each one: Mathlib's `TermCongr` holes record it).
pub fn synth_inst_value<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
) -> R<(crate::InstSynth, Option<ExprId>)> {
    use crate::InstSynth;
    if chk.ctx.mctx().decl(m).is_none() {
        C::decode_mvar(chk, m);
    }
    let Some(d) = chk.ctx.mctx().decl(m) else {
        return decline("synthesizeInstMVarCore: a metavariable the question did not decode");
    };
    let (ty, scope, lctx) = (d.ty, d.scope.clone(), d.lctx.clone());
    let ty = inst(chk, ty);
    if is_class(chk, ty)?.is_none() {
        return Ok((InstSynth::Failed, None));
    }
    Ok(
        match try_synth_instance(chk, ty, Some(&scope), Some(lctx), false)? {
            None => (InstSynth::Stuck, None),
            Some(None) => (InstSynth::Failed, None),
            Some(Some(v)) => (InstSynth::Assigned, Some(v)),
        },
    )
}

/// [`synth_inst_mvar`] with what `synthesizeInstMVarCore`'s `trySynthInstance` answered: an
/// instance (assigned), `.undef` (a stuck search: `false`, tried again later), or `.none` (no
/// instance: Lean's `failed to synthesize` error).
pub fn synth_inst_mvar_core<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
) -> R<crate::InstSynth> {
    use crate::InstSynth;
    if chk.ctx.mctx().decl(m).is_none() {
        C::decode_mvar(chk, m);
    }
    let Some(d) = chk.ctx.mctx().decl(m) else {
        return decline("synthesizeInstMVarCore: a metavariable the question did not decode");
    };
    if d.kind == MVarKind::SyntheticOpaque {
        return Ok(InstSynth::Stuck);
    }
    let (ty, scope, lctx) = (d.ty, d.scope.clone(), d.lctx.clone());
    if is_class(chk, ty)?.is_none() {
        return Ok(InstSynth::Failed);
    }
    match try_synth_instance(chk, ty, Some(&scope), Some(lctx), false)? {
        None => Ok(InstSynth::Stuck),
        Some(None) => Ok(InstSynth::Failed),
        Some(Some(v)) => {
            if chk.ctx.mctx().value(m).is_some() {
                return Ok(InstSynth::Failed);
            }
            assign(chk, m, v);
            Ok(InstSynth::Assigned)
        }
    }
}

/// [`synth_pending`] (`pending`: `synthPendingImp`, under `withIncSynthPending`) or
/// [`synth_inst_mvar`].
fn synth_mvar<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId, pending: bool) -> R<bool> {
    crate::trace(|| format!("synthPending {}", chk.pp(m)));
    if chk.ctx.mctx().decl(m).is_none() {
        C::decode_mvar(chk, m);
    }
    let Some(d) = chk.ctx.mctx().decl(m) else {
        return decline("synthPending: a metavariable the question did not decode");
    };
    if d.kind == MVarKind::SyntheticOpaque {
        return Ok(false);
    }
    let (ty, scope, lctx) = (d.ty, d.scope.clone(), d.lctx.clone());
    if is_class(chk, ty)?.is_none() {
        return Ok(false);
    }
    if pending {
        // `getRecordedOption maxSynthPendingDepth`
        chk.ctx
            .note_recorded_read(crate::RecordedRead::MaxSynthPendingDepth);
        let outer = chk.ctx.config();
        let too_deep = outer.synth_pending_depth > outer.max_synth_pending_depth;
        if C::tracing(chk) {
            C::trace_push(
                chk,
                if too_deep {
                    SynthTraceEvent::SynthPendingTooDeep
                } else {
                    SynthTraceEvent::SynthPending(m)
                },
            );
        }
        if too_deep {
            C::record_synth_pending_failure(chk, ty);
            return Ok(false);
        }
    }
    // `withIncSynthPending` (`synthPending` only), then `synthInstance?`; a stuck search answers
    // none (`catchInternalId isDefEqStuckExceptionId (synthInstance? ..) (fun _ => pure none)`,
    // `trySynthInstance`'s `.undef`: tried again later).
    let Some(Some(v)) = try_synth_instance(chk, ty, Some(&scope), Some(lctx), pending)? else {
        return Ok(false);
    };
    crate::trace(|| {
        format!(
            "synthPending {} : {} := {}",
            chk.pp(m),
            chk.pp(ty),
            chk.pp(v)
        )
    });
    if chk.ctx.mctx().value(m).is_some() {
        return Ok(false);
    }
    assign(chk, m, v);
    Ok(true)
}

/// `synthInstance? ty` under `synthInstanceConfig` (the whole configuration replaced) and
/// `withInTypeClassResolution` (after `withIncSynthPending` when `inc_pending`): `Some(answer)`, or
/// `None` for a stuck search (`.undef`). With `scope` (the local context of the metavariable whose
/// type `ty` is: `mvarId.withContext`), the local instances are those of the context's whose
/// variables it has (in order). With `lctx` (that metavariable's local
/// context), the search's metavariables are made in it, as `withContext` makes them.
fn try_synth_instance<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    scope: Option<&crate::ScopeSet>,
    lctx: Option<std::rc::Rc<[u32]>>,
    inc_pending: bool,
) -> R<Option<Option<ExprId>>> {
    let mut cfg = synth_instance_config(chk.ctx.config());
    if inc_pending {
        cfg.synth_pending_depth += 1;
    }
    let saved = C::local_instances(chk).clone();
    if let Some(scope) = scope {
        let own: Vec<(NameId, ExprId)> = saved
            .iter()
            .filter(|&&(_, x)| crate::assign::lctx_code(chk, x).is_some_and(|k| scope.contains(&k)))
            .copied()
            .collect();
        *C::local_instances(chk) = own;
    }
    let outer_scope = lctx.map(|l| C::set_scope(chk, l));
    let r = C::with_config(chk, cfg, |chk| synth_instance(chk, ty));
    if let Some(l) = outer_scope {
        C::set_scope(chk, l);
    }
    *C::local_instances(chk) = saved;
    match r {
        Ok(r) => Ok(Some(r)),
        // `catchInternalId` puts nothing back: the search's context and each `isDefEq` that throws
        // restore themselves.
        Err(e) if crate::is_stuck(&e) => Ok(None),
        Err(e) => Err(e),
    }
}

/// The elaborator's `synthesizeInstMVarCore m` (`Lean/Elab/SyntheticMVars.lean`), in the current
/// context: the instance of `m`'s type unified with `m` (`true`), or `false` for a search stuck on
/// metavariables, to try later (`.undef`). No instance, or one that does not unify with `m`'s
/// value, declines: Meta throws.
pub fn synthesize_inst_mvar_core<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    crate::ensure_mvar(chk, m);
    let Some(d) = chk.ctx.mctx().decl(m) else {
        return decline("synthesizeInstMVarCore: an undeclared metavariable");
    };
    let (ty, lctx) = (d.ty, d.lctx.clone());
    let ty = inst(chk, ty);
    match try_synth_instance(chk, ty, None, Some(lctx), false)? {
        None => Ok(false),
        Some(None) => decline("synthesizeInstMVarCore: failed to synthesize"),
        Some(Some(v)) => {
            let lhs = if chk.ctx.mctx().value(m).is_some() {
                inst(chk, m)
            } else {
                m
            };
            if !crate::defeq::is_def_eq(chk, lhs, v)? {
                return decline("synthesizeInstMVarCore: an instance that does not unify");
            }
            Ok(true)
        }
    }
}

/// A nested resolution's raw cache key (`SynthInstanceCacheKey`): the local instances, the type
/// with its output parameters erased, `synthPendingDepth` and `maxResultSize`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NestedKey {
    /// `localInsts`
    pub local_insts: Vec<(NameId, ExprId)>,
    /// `type` (the cache key's: output parameters erased)
    pub ty: ExprId,
    /// `synthPendingDepth`
    pub synth_pending_depth: u32,
    /// `maxResultSize`
    pub max_result_size: usize,
    /// The checker's own variables (a telescope's) the type and the local instances mention, and
    /// those their declarations mention, each with its declaration's type and value (`Expr.eqv`
    /// keys): a later telescope reuses an id, and an answer for one holds for another whose
    /// variables are declared alike, as Meta's cache answers each fresh variable's queries.
    pub fvars: Vec<(u32, ExprId, Option<ExprId>)>,
}

/// Where a nested resolution's answer is kept ([`SynthHost::nested_cache`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NestedTier {
    /// A key without metavariables or variables of the checker's own: kept across questions.
    Closed,
    /// A key mentioning variables of the checker's own ([`NestedKey::fvars`]) and no
    /// metavariables: kept for the question (spec 023 FR89).
    Telescope,
    /// A key with metavariables: the resolution's only.
    Open,
}

/// Whether `trySynthInstance ty` at the current position names a variable of the checker's own (in
/// `ty` or a local instance): the native search keeps no answer for it ([`mentions_checker_fvar`]),
/// where Lean's cache keys the query by the variable.
pub fn names_checker_fvar<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> bool {
    let insts = C::local_instances(chk).clone();
    mentions_checker_fvar(chk, ty, &insts)
}

/// Whether `e` or the local instances `insts` mention a variable of the checker's own (a
/// telescope's): a later telescope reuses its id, so a cache keyed by it would take one query for
/// another, where Lean's variables are unique.
fn mentions_checker_fvar<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    e: ExprId,
    insts: &[(NameId, ExprId)],
) -> bool {
    let checker = |i: u32| i & FOREIGN_FVAR == 0 && i != WILD_FVAR;
    if insts
        .iter()
        .any(|&(_, x)| matches!(chk.st.expr_view(x), ExprView::FVar(FVarId(i)) if checker(i)))
    {
        return true;
    }
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(FVarId(i)) if checker(i) => return true,
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
            ExprView::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    false
}

/// The checker's own variables `e` and the local instances `insts` mention, and those their
/// declarations mention, in order, each with its declaration's type and value as `Expr.eqv` keys
/// ([`NestedKey::fvars`]); `None` when one has no declaration here.
fn checker_fvar_decls<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    insts: &[(NameId, ExprId)],
) -> Option<Vec<(u32, ExprId, Option<ExprId>)>> {
    let checker = |i: u32| i & FOREIGN_FVAR == 0 && i != WILD_FVAR;
    let mut ids = std::collections::BTreeSet::new();
    let mut seen = FxHashSet::default();
    let mut stack: Vec<ExprId> = insts.iter().map(|&(_, x)| x).collect();
    stack.push(e);
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(FVarId(i)) if checker(i) => {
                if ids.insert(i) {
                    let d = chk.lctx.get(i as usize)?;
                    stack.push(d.ty);
                    stack.extend(d.value);
                }
            }
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
            ExprView::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    Some(
        ids.into_iter()
            .map(|i| {
                let (ty, value) = (chk.lctx[i as usize].ty, chk.lctx[i as usize].value);
                let ty = eqv_key_of(&mut chk.st, ty);
                (i, ty, value.map(|v| eqv_key_of(&mut chk.st, v)))
            })
            .collect(),
    )
}

/// `SynthNorm.normalizeContext?` on the arena: the free-variable-normalized cache context of a
/// `.noMVars` query ([`synth_norm`]).
pub struct Norm {
    /// The closure's free variables by canonical position, each after the variables its type
    /// mentions (`idx2fvar`).
    pub idx2fvar: Vec<ExprId>,
    /// Their types, each abstracted over the variables before it (`fvarTypes`).
    pub types: Vec<ExprId>,
    /// The key type abstracted over the closure (`normType`).
    pub norm_type: ExprId,
    /// The local instances, their variables abstracted over the closure (`canonLocalInsts`).
    pub canon_local_insts: Vec<(NameId, ExprId)>,
}

/// `SynthNorm.normalizeContext? key insts`: the free variables of the local instances `insts`,
/// then of `key`, and transitively of their types, each after those its type mentions; `None`
/// where Lean bails (a let-bound variable, or a type with an unassigned metavariable) or the
/// closure is empty (the key is context-free as it is).
pub fn synth_norm<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    key: ExprId,
    insts: &[(NameId, ExprId)],
) -> Option<Norm> {
    let mut st = NormSt::default();
    for &(_, f) in insts {
        norm_add_fvars(chk, &mut st, f)?;
    }
    norm_add_fvars(chk, &mut st, key)?;
    if st.idx2fvar.is_empty() {
        return None;
    }
    let norm_type = chk.abstract_fvars(key, &st.idx2fvar);
    let canon_local_insts = insts
        .iter()
        .map(|&(c, f)| (c, chk.abstract_fvars(f, &st.idx2fvar)))
        .collect();
    Some(Norm {
        idx2fvar: st.idx2fvar,
        types: st.types,
        norm_type,
        canon_local_insts,
    })
}

#[derive(Default)]
struct NormSt {
    set: FxHashSet<ExprId>,
    idx2fvar: Vec<ExprId>,
    types: Vec<ExprId>,
}

/// `SynthNorm.addFVars e` (`None`: bail).
fn norm_add_fvars<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut NormSt, e: ExprId) -> Option<()> {
    if !chk.st.expr(e).has_fvar() {
        return Some(());
    }
    for x in fvars_in_order(chk, e) {
        if st.set.contains(&x) {
            continue;
        }
        let d = chk.local_decl(x)?;
        // A let-bound variable's value is visible to unfolding (a nondependent one's is not:
        // `LocalDecl.value?` takes it as a plain hypothesis).
        if d.value.is_some() && !C::is_nondep_let(chk, x) {
            return None;
        }
        let mut ty = d.ty;
        if chk.st.expr(ty).has_mvar() {
            ty = inst(chk, ty);
            if chk.st.expr(ty).has_mvar() {
                return None;
            }
        }
        norm_add_fvars(chk, st, ty)?;
        let t = chk.abstract_fvars(ty, &st.idx2fvar);
        st.types.push(t);
        st.set.insert(x);
        st.idx2fvar.push(x);
    }
    Some(())
}

/// `(collectFVars {} e).fvarIds`: the free variables of `e` in the order `CollectFVars.main` visits
/// them (a binder's type before its body, a function before its argument), each once.
fn fvars_in_order<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(_) => {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            ExprView::App(f, a) => stack.extend([a, f]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([b, t]),
            ExprView::Let(_, t, v, b, _) => stack.extend([b, v, t]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    out
}

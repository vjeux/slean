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
use crate::R;
use crate::ctx::FOREIGN_FVAR;
use crate::mk_binding::{mk_forall_fvars, mk_lambda_fvars};
use crate::{ArenaCtx, Lctx, MCtx, MVarKind, Snap, Transparency, eqv_key_of, inst};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_kernel::level::LevelOps as _;
use slean_kernel::walk;
use slean_term::TermsMut as _;
use slean_term::{
    BinderInfo, ExprId, ExprNode, ExprView, FVarId, LevelId, LevelView, NameId, NatValue,
    Terms as _,
};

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

impl AbstractResult {
    /// `numMVars == 0 && paramNames.isEmpty`.
    pub fn is_closed(&self) -> bool {
        self.num_mvars == 0 && self.param_names.is_empty()
    }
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
    pub priority: crate::Priority,
    /// `synthOrder`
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
#[derive(Clone, Debug)]
pub enum InstanceVal {
    /// A local instance's free variable.
    Local(ExprId),
    /// A global instance's constant at fresh universe metavariables.
    Global {
        /// The instance.
        name: NameId,
        /// Its universe parameters, one metavariable each.
        num_levels: u32,
        /// The metavariables, when `getInstances` finds the candidate or when it is tried.
        levels: crate::rules::InstanceLevels,
    },
}

impl Instance {
    /// The candidate's term, to try it.
    pub fn make<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>) -> ExprId {
        self.at(chk, |levels, chk, _, n| levels.tried(chk, n))
    }

    /// The candidate's term as the traces show it.
    fn traced<C: ArenaCtx>(&self, chk: &mut Checker<'_, C>) -> ExprId {
        self.at(chk, |levels, chk, name, n| levels.traced(chk, name, n))
    }

    fn at<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        levels_of: impl FnOnce(
            crate::rules::InstanceLevels,
            &mut Checker<'_, C>,
            NameId,
            u32,
        ) -> Vec<LevelId>,
    ) -> ExprId {
        match self.val {
            InstanceVal::Local(e) => e,
            InstanceVal::Global {
                name,
                num_levels,
                levels,
            } => {
                let ls = levels_of(levels, chk, name, num_levels);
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
    /// What a query's answer rests on, as its cache entry records it (`RecordedDeps`): what
    /// [`ArenaCtx::note_recorded_read`] and [`SynthHost::note_class`] noted.
    type Deps: Clone;

    /// `recordLocalInstClass class` and `recordInstClassChanges class _`: `getInstances` reads the
    /// instances of `class`, local and global.
    fn note_class(chk: &mut Checker<'_, Self>, class: NameId);

    /// The running log of dependencies, an empty one started (`synthInstanceCore?` records its own).
    fn take_deps(chk: &mut Checker<'_, Self>) -> Self::Deps;

    /// `deps.mergeInto log`: `deps` added to the running log.
    fn merge_deps(chk: &mut Checker<'_, Self>, deps: &Self::Deps);

    /// `synthInstanceCore?` starts: `Environment.markRecordingStart`, from which Lean logs the
    /// changes to declarations an answer may rest on (a definition made reducible, say).
    fn query_starts(chk: &mut Checker<'_, Self>);

    /// `SynthInstance.checkSystem`: an interrupt, or the query's heartbeat budget
    /// (`synthInstance.maxHeartbeats`), its native steps counted deterministically.
    fn check_system(chk: &mut Checker<'_, Self>) -> R<()>;

    /// `withCurrHeartbeats k`: the heartbeat limits count from here in `k`.
    fn with_curr_heartbeats<T>(
        chk: &mut Checker<'_, Self>,
        k: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T {
        k(chk)
    }

    /// `synthInstance.canonInstances`, read as `getRecordedOption` reads it.
    fn canon_instances(chk: &mut Checker<'_, Self>) -> bool;

    /// The global instance index's candidates for `ty` (`getUnify` of the instance discrimination
    /// tree, in its order).
    fn global_instances(chk: &mut Checker<'_, Self>, ty: ExprId) -> R<Vec<InstanceEntry>>;

    /// Whether `getInstances` leaves the instance `name` out: erased (`getErasedInstances`), or
    /// not visible to an environment that is exporting.
    fn instance_hidden(chk: &mut Checker<'_, Self>, name: NameId) -> bool;

    /// `getInstances` on a goal whose telescope's body `ty` is not a class: Lean's `type class
    /// instance expected`, kept by the host, as [`crate::lean_exception`]'s error.
    fn not_a_class(chk: &mut Checker<'_, Self>, ty: ExprId) -> Box<crate::Stop>;

    /// `SynthInstance.main`'s handler for the search of `goal`, which ended with `e`: at a limit (a
    /// runtime exception), Lean's `failed to synthesize` error naming `goal`, no runtime exception
    /// to what is around the search, kept by the host as [`crate::lean_exception`]'s error; else
    /// `e`.
    fn search_threw(
        chk: &mut Checker<'_, Self>,
        goal: ExprId,
        e: Box<crate::Stop>,
    ) -> Box<crate::Stop>;

    /// The local instances of the local context `home`, in order: each class and variable.
    fn home_instances(
        chk: &mut Checker<'_, Self>,
        home: crate::Home,
    ) -> std::rc::Rc<[(NameId, ExprId)]>;

    /// What `abstractMVars` reads of the metavariable `m`: its type and user name, `None` when it isn't
    /// of the context's depth. Lean panics at one that nobody declared, and goes on with the default
    /// declaration.
    fn mvar_to_abstract(chk: &mut Checker<'_, Self>, m: ExprId) -> Option<(ExprId, NameId)>;

    /// How often the question panicked at a metavariable that nobody declared.
    fn undeclared_met(chk: &Checker<'_, Self>) -> u32;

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

    /// The answers the engine keeps itself ([`EngineQuery`]): this resolution's to its queries with
    /// metavariables (`open`), which they can mention, else the question's.
    fn engine_answers<'c>(
        chk: &'c mut Checker<'_, Self>,
        open: bool,
    ) -> &'c mut FxHashMap<EngineQuery, CachedAnswer<Self::Deps>>;

    /// `debug.synthInstance.checkCacheHits`: an answer from a cache is searched for again
    /// ([`SynthHost::uncharged`]) and compared.
    fn checks_hits(chk: &Checker<'_, Self>) -> bool;

    /// Runs `k` with heartbeat limits of its own, for nobody to pay, and with no answer from a cache checked.
    fn uncharged<T>(chk: &mut Checker<'_, Self>, k: impl FnOnce(&mut Checker<'_, Self>) -> T) -> T;

    /// `panicCacheHitDiffers`: the cache served `served` for `ty`, and the search again gave `again`. An
    /// error where the search ended at a limit that ends what's around it too.
    fn hit_differs(
        chk: &mut Checker<'_, Self>,
        ty: ExprId,
        served: &Option<AbstractResult>,
        again: R<Option<AbstractResult>>,
    ) -> R<()>;

    /// Where Meta's resolution cache puts the answer of a query it hasn't got.
    type Slot;

    /// `findCachedResult?` in Meta's resolution cache: the entry for the query's raw key, else
    /// (`findRelevantResult?`), for a query without metavariables, one for its type alone whose search
    /// consulted local instances that agree with the current ones (such an entry outlives the declaration
    /// that made it).
    fn lean_cache_find(
        chk: &mut Checker<'_, Self>,
        q: &Query,
    ) -> R<Result<CachedAnswer<Self::Deps>, Self::Slot>>;

    /// `cacheResult` and `cacheRelevantResult` for the answer of a query missing from Meta's cache.
    fn lean_cache_add(
        chk: &mut Checker<'_, Self>,
        q: &Query,
        slot: Self::Slot,
        a: &CachedAnswer<Self::Deps>,
    ) -> R<()>;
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

/// `mkFreshExprMVar ty .natural .anonymous` in the local context `lctx`.
fn mk_fresh_expr_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId, lctx: Lctx) -> ExprId {
    chk.ctx
        .mctx_mut()
        .mk_fresh_aux_mvar(&mut chk.st, ty, lctx, 0)
}

/// `mkFreshLevelMVar`
pub(crate) fn mk_fresh_level_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> LevelId {
    chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st)
}

/// `isClassQuick? e`: `Some(Some c)`, `Some(None)` (`.none`) or `None` (`.undef`).
fn is_class_quick<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<Option<NameId>>> {
    let quick_const = |chk: &mut Checker<'_, C>, n: NameId| -> R<Option<Option<NameId>>> {
        if C::is_class(chk, n) {
            return Ok(Some(Some(n)));
        }
        Ok(match chk.find_or_load_const(n) {
            // `getConstTemp?` throws.
            None => {
                let unknown = crate::Throw::UnknownConstant(n);
                return crate::error::throw(chk, unknown);
            }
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
        })
    };
    Ok(match chk.st.expr_view(e) {
        ExprView::BVar(_)
        | ExprView::Nat(NatValue::Small(_))
        | ExprView::Nat(NatValue::Big(_))
        | ExprView::Str(_)
        | ExprView::FVar(_)
        | ExprView::Sort(_)
        | ExprView::Lam(..) => Some(None),
        ExprView::Let(..) | ExprView::Proj(..) => None,
        ExprView::Pi(_, _, b, _) => is_class_quick(chk, b)?,
        ExprView::MData(_, x) => is_class_quick(chk, x)?,
        ExprView::Const(n, _) => quick_const(chk, n)?,
        ExprView::MVar(_) => {
            crate::ensure_mvar(chk, e);
            match chk.ctx.mctx().value(e) {
                Some(v) => is_class_quick(chk, v)?,
                None => Some(None),
            }
        }
        ExprView::App(..) => {
            let f = chk.st.app_head(e);
            match chk.st.expr_view(f) {
                ExprView::Const(n, _) => quick_const(chk, n)?,
                ExprView::Lam(..) => None,
                ExprView::MVar(_) => {
                    crate::ensure_mvar(chk, f);
                    let Some(v) = chk.ctx.mctx().value(f) else {
                        return Ok(Some(None));
                    };
                    let vf = chk.st.app_head(v);
                    match chk.st.expr_view(vf) {
                        ExprView::Const(n, _) => quick_const(chk, n)?,
                        _ => None,
                    }
                }
                _ => Some(None),
            }
        }
    })
}

/// `isClass? type`: [`is_class_imp`], its exceptions `none`.
pub fn is_class<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<NameId>> {
    match is_class_imp(chk, ty) {
        Err(e) if crate::caught(chk, &e) => Ok(None),
        r => r,
    }
}

/// `isClassImp? type`, for any checker context: the free variables of `isClassExpensive?`'s
/// telescope take their names as Lean's do (its local instances are not kept: nothing in it reads
/// them).
fn is_class_imp<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<NameId>> {
    match is_class_quick(chk, ty)? {
        Some(r) => Ok(r),
        None => {
            // `isClassExpensive?`: at reducible, the telescope of `whnf`s, its body's head.
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Reducible;
            C::with_config(chk, cfg, |chk| {
                telescope_reducing(chk, ty, true, |chk, _, body| {
                    let f = chk.st.app_head(body);
                    Ok(match chk.st.expr_view(f) {
                        ExprView::Const(c, _) if C::is_class(chk, c) => Some(c),
                        _ => None,
                    })
                })
            })
        }
    }
}

/// `withNewLocalInstancesImp fvars`: each of `fvars` whose type is a class becomes a local
/// instance, until the scope around ends ([`scoped`]).
pub(crate) fn with_new_local_instances<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    fvars: &[ExprId],
) -> R<()> {
    for &x in fvars {
        let ty = chk.local_decl(x).expect("a telescope's variable").ty;
        if let Some(c) = is_class_imp(chk, ty)? {
            // `isImplementationDetail` names (`_`-prefixed internal ones) are never a binder's.
            let k = crate::assign::lctx_code(chk, x).expect("a binder's variable");
            chk.ctx.mctx_mut().open.insts.push((c, k));
        }
    }
    Ok(())
}

/// The local instances at the current position (`getLocalInstances`), in order: each class and
/// variable.
pub fn local_instances<C: SynthHost>(chk: &mut Checker<'_, C>) -> Vec<(NameId, ExprId)> {
    let base = chk.ctx.mctx().base_lctx.clone();
    let mut insts = Vec::new();
    if !base.bare() {
        let home = C::home_instances(chk, base.home());
        let has = |x| crate::assign::lctx_code(chk, x).is_some_and(|k| base.contains(&k));
        insts.extend(home.iter().filter(|(_, x)| !base.partial() || has(*x)));
    }
    for (c, k) in chk.ctx.mctx().open.insts.clone() {
        insts.push((c, crate::assign::of_lctx_code(chk, k)));
    }
    insts
}

/// The binders that the engine is under, in order: their variables' codes of a local context, and those of them that are
/// local instances, each with its class. Only here is one added ([`open_binders`]), by whoever opens it, and it ends with
/// the scope that it was opened in ([`scoped`]).
#[derive(Clone, Debug, Default)]
pub struct Open {
    locals: Vec<u32>,
    insts: Vec<(NameId, u32)>,
}

impl Open {
    /// Those of a local context ([`crate::MCtx::enter`]).
    pub(crate) fn of(locals: Vec<u32>, insts: Vec<(NameId, u32)>) -> Open {
        Open { locals, insts }
    }

    /// The variables' codes.
    pub fn locals(&self) -> &[u32] {
        &self.locals
    }

    /// The local instances' classes and variables' codes.
    pub fn insts(&self) -> &[(NameId, u32)] {
        &self.insts
    }

    /// None, at a question's start (the room for `most` stays).
    pub(crate) fn clear(&mut self, most: usize) {
        self.locals.clear();
        self.locals.shrink_to(most);
        self.insts.clear();
        self.insts.shrink_to(most);
    }
}

/// Runs `k`, which may open binders ([`open_binders`]): they and their local instances end with it.
pub(crate) fn scoped<'a, C: ArenaCtx, T>(
    chk: &mut Checker<'a, C>,
    k: impl FnOnce(&mut Checker<'a, C>) -> T,
) -> T {
    let open = &chk.ctx.mctx().open;
    let (locals, insts) = (open.locals.len(), open.insts.len());
    let contexts = chk.ctx.mctx().traced_contexts;
    let r = k(chk);
    while chk.ctx.mctx().traced_contexts > contexts {
        chk.ctx.mctx_mut().traced_contexts -= 1;
        if !C::take_back_empty_context(chk) {
            C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::BindingExit);
        }
    }
    let open = &mut chk.ctx.mctx_mut().open;
    open.locals.truncate(locals);
    open.insts.truncate(insts);
    r
}

/// The variables `xs` in the local context (a telescope's `withLCtx'`), where the metavariables made
/// under them get them.
pub(crate) fn enter_binders<C: ArenaCtx>(chk: &mut Checker<'_, C>, xs: &[ExprId]) {
    for &x in xs {
        let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        let open = &mut chk.ctx.mctx_mut().open;
        debug_assert!(!open.locals.contains(&c), "a variable opened twice");
        open.locals.push(c);
    }
    if !xs.is_empty() && C::records_traces(chk) {
        let open = chk.ctx.mctx().open.locals.clone();
        let vars: Vec<_> = (open
            .into_iter()
            .map(|c| crate::assign::of_lctx_code(chk, c)))
        .collect();
        trace_context(chk, &vars);
    }
}

/// What's traced until the scope around ends ([`scoped`]) is in the question's local context with the variables `vars`.
pub(crate) fn trace_context<C: ArenaCtx>(chk: &mut Checker<'_, C>, vars: &[ExprId]) {
    let binders = traced_vars(chk, vars);
    C::defeq_trace_push(chk, crate::trace::DefEqTraceEvent::BindingEnter { binders });
    chk.ctx.mctx_mut().traced_contexts += 1;
}

/// The variables `vars`, as a message shows them: their numbers, names and types.
pub(crate) fn traced_vars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    vars: &[ExprId],
) -> Vec<(u32, NameId, ExprId)> {
    let shown = |&x: &ExprId| {
        let ExprView::FVar(slean_term::FVarId(id)) = chk.st.expr_view(x) else {
            return None;
        };
        let d = chk.local_decl(x)?;
        Some((id, d.name, crate::inst_shown(chk, d.ty)))
    };
    vars.iter().filter_map(shown).collect()
}

/// [`enter_binders`], and those whose types are classes among the local instances
/// (`withNewLocalInstances`).
pub(crate) fn open_binders<C: ArenaCtx>(chk: &mut Checker<'_, C>, xs: &[ExprId]) -> R<()> {
    enter_binders(chk, xs);
    with_new_local_instances(chk, xs)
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
    telescope(
        chk,
        t,
        Telescope {
            whnf_type,
            ..Telescope::ALL
        },
        k,
    )
}

/// `forallTelescope type k`.
pub fn forall_telescope<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    let how = Telescope {
        reducing: false,
        ..Telescope::ALL
    };
    telescope(chk, ty, how, k)
}

/// How `forallTelescopeReducingAuxAux` opens a type.
#[derive(Clone, Copy)]
pub(crate) struct Telescope {
    /// `reducing`: after its last `∀` the type is reduced, to find more.
    pub reducing: bool,
    /// `maxFVars?` (`usize::MAX`: all).
    pub max: usize,
    /// `cleanupAnnotations`: the variables' types without `optParam` and the like.
    pub cleanup: bool,
    /// `whnfTypeIfReducing`: what comes after the variables is handed on reduced.
    pub whnf_type: bool,
}

impl Telescope {
    /// `forallTelescopeReducing`'s.
    pub const ALL: Telescope = Telescope {
        reducing: true,
        max: usize::MAX,
        cleanup: false,
        whnf_type: false,
    };
}

/// [`open_telescope`], whose variables end with `k`.
pub(crate) fn telescope<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    how: Telescope,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    scoped(chk, |chk| {
        let (xs, ty) = open_telescope(chk, ty, how)?;
        k(chk, &xs, ty)
    })
}

/// `forallTelescopeReducingAuxAux`: the variables of `ty`, open until the scope around ends ([`scoped`]), and what comes after
/// them.
pub(crate) fn open_telescope<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    how: Telescope,
) -> R<(Vec<ExprId>, ExprId)> {
    let mut fvars: Vec<ExprId> = Vec::new();
    let mut j = 0;
    let mut t = ty;
    loop {
        if fvars.len() < how.max
            && let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t)
        {
            let mut d = chk.instantiate_rev(d, &fvars[j..]);
            if how.cleanup {
                d = chk.cleanup_annotations(d);
            }
            // `mkFreshFVarId`, its name's index noted (a local hypothesis's origin: `simp`'s
            // congruence hypotheses).
            let x = crate::fresh_local(chk, n, d, bi, None);
            fvars.push(x);
            t = b;
            continue;
        }
        let body = chk.instantiate_rev(t, &fvars[j..]);
        open_binders(chk, &fvars[j..])?;
        if how.reducing && fvars.len() < how.max {
            let w = chk.whnf(body)?;
            if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                j = fvars.len();
                t = w;
                continue;
            }
            return Ok((fvars, if how.whnf_type { w } else { body }));
        }
        return Ok((fvars, body));
    }
}

/// `withLocalDecl name .default type k`.
pub(crate) fn with_local_decl<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    name: NameId,
    ty: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<T>,
) -> R<T> {
    // `mkFreshFVarId`
    let x = crate::fresh_local(chk, name, ty, BinderInfo::Default, None);
    scoped(chk, |chk| {
        open_binders(chk, &[x])?;
        k(chk, x)
    })
}

/// `abstractMVars e levels`: the metavariables at the context's depth abstracted, each expression
/// one a fresh free variable (its name taken from the generator) bound by a leading `fun`, with
/// `levels` each universe one a parameter `_abstMVar.<i>`. And the heartbeats Lean's pays.
pub fn abstract_mvars<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    levels: bool,
) -> R<(AbstractResult, u64)> {
    let e = inst(chk, e);
    let abst = chk.st.mk_name_str(NameId::ANONYMOUS, "_abstMVar");
    let x = chk.st.mk_name_str(NameId::ANONYMOUS, "x");
    let mut s = Abst {
        levels,
        abst,
        x,
        param_names: Vec::new(),
        fvars: Vec::new(),
        mvars: Vec::new(),
        lmap: FxHashMap::default(),
        emap: FxHashMap::default(),
        terms: FxHashMap::default(),
        heartbeats: 0,
    };
    let (e, heartbeats) = s.expr(chk, e)?;
    let expr = crate::mk_binding::lctx_mk_lambda(chk, &s.fvars, e)?;
    let r = AbstractResult {
        param_names: s.param_names,
        num_mvars: s.fvars.len(),
        mvars: s.mvars,
        expr,
    };
    Ok((r, heartbeats.saturating_add(s.heartbeats)))
}

/// spec 001 FR5: the heartbeats Lean's `abstractMVars` pays for a node with metavariables, measured on
/// terms of 100 and 1,100 of each: its walk's result, the node made anew, and again in `mkLambda`.
fn abstract_heartbeats<C: SynthHost>(chk: &Checker<'_, C>, e: ExprId) -> u64 {
    match chk.st.expr_view(e) {
        ExprView::MVar(_) | ExprView::MData(..) | ExprView::Proj(..) => 2,
        ExprView::Let(..) => 4,
        ExprView::Const(_, ls) => {
            let of = |&u: &LevelId| if chk.st.level(u).has_mvar() { 4 } else { 2 };
            1 + chk.st.levels(ls).iter().map(of).sum::<u64>()
        }
        _ => 3,
    }
}

/// How many nodes a walk of Lean's visits in the `parts` of an answer, of those `visited` tells
/// from a node and how many binders of its part it is under (spec 001 FR5).
///
/// `abstractMVars` keeps no memo, so a node it made anew is another object wherever it occurs, and
/// the walk visits it at each occurrence; `made` tells these nodes. Lean's update functions return
/// the object they were given where nothing below it changed, so any other part is one object
/// however often it occurs, and the walk's pointer cache visits it once. The engine hash-conses the
/// answer: its graph has too few nodes for a search whose answers double, which then never ends,
/// and its tree too many for an answer that names a shared term of the local context, for which six
/// modules of Mathlib were refused.
fn answer_nodes<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    parts: &[ExprId],
    visited: fn(&ExprNode, u32) -> bool,
    made: &mut dyn FnMut(ExprId, u32) -> bool,
) -> u64 {
    struct Walk<'a> {
        visited: fn(&ExprNode, u32) -> bool,
        made: &'a mut dyn FnMut(ExprId, u32) -> bool,
        counts: FxHashMap<(ExprId, u32), u64>,
        shared: Vec<ExprId>,
    }
    fn go<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, under: u32, w: &mut Walk<'_>) -> u64 {
        let n = chk.st.expr(e);
        // (every depth past a node's own range is the same to it)
        let under = under.min(n.loose_bvar_range());
        if !(w.visited)(n, under) {
            return 0;
        }
        if let Some(&r) = w.counts.get(&(e, under)) {
            return r;
        }
        if !(w.made)(e, under) {
            w.shared.push(e);
            return 0;
        }
        let mut r = 1u64;
        for (k, binders) in children(chk, e).into_iter().flatten() {
            r = r.saturating_add(go(chk, k, under + binders, w));
        }
        w.counts.insert((e, under), r);
        r
    }
    let mut w = Walk {
        visited,
        made,
        counts: FxHashMap::default(),
        shared: Vec::new(),
    };
    let mut r = 0u64;
    for &p in parts {
        r = r.saturating_add(go(chk, p, 0, &mut w));
    }
    let mut seen = FxHashSet::default();
    while let Some(x) = w.shared.pop() {
        let n = chk.st.expr(x);
        if visited(n, n.loose_bvar_range()) && seen.insert(x) {
            r = r.saturating_add(1);
            w.shared
                .extend(children(chk, x).into_iter().flatten().map(|(k, _)| k));
        }
    }
    r
}

/// The terms `e` is made of, each with how many more binders it is under.
fn children<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> [Option<(ExprId, u32)>; 3] {
    match chk.st.expr_view(e) {
        ExprView::App(f, a) => [Some((f, 0)), Some((a, 0)), None],
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [Some((t, 0)), Some((b, 1)), None],
        ExprView::Let(_, t, v, b, _) => [Some((t, 0)), Some((v, 0)), Some((b, 1))],
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => [Some((x, 0)), None, None],
        _ => [None; 3],
    }
}

/// Which nodes name one of some metavariables or universes, each node asked once.
struct Naming<'a> {
    mvars: &'a [ExprId],
    levels: &'a [LevelId],
    /// Whether a node's flags allow it to name one.
    can: fn(&ExprNode) -> bool,
    of_exprs: FxHashMap<ExprId, bool>,
    of_levels: FxHashMap<LevelId, bool>,
}

impl<'a> Naming<'a> {
    fn new(mvars: &'a [ExprId], levels: &'a [LevelId], can: fn(&ExprNode) -> bool) -> Self {
        Naming {
            mvars,
            levels,
            can,
            of_exprs: FxHashMap::default(),
            of_levels: FxHashMap::default(),
        }
    }

    fn level<C: ArenaCtx>(&mut self, chk: &Checker<'_, C>, l: LevelId) -> bool {
        if self.levels.contains(&l) {
            return true;
        }
        if let Some(&r) = self.of_levels.get(&l) {
            return r;
        }
        let r = match chk.st.level_view(l) {
            LevelView::Succ(u) => self.level(chk, u),
            LevelView::Max(u, v) | LevelView::IMax(u, v) => {
                self.level(chk, u) || self.level(chk, v)
            }
            _ => false,
        };
        self.of_levels.insert(l, r);
        r
    }

    fn expr<C: ArenaCtx>(&mut self, chk: &Checker<'_, C>, e: ExprId) -> bool {
        if !(self.can)(chk.st.expr(e)) {
            return false;
        }
        if let Some(&r) = self.of_exprs.get(&e) {
            return r;
        }
        let r = match chk.st.expr_view(e) {
            ExprView::MVar(_) => self.mvars.contains(&e),
            ExprView::Sort(l) => self.level(chk, l),
            ExprView::Const(_, ls) => chk.st.levels(ls).iter().any(|&l| self.level(chk, l)),
            _ => children(chk, e)
                .into_iter()
                .flatten()
                .any(|(k, _)| self.expr(chk, k)),
        };
        self.of_exprs.insert(e, r);
        r
    }
}

/// How many nodes an assignment's checks visit in an opened answer ([`answer_nodes`]), of those
/// with a metavariable or a free variable. Lean made anew exactly the nodes that name one of the
/// fresh metavariables opening introduced, expression or universe; one that names a metavariable
/// of a lower depth it left as it was.
fn assignment_nodes<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    e: ExprId,
    fresh_mvars: &[ExprId],
    fresh_levels: &[LevelId],
) -> u64 {
    let mut fresh = Naming::new(fresh_mvars, fresh_levels, ExprNode::has_mvar);
    let visited = |n: &ExprNode, _: u32| n.has_expr_mvar() || n.has_fvar();
    answer_nodes(chk, &[e], visited, &mut |x, _| fresh.expr(chk, x))
}

/// How many nodes `instantiateLevelParamsArray` visits in the value of the answer `a`
/// ([`answer_nodes`]), of those with a universe parameter. Lean made anew those that name one of
/// the answer's own (`params`) or a variable of its telescope; a term of the local context names
/// the universes of the declaration, and stays shared.
fn level_param_nodes<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    a: &AbstractResult,
    params: &[LevelId],
) -> u64 {
    let parts = telescope_parts(chk, a.expr, a.num_mvars);
    let mut own = Naming::new(&[], params, ExprNode::has_level_param);
    let mut made = |x, under| chk.st.expr(x).loose_bvar_range() > under || own.expr(chk, x);
    let binders = parts.len() as u64 - 1;
    binders.saturating_add(answer_nodes(
        chk,
        &parts,
        |n, _| n.has_level_param(),
        &mut made,
    ))
}

/// The types of the first `num` binders of `e`, a function or the type of one, and its body.
fn telescope_parts<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId, num: usize) -> Vec<ExprId> {
    let mut parts = Vec::with_capacity(num + 1);
    while parts.len() < num {
        let (ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _)) = chk.st.expr_view(e) else {
            break;
        };
        parts.push(d);
        e = b;
    }
    parts.push(e);
    parts
}

/// How many nodes instantiating the first `num` binders of `e` visits ([`answer_nodes`]): Lean
/// instantiates each binder's type with the variables before it, and the body once, each a walk
/// over the nodes that name one of these variables, all made anew.
fn telescope_nodes<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, num: usize) -> u64 {
    let parts = telescope_parts(chk, e, num);
    let visited = |n: &ExprNode, under: u32| n.loose_bvar_range() > under;
    answer_nodes(chk, &parts, visited, &mut |_, _| true)
}

struct Abst {
    /// Whether universe metavariables are abstracted too.
    levels: bool,
    abst: NameId,
    x: NameId,
    param_names: Vec<NameId>,
    fvars: Vec<ExprId>,
    /// The metavariables abstracted, in order (`mvars`).
    mvars: Vec<ExprId>,
    lmap: FxHashMap<LevelId, LevelId>,
    emap: FxHashMap<ExprId, ExprId>,
    /// Each term abstracted, and the heartbeats of its nodes with metavariables ([`abstract_heartbeats`]),
    /// a shared one's each time it occurs: Lean walks it each time, and so does this one where Lean panics.
    terms: FxHashMap<ExprId, (ExprId, u64)>,
    /// The heartbeats of the abstracted metavariables' types.
    heartbeats: u64,
}

impl Abst {
    fn level<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, u: LevelId) -> LevelId {
        if !self.levels || !chk.st.level(u).has_mvar() {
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
                chk.st.mk_level_max_prime(v, w)
            }
            LevelView::IMax(v, w) => {
                let (v, w) = (self.level(chk, v), self.level(chk, w));
                chk.st.mk_level_imax_prime(v, w)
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

    /// `abstractExprMVars e`, and its heartbeats ([`Abst::terms`]).
    fn expr<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<(ExprId, u64)> {
        if !chk.st.expr(e).has_mvar() {
            return Ok((e, 0));
        }
        if let ExprView::MVar(_) = chk.st.expr_view(e) {
            return Ok((self.mvar(chk, e)?, abstract_heartbeats(chk, e)));
        }
        if let Some(&r) = self.terms.get(&e) {
            return Ok(r);
        }
        let undeclared = C::undeclared_met(chk);
        let mut heartbeats = abstract_heartbeats(chk, e);
        let mut part = |s: &mut Self, chk: &mut Checker<'_, C>, x: ExprId| -> R<ExprId> {
            let (x, n) = s.expr(chk, x)?;
            heartbeats = heartbeats.saturating_add(n);
            Ok(x)
        };
        let r = match chk.st.expr_view(e) {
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
                let x = part(self, chk, x)?;
                chk.st.mk_proj(n, i, x)
            }
            ExprView::App(f, a) => {
                let (f, a) = (part(self, chk, f)?, part(self, chk, a)?);
                chk.st.mk_app(f, a)
            }
            ExprView::MData(m, x) => {
                let x = part(self, chk, x)?;
                chk.st.mk_mdata(m, x)
            }
            ExprView::Lam(n, d, b, bi) => {
                let (d, b) = (part(self, chk, d)?, part(self, chk, b)?);
                chk.st.mk_lam(n, d, b, bi)
            }
            ExprView::Pi(n, d, b, bi) => {
                let (d, b) = (part(self, chk, d)?, part(self, chk, b)?);
                chk.st.mk_pi(n, d, b, bi)
            }
            ExprView::Let(n, t, v, b, nd) => {
                let (t, v) = (part(self, chk, t)?, part(self, chk, v)?);
                let b = part(self, chk, b)?;
                chk.st.mk_let(n, t, v, b, nd)
            }
            _ => e,
        };
        if C::undeclared_met(chk) == undeclared {
            self.terms.insert(e, (r, heartbeats));
        }
        Ok((r, heartbeats))
    }

    /// The metavariable `e` abstracted: a free variable for each.
    fn mvar<C: SynthHost>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
        let Some((ty, user)) = C::mvar_to_abstract(chk, e) else {
            return Ok(e);
        };
        if let Some(&x) = self.emap.get(&e) {
            return Ok(x);
        }
        let ty = inst(chk, ty);
        let (ty, heartbeats) = self.expr(chk, ty)?;
        self.heartbeats = self.heartbeats.saturating_add(heartbeats);
        let name = if user == NameId::ANONYMOUS {
            // `(`x).appendIndexAfter fvars.size`
            let i = self.fvars.len() as u32;
            slean_kernel::nbe::inductive::append_index_after(&mut chk.st, self.x, i)
        } else {
            user
        };
        // `mkFreshFVarId`
        let x = crate::fresh_local(chk, name, ty, BinderInfo::Default, None);
        self.emap.insert(e, x);
        self.fvars.push(x);
        self.mvars.push(e);
        Ok(x)
    }
}

/// `openAbstractMVarsResult a`'s value: fresh universe metavariables for the parameters, then
/// `lambdaMetaTelescope e (some numMVars)`: a fresh natural metavariable for each abstracted one.
pub fn open_abstract_mvars_result<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    a: &AbstractResult,
) -> R<ExprId> {
    Ok(open_abstract_mvars_result_fresh(chk, a)?.0)
}

/// [`open_abstract_mvars_result`], with the fresh expression and universe metavariables it
/// introduced: the nodes naming one of them are exactly those Lean rebuilt ([`assignment_nodes`]).
fn open_abstract_mvars_result_fresh<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    a: &AbstractResult,
) -> R<(ExprId, Vec<ExprId>, Vec<LevelId>)> {
    let us: Vec<LevelId> = a
        .param_names
        .iter()
        .map(|_| mk_fresh_level_mvar(chk))
        .collect();
    // Opening the answer walks it for its universe parameters, then for its telescope, a
    // heartbeat a node on stock Lean ([`answer_nodes`]).
    if !a.param_names.is_empty() {
        let params: Vec<LevelId> = a.param_names.iter().map(|&n| chk.st.mk_param(n)).collect();
        chk.ctx
            .charge_heartbeats(level_param_nodes(chk, a, &params));
    }
    let mut e = chk.instantiate_level_params(a.expr, &a.param_names, &us);
    chk.ctx
        .charge_heartbeats(telescope_nodes(chk, e, a.num_mvars));
    let lctx = chk.ctx.mctx().current_lctx();
    let mut mvars: Vec<ExprId> = Vec::new();
    while mvars.len() < a.num_mvars {
        let ExprView::Lam(_, d, b, _) = chk.st.expr_view(e) else {
            break;
        };
        let d = chk.instantiate_rev(d, &mvars);
        let m = mk_fresh_expr_mvar(chk, d, lctx.clone());
        mvars.push(m);
        e = b;
    }
    let e = chk.instantiate_rev(e, &mvars);
    Ok((e, mvars, us))
}

/// `getInstances type`: the candidates, tried last first.
pub fn get_instances<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Vec<Instance>> {
    // The local instances before the telescope adds its own (Lean reads them first).
    let locals = local_instances(chk);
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
        C::note_class(chk, class_name);
        let mut entries = C::global_instances(chk, ty)?;
        // `insertionSort fun e₁ e₂ => e₁.priority < e₂.priority`: stable.
        for i in 1..entries.len() {
            let mut j = i;
            while j > 0 && entries[j].priority < entries[j - 1].priority {
                entries.swap(j, j - 1);
                j -= 1;
            }
        }
        let mut out: Vec<Instance> = Vec::with_capacity(entries.len());
        for e in entries {
            if C::instance_hidden(chk, e.name) {
                continue;
            }
            let levels = crate::rules::InstanceLevels::found(chk, e.num_levels);
            out.push(Instance {
                val: InstanceVal::Global {
                    name: e.name,
                    num_levels: e.num_levels,
                    levels,
                },
                synth_order: e.synth_order,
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
            let vals: Vec<ExprId> = out.iter().map(|i| i.traced(chk)).collect();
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
                chk.st.mk_level_max_prime(a, b)
            }
            LevelView::IMax(a, b) => {
                let (a, b) = (self.level(chk, a), self.level(chk, b));
                chk.st.mk_level_imax_prime(a, b)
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
                    let v = chk.st.mk_fvar(crate::Vars::Key.nth(i as usize));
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
/// argument, abstracted over `xs` and made in the local context `lctx` around them), its type's body, and the metavariables of its instance-implicit arguments in synthesis
/// order.
fn get_subgoals<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    lctx: &Lctx,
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
            let mvar = mk_fresh_expr_mvar(chk, t, lctx.clone());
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
    let lctx = chk.ctx.mctx().current_lctx();
    forall_telescope_reducing(chk, mvar_type, false, |chk, xs, mvar_type_body| {
        let (subgoals, inst_val, inst_type_body) = get_subgoals(chk, &lctx, xs, instance)?;
        for &g in &subgoals {
            mctx(chk).mark_instance_typed(g);
        }
        let tr_pos = if C::tracing(chk) {
            Some(C::trace_push(
                chk,
                SynthTraceEvent::TryResolveEnter {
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
                if let SynthTraceEvent::TryResolveEnter { mvar_ty, inst_ty } = ev {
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
    used.extend(walk::fvars(&chk.st, e));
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

/// `generate`'s message, "apply {inst} to {ty}", as it's shown now: Lean makes it when the step is done, in the metavariable
/// context that the step left.
fn apply_event<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, ty: ExprId) -> SynthTraceEvent {
    SynthTraceEvent::ApplyEnter {
        inst: crate::inst_shown(chk, e),
        ty: crate::inst(chk, ty),
    }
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
                    let k = eqv_key_of(chk, key);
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
            let (val, fresh_mvars, fresh_levels) =
                open_abstract_mvars_result_fresh(chk, &answer.result)?;
            // Assigning the answer walks it again ([`answer_nodes`]): the quick check and
            // `typeOccursCheck` over the nodes with a metavariable, some four heartbeats a node
            // on stock Lean, and comparing its type over the nodes that name a binder of it.
            // This is where a search whose answers grow spends most of a round, and where Lean
            // crosses its limit; charged only for making the answer, the engine went on to one
            // enormous answer Lean never makes.
            let nodes = assignment_nodes(chk, val, &fresh_mvars, &fresh_levels)
                .saturating_mul(4)
                .saturating_add(telescope_nodes(
                    chk,
                    answer.result_type,
                    answer.result.num_mvars,
                ));
            chk.ctx.charge_heartbeats(nodes);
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
        let (result, heartbeats) = abstract_mvars(chk, val, true)?;
        chk.ctx.charge_heartbeats(heartbeats);
        // Inferring the answer's type opens its telescope ([`answer_nodes`]).
        chk.ctx
            .charge_heartbeats(telescope_nodes(chk, result.expr, result.num_mvars));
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
                let k = eqv_key_of(chk, c.key);
                let ty = eqv_key_of(chk, answer.result_type);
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
                    if eqv_key_of(chk, t) == ty {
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
        let k = eqv_key_of(chk, key);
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
        let k2 = eqv_key_of(chk, key2);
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
            let lctx = chk.ctx.mctx().current_lctx();
            let mvar2 = mk_fresh_expr_mvar(chk, mvar_type2, lctx);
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
        let k = eqv_key_of(chk, key);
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
                let inst = inst.traced(chk);
                let ty = crate::infer::infer_type(chk, mvar)?;
                let ev = apply_event(chk, inst, ty);
                Ok(Some((C::trace_push(chk, ev), inst)))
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
                if let Some((pos, inst)) = tr_pos {
                    let ev = with_mctx(chk, &mctx, |chk| {
                        let ty = crate::infer::infer_type(chk, mvar)?;
                        Ok(apply_event(chk, inst, ty))
                    })?;
                    C::trace_patch(chk, pos, |old| *old = ev);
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
        chk.ctx.charge_heartbeats(crate::beats::RESUME);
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
/// one without metavariables, at the current metavariable context depth.
fn main<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    max_result_size: usize,
) -> R<Option<AbstractResult>> {
    let lctx = chk.ctx.mctx().current_lctx();
    let mvar = mk_fresh_expr_mvar(chk, ty, lctx);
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
    let r = C::with_curr_heartbeats(chk, |chk| {
        s.new_subgoal(chk, &initial, key, mvar, Waiter::Root)?;
        s.synth(chk)
    });
    chk.ctx.mctx_mut().switch_to(&initial);
    r.map_err(|e| C::search_threw(chk, ty, e))
}

/// The running query's log of dependencies, which goes on (`(← getThe Core.State).recordedDeps`).
fn deps_so_far<C: SynthHost>(chk: &mut Checker<'_, C>) -> C::Deps {
    let deps = C::take_deps(chk);
    C::merge_deps(chk, &deps);
    deps
}

/// The query's search, at a new metavariable context depth (`withNewMCtxDepth
/// (allowLevelAssignments := true)`), the context restored after it.
fn search<C: SynthHost>(chk: &mut Checker<'_, C>, q: &Query) -> R<Option<AbstractResult>> {
    // The context so far is frozen meanwhile ([`MCtx::freeze`]): the search's snapshots copy only what
    // it assigns.
    let frozen = mctx(chk).freeze();
    let depth = chk.ctx.mctx().depth;
    mctx(chk).depth = depth + 1;
    let ty = match q.kind {
        PreprocessKind::MVarsNoOutputParams => Ok(q.ty),
        _ => preprocess_out_param(chk, q.ty),
    };
    let r = ty.and_then(|ty| main(chk, ty, q.max_result_size));
    // The state before moved back in (the search's dropped, its metavariables with it): no copy.
    mctx(chk).thaw(frozen);
    mctx(chk).depth = depth;
    r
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

/// A type class query as `synthInstanceCore?` prepares it. The search and both caches ask with one,
/// and only [`Query::prepare`] makes it.
pub struct Query {
    ty: ExprId,
    key: ExprId,
    kind: PreprocessKind,
    local_insts: Vec<(NameId, ExprId)>,
    synth_pending_depth: u32,
    max_result_size: usize,
}

impl Query {
    /// The query for `type` at the current position.
    fn prepare<C: SynthHost>(
        chk: &mut Checker<'_, C>,
        ty: ExprId,
        max_result_size: usize,
    ) -> R<Query> {
        let (ty, key, kind) = preprocess(chk, ty)?;
        Ok(Query {
            ty,
            key,
            kind,
            local_insts: local_instances(chk),
            synth_pending_depth: chk.ctx.config().synth_pending_depth.read(&*chk.ctx),
            max_result_size,
        })
    }

    /// `cacheKeyType`: the type, its output parameters and the universe parameters only they use
    /// replaced by wildcards.
    pub fn key(&self) -> ExprId {
        self.key
    }

    /// Which metavariables the type has.
    pub fn kind(&self) -> PreprocessKind {
        self.kind
    }

    /// `localInsts`: each class and variable.
    pub fn local_insts(&self) -> &[(NameId, ExprId)] {
        &self.local_insts
    }

    /// `synthPendingDepth`, where the query is asked.
    pub fn synth_pending_depth(&self) -> u32 {
        self.synth_pending_depth
    }

    /// `maxResultSize`
    pub fn max_result_size(&self) -> usize {
        self.max_result_size
    }
}

/// What a cache keeps of a query (`cacheValue?`'s).
#[derive(Clone)]
pub struct CachedAnswer<D> {
    /// The instance found, or none.
    pub value: Option<AbstractResult>,
    /// What it rests on ([`SynthHost::Deps`]).
    pub deps: D,
}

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
    let lctx = chk.ctx.mctx().current_lctx();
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
        let mut inner = Vec::new();
        for i in 0..args.len() {
            let w = chk.whnf(t)?;
            let ExprView::Pi(_, d, b, _) = chk.st.expr_view(w) else {
                let text = "type class resolution failed, insufficient number of arguments";
                return crate::error::throw(chk, crate::Throw::Text(text));
            };
            if out.contains(&(i as u32)) {
                let m = mk_fresh_expr_mvar(chk, d, lctx.clone());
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
                let n = mk_fresh_expr_mvar(chk, nty, lctx.clone());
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
fn check_may_have_side_effects<C: SynthHost>(chk: &mut Checker<'_, C>, r: ExprId) -> R<bool> {
    if chk.st.expr(r).has_mvar() {
        return Ok(true);
    }
    let mut fvars = walk::fvars(&chk.st, r);
    let mut i = 0;
    while let Some(&x) = fvars.get(i) {
        i += 1;
        let d = crate::infer::fvar_decl(chk, x)?;
        for e in [Some(d.ty), d.value].into_iter().flatten() {
            let e = inst(chk, e);
            if chk.st.expr(e).has_mvar() {
                return Ok(true);
            }
            for y in walk::fvars(&chk.st, e) {
                if !fvars.contains(&y) {
                    fvars.push(y);
                }
            }
        }
    }
    Ok(false)
}

/// Runs `k`, which infers the type of a term with metavariables or checks one: Meta keeps neither, and
/// takes the names of its telescopes each time.
fn taking_names<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    k: impl FnOnce(&mut Checker<'_, C>) -> T,
) -> T {
    let turned = !chk.ctx.follows_lean_caches() && chk.ctx.follow_lean_caches(true);
    let r = k(chk);
    if turned {
        chk.ctx.follow_lean_caches(false);
    }
    r
}

/// `assignOutParams type result`: `isDefEq type (inferType result)` at default transparency,
/// synthetic opaque metavariables assignable.
fn assign_out_params<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId, r: ExprId) -> R<bool> {
    let rt = match chk.st.expr(r).has_mvar() {
        true => taking_names(chk, |chk| crate::infer::infer_type(chk, r))?,
        false => crate::infer::infer_type(chk, r)?,
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    cfg.assign_synthetic_opaque = true;
    let eq = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, ty, rt))?;
    if !eq && C::tracing(chk) {
        let (result_ty, ty) = (crate::inst_shown(chk, rt), crate::inst_shown(chk, ty));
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
    if check_may_have_side_effects(chk, r)? {
        taking_names(chk, |chk| {
            crate::check::check_traced(chk, r, Transparency::All)
        })?;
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
        Some(a) if a.is_closed() => Ok(assign_out_params(chk, ty, a.expr)?.then_some(a.expr)),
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
    a.and_then(|a| {
        if a.is_closed() && kind != PreprocessKind::MVarsOutputParams {
            result.map(|expr| AbstractResult { expr, ..a })
        } else {
            Some(a)
        }
    })
}

/// `synthInstance? type` for a query inside the question, under `synthInstance?`'s configuration.
pub fn synth_instance<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<ExprId>> {
    let ty = inst(chk, ty);
    if !C::tracing(chk) {
        return synth_instance_core(chk, ty, None);
    }
    let enter = C::trace_push(chk, SynthTraceEvent::NestedEnter { ty });
    let r = synth_instance_core(chk, ty, None);
    let ty = inst(chk, ty);
    C::trace_patch(chk, enter, |ev| *ev = SynthTraceEvent::NestedEnter { ty });
    let outcome = match &r {
        Ok(Some(_)) => SynthTraceOutcome::Ok,
        Ok(None) => SynthTraceOutcome::Fail,
        Err(e) if crate::is_stuck(e) => SynthTraceOutcome::Stuck,
        Err(_) => SynthTraceOutcome::Fail,
    };
    C::trace_push(chk, SynthTraceEvent::NestedExit { outcome });
    r
}

/// `synthInstanceCore? type maxResultSize?`, but for its configuration and its trace node.
pub fn synth_instance_core<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    max_result_size: Option<usize>,
) -> R<Option<ExprId>> {
    // `getRecordedOption synthInstance.maxSize`: the enclosing query's read.
    let max_result_size = max_result_size.unwrap_or_else(|| {
        chk.ctx.note_recorded_read(crate::RecordedRead::MaxSize);
        C::max_result_size(chk)
    });
    C::query_starts(chk);
    // The query has a log of its own for its cache entry, and it's all the enclosing query's too, however
    // it ends (`finally`).
    let outer = C::take_deps(chk);
    let ty = inst(chk, ty);
    let r = Query::prepare(chk, ty, max_result_size).and_then(|q| answer(chk, &q));
    let own = C::take_deps(chk);
    C::merge_deps(chk, &outer);
    C::merge_deps(chk, &own);
    r
}

/// A query's instance, from a cache or the search.
fn answer<C: SynthHost>(chk: &mut Checker<'_, C>, q: &Query) -> R<Option<ExprId>> {
    let tracing = C::tracing(chk);
    // Meta's cache, as the question found it and with what the question added. It may have no name for
    // a query with metavariables or with variables of the checker's own: the engine keeps those itself.
    let open = chk.st.expr(q.key).has_mvar();
    let own = (open || mentions_checker_fvar(chk, q.key, &q.local_insts)).then(|| EngineQuery {
        local_insts: q.local_insts.clone(),
        // The cache's keys compare their types with `Expr.eqv`.
        ty: eqv_key_of(chk, q.key),
        synth_pending_depth: q.synth_pending_depth,
        max_result_size: q.max_result_size,
    });
    let kept = own
        .as_ref()
        .and_then(|own| C::engine_answers(chk, open).get(own).cloned());
    let found = match kept {
        Some(a) => Ok(a),
        None => C::lean_cache_find(chk, q)?,
    };
    if tracing {
        let (ty, cached) = (q.ty, found.is_ok());
        C::trace_push(chk, SynthTraceEvent::Cache { ty, cached });
    }
    let cached = found.is_ok();
    let out = match found {
        Ok(a) => {
            C::merge_deps(chk, &a.deps);
            check_hit(chk, q, &a.value)?;
            apply_cached_abstract_result(chk, q.ty, a.value)?
        }
        Err(slot) => {
            let a = search(chk, q)?;
            let out = apply_abstract_result(chk, q.ty, a.clone())?;
            let a = CachedAnswer {
                value: cache_value(q.kind, a, out),
                deps: deps_so_far(chk),
            };
            C::lean_cache_add(chk, q, slot, &a)?;
            if let Some(own) = own {
                C::engine_answers(chk, open).insert(own, a);
            }
            out
        }
    };
    if tracing {
        C::trace_push(chk, SynthTraceEvent::NestedResult { val: out, cached });
    }
    Ok(out)
}

/// `checkHit served?`: with `debug.synthInstance.checkCacheHits`, the search again, which must find what
/// the cache served. It changes no state and costs no heartbeats.
fn check_hit<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    q: &Query,
    served: &Option<AbstractResult>,
) -> R<()> {
    if !C::checks_hits(chk) {
        return Ok(());
    }
    let (saved, mark) = (snapshot(chk), C::env_mark(chk));
    let again = C::uncharged(chk, |chk| {
        let a = search(chk, q)?;
        match apply_abstract_result(chk, q.ty, a.clone()) {
            Ok(out) => Ok(cache_value(q.kind, a, out)),
            // Stuck on the output parameters, which aren't part of the key: nothing to compare.
            Err(e) if crate::is_stuck(&e) => Ok(served.clone()),
            Err(e) => Err(e),
        }
    });
    let same = match (&again, served) {
        (Ok(None), None) => true,
        // `Expr`'s `==` is `Expr.eqv`.
        (Ok(Some(a)), Some(b)) => {
            a.num_mvars == b.num_mvars
                && a.param_names == b.param_names
                && eqv_key_of(chk, a.expr) == eqv_key_of(chk, b.expr)
        }
        _ => false,
    };
    let r = match same {
        true => Ok(()),
        false => C::hit_differs(chk, q.ty, served, again),
    };
    C::env_rollback(chk, mark);
    mctx(chk).switch_to(&saved);
    r
}

/// `synthPending m`: resolves the instance a synthetic metavariable `m` stands for, whether it
/// was assigned.
pub fn synth_pending<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    chk.with_inc_rec_depth(|chk| synth_mvar(chk, m, true))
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

/// `mvarId.withContext k` for a metavariable of the local context `lctx`: its declarations and its
/// local instances.
fn with_context<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    lctx: &Lctx,
    k: impl FnOnce(&mut Checker<'_, C>) -> T,
) -> T {
    match chk.ctx.mctx().current_lctx().is(lctx) {
        true => k(chk),
        false => C::with_lctx(chk, lctx, k),
    }
}

/// [`synth_pending`] (`pending`: `synthPendingImp`, under `withIncSynthPending`) or
/// [`synth_inst_mvar`].
fn synth_mvar<C: SynthHost>(chk: &mut Checker<'_, C>, m: ExprId, pending: bool) -> R<bool> {
    crate::trace(|| format!("synthPending {}", chk.pp(m)));
    let idx = crate::decl_index(chk, m)?;
    let d = &chk.ctx.mctx().decls()[idx];
    if d.kind == MVarKind::SyntheticOpaque {
        return Ok(false);
    }
    let (ty, lctx) = (d.ty, d.lctx.clone());
    with_context(chk, &lctx, |chk| synth_of_type(chk, m, ty, pending))
}

/// [`synth_mvar`] in the context of the metavariable `m`, of type `ty`.
fn synth_of_type<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
    ty: ExprId,
    pending: bool,
) -> R<bool> {
    if is_class(chk, ty)?.is_none() {
        return Ok(false);
    }
    if pending {
        // `getRecordedOption maxSynthPendingDepth`
        chk.ctx
            .note_recorded_read(crate::RecordedRead::MaxSynthPendingDepth);
        let outer = chk.ctx.config();
        let too_deep = outer.synth_pending_depth.read(&*chk.ctx)
            > outer.max_synth_pending_depth.read(&*chk.ctx);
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
    let Some(Some(v)) = try_synth_instance(chk, ty, pending)? else {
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
/// `None` for a stuck search (`.undef`).
fn try_synth_instance<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    inc_pending: bool,
) -> R<Option<Option<ExprId>>> {
    let mut cfg = crate::rules::synth_instance_config(chk.ctx.config());
    if inc_pending {
        cfg.synth_pending_depth = (cfg.synth_pending_depth.read(&*chk.ctx) + 1).into();
    }
    match C::with_config(chk, cfg, |chk| synth_instance(chk, ty)) {
        Ok(r) => Ok(Some(r)),
        // `catchInternalId` puts nothing back: the search's context and each `isDefEq` that throws
        // restore themselves.
        Err(e) if crate::is_stuck(&e) => Ok(None),
        Err(e) => Err(e),
    }
}

/// A nested query whose answer the engine keeps itself ([`SynthHost::engine_answers`]): the parts of
/// Lean's raw key (`SynthInstanceCacheKey`) that can differ within a question. A variable of the
/// checker's own is named by its number, no other variable's in the question, as Lean's `FVarId`: a
/// telescope opened again asks again, and one variable's query gets the answer it got before.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct EngineQuery {
    /// `localInsts`
    pub local_insts: Vec<(NameId, ExprId)>,
    /// `type` (the cache key's: output parameters erased)
    pub ty: ExprId,
    /// `synthPendingDepth`
    pub synth_pending_depth: u32,
    /// `maxResultSize`
    pub max_result_size: usize,
}

/// Whether `trySynthInstance ty` at the current position names a variable of the checker's own, in
/// `ty` or a local instance ([`mentions_checker_fvar`]).
pub fn names_checker_fvar<C: SynthHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> bool {
    let insts = local_instances(chk);
    mentions_checker_fvar(chk, ty, &insts)
}

/// Whether `e` or the local instances `insts` mention a variable of the checker's own (a
/// telescope's), which Lean's code has no name for.
pub(crate) fn mentions_checker_fvar<C: ArenaCtx>(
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
    let own = |x| matches!(chk.st.expr_view(x), ExprView::FVar(FVarId(i)) if checker(i));
    walk::find(&chk.st, e, |_, n| n.has_own_fvar(), own)
}

/// `SynthNorm.Context` on the arena: the free-variable normalization of a `.noMVars` query's type and of the local
/// instances its answer rests on ([`NormSt::extend_joint`]).
pub struct Norm {
    /// The free variables by canonical position, each after the variables its type mentions (`idx2fvar`).
    pub idx2fvar: Vec<ExprId>,
    /// Their types, each abstracted over the variables before it (`fvarTypes`).
    pub types: Vec<ExprId>,
    /// The key type abstracted over them (`normType`).
    pub norm_type: ExprId,
    /// The local instances, their variables abstracted over them (`canonLocalInsts`).
    pub canon_local_insts: Vec<(NameId, ExprId)>,
}

/// `SynthNorm.State`: the free variables numbered so far.
#[derive(Clone, Default)]
pub struct NormSt {
    set: FxHashSet<ExprId>,
    idx2fvar: Vec<ExprId>,
    types: Vec<ExprId>,
}

impl NormSt {
    /// `SynthNorm.normalizeType? ty`: the free variables of `ty` and, transitively, of their types, each after those
    /// its type mentions; `None` where Lean bails (a let-bound variable, or a type with an unassigned metavariable).
    /// A variable the local context does not declare is Lean's exception.
    pub fn of_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<NormSt>> {
        let mut st = NormSt::default();
        Ok(norm_add_fvars(chk, &mut st, ty)?.then_some(st))
    }

    /// `SynthNorm.extendJoint? typeSt ty rel`, `self` that of `ty` ([`NormSt::of_type`]): the variables of the local
    /// instances `rel` numbered after its own, so that none gives a key for `ty` alone; `None` where Lean bails (a
    /// local instance that is no variable, too).
    pub fn extend_joint<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        ty: ExprId,
        rel: &[(NameId, ExprId)],
    ) -> R<Option<Norm>> {
        let mut st = self.clone();
        for &(_, f) in rel {
            if !matches!(chk.st.expr_view(f), ExprView::FVar(_))
                || !norm_add_fvars(chk, &mut st, f)?
            {
                return Ok(None);
            }
        }
        let norm_type = chk.abstract_fvars(ty, &st.idx2fvar);
        let canon_local_insts = rel
            .iter()
            .map(|&(c, f)| (c, chk.abstract_fvars(f, &st.idx2fvar)))
            .collect();
        Ok(Some(Norm {
            idx2fvar: st.idx2fvar,
            types: st.types,
            norm_type,
            canon_local_insts,
        }))
    }
}

/// `SynthNorm.addFVars e` (`false`: bail).
fn norm_add_fvars<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut NormSt, e: ExprId) -> R<bool> {
    if !chk.st.expr(e).has_fvar() {
        return Ok(true);
    }
    for x in walk::fvars(&chk.st, e) {
        if st.set.contains(&x) {
            continue;
        }
        let d = crate::infer::fvar_decl(chk, x)?;
        // A let-bound variable's value is visible to unfolding.
        if d.value.is_some() {
            return Ok(false);
        }
        let mut ty = d.ty;
        if chk.st.expr(ty).has_mvar() {
            ty = inst(chk, ty);
            if chk.st.expr(ty).has_mvar() {
                return Ok(false);
            }
        }
        if !norm_add_fvars(chk, st, ty)? {
            return Ok(false);
        }
        let t = chk.abstract_fvars(ty, &st.idx2fvar);
        st.types.push(t);
        st.set.insert(x);
        st.idx2fvar.push(x);
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ctx::with_test_checker;
    use slean_term::LevelsId;

    /// spec 001 FR5: an assignment's checks walk an opened answer as Lean shares it. The nodes
    /// naming a fresh metavariable count each time they occur, expression or universe, and a
    /// shared part counts once — one holding a metavariable from a lower depth included, since
    /// Lean's update functions return it as the object it was.
    #[test]
    fn an_assignment_walks_a_shared_part_once() {
        with_test_checker(|chk| {
            let f_name = chk.st.mk_name_from_dotted("f");
            let f = chk.st.mk_const(f_name, LevelsId::EMPTY);
            let m_name = chk.st.mk_name_from_dotted("m");
            let m = chk.st.mk_mvar(m_name);
            let old_name = chk.st.mk_name_from_dotted("old");
            let old = chk.st.mk_mvar(old_name);
            let x = chk.st.mk_fvar(FVarId(1));
            let mut shared = chk.st.mk_apps(old, &[x]);
            for _ in 0..20 {
                shared = chk.st.mk_apps(f, &[shared, shared]);
            }
            let answer = chk.st.mk_apps(m, &[shared, shared]);
            assert_eq!(assignment_nodes(chk, answer, &[m], &[]), 46);
            let mut rebuilt = m;
            for _ in 0..10 {
                rebuilt = chk.st.mk_apps(f, &[rebuilt, rebuilt]);
            }
            assert!(assignment_nodes(chk, rebuilt, &[m], &[]) > 1_000);
            let u_name = chk.st.mk_name_from_dotted("u");
            let u = chk.st.mk_level_mvar(u_name);
            let levels = chk.st.intern_levels(&[u]);
            let c = chk.st.mk_const(f_name, levels);
            let mut rebuilt = chk.st.mk_apps(c, &[x]);
            for _ in 0..10 {
                rebuilt = chk.st.mk_apps(f, &[rebuilt, rebuilt]);
            }
            assert!(assignment_nodes(chk, rebuilt, &[], &[u]) > 1_000);
            assert!(assignment_nodes(chk, rebuilt, &[], &[]) < 30);
        });
    }

    /// `f e e`, then `f` of that twice, and so on: `rounds` applications deep, 2^`rounds` `e`s.
    fn doubled<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut e: ExprId, rounds: u32) -> ExprId {
        let f_name = chk.st.mk_name_from_dotted("f");
        let f = chk.st.mk_const(f_name, LevelsId::EMPTY);
        for _ in 0..rounds {
            e = chk.st.mk_apps(f, &[e, e]);
        }
        e
    }

    /// spec 001 FR5: opening an answer walks a shared part once, which names the declaration's own
    /// universe, and what names an abstracted universe or a variable of the telescope at each
    /// occurrence.
    #[test]
    fn opening_an_answer_walks_a_shared_part_once() {
        with_test_checker(|chk| {
            let (u, abst) = (
                chk.st.mk_name_from_dotted("u"),
                chk.st.mk_name_from_dotted("_abstMVar"),
            );
            let (own, param) = (chk.st.mk_param(u), chk.st.mk_param(abst));
            let c_name = chk.st.mk_name_from_dotted("c");
            let own = chk.st.intern_levels(&[own]);
            let own = chk.st.mk_const(c_name, own);
            let of_param = chk.st.intern_levels(&[param]);
            let of_param = chk.st.mk_const(c_name, of_param);
            let domain = chk.st.mk_sort(param);
            let x = chk.st.mk_bvar(0);
            // `fun x : Sort _abstMVar => body`
            let nodes = |chk: &mut Checker<'_, _>, body| {
                let expr = chk
                    .st
                    .mk_lam(NameId::ANONYMOUS, domain, body, BinderInfo::Default);
                let a = AbstractResult {
                    param_names: vec![abst],
                    num_mvars: 1,
                    mvars: vec![],
                    expr,
                };
                level_param_nodes(chk, &a, &[param])
            };
            // The function, its domain, two applications of `x`, and once the 41 of the shared part.
            let shared = doubled(chk, own, 20);
            let body = chk.st.mk_apps(x, &[shared, shared]);
            assert_eq!(nodes(chk, body), 45);
            let named = doubled(chk, of_param, 10);
            assert!(nodes(chk, named) > 1_000);
            let bound = chk.st.mk_app(own, x);
            let bound = doubled(chk, bound, 10);
            assert!(nodes(chk, bound) > 1_000);
        });
    }

    /// spec 001 FR5: instantiating a telescope, and comparing an answer's type, walk what names one
    /// of its binders at each occurrence, and nothing of a shared part, whose own binders are not
    /// the answer's.
    #[test]
    fn a_telescope_s_walk_leaves_the_binders_of_a_shared_part() {
        with_test_checker(|chk| {
            let prop = chk.st.mk_sort(LevelId::ZERO);
            let (a, x) = (prop, chk.st.mk_bvar(0));
            let px = doubled(chk, x, 1);
            let pi = |chk: &mut Checker<'_, _>, body| {
                chk.st
                    .mk_pi(NameId::ANONYMOUS, a, body, BinderInfo::Default)
            };
            let own_binder = pi(chk, px);
            let shared = doubled(chk, own_binder, 20);
            assert_eq!(telescope_nodes(chk, shared, 0), 0);
            let answer = pi(chk, shared);
            assert_eq!(telescope_nodes(chk, answer, 1), 0);
            let naming = doubled(chk, x, 10);
            let answer = pi(chk, naming);
            assert!(telescope_nodes(chk, answer, 1) > 1_000);
            // Under another binder the answer's variable is one further.
            let y = chk.st.mk_bvar(1);
            let naming = doubled(chk, y, 10);
            let under = pi(chk, naming);
            let answer = pi(chk, under);
            assert!(telescope_nodes(chk, answer, 1) > 1_000);
        });
    }
}

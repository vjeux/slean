//! What slean-meta-arena's `synth` asks of Lean's side when it answers a type class query (spec 023
//! FR83): the instance index, the class facts, the limits, Meta's cache of resolutions as the question
//! found it and what it gets with the answer; and the trace a question leaves, as Lean's.

use super::*;
use lean_types::lean::meta::basic::{
    SynthInstanceCacheEntry, SynthInstanceCacheKey, SynthInstanceSharedEntry,
};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use slean_meta_arena::synth::{
    AbstractResult, CachedAnswer, InstanceEntry, NormSt, PreprocessKind, Query, SynthHost,
};

names! {
    N_EXPONENTIATION_THRESHOLD = "exponentiation.threshold";
    N_SHIFT_LEFT_THRESHOLD = "shiftLeft.threshold";
}

names! {
    TR_SYNTH = "Meta.synthInstance";
    TR_INSTANCES = "Meta.synthInstance.instances";
    TR_APPLY = "Meta.synthInstance.apply";
    TR_TRY_RESOLVE = "Meta.synthInstance.tryResolve";
    TR_ANSWER = "Meta.synthInstance.answer";
    TR_NEW_ANSWER = "Meta.synthInstance.newAnswer";
    TR_UNUSED_ARGS = "Meta.synthInstance.unusedArgs";
    TR_RESUME = "Meta.synthInstance.resume";
    TR_IS_DEF_EQ = "Meta.isDefEq";
    TR_IS_DEF_EQ_ON_FAILURE = "Meta.isDefEq.onFailure";
    TR_IS_DEF_EQ_DELTA = "Meta.isDefEq.delta";
    TR_IS_DEF_EQ_UNFOLD_L = "Meta.isDefEq.delta.unfoldLeft";
    TR_IS_DEF_EQ_UNFOLD_R = "Meta.isDefEq.delta.unfoldRight";
    TR_IS_DEF_EQ_UNFOLD_LR = "Meta.isDefEq.delta.unfoldLeftRight";
    TR_IS_DEF_EQ_ASSIGN = "Meta.isDefEq.assign";
    TR_IS_DEF_EQ_BEFORE_MK_LAMBDA = "Meta.isDefEq.assign.beforeMkLambda";
    TR_IS_DEF_EQ_TYPE_ERROR = "Meta.isDefEq.assign.typeError";
    TR_IS_DEF_EQ_CHECK_TYPES = "Meta.isDefEq.assign.checkTypes";
    TR_IS_DEF_EQ_TRANSPARENCY = "Meta.isDefEq.transparency";
    TR_IS_DEF_EQ_STUCK = "Meta.isDefEq.stuck";
    TR_IS_DEF_EQ_STUCK_MVAR = "Meta.isDefEq.stuckMVar";
    TR_IS_DEF_EQ_FO_APPROX = "Meta.isDefEq.foApprox";
    TR_IS_DEF_EQ_CONST_APPROX = "Meta.isDefEq.constApprox";
    TR_IS_DEF_EQ_HINT = "Meta.isDefEq.hint";
    TR_CHECK = "Meta.check";
    TR_IS_LEVEL_DEF_EQ = "Meta.isLevelDefEq";
    TR_IS_LEVEL_DEF_EQ_STEP = "Meta.isLevelDefEq.step";
    TR_IS_LEVEL_DEF_EQ_STUCK = "Meta.isLevelDefEq.stuck";
    TR_PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
    N_TC = "_tc";
    TR_SUBST = "Meta.Tactic.subst";
    N_SLEAN_TR = "_slean_tr";
}

/// Answers the engine keeps itself ([`SynthHost::engine_answers`]).
type EngineAnswers =
    slean_meta_arena::FxHashMap<slean_meta_arena::synth::EngineQuery, CachedAnswer<Deps>>;

/// The question's type class resolution state the engine reads through [`SynthHost`].
pub(crate) struct SynthState {
    canon: bool,
    env: lean_types::lean::environment::LeanEnvironment,
    erased: Obj,
    exporting: bool,
    globals: DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
    memo: SynthMemo,
    steps: u64,
    /// `synthInstance.maxHeartbeats` (times 1000; 0: no limit).
    max_heartbeats: u64,
    /// `synthInstance.maxSize`: a nested resolution's maximum answer size.
    max_size: usize,
    /// This resolution's answers to its queries with metavariables.
    open_answers: EngineAnswers,
    /// The question's answers to its queries that name the engine's own variables, from
    /// [`SynthSeed::answers`] and back.
    answers: EngineAnswers,
    /// Meta's resolution cache as the question found it ([`SynthHost::lean_cache_find`]), and what it
    /// gets with the question's answer.
    pub(super) lean: Box<LeanTiers>,
    /// `debug.synthInstance.checkCacheHits`, but not while a hit is checked.
    checks_hits: bool,
}

/// What a query's answer rests on (`RecordedDeps`), as the engine notes it ([`MetaCtx::deps`]).
#[derive(Clone, Default)]
pub(crate) struct Deps {
    /// The options it read and the hints' generation, as [`slean_meta_arena::RecordedRead`] bits.
    reads: u8,
    /// The classes whose instances it read (`localInstClasses`, and those of `instClassChanges`:
    /// `getInstances` records both), in order, each once.
    classes: Vec<NameId>,
}

impl Deps {
    pub(super) fn note_read(&mut self, r: slean_meta_arena::RecordedRead) {
        self.reads |= r as u8;
    }

    fn note_class(&mut self, c: NameId) {
        if !self.classes.contains(&c) {
            self.classes.push(c);
        }
    }

    /// `deps.mergeInto self`
    fn merge(&mut self, deps: &Deps) {
        self.reads |= deps.reads;
        for &c in &deps.classes {
            self.note_class(c);
        }
    }

    fn in_lean(&self, chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> LeanDeps {
        let classes = self.classes.iter();
        LeanDeps {
            reads: self.reads,
            classes: classes.map(|&c| chk.ctx.name_obj(&chk.st, c)).collect(),
        }
    }
}

/// [`Deps`] in Lean's names: what a native question leaves for Meta's own log
/// ([`record_search_deps`]).
#[derive(Clone, Default)]
pub(crate) struct LeanDeps {
    reads: u8,
    classes: Vec<Name>,
}

impl LeanDeps {
    /// What the question `chk` answers noted so far.
    pub(super) fn noted(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> LeanDeps {
        chk.ctx.deps.borrow().in_lean(chk)
    }

    /// The options it read.
    fn options(&self) -> Vec<Name> {
        use slean_meta_arena::RecordedRead as Read;
        let mut names = Vec::new();
        for (read, name) in [
            (
                Read::CanonInstances,
                crate::lean_globals::lean::meta::synth_instance::CANON_INSTANCES
                    .get()
                    .name()
                    .clone(),
            ),
            (
                Read::MaxSize,
                crate::meta::imports::synth_instance_max_size_option()
                    .name()
                    .clone(),
            ),
            (
                Read::MaxSynthPendingDepth,
                crate::meta::imports::max_synth_pending_depth_option()
                    .name()
                    .clone(),
            ),
            (
                Read::ExponentiationThreshold,
                N_EXPONENTIATION_THRESHOLD.get().clone(),
            ),
            (
                Read::ShiftLeftThreshold,
                N_SHIFT_LEFT_THRESHOLD.get().clone(),
            ),
        ] {
            if self.reads & read as u8 != 0 {
                names.push(name);
            }
        }
        names
    }

    /// Whether it read the unification hints.
    fn hints(&self) -> bool {
        self.reads & slean_meta_arena::RecordedRead::UnificationHints as u8 != 0
    }
}

/// A query's entry for Meta's resolution cache: its key's in `raw`, or its type's in `shared`.
enum NewEntry {
    Raw(SynthInstanceCacheKey, SynthInstanceCacheEntry),
    Shared(SynthInstanceCacheKey, SynthInstanceSharedEntry),
}

impl NewEntry {
    /// `c` with the entry (`insertRaw`, `insertShared`).
    fn insert(
        &self,
        c: crate::meta::synth_instance::cache::Cache,
    ) -> crate::meta::synth_instance::cache::Cache {
        use crate::meta::synth_instance::cache;
        match self {
            NewEntry::Raw(k, e) => cache::insert_raw(c, k.clone(), e.clone()),
            NewEntry::Shared(k, e) => cache::insert_shared(c, k.clone(), e.clone()),
        }
    }
}

/// Meta's resolution cache for a question's queries (`findCachedResult?`, `cacheResult`): its
/// transient tier when the question started and its persistent tier (the environment's), the
/// key components the question fixes, and the entries its queries add.
pub(crate) struct LeanTiers {
    /// The transient tier, with the entries this question added.
    transient: crate::meta::synth_instance::cache::Cache,
    /// The environment: its persistent tier, with those stamped again, and the stamps of the entries'
    /// dependencies.
    env: lean_types::lean::environment::LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    /// The question's raw key: the local instances, option flags, tracing and exporting of its
    /// nested queries' keys.
    base_key: SynthInstanceCacheKey,
    /// What Meta's cache gets with the question's answer, in order.
    pending: Vec<(NewEntry, Tier)>,
    /// The options the entries the question used recorded, beyond the engine's reads.
    extra_reads: Vec<Name>,
    /// The answers from the cache that the search again didn't give.
    differ: Vec<HitDiffers>,
    /// Whether the question made a query ([`SynthHost::query_starts`]).
    asked: bool,
}

/// Which tiers of Meta's cache an entry goes to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    /// `modifySynthCache f (persist := false)`
    Transient,
    /// `modifySynthCache f (persist := true)`
    Both,
    /// An entry of the environment's, stamped again (`findCachedResult?`).
    Persistent,
}

/// What the questions on one arena have found out about instances.
#[derive(Default)]
pub(crate) struct SynthMemo {
    /// The entries of the instances' tree they have met, by the objects (kept alive).
    entries: FxHashMap<usize, (Obj, InstanceEntry)>,
    /// The erased-instances set object the hidden answers are for.
    erased: Option<Obj>,
    hidden: FxHashMap<NameId, bool>,
    /// Exporting, which instances the exported environment `exported_env` hides too (kept alive:
    /// its address is the answers' identity), with the erased set.
    exported_env: Option<Obj>,
    hidden_exported: FxHashMap<NameId, bool>,
}

impl SynthMemo {
    /// What holds for a question with the erased instances `erased`: hidden answers stay while the
    /// erased set is the same.
    fn refresh(&mut self, erased: &Obj) {
        if self.erased.as_ref().map(|e| e.addr()) != Some(erased.addr()) {
            self.hidden.clear();
            self.hidden_exported.clear();
            self.erased = Some(erased.clone());
        }
    }
}

slean_base::session_cache! {
    /// What [`LeanTiers::keep`] kept for [`LeanTiers::flush_kept`]: its question's environment.
    /// spec 003 FR22: the bound session's (a question ending without a flush left it in a plain
    /// thread-local, its session's environment kept by an idle worker).
    state static KEPT_TIERS: std::cell::RefCell<Option<Box<LeanTiers>>> = std::cell::RefCell::new(None);
}

fn decode_entry(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: &lean_types::lean::meta::instances::InstanceEntry,
) -> InstanceEntry {
    use lean_types::lean::meta::instances::InstanceEntryApi as _;
    let (name, num_levels) = match e.val().view() {
        ExprView::Const { decl_name, us } => (
            chk.ctx.name_id(&mut chk.st, decl_name),
            us.iter().count() as u32,
        ),
        _ => panic!("global instance is not a constant"),
    };
    InstanceEntry {
        name,
        num_levels,
        priority: super::priority(e.priority()),
        synth_order: e
            .synth_order()
            .iter()
            .map(|n| n.to_u64().unwrap_or(u64::MAX) as u32)
            .collect::<Vec<u32>>()
            .into(),
    }
}

fn state<'c>(chk: &'c mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> &'c mut SynthState {
    chk.ctx
        .synth
        .as_mut()
        .expect("a type class resolution question")
}

impl SynthHost for MetaCtx<'_> {
    type Deps = Deps;

    fn note_class(chk: &mut slean_meta_arena::Checker<'_, Self>, class: NameId) {
        chk.ctx.deps.get_mut().note_class(class);
    }

    fn take_deps(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Deps {
        std::mem::take(chk.ctx.deps.get_mut())
    }

    fn merge_deps(chk: &mut slean_meta_arena::Checker<'_, Self>, deps: &Deps) {
        chk.ctx.deps.get_mut().merge(deps);
    }

    fn query_starts(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        state(chk).lean.asked = true;
    }

    fn check_system(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<()> {
        // `SynthInstance.checkSystem` (spec 023 FR39), its heartbeats charged natively.
        lean_obj::charge(slean_meta_arena::beats::SEARCH);
        let s = state(chk);
        s.steps += 1;
        let max = s.max_heartbeats;
        let stop = if chk.ctx.interrupted() {
            slean_meta_arena::DefEqStop::Interrupted
        } else if chk.ctx.heartbeats_past(max) {
            slean_meta_arena::DefEqStop::SynthHeartbeats
        } else {
            return Ok(());
        };
        use slean_meta_arena::ArenaCtx as _;
        Self::record_defeq_stop(chk, stop);
        slean_meta_arena::decline("synthInstance: a limit")
    }

    fn with_curr_heartbeats<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> T,
    ) -> T {
        let now = slean_leanobj::abi::heartbeats();
        let outer = std::mem::replace(&mut chk.ctx.init_heartbeats, now);
        let r = k(chk);
        chk.ctx.init_heartbeats = outer;
        r
    }

    fn canon_instances(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        state(chk).canon
    }

    fn global_instances(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> slean_meta_arena::R<Vec<InstanceEntry>> {
        let globals = state(chk).globals.clone();
        let found = lookup::unifiers(chk, &globals, ty)?;
        let entry = |e: &lean_types::lean::meta::instances::InstanceEntry| {
            if let Some((_, known)) = state(chk).memo.entries.get(&e.as_obj().addr()) {
                return known.clone();
            }
            let entry = decode_entry(chk, e);
            let kept = (e.as_obj().clone(), entry.clone());
            state(chk).memo.entries.insert(kept.0.addr(), kept);
            entry
        };
        Ok(found.iter().map(entry).collect())
    }

    fn instance_hidden(chk: &mut slean_meta_arena::Checker<'_, Self>, name: NameId) -> bool {
        // Erased instances, and exporting the ones the exported environment lacks: answers kept
        // with the erased set they are for, and exporting with the environment.
        let s = state(chk);
        let env = s.env.as_obj().clone();
        let kept = if s.exporting {
            let same = s.memo.exported_env.as_ref().is_some_and(|e| e.ptr_eq(&env));
            same.then(|| s.memo.hidden_exported.get(&name)).flatten()
        } else {
            s.memo.hidden.get(&name)
        };
        if let Some(&h) = kept {
            return h;
        }
        let n = chk.ctx.name_obj(&chk.st, name);
        let s = state(chk);
        let h = crate::meta::imports::name_set_contains(&s.erased, &n)
            || (s.exporting && !crate::meta::imports::environment_contains(&s.env, &n, true));
        if s.exporting {
            if !s.memo.exported_env.as_ref().is_some_and(|e| e.ptr_eq(&env)) {
                s.memo.hidden_exported.clear();
                s.memo.exported_env = Some(env);
            }
            s.memo.hidden_exported.insert(name, h);
        } else {
            s.memo.hidden.insert(name, h);
        }
        h
    }

    fn not_a_class(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> Box<slean_meta_arena::Stop> {
        let goal = EngineTerm::of(chk, ty);
        chk.ctx.search_error = Some(Box::new(SearchError { limit: None, goal }));
        slean_meta_arena::lean_exception(false)
    }

    fn search_threw(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        goal: ExprId,
        e: Box<slean_meta_arena::Stop>,
    ) -> Box<slean_meta_arena::Stop> {
        // No limit pending: the search ended stuck, or with an exception that is no runtime one
        // (the innermost search's error among them).
        let limit = chk.ctx.defeq_stop.get().filter(|stop| stop.is_runtime());
        if limit.is_none() {
            return e;
        }
        chk.ctx.defeq_stop.set(None);
        let goal = EngineTerm::of(chk, goal);
        chk.ctx.search_error = Some(Box::new(SearchError { limit, goal }));
        slean_meta_arena::lean_exception(false)
    }

    fn home_instances(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        home: slean_meta_arena::Home,
    ) -> std::rc::Rc<[(NameId, ExprId)]> {
        use lean_types::lean::metavar_context::LocalInstanceApi as _;
        let h = chk.ctx.home(home);
        if let Some(insts) = &h.decoded_insts {
            return insts.clone();
        }
        let mut insts = Vec::new();
        for li in h.insts.clone().iter() {
            let class = chk.ctx.name_id(&mut chk.st, li.class_name());
            insts.push((class, chk.ctx.dec.expr(&mut chk.st, li.fvar().as_obj())));
        }
        chk.ctx.dec.sync_fvar_decls_len();
        let insts: std::rc::Rc<[_]> = insts.into();
        chk.ctx.homes[home.0 as usize].decoded_insts = Some(insts.clone());
        insts
    }

    fn mvar_to_abstract(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        m: ExprId,
    ) -> Option<(ExprId, NameId)> {
        chk.ctx.decode_mvar_self(&mut chk.st, m);
        let depth = chk.ctx.arena.depth;
        if let Some(d) = chk.ctx.arena.decl(m) {
            return (d.depth == depth).then_some((d.ty, d.user_name));
        }
        let TExprView::MVar(n) = chk.st.expr_view(m) else {
            return None;
        };
        // `MetavarContext.getDecl`, with its panic.
        let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
        let mctx = chk.ctx.dec.mctx.clone()?;
        let d = crate::data::vocab::metavar_context::mctx_get_decl(&mctx, id);
        chk.ctx.undeclared_met += 1;
        (d.depth().to_u64() == Some(depth.into())).then(|| {
            let ty = chk.ctx.dec.expr(&mut chk.st, d.r#type().as_obj());
            (ty, chk.ctx.dec.name(&mut chk.st, d.user_name().as_obj()))
        })
    }

    fn undeclared_met(chk: &slean_meta_arena::Checker<'_, Self>) -> u32 {
        chk.ctx.undeclared_met
    }

    fn mvar_at_depth(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId) -> bool {
        chk.ctx.decode_mvar_self(&mut chk.st, m);
        let depth = chk.ctx.arena.depth;
        chk.ctx.arena.decl(m).is_some_and(|d| d.depth == depth)
    }

    fn out_level_param_positions(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Vec<u32>> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let pos = crate::env::class::get_out_level_param_positions_q(chk.ctx.env.clone(), &n);
        pos.get().map(|a| {
            a.iter()
                .map(|k| k.to_u64().unwrap_or(u64::MAX) as u32)
                .collect()
        })
    }

    fn max_result_size(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        state(chk).max_size
    }

    fn engine_answers<'c>(
        chk: &'c mut slean_meta_arena::Checker<'_, Self>,
        open: bool,
    ) -> &'c mut EngineAnswers {
        let s = state(chk);
        if open {
            &mut s.open_answers
        } else {
            &mut s.answers
        }
    }

    fn checks_hits(chk: &slean_meta_arena::Checker<'_, Self>) -> bool {
        let s = chk.ctx.synth.as_ref().expect("a query's state");
        s.checks_hits
    }

    fn uncharged<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        k: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> T,
    ) -> T {
        let heartbeats = crate::core::rt::imports::get_num_heartbeats();
        state(chk).checks_hits = false;
        let r = Self::with_curr_heartbeats(chk, k);
        state(chk).checks_hits = true;
        crate::core::rt::imports::set_num_heartbeats(heartbeats);
        r
    }

    fn hit_differs(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
        served: &Option<AbstractResult>,
        again: slean_meta_arena::R<Option<AbstractResult>>,
    ) -> slean_meta_arena::R<()> {
        hit_differs(chk, ty, served, again)
    }

    type Slot = Slot;

    fn lean_cache_find(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        q: &Query,
    ) -> slean_meta_arena::R<Result<CachedAnswer<Deps>, Slot>> {
        lean_cache_find(chk, q)
    }

    fn lean_cache_add(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        q: &Query,
        slot: Slot,
        a: &CachedAnswer<Deps>,
    ) -> slean_meta_arena::R<()> {
        lean_cache_add(chk, q, slot, a)
    }

    fn level_mvar_at_depth(chk: &mut slean_meta_arena::Checker<'_, Self>, l: LevelId) -> bool {
        chk.ctx.decode_level_mvar_self(&mut chk.st, l);
        // `mctx.getLevelDepth l`
        let depth = match chk.ctx.arena.level_depth(l) {
            Some(depth) => depth,
            None => <Self as slean_meta_arena::ArenaCtx>::undeclared_level(chk, l),
        };
        depth == chk.ctx.arena.depth
    }

    fn record_synth_pending_failure(chk: &mut slean_meta_arena::Checker<'_, Self>, ty: ExprId) {
        if chk.ctx.diag_on {
            let key = encode_trace_expr(chk, ty, &mut FxHashMap::default());
            // Recorded once by type, as Lean does.
            if chk
                .ctx
                .diag_synth_pending
                .borrow()
                .iter()
                .all(|(k, _)| *k != key)
            {
                let shown = EngineTerm::of(chk, ty);
                chk.ctx.diag_synth_pending.borrow_mut().push((key, shown));
            }
        }
    }

    fn record_instance(chk: &mut slean_meta_arena::Checker<'_, Self>, name: NameId) {
        if chk.ctx.diag_on {
            chk.ctx.diag_instances.borrow_mut().push(name);
        }
    }

    fn tracing(chk: &slean_meta_arena::Checker<'_, Self>) -> bool {
        chk.ctx.synth_tracing
    }

    fn trace_push(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::synth::SynthTraceEvent,
    ) -> usize {
        let v = chk.ctx.defeq_trace.get_or_insert_default();
        let idx = v.len();
        v.push(slean_meta_arena::trace::ArenaTraceEvent::Synth(ev));
        idx
    }

    fn trace_patch(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        idx: usize,
        f: impl FnOnce(&mut slean_meta_arena::synth::SynthTraceEvent),
    ) {
        if let Some(slean_meta_arena::trace::ArenaTraceEvent::Synth(ev)) =
            chk.ctx.defeq_trace.as_mut().and_then(|v| v.get_mut(idx))
        {
            f(ev);
        }
    }
}

/// The native answer as Lean's `AbstractMVarsResult` (`None` when a part cannot be encoded).
fn encode_result(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &Option<AbstractResult>,
) -> Option<Option<lean_types::lean::meta::basic::AbstractMVarsResult>> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let Some(a) = r else {
        return Some(None);
    };
    let params: Vec<Name> = a
        .param_names
        .iter()
        .map(|&n| chk.ctx.name_obj(&chk.st, n))
        .collect();
    let mut memo = FxHashMap::default();
    let mut mvars = Vec::with_capacity(a.mvars.len());
    for &mv in &a.mvars {
        mvars.push(encode_for_cache(chk, mv, &mut memo)?);
    }
    let expr = encode_for_cache(chk, a.expr, &mut memo)?;
    Some(Some(
        lean_types::lean::meta::basic::AbstractMVarsResult::mk(
            lean_obj::LArray::from_vec(params),
            lean_obj::LArray::from_vec(mvars),
            expr,
        ),
    ))
}

/// The exception a type class search ended with, which Meta throws after the question (spec 023
/// FR106).
pub(crate) struct SearchError {
    /// The limit that stopped the search (`SynthInstance.main`'s handler: `failed to
    /// synthesize`), or `None` where `getInstances` met a goal that is not a class.
    limit: Option<slean_meta_arena::DefEqStop>,
    goal: EngineTerm,
}

impl SearchError {
    pub(super) fn throw<T>(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<T> {
        use crate::meta::imports as lean;
        let SearchError { limit, goal } = self;
        goal.within(m, |m, goal| {
            let goal = crate::core::rt::message::indent_expr(&goal);
            let msg = match limit.map(|stop| super::throw_stop(m, stop)) {
                Some(Err(ex)) => crate::m!(
                    "failed to synthesize",
                    goal,
                    "\n",
                    crate::core::rt::imports::exception_to_message_data(ex),
                    lean::use_diagnostic_msg()
                ),
                _ => crate::m!("type class instance expected", goal),
            };
            lean::throw_error_meta(m, msg)
        })
    }
}

/// An answer from a cache that the search again didn't give (`checkHit` in `synthInstanceCore?`).
pub(crate) struct HitDiffers {
    ty: Expr,
    served: String,
    again: Result<String, Threw>,
}

/// The exception a search ended with.
enum Threw {
    Search(Box<SearchError>),
    Meta(Box<super::MetaException>),
}

impl HitDiffers {
    /// `panicCacheHitDiffers`
    fn panic(self, m: &mut MetaM<'_>) {
        use crate::core::rt::imports as core_lean;
        let again = self.again.unwrap_or_else(|threw| {
            let r: crate::meta::imports::MetaResult<()> = match threw {
                Threw::Search(e) => e.throw(m),
                Threw::Meta(t) => super::throw_exception(m, *t),
            };
            let ex = r.expect_err("an exception");
            let msg = core_lean::message_data_to_string(core_lean::exception_to_message_data(ex));
            format!("exception: {}", msg.as_str())
        });
        crate::meta::synth_instance::panic_cache_hit_differs(&format!(
            "type class resolution cache hit differs from recomputation for\n  {}\ncached: {}\nrecomputed: {again}\na dependency of the entry was not recorded",
            crate::meta::imports::expr_dbg_to_string(&self.ty).as_str(),
            self.served,
        ));
    }
}

/// [`SynthHost::hit_differs`]: the panic comes when the question's entries are filed.
fn hit_differs(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
    served: &Option<AbstractResult>,
    again: slean_meta_arena::R<Option<AbstractResult>>,
) -> slean_meta_arena::R<()> {
    let term = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e| {
        encode_trace_expr(chk, e, &mut FxHashMap::default())
    };
    let text = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                r: &Option<AbstractResult>| match r {
        None => "none".to_string(),
        Some(r) => crate::meta::imports::expr_dbg_to_string(&term(chk, r.expr))
            .as_str()
            .to_string(),
    };
    let again = match again {
        Ok(r) => Ok(text(chk, &r)),
        Err(e) => {
            let threw = match chk.ctx.search_error.take() {
                Some(s) => Some(Threw::Search(s)),
                None => super::exception_of(chk, &e).map(|t| Threw::Meta(Box::new(t))),
            };
            // (A limit's exception goes through Lean's `try`.)
            match threw {
                Some(t) if slean_meta_arena::caught(chk, &e) => Err(t),
                _ => return Err(e),
            }
        }
    };
    let (ty, served) = (term(chk, ty), text(chk, served));
    let differs = HitDiffers { ty, served, again };
    state(chk).lean.differ.push(differs);
    Ok(())
}

/// A term of the engine's in a message of Meta's, with what declares the free variables and
/// metavariables of the engine's own it mentions.
pub(crate) struct EngineTerm {
    e: Expr,
    /// The free variables (id, name, type), each after those its type mentions.
    locals: Vec<(u32, Name, Expr)>,
    mvars: Vec<TraceMVar>,
    lmvars: Vec<(lean_types::lean::level::LevelMVarId, u64)>,
}

impl EngineTerm {
    /// `e` as the metavariable context instantiates it now.
    fn of(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> EngineTerm {
        let e = slean_meta_arena::inst_shown(chk, e);
        let mut memo = FxHashMap::default();
        let mut t = EngineTerm {
            e: encode_trace_expr(chk, e, &mut memo),
            locals: Vec::new(),
            mvars: Vec::new(),
            lmvars: Vec::new(),
        };
        t.declare(chk, e, &mut memo, &mut Default::default());
        t
    }

    fn declare(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
        memo: &mut FxHashMap<ExprId, Expr>,
        seen: &mut slean_base::hash::table::FxHashSet<ExprId>,
    ) {
        let x = chk.st.expr(e);
        if !(x.has_fvar() || x.has_mvar()) || !seen.insert(e) {
            return;
        }
        match chk.st.expr_view(e) {
            TExprView::FVar(FVarId(i))
                if i & (FOREIGN_FVAR | slean_meta_arena::synth::TC_FVAR) == 0 =>
            {
                if let Some(d) = chk.local_decl(e) {
                    let ty = slean_meta_arena::inst_shown(chk, d.ty);
                    self.declare(chk, ty, memo, seen);
                    let ty = encode_trace_expr(chk, ty, memo);
                    self.locals.push((i, chk.ctx.name_obj(&chk.st, d.name), ty));
                }
            }
            TExprView::MVar(n) => {
                let made = chk.ctx.arena.created_mvar_indices();
                if let Some(&made) = made.iter().find(|m| m.term == e) {
                    self.declare(chk, made.ty, memo, seen);
                    self.mvars.push(TraceMVar::of(chk, made, n, memo));
                }
            }
            TExprView::Const(_, ls) => {
                for l in chk.st.levels(ls).to_vec() {
                    self.declare_level(chk, l);
                }
            }
            TExprView::Sort(l) => self.declare_level(chk, l),
            TExprView::App(a, b) | TExprView::Lam(_, a, b, _) | TExprView::Pi(_, a, b, _) => {
                self.declare(chk, a, memo, seen);
                self.declare(chk, b, memo, seen);
            }
            TExprView::Let(_, a, b, c, _) => {
                self.declare(chk, a, memo, seen);
                self.declare(chk, b, memo, seen);
                self.declare(chk, c, memo, seen);
            }
            TExprView::MData(_, a) | TExprView::Proj(_, _, a) => self.declare(chk, a, memo, seen),
            _ => {}
        }
    }

    fn declare_level(&mut self, chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, l: LevelId) {
        use lean_types::lean::level::LevelMVarIdApi as _;
        match chk.st.level_view(l) {
            TLevelView::MVar(n) => {
                let made = chk.ctx.arena.created_level_indices();
                if let Some(&(_, idx)) = made.iter().find(|(m, _)| *m == l) {
                    let id = chk.ctx.name_obj(&chk.st, n);
                    let id = lean_types::lean::level::LevelMVarId::mk(id);
                    if !self.lmvars.iter().any(|(known, _)| *known == id) {
                        self.lmvars.push((id, idx));
                    }
                }
            }
            TLevelView::Succ(a) => self.declare_level(chk, a),
            TLevelView::Max(a, b) | TLevelView::IMax(a, b) => {
                self.declare_level(chk, a);
                self.declare_level(chk, b);
            }
            _ => {}
        }
    }

    /// Runs `k` on the term where Meta's contexts declare what it mentions of the engine's.
    pub(super) fn within<R>(
        self,
        m: &mut MetaM<'_>,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> R,
    ) -> R {
        let mctx = trace_mctx(m, self.mvars, self.lmvars);
        let mut lctx = m.lctx().clone();
        for (i, name, ty) in self.locals {
            lctx = crate::data::vocab::local_context::mk_local_decl(
                lctx,
                trace_fvar_id(i),
                name,
                ty,
                lean_types::lean::expr::BinderInfo::Default,
                lean_types::lean::local_context::LocalDeclKind::Default,
            );
        }
        let e = self.e;
        m.with_mctx(mctx, |m| m.with_lctx(lctx, |m| k(m, e)))
    }
}

/// Lightweight capture of the fields needed to materialize [`LeanTiers`] lazily inside
/// [`resolution`] (only ~0.9% of `isDefEq`/`whnf` questions ever run typeclass resolution, so
/// the other 99.1% skip allocating `Box<LeanTiers>`, `SynthInstanceCacheKey`, `Expr::bvar(0)`,
/// `LArray::new()`, and cloning `env`/`opts`).
pub(crate) struct LazyLeanTiers {
    transient: crate::meta::synth_instance::cache::Cache,
    synth_pending_depth: lean_obj::Nat,
    option_flags: u16,
    tracing: bool,
    exporting: bool,
}

impl LazyLeanTiers {
    #[inline]
    pub(crate) fn of(m: &MetaM<'_>) -> Self {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        use lean_types::lean::meta::basic::{CacheApi as _, ContextApi as _, StateApi as _};
        let tracing = m.inner().options().has_trace()
            && crate::core::rt::trace::is_tracing_enabled_for(
                m.inner(),
                crate::meta::synth_instance::C_SYNTH.get(),
            );
        Self {
            transient: m.with_state(|s| s.cache().synth_instance().clone()),
            synth_pending_depth: m.ctx().synth_pending_depth().clone(),
            option_flags: m.inner().ctx().option_flags(),
            tracing,
            exporting: m.with_env_ref(|e| e.is_exporting()),
        }
    }

    pub(crate) fn materialize(
        self,
        env: &lean_types::lean::environment::LeanEnvironment,
        opts: &Obj,
    ) -> Box<LeanTiers> {
        use lean_types::lean::data::options::Options;
        use lean_types::lean::meta::basic::SynthInstanceCacheKey;
        let base_key = SynthInstanceCacheKey::mk(
            lean_obj::LArray::new(),
            Expr::bvar(lean_obj::Nat::small(0)),
            self.synth_pending_depth,
            lean_obj::Nat::small(0),
            self.option_flags,
            self.tracing,
            self.exporting,
            lean_obj::LArray::new(),
        );
        Box::new(LeanTiers {
            transient: self.transient,
            env: env.clone(),
            opts: <Options as Value>::cast_ref(opts).clone(),
            base_key,
            pending: Vec::new(),
            extra_reads: Vec::new(),
            differ: Vec::new(),
            asked: false,
        })
    }
}

/// What a question outside a resolution (`isDefEq`, `whnf`) needs if it resolves a pending
/// metavariable (`synthPending`): the options a resolution reads, and Meta's cache.
pub(crate) struct SynthSeed {
    pub(crate) opts: SynthOptions,
    /// Meta's resolution cache for the resolutions' nested queries, and what they leave there
    /// ([`LeanTiers`]), across the question's resolutions.
    pub(crate) lean: Option<Box<LeanTiers>>,
    /// Deferred [`LeanTiers`] seed materialized only if [`resolution`] is entered.
    pub(crate) lazy_lean: Option<LazyLeanTiers>,
    /// The answers of the question's resolutions to their queries that name the engine's own
    /// variables (a telescope's), in the question's environment ([`SynthSeed::set_env`]).
    pub(crate) answers: EngineAnswers,
}

impl SynthSeed {
    /// The question goes on in the environment `env`, which code of Lean's it called left: Meta's
    /// entries are checked against it from here on, as `findCachedResult?` checks them against the
    /// current one, and in an `other` one the engine keeps no answer from before.
    pub(super) fn set_env(
        &mut self,
        env: lean_types::lean::environment::LeanEnvironment,
        other: bool,
    ) {
        if let Some(l) = self.lean.as_mut() {
            l.env = env;
        }
        if other {
            self.answers.clear();
        }
    }
}

impl LeanTiers {
    /// Meta's resolution cache as a question in `m` finds it.
    pub(crate) fn of(m: &MetaM<'_>) -> Box<LeanTiers> {
        LazyLeanTiers::of(m).materialize(&m.env(), m.options().as_obj())
    }

    /// `findCachedResult? key`: the entry for `key` whose recorded dependencies hold now, stamped again
    /// where the environment moved on, so that no later look at it has to go through the changes since.
    fn find(&mut self, key: &SynthInstanceCacheKey) -> Option<SynthInstanceCacheEntry> {
        use crate::meta::synth_instance::cache;
        let found = cache::find_entry(&self.transient, &self.env, &self.opts, key)?;
        let Some(stamped) = cache::stamped(&found.entry, &self.env) else {
            return Some(found.entry);
        };
        let tier = if found.persistent {
            Tier::Persistent
        } else {
            Tier::Transient
        };
        self.insert(NewEntry::Raw(key.clone(), stamped.clone()), tier);
        Some(stamped)
    }

    /// An entry for Meta's cache, which the question's later queries find.
    fn insert(&mut self, entry: NewEntry, tier: Tier) {
        use crate::meta::cache_keys as env_cache;
        if tier == Tier::Persistent {
            let c = entry.insert(env_cache::environment_synth_cache(&self.env));
            self.env = env_cache::environment_set_synth_cache(self.env.clone(), c);
        } else {
            self.transient = entry.insert(self.transient.clone());
        }
        self.pending.push((entry, tier));
    }

    pub(crate) fn is_empty_output(&self) -> bool {
        self.pending.is_empty()
            && self.extra_reads.is_empty()
            && self.differ.is_empty()
            && !self.marks()
    }

    /// Whether a query of the question's marks the environment (`markRecordingStart`): one was made,
    /// and a constant was added since the last that did.
    fn marks(&self) -> bool {
        self.asked && self.env.const_gen() > self.env.recording_const_gen()
    }

    /// Keeps `self` for [`LeanTiers::flush_kept`], from where the question ends without a Meta
    /// monad that can write.
    pub(crate) fn keep(self: Box<Self>) {
        KEPT_TIERS.with(|k| *k.fresh().borrow_mut() = Some(self));
    }

    /// [`LeanTiers::flush`] of what [`LeanTiers::keep`] kept, if anything.
    pub(crate) fn flush_kept(m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        match KEPT_TIERS.with(|k| k.fresh().borrow_mut().take()) {
            Some(l) => l.flush(m),
            None => Ok(()),
        }
    }

    /// Applies to Meta's state, in `m`, what the native searches left for it: the mark that they
    /// started, their entries, and the options the entries they used read.
    pub(crate) fn flush(mut self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        self.file(m)
    }

    /// [`LeanTiers::flush`] in the middle of a question, before code of Lean's runs.
    pub(super) fn file(&mut self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        if self.marks() {
            m.inner_mut().state().update(|s| {
                let env = crate::env::environment::mark_recording_start(s.env().clone());
                s.with_env(env)
            });
        }
        self.asked = false;
        for d in std::mem::take(&mut self.differ) {
            d.panic(m);
        }
        for n in std::mem::take(&mut self.extra_reads) {
            crate::meta::synth_instance::get_recorded_option_raw(m.inner_mut(), &n)?;
        }
        for (e, tier) in std::mem::take(&mut self.pending) {
            use crate::meta::synth_instance::cache;
            if tier != Tier::Transient {
                cache::modify_persistent(m, |c| e.insert(c));
            }
            if tier != Tier::Persistent {
                cache::modify_transient(m, |c| e.insert(c));
            }
        }
        Ok(())
    }

    /// Meta's cache as code of Lean's that the question ran left it.
    pub(super) fn take_up(&mut self, st: &lean_types::lean::meta::basic::State) {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        self.transient = st.cache().synth_instance().clone();
    }
}

/// The options a resolution reads: `instances.canon`, `synthInstance.maxSize`, and
/// `synthInstance.maxHeartbeats` (times 1000; 0: no limit).
#[derive(Clone, Copy)]
pub(crate) struct SynthOptions {
    pub(crate) canon: bool,
    pub(crate) max_size: usize,
    pub(crate) max_heartbeats: u64,
    /// `debug.synthInstance.checkCacheHits`
    checks_hits: bool,
}

/// The resolution options under `opts` (kept for the last options object: a question reads them
/// each time).
pub(crate) fn synth_options(opts: &lean_types::lean::data::options::Options) -> SynthOptions {
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static LAST: std::cell::RefCell<Option<(Obj, SynthOptions)>> =
            const { std::cell::RefCell::new(None) };
    }
    if let Some(r) = LAST.with_fresh(|l| {
        l.borrow()
            .as_ref()
            .filter(|(o, _)| o.ptr_eq(opts.as_obj()))
            .map(|&(_, r)| r)
    }) {
        return r;
    }
    use crate::data::data::options::get;
    let canon = get(
        opts,
        crate::lean_globals::lean::meta::synth_instance::CANON_INSTANCES.get(),
    );
    let max_size = get(opts, crate::meta::imports::synth_instance_max_size_option());
    let hb = crate::meta::synth_instance::get_max_heartbeats(opts);
    let checks_hits = get(
        opts,
        crate::lean_globals::lean::meta::synth_instance::CHECK_CACHE_HITS.get(),
    );
    let r = SynthOptions {
        checks_hits,
        canon,
        max_size: max_size.saturating_usize(),
        max_heartbeats: hb.to_u64().unwrap_or(u64::MAX),
    };
    LAST.with_fresh(|l| *l.borrow_mut() = Some((opts.as_obj().clone(), r)));
    r
}

/// `synthPendingImp m` (`pending`), or the elaborator's `synthesizeInstMVarCore m`, in a question
/// other than a resolution ([`resolution`]).
pub(super) fn synth_pending_outside(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
    pending: bool,
) -> slean_meta_arena::R<bool> {
    resolution(chk, |chk| match pending {
        true => slean_meta_arena::synth::synth_pending(chk, m),
        false => slean_meta_arena::synth::synth_inst_mvar(chk, m),
    })
}

/// `trySynthInstance ty` in a question other than a resolution, at the current position: the
/// question's context and local instances, then the engine's open binders and those of them whose
/// types are classes. `synthInstance?`'s configuration, a stuck search no answer
/// (`LOption.undef`, which its callers take as a failure).
pub(super) fn synth_instance_outside(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
) -> slean_meta_arena::R<Option<ExprId>> {
    resolution(chk, |chk| {
        use slean_meta_arena::ArenaCtx as _;
        let cfg = slean_meta_arena::rules::synth_instance_config(chk.ctx.config());
        match MetaCtx::with_config(chk, cfg, |chk| {
            slean_meta_arena::synth::synth_instance(chk, ty)
        }) {
            Ok(r) => Ok(r),
            Err(e) if slean_meta_arena::is_stuck(&e) => Ok(None),
            Err(e) => Err(e),
        }
    })
}

/// `synthInstanceCore? ty maxResultSize?`, asked by Meta itself.
pub(super) fn synth_instance_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
    max_result_size: Option<usize>,
) -> slean_meta_arena::R<Option<ExprId>> {
    resolution(chk, |chk| {
        use slean_meta_arena::ArenaCtx as _;
        let cfg = slean_meta_arena::rules::synth_instance_config(chk.ctx.config());
        MetaCtx::with_config(chk, cfg, |chk| {
            slean_meta_arena::synth::synth_instance_core(chk, ty, max_result_size)
        })
    })
}

/// `getInstances ty`, asked by Meta itself: each instance's term, its universe metavariables made, and
/// the order of its subgoals.
pub(super) fn get_instances_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
) -> slean_meta_arena::R<Vec<(ExprId, std::rc::Rc<[u32]>)>> {
    resolution(chk, |chk| {
        let found = slean_meta_arena::synth::get_instances(chk, ty)?;
        let found = found.into_iter();
        Ok(found.map(|i| (i.make(chk), i.synth_order)).collect())
    })
}

/// Runs `k` in the state of a type class resolution, Meta's cache and the instance tree's memo
/// lent to it. Its local context and local instances are those of where the engine stands, or of a
/// metavariable whose instance is searched for (`with_context`).
pub(super) fn resolution<R>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    k: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> R,
) -> R {
    let mut seed = chk.ctx.synth_seed.take().expect("a resolution's seed");
    let lean = match (seed.lean.take(), seed.lazy_lean.take()) {
        (Some(lean), _) => lean,
        (None, Some(lazy)) => lazy.materialize(&chk.ctx.env, &chk.ctx.options),
        (None, None) => unreachable!("Meta's cache, in the seed"),
    };
    let env = chk.ctx.env.clone();
    let (globals, erased) = {
        use lean_types::lean::meta::instances::InstancesApi as _;
        let s = crate::meta::instances::instances_state(&env);
        (s.discr_tree().clone(), s.erased().clone())
    };
    let mut memo = chk.ctx.synth_memo.take().unwrap_or_default();
    memo.refresh(&erased);
    let exporting = env.is_exporting();
    chk.ctx.synth = Some(Box::new(SynthState {
        canon: seed.opts.canon,
        env,
        erased,
        exporting,
        globals,
        memo,
        steps: 0,
        max_heartbeats: seed.opts.max_heartbeats,
        max_size: seed.opts.max_size,
        open_answers: Default::default(),
        answers: std::mem::take(&mut seed.answers),
        // Meta's cache, its entries kept across the question's resolutions.
        lean,
        checks_hits: seed.opts.checks_hits,
    }));
    let r = k(chk);
    if let Some(s) = chk.ctx.synth.take() {
        seed.lean = Some(s.lean);
        seed.answers = s.answers;
        chk.ctx.synth_memo = Some(s.memo);
    }
    chk.ctx.synth_seed = Some(seed);
    r
}

/// Records in Meta's log what a native question rests on, `deps`, as Lean's code records it where it
/// reads it, so that an enclosing search's cache entry depends on what Lean's would (spec 023 FR38,
/// FR10): the options looked up through `getRecordedOption`, the unification hints' generation, and
/// the classes whose instances its searches read (`recordLocalInstClass`, `recordInstClassChanges`).
pub(crate) fn record_search_deps(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    deps: LeanDeps,
) -> crate::meta::imports::MetaResult<()> {
    if !c.ctx().is_recording_deps() {
        return Ok(());
    }
    for name in deps.options() {
        crate::meta::synth_instance::get_recorded_option_raw(c, &name)?;
    }
    if deps.hints() {
        crate::meta::unification_hint::record_hints_access(c)?;
    }
    for class in deps.classes {
        let changes = crate::meta::instances::get_instance_class_changes(&c.env(), &class);
        crate::env::core_m_ops::record_local_inst_class(c, class.clone())?;
        crate::env::core_m_ops::record_inst_class_changes(c, class, changes)?;
    }
    Ok(())
}

/// The resolution cache entries the native searches have filed for Meta so far: the mark
/// [`env_rollback`] goes back to ([`slean_meta_arena::ArenaCtx::env_mark`]).
pub(super) fn env_mark(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> usize {
    pending_tiers(chk).map_or(0, |l| l.pending.len())
}

/// `checkpointDefEq`'s `s.restore` ([`slean_meta_arena::ArenaCtx::env_rollback`]): the entries
/// filed since `mark` leave Meta's environment (its persistent tier, which `restore` resets) and
/// stay in its transient cache (which `restore` keeps).
pub(super) fn env_rollback(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, mark: usize) {
    if let Some(l) = pending_tiers(chk) {
        let filed = l.pending.split_off(mark.min(l.pending.len()));
        let kept = filed.into_iter().filter(|p| p.1 != Tier::Persistent);
        l.pending.extend(kept.map(|(e, _)| (e, Tier::Transient)));
    }
}

/// The [`LeanTiers`] the native searches running file into: the resolution's, else (between the
/// resolutions an `isDefEq` question runs) the question's.
fn pending_tiers<'a>(
    chk: &'a mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Option<&'a mut LeanTiers> {
    if let Some(s) = chk.ctx.synth.as_mut() {
        return Some(&mut s.lean);
    }
    chk.ctx.synth_seed.as_mut()?.lean.as_deref_mut()
}

/// Where `cacheResult` and `cacheRelevantResult` put the answer of a query that Meta's cache hasn't got.
pub(crate) struct Slot {
    /// Its raw key, where Meta can name its variables.
    raw: Option<SynthInstanceCacheKey>,
    /// Its type alone: the key, and the normalization of its variables, which the local instances the
    /// answer rests on extend. A query without metavariables' only.
    shared: Option<(SynthInstanceCacheKey, NormSt)>,
}

/// The local instances `insts`, as Meta's.
fn encode_local_insts(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    insts: &[(NameId, ExprId)],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>> {
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
    let insts = insts.iter().map(|&(c, f)| {
        let f = encode_for_cache(chk, f, memo)?;
        Some(LocalInstance::mk(chk.ctx.name_obj(&chk.st, c), f))
    });
    Some(lean_obj::LArray::from_vec(insts.collect::<Option<_>>()?))
}

/// The terms `es`, as Meta's.
fn encode_exprs(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    es: &[ExprId],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<lean_obj::LArray<Expr>> {
    let es = es.iter().map(|&e| encode_for_cache(chk, e, memo));
    Some(lean_obj::LArray::from_vec(es.collect::<Option<_>>()?))
}

/// The key of the query `q` with the type `ty` in place of its own, and no local instances.
fn key_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
    ty: Expr,
) -> SynthInstanceCacheKey {
    use lean_types::lean::meta::basic::SynthInstanceCacheKeyApi as _;
    let k = state(chk).lean.base_key.clone();
    k.with_type(ty)
        .with_synth_pending_depth(lean_obj::Nat::from_u64(q.synth_pending_depth().into()))
        .with_max_result_size(lean_obj::Nat::from_u64(q.max_result_size() as u64))
}

/// `synthInstanceCore?`'s `rawKey`, where Meta can name the query's variables and its local instances':
/// those of where the engine stands (a pending metavariable's are its declaration's, not the question's:
/// `synthPending` resolves under `withLCtx mvarDecl.lctx mvarDecl.localInstances`).
fn raw_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<SynthInstanceCacheKey> {
    use lean_types::lean::meta::basic::SynthInstanceCacheKeyApi as _;
    let metas = q.local_insts().iter().all(|&(_, f)| {
        matches!(chk.st.expr_view(f), TExprView::FVar(FVarId(i))
            if i & slean_meta_arena::ctx::FOREIGN_FVAR != 0)
    });
    if !metas {
        return None;
    }
    let ty = encode_for_cache(chk, q.key(), memo)?;
    let insts = encode_local_insts(chk, q.local_insts(), memo)?;
    Some(key_of(chk, q, ty).with_local_insts(insts))
}

/// `synthInstanceCore?`'s `baseKey?` and `typeSt?`: a query without metavariables by its type alone,
/// and the normalization of its variables (computed on the arena: the search's own variables are named by
/// position like the question's).
fn shared_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> slean_meta_arena::R<Option<(SynthInstanceCacheKey, NormSt)>> {
    use lean_types::lean::meta::basic::SynthInstanceCacheKeyApi as _;
    if q.kind() != PreprocessKind::NoMVars {
        return Ok(None);
    }
    let Some(st) = NormSt::of_type(chk, q.key())? else {
        return Ok(None);
    };
    let Some(base) = st.extend_joint(chk, q.key(), &[])? else {
        return Ok(None);
    };
    let ty = encode_for_cache(chk, base.norm_type, memo);
    let types = encode_exprs(chk, &base.types, memo);
    Ok(ty
        .zip(types)
        .map(|(ty, types)| (key_of(chk, q, ty).with_norm_f_var_types(types), st)))
}

/// The query's local instances of the classes `classes`, normalized jointly with its type from the
/// type's own normalization `st` (`SynthNorm.extendJoint?` of `localInsts.filter`).
fn relevant_norm(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    st: &NormSt,
    q: &Query,
    classes: &[NameId],
) -> slean_meta_arena::R<Option<slean_meta_arena::synth::Norm>> {
    let relevant = q.local_insts().iter().filter(|(c, _)| classes.contains(c));
    let relevant: Vec<(NameId, ExprId)> = relevant.copied().collect();
    st.extend_joint(chk, q.key(), &relevant)
}

/// `findRelevantResult?` in the shared entries of `base_key`: the one whose relevant local instances
/// are the query's, with the closure its result is abstracted over.
fn find_relevant(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    base_key: &SynthInstanceCacheKey,
    st: &NormSt,
    q: &Query,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> slean_meta_arena::R<Option<(SynthInstanceCacheEntry, Vec<ExprId>)>> {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        SynthInstanceCacheEntryApi as _, SynthInstanceRelevantLocalInsts,
        SynthInstanceRelevantLocalInstsApi as _, SynthInstanceSharedEntryApi as _,
    };
    let l = &state(chk).lean;
    let (env, opts) = (l.env.clone(), l.opts.clone());
    let candidates = cache::shared_candidates(&l.transient, &env, base_key);
    // Entries for different contexts mostly share their classes: the context is normalized once per
    // class set.
    type Current = Option<(SynthInstanceRelevantLocalInsts, Vec<ExprId>)>;
    let mut current: Vec<(lean_obj::LArray<Name>, Current)> = Vec::new();
    for e in candidates {
        if !cache::holds(&env, &opts, e.to_synth_instance_cache_entry().deps()) {
            continue;
        }
        let classes = e.relevant().classes();
        let at = current
            .iter()
            .position(|(c, _)| cache::same_names(c, classes));
        let at = match at {
            Some(at) => at,
            None => {
                let ids = classes.iter().map(|c| chk.ctx.name_id(&mut chk.st, c));
                let ids: Vec<NameId> = ids.collect();
                let ctx = relevant_norm(chk, st, q, &ids)?.and_then(|n| {
                    let rel = SynthInstanceRelevantLocalInsts::mk(
                        classes.clone(),
                        encode_local_insts(chk, &n.canon_local_insts, memo)?,
                        encode_exprs(chk, &n.types, memo)?,
                    );
                    Some((rel, n.idx2fvar))
                });
                current.push((classes.clone(), ctx));
                current.len() - 1
            }
        };
        if let Some((rel, xs)) = &current[at].1
            && cache::relevant_beq(rel, e.relevant())
        {
            let e = e.to_synth_instance_cache_entry().clone();
            return Ok(Some((e, xs.clone())));
        }
    }
    Ok(None)
}

/// [`SynthHost::lean_cache_find`]: Meta's `findCachedResult?` for the query's raw key, then
/// `findRelevantResult?` for its type alone, whose entry, re-instantiated, also goes under the raw key
/// as `synthInstanceCore?` puts it.
fn lean_cache_find(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
) -> slean_meta_arena::R<Result<CachedAnswer<Deps>, Slot>> {
    use lean_types::lean::meta::basic::{
        AbstractMVarsResultApi as _, SynthInstanceCacheEntryApi as _,
    };
    let mut memo = FxHashMap::default();
    let raw = raw_key(chk, q, &mut memo);
    if let Some(e) = raw.as_ref().and_then(|k| state(chk).lean.find(k)) {
        return Ok(Ok(decode_entry_answer(chk, &e, &[])));
    }
    // A query found under the key as it is isn't normalized.
    let shared = shared_key(chk, q, &mut memo)?;
    let hit = match &shared {
        Some((k, st)) => find_relevant(chk, k, st, q, &mut memo)?,
        None => None,
    };
    let Some((e, xs)) = hit else {
        return Ok(Err(Slot { raw, shared }));
    };
    // (if Meta can name all the closure's variables)
    if let (Some(raw), Some(names)) = (raw, encode_exprs(chk, &xs, &mut memo)) {
        let r = e.result_q().get().map(|r| {
            r.clone()
                .with_expr(crate::meta::imports::expr_instantiate_rev(r.expr(), &names))
        });
        let r = lean_types::Option::from_option(r);
        let entry = SynthInstanceCacheEntry::mk(e.deps().clone(), r);
        let entry = NewEntry::Raw(raw, entry);
        state(chk).lean.insert(entry, Tier::Transient);
    }
    Ok(Ok(decode_entry_answer(chk, &e, &xs)))
}

/// What an entry of Meta's cache answers, with what it rests on: decoded with the question's decoder,
/// then instantiated with the closure's variables `xs` where its result is abstracted over them.
fn decode_entry_answer(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    entry: &SynthInstanceCacheEntry,
    xs: &[ExprId],
) -> CachedAnswer<Deps> {
    use lean_types::lean::meta::basic::{
        AbstractMVarsResultApi as _, SynthInstanceCacheEntryApi as _,
    };
    let deps = deps_of(chk, entry.deps());
    let value = entry.result_q().get().map(|r| {
        let expr = chk.ctx.dec.expr(&mut chk.st, r.expr().as_obj());
        let mvars = r.mvars();
        let mvars = mvars.iter();
        let mvars: Vec<ExprId> = mvars
            .map(|m| chk.ctx.dec.expr(&mut chk.st, m.as_obj()))
            .collect();
        chk.ctx.dec.sync_fvar_decls_len();
        let names = r.param_names();
        let names = names.iter().map(|n| chk.ctx.name_id(&mut chk.st, n));
        AbstractResult {
            param_names: names.collect(),
            num_mvars: mvars.len(),
            mvars,
            expr: chk.instantiate_rev(expr, xs),
        }
    });
    CachedAnswer { value, deps }
}

/// [`SynthHost::lean_cache_add`]: `cacheResult`, then `cacheRelevantResult`, into the question's view of
/// Meta's cache and what it gets with the question's answer.
fn lean_cache_add(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
    slot: Slot,
    a: &CachedAnswer<Deps>,
) -> slean_meta_arena::R<()> {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        SynthInstanceCacheEntryApi as _, SynthInstanceRelevantLocalInsts,
        SynthInstanceRelevantLocalInstsApi as _, SynthInstanceSharedEntry,
        SynthInstanceSharedEntryApi as _,
    };
    let deps = a.deps.in_lean(chk);
    let l = &state(chk).lean;
    let log = cache::entry_deps(&query_deps(&l.env, &l.opts, &deps));
    let tier = |persist| if persist { Tier::Both } else { Tier::Transient };
    // The question's single decoder writes back the terms it decoded as their objects.
    if let Some(k) = slot.raw
        && let Some(r) = encode_result(chk, &a.value)
    {
        let r = lean_types::Option::from_option(r);
        let tier = tier(q.kind() == PreprocessKind::NoMVars && cache::raw_persists(&k, &r));
        let e = SynthInstanceCacheEntry::mk(log.clone(), r);
        state(chk).lean.insert(NewEntry::Raw(k, e), tier);
    }
    if let Some((k, st)) = slot.shared
        && let Some(n) = relevant_norm(chk, &st, q, &a.deps.classes)?
    {
        let abstracted = a.value.as_ref().map(|r| AbstractResult {
            expr: chk.abstract_fvars(r.expr, &n.idx2fvar),
            ..r.clone()
        });
        // A result mentioning other free variables is not determined by the key.
        if let Some(r) = &abstracted
            && chk.st.expr(r.expr).has_fvar()
        {
            return Ok(());
        }
        let mut memo = FxHashMap::default();
        let canon = encode_local_insts(chk, &n.canon_local_insts, &mut memo);
        let types = encode_exprs(chk, &n.types, &mut memo);
        if let Some(r) = encode_result(chk, &abstracted)
            && let (Some(canon), Some(types)) = (canon, types)
        {
            let classes = lean_obj::LArray::from_vec(deps.classes);
            let relevant = SynthInstanceRelevantLocalInsts::mk(classes, canon, types);
            let tier = tier(abstracted.is_none_or(|r| r.is_closed()));
            let e = SynthInstanceCacheEntry::mk(log, lean_types::Option::from_option(r));
            let e = SynthInstanceSharedEntry::mk(e, relevant);
            state(chk).lean.insert(NewEntry::Shared(k, e), tier);
        }
    }
    Ok(())
}

/// `deps` as a query's log (`synthInstanceCore?`'s recording, in `env` under `opts`).
fn query_deps(
    env: &lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    deps: &LeanDeps,
) -> lean_types::lean::core_m::RecordedDeps {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    let hints = deps
        .hints()
        .then(crate::meta::unification_hint::hints_env_extension);
    let hints = hints.and_then(|x| x.gen_idx_q().get().cloned());
    let gens = hints.into_iter().map(|i| {
        let g = crate::env::environment::env_ext_get_gen_at(env, &i);
        lean_types::Prod::new(i, g)
    });
    let changes = deps.classes.iter().map(|c| {
        let l = crate::meta::instances::get_instance_class_changes(env, c);
        lean_types::Prod::new(c.clone(), l)
    });
    lean_types::lean::core_m::RecordedDeps::mk(
        lean_obj::LArray::from_vec(deps.options()),
        opts.clone(),
        lean_obj::LArray::from_vec(gens.collect()),
        crate::meta::imports::environment_tracked_gen(env),
        env.decl_change_log().size().clone(),
        env.const_gen().clone(),
        lean_obj::LArray::from_vec(deps.classes.clone()),
        lean_obj::LArray::from_vec(changes.collect()),
    )
}

/// What a Meta cache entry with the log `log` rests on, as the engine notes it. The options it read
/// that the engine never reads are noted apart ([`LeanTiers::extra_reads`]).
fn deps_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    log: &lean_types::lean::core_m::RecordedDeps,
) -> Deps {
    use lean_types::lean::core_m::RecordedDepsApi as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_meta_arena::RecordedRead as Read;
    let mut deps = Deps::default();
    for c in log.local_inst_classes().iter() {
        deps.note_class(chk.ctx.name_id(&mut chk.st, c));
    }
    for n in log.options().iter() {
        deps.note_read(
            if n == crate::lean_globals::lean::meta::synth_instance::CANON_INSTANCES
                .get()
                .name()
            {
                Read::CanonInstances
            } else if n == crate::meta::imports::synth_instance_max_size_option().name() {
                Read::MaxSize
            } else if n == crate::meta::imports::max_synth_pending_depth_option().name() {
                Read::MaxSynthPendingDepth
            } else if n == N_EXPONENTIATION_THRESHOLD.get() {
                Read::ExponentiationThreshold
            } else if n == N_SHIFT_LEFT_THRESHOLD.get() {
                Read::ShiftLeftThreshold
            } else {
                let l = &mut state(chk).lean;
                if !l.extra_reads.contains(n) {
                    l.extra_reads.push(n.clone());
                }
                continue;
            },
        );
    }
    let hints = crate::meta::unification_hint::hints_env_extension();
    let hints = hints.gen_idx_q().get().cloned();
    if hints.is_some_and(|h| log.ext_gens().iter().any(|d| *d.fst() == h)) {
        deps.note_read(Read::UnificationHints);
    }
    deps
}

// ---------------------------------------------------------------------------------------------
// Unified `trace.Meta.{synthInstance,isDefEq,isLevelDefEq}*` encoding and replay into `MetaM`
// (spec 023 FR36, FR79).

/// What a native question in `m` traces: its searches, and its unifications and checks.
pub(super) fn arena_trace_flags(m: &MetaM<'_>) -> TraceFlags {
    if !m.inner().options().has_trace() {
        return TraceFlags::default();
    }
    let c = m.inner();
    let synth_tr = [
        TR_SYNTH.get(),
        TR_INSTANCES.get(),
        TR_APPLY.get(),
        TR_TRY_RESOLVE.get(),
        TR_ANSWER.get(),
        TR_NEW_ANSWER.get(),
        TR_UNUSED_ARGS.get(),
        TR_RESUME.get(),
        crate::meta::synth_instance::C_CACHE.get(),
        crate::meta::synth_instance::C_SYNTH_PENDING.get(),
    ]
    .into_iter()
    .any(|cls| crate::core::rt::trace::is_tracing_enabled_for(c, cls));
    let defeq_tr = [
        TR_IS_DEF_EQ.get(),
        TR_IS_DEF_EQ_ON_FAILURE.get(),
        TR_IS_DEF_EQ_DELTA.get(),
        TR_IS_DEF_EQ_UNFOLD_L.get(),
        TR_IS_DEF_EQ_UNFOLD_R.get(),
        TR_IS_DEF_EQ_UNFOLD_LR.get(),
        TR_IS_DEF_EQ_ASSIGN.get(),
        TR_IS_DEF_EQ_BEFORE_MK_LAMBDA.get(),
        TR_IS_DEF_EQ_TYPE_ERROR.get(),
        TR_IS_DEF_EQ_CHECK_TYPES.get(),
        TR_IS_DEF_EQ_TRANSPARENCY.get(),
        TR_IS_DEF_EQ_STUCK.get(),
        TR_IS_DEF_EQ_STUCK_MVAR.get(),
        TR_IS_DEF_EQ_FO_APPROX.get(),
        TR_IS_DEF_EQ_CONST_APPROX.get(),
        TR_IS_DEF_EQ_HINT.get(),
        TR_CHECK.get(),
        TR_IS_LEVEL_DEF_EQ.get(),
        TR_IS_LEVEL_DEF_EQ_STEP.get(),
        TR_IS_LEVEL_DEF_EQ_STUCK.get(),
    ]
    .into_iter()
    .any(|cls| crate::core::rt::trace::is_tracing_enabled_for(c, cls));
    use crate::meta::app_builder::{C_APP_BUILDER, C_APP_BUILDER_ERROR, C_APP_BUILDER_RESULT};
    let app_builder = [
        C_APP_BUILDER.get(),
        C_APP_BUILDER_RESULT.get(),
        C_APP_BUILDER_ERROR.get(),
    ]
    .into_iter()
    .any(|cls| crate::core::rt::trace::is_tracing_enabled_for(c, cls));
    TraceFlags {
        synth: synth_tr,
        defeq: defeq_tr,
        app_builder,
        subst: crate::core::rt::trace::is_tracing_enabled_for(c, TR_SUBST.get()),
    }
}

/// Which of the engine's trace events a question records.
#[derive(Clone, Copy, Default)]
pub(super) struct TraceFlags {
    /// `trace.Meta.synthInstance*`
    pub synth: bool,
    /// `trace.Meta.isDefEq*` and `trace.Meta.isLevelDefEq*`
    pub defeq: bool,
    /// `trace.Meta.appBuilder*`
    pub app_builder: bool,
    /// `trace.Meta.Tactic.subst`
    pub subst: bool,
}

pub(super) enum EncodedArenaTrace {
    // --- appBuilder ---
    /// `f` and the arguments, `None` one that's left open.
    AppBuilderEnter(MessageData, Vec<Option<Expr>>),
    AppBuilderExit(AppBuilt),
    // --- Tactic.subst ---
    Subst(MessageData),
    SubstGoal {
        when: String,
        vars: Vec<(u32, Name, Expr)>,
        ty: Expr,
    },
    // --- SynthInstance ---
    Instances(Vec<Expr>),
    SubgoalEnter {
        key: Expr,
        has_instances: bool,
    },
    SubgoalExit,
    ApplyEnter {
        inst: Expr,
        ty: Expr,
    },
    ApplyExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    TryResolveEnter {
        mvar_ty: Expr,
        inst_ty: Expr,
    },
    TryResolveExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    SkipMVarAnswer(Expr),
    AnswerTooBig {
        ty: Expr,
        size: usize,
        max: usize,
    },
    AnswerEnter {
        ty: Expr,
    },
    AnswerExit,
    NewAnswer {
        size: usize,
        val: Expr,
    },
    UnusedArgs {
        ty: Expr,
        reduced: Expr,
        transformer: Expr,
    },
    ResumeEnter {
        answer_ty: Expr,
        subgoal_ty: Expr,
        goal_ty: Expr,
    },
    ResumeSize {
        size: usize,
    },
    NestedEnter {
        ty: Expr,
    },
    NestedResult {
        val: Option<Expr>,
        cached: bool,
    },
    NestedExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    ResumeExit,
    Cache {
        ty: Expr,
        cached: bool,
    },
    ResultMismatch {
        result_ty: Expr,
        ty: Expr,
    },
    SynthPending(Expr),
    SynthPendingTooDeep,
    // --- isDefEq ---
    DefEqEnter {
        t: Expr,
        s: Expr,
        transparency: slean_meta_arena::Transparency,
    },
    DefEqExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    OnFailureEnter {
        t: Expr,
        s: Expr,
    },
    OnFailureExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    DeltaEnter {
        t: Expr,
        s: Expr,
    },
    DeltaExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    DeltaUnfold {
        kind: slean_meta_arena::trace::DeltaUnfoldKind,
        name: Name,
    },
    AssignEnter {
        lhs: Expr,
        rhs: Expr,
    },
    AssignExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    BeforeMkLambda {
        mvar: Expr,
        args: Vec<Expr>,
        val: Expr,
    },
    AssignTypeError {
        mvar: Expr,
        val: Expr,
    },
    CheckTypesEnter {
        mvar: Expr,
        mvar_ty: Expr,
        val: Expr,
        val_ty: Expr,
    },
    CheckTypesExit {
        outcome: slean_meta_arena::synth::SynthTraceOutcome,
    },
    TransparencyBump {
        from: slean_meta_arena::Transparency,
    },
    MVarPair {
        t: Expr,
        t_assign: bool,
        s: Expr,
        s_assign: bool,
    },
    DefEqStuck {
        t: Expr,
        s: Expr,
    },
    StuckMVar {
        mvar: Expr,
        ty: Expr,
    },
    Approx {
        step: slean_meta_arena::trace::Approx,
        mvar: Expr,
        args: Vec<Expr>,
        val: Expr,
    },
    HintQuery {
        t: Expr,
        s: Expr,
    },
    HintCandEnter {
        name: Name,
        t: Expr,
        s: Expr,
    },
    HintSucceeded {
        name: Name,
    },
    HintCandExit {
        ok: bool,
        t: Expr,
        s: Expr,
    },
    BindingEnter {
        binders: Vec<(u32, Name, Expr)>,
    },
    BindingExit,
    CheckEnter,
    CheckExit {
        e: Expr,
        ok: bool,
    },
    // --- isLevelDefEq ---
    LevelEnter {
        lhs: lean_types::lean::level::Level,
        rhs: lean_types::lean::level::Level,
    },
    LevelExit {
        ok: Option<bool>,
    },
    LevelStep {
        prefix: &'static str,
        lhs: lean_types::lean::level::Level,
        rhs: lean_types::lean::level::Level,
    },
    LevelStuck {
        lhs: lean_types::lean::level::Level,
        rhs: lean_types::lean::level::Level,
    },
}

pub(super) fn trace_fvar_id(i: u32) -> lean_types::lean::expr::FVarId {
    use lean_types::lean::expr::FVarIdApi as _;
    lean_types::lean::expr::FVarId::mk(Name::num(
        N_SLEAN_TR.get().clone(),
        lean_obj::Nat::from_u64(i as u64),
    ))
}

/// The name that a trace has for the variable `i` in a term: one that instance search opened has a name of its own.
pub(super) fn trace_fvar_name(i: u32) -> Name {
    use lean_types::lean::expr::FVarIdApi as _;
    use slean_meta_arena::synth::TC_FVAR;
    if i & FOREIGN_FVAR == 0 && i & TC_FVAR != 0 {
        return Name::num(
            N_TC.get().clone(),
            lean_obj::Nat::from_u64((i & !TC_FVAR).into()),
        );
    }
    trace_fvar_id(i).name().clone()
}

/// What came of a node of `mkAppM`'s.
pub(super) enum AppBuilt {
    Made(Expr),
    /// An exception that Lean's `try` catches: `Meta`'s own, taken when it's shown, or that unification is stuck.
    Threw(std::cell::RefCell<Option<super::MetaException>>),
    /// Any other.
    Ended,
}

fn transparency_str(t: slean_meta_arena::Transparency) -> &'static str {
    match t {
        slean_meta_arena::Transparency::All => "all",
        slean_meta_arena::Transparency::Default => "default",
        slean_meta_arena::Transparency::Reducible => "reducible",
        slean_meta_arena::Transparency::Instances => "instances",
        slean_meta_arena::Transparency::Implicit => "implicit",
        slean_meta_arena::Transparency::None => "none",
    }
}

/// The engine's variables `vars` in a message's local context, on Lean's terms.
fn encode_traced_vars(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    vars: &[(u32, NameId, ExprId)],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Vec<(u32, Name, Expr)> {
    let lean = |&(id, n, ty): &(u32, NameId, ExprId)| {
        let n = chk.ctx.name_obj(&chk.st, n);
        (id, n, encode_trace_expr(chk, ty, memo))
    };
    vars.iter().map(lean).collect()
}

/// The generated name of the engine's variable `x`, as a message gives it.
fn traced_name(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, x: ExprId) -> MessageData {
    use lean_types::lean::expr::FVarIdApi as _;
    let id = match chk.st.expr_view(x) {
        slean_term::ExprView::FVar(id) => id.0,
        _ => unreachable!("a variable"),
    };
    crate::core::rt::message::of_name(super::own_fvar_id(chk, id).name())
}

/// The question's local context, which `lctx` is or [`EncodedArenaTrace::BindingEnter`] made `lctx` of, with the engine's
/// variables `vars` and no other of them.
fn traced_lctx(
    mut lctx: lean_types::lean::local_context::LocalContext,
    vars: &[(u32, Name, Expr)],
) -> lean_types::lean::local_context::LocalContext {
    use crate::data::vocab::local_context::{fvar_id, is_empty, last_decl, mk_local_decl, pop};
    use lean_types::lean::expr::FVarIdApi as _;
    let own = |d: &lean_types::lean::local_context::LocalDecl| {
        let id = fvar_id(d);
        matches!(id.name().view(), NameView::Num { pre, .. } if pre == N_SLEAN_TR.get())
    };
    while !is_empty(&lctx) && last_decl(&lctx).get().is_some_and(own) {
        lctx = pop(lctx);
    }
    for (id, name, ty) in vars {
        lctx = mk_local_decl(
            lctx,
            trace_fvar_id(*id),
            name.clone(),
            ty.clone(),
            lean_types::lean::expr::BinderInfo::Default,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
    }
    lctx
}

/// `trace[Meta.Tactic.subst] "<when> <goal>"`, the goal `ty` with the engine's variables `vars` in its local context.
fn replay_subst_goal(
    m: &mut MetaM<'_>,
    when: &str,
    vars: &[(u32, Name, Expr)],
    ty: &Expr,
) -> crate::meta::imports::MetaResult<()> {
    use lean_types::lean::expr::MVarIdApi as _;
    let lctx = traced_lctx(m.lctx().clone(), vars);
    let id = lean_types::lean::expr::MVarId::mk(N_SLEAN_TR.get().clone());
    let mctx = crate::data::vocab::metavar_context::add_expr_mvar_decl(
        m.mctx(),
        id.clone(),
        Name::anonymous(),
        lctx,
        m.local_instances().clone(),
        ty.clone(),
        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
        lean_obj::Nat::small(0),
    );
    let when = crate::core::rt::message::of_text(when);
    let msg = crate::m!(when, " ", MessageData::of_goal(id));
    m.with_mctx(mctx, |m| {
        crate::core::rt::trace::add_trace(m, TR_SUBST.get(), msg)
    })
}

pub(super) fn encode_arena_trace(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    evs: &[slean_meta_arena::trace::ArenaTraceEvent],
) -> Vec<EncodedArenaTrace> {
    use slean_meta_arena::Stop;
    use slean_meta_arena::app_builder::Of;
    use slean_meta_arena::level::LevelTraceEvent as L;
    use slean_meta_arena::synth::SynthTraceEvent as E;
    use slean_meta_arena::trace::{
        AppBuilderEvent as B, ArenaTraceEvent as A, DefEqTraceEvent as D, SubstEvent as S,
    };
    let mut memo = FxHashMap::default();
    evs.iter()
        .map(|ev| match ev {
            A::AppBuilder(B::Enter(f, xs)) => {
                let f = match *f {
                    Of::Const(c) => {
                        crate::core::rt::message::of_name(&chk.ctx.name_obj(&chk.st, c))
                    }
                    Of::Term(f) => {
                        crate::core::rt::message::of_expr(&encode_trace_expr(chk, f, &mut memo))
                    }
                };
                let xs = xs
                    .iter()
                    .map(|x| Some(encode_trace_expr(chk, (*x)?, &mut memo)));
                EncodedArenaTrace::AppBuilderEnter(f, xs.collect())
            }
            A::AppBuilder(B::Exit(Ok(e))) => EncodedArenaTrace::AppBuilderExit(AppBuilt::Made(
                encode_trace_expr(chk, *e, &mut memo),
            )),
            A::AppBuilder(B::Exit(Err(stop))) => EncodedArenaTrace::AppBuilderExit(match &**stop {
                Stop::Throws(_) | Stop::Stuck => {
                    AppBuilt::Threw(super::exception_of(chk, stop).into())
                }
                Stop::Lean { .. } | Stop::Declined(_) => AppBuilt::Ended,
            }),
            A::Subst(S::Substituting(x, e)) => {
                let id = traced_name(chk, *x);
                let [x, e] = [x, e].map(|&e| encode_trace_expr(chk, e, &mut memo));
                let msg = crate::m!("substituting ", x, " (id: ", id, ") with ", e);
                EncodedArenaTrace::Subst(msg)
            }
            A::Subst(S::Reverted(xs)) => {
                let ids = xs.iter().rev().fold(lean_types::List::nil(), |l, &x| {
                    lean_types::List::cons(traced_name(chk, x), l)
                });
                let ids = crate::core::rt::message::of_list(ids);
                EncodedArenaTrace::Subst(crate::m!("reverted variables ", ids))
            }
            A::Subst(S::Goal(when, vars, ty)) => EncodedArenaTrace::SubstGoal {
                when: when.clone(),
                vars: encode_traced_vars(chk, vars, &mut memo),
                ty: encode_trace_expr(chk, *ty, &mut memo),
            },
            A::Synth(ev) => match ev {
                E::Instances(vs) => EncodedArenaTrace::Instances(
                    vs.iter()
                        .map(|&e| encode_trace_expr(chk, e, &mut memo))
                        .collect(),
                ),
                E::SubgoalEnter { key, has_instances } => EncodedArenaTrace::SubgoalEnter {
                    key: encode_trace_expr(chk, *key, &mut memo),
                    has_instances: *has_instances,
                },
                E::SubgoalExit => EncodedArenaTrace::SubgoalExit,
                E::ApplyEnter { inst, ty } => EncodedArenaTrace::ApplyEnter {
                    inst: encode_trace_expr(chk, *inst, &mut memo),
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                },
                E::ApplyExit { outcome } => EncodedArenaTrace::ApplyExit { outcome: *outcome },
                E::TryResolveEnter { mvar_ty, inst_ty } => EncodedArenaTrace::TryResolveEnter {
                    mvar_ty: encode_trace_expr(chk, *mvar_ty, &mut memo),
                    inst_ty: encode_trace_expr(chk, *inst_ty, &mut memo),
                },
                E::TryResolveExit { outcome } => {
                    EncodedArenaTrace::TryResolveExit { outcome: *outcome }
                }
                E::SkipMVarAnswer(e) => {
                    EncodedArenaTrace::SkipMVarAnswer(encode_trace_expr(chk, *e, &mut memo))
                }
                E::AnswerTooBig { ty, size, max } => EncodedArenaTrace::AnswerTooBig {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                    size: *size,
                    max: *max,
                },
                E::AnswerEnter { ty } => EncodedArenaTrace::AnswerEnter {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                },
                E::AnswerExit => EncodedArenaTrace::AnswerExit,
                E::NewAnswer { size, val } => EncodedArenaTrace::NewAnswer {
                    size: *size,
                    val: encode_trace_expr(chk, *val, &mut memo),
                },
                E::UnusedArgs {
                    ty,
                    reduced,
                    transformer,
                } => EncodedArenaTrace::UnusedArgs {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                    reduced: encode_trace_expr(chk, *reduced, &mut memo),
                    transformer: encode_trace_expr(chk, *transformer, &mut memo),
                },
                E::ResumeEnter {
                    answer_ty,
                    subgoal_ty,
                    goal_ty,
                } => EncodedArenaTrace::ResumeEnter {
                    answer_ty: encode_trace_expr(chk, *answer_ty, &mut memo),
                    subgoal_ty: encode_trace_expr(chk, *subgoal_ty, &mut memo),
                    goal_ty: encode_trace_expr(chk, *goal_ty, &mut memo),
                },
                E::ResumeSize { size } => EncodedArenaTrace::ResumeSize { size: *size },
                E::NestedEnter { ty } => EncodedArenaTrace::NestedEnter {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                },
                E::NestedResult { val, cached } => EncodedArenaTrace::NestedResult {
                    val: val.map(|v| encode_trace_expr(chk, v, &mut memo)),
                    cached: *cached,
                },
                E::NestedExit { outcome } => EncodedArenaTrace::NestedExit { outcome: *outcome },
                E::ResumeExit => EncodedArenaTrace::ResumeExit,
                E::Cache { ty, cached } => EncodedArenaTrace::Cache {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                    cached: *cached,
                },
                E::ResultMismatch { result_ty, ty } => EncodedArenaTrace::ResultMismatch {
                    result_ty: encode_trace_expr(chk, *result_ty, &mut memo),
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                },
                E::SynthPending(m) => {
                    EncodedArenaTrace::SynthPending(encode_trace_expr(chk, *m, &mut memo))
                }
                E::SynthPendingTooDeep => EncodedArenaTrace::SynthPendingTooDeep,
            },
            A::DefEq(ev) => match ev {
                D::Enter { t, s, transparency } => EncodedArenaTrace::DefEqEnter {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                    transparency: *transparency,
                },
                D::Exit { outcome } => EncodedArenaTrace::DefEqExit { outcome: *outcome },
                D::OnFailureEnter { t, s } => EncodedArenaTrace::OnFailureEnter {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::OnFailureExit { outcome } => {
                    EncodedArenaTrace::OnFailureExit { outcome: *outcome }
                }
                D::DeltaEnter { t, s } => EncodedArenaTrace::DeltaEnter {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::DeltaExit { outcome } => EncodedArenaTrace::DeltaExit { outcome: *outcome },
                D::DeltaUnfold { kind, name } => EncodedArenaTrace::DeltaUnfold {
                    kind: *kind,
                    name: chk.ctx.name_obj(&chk.st, *name),
                },
                D::AssignEnter { lhs, rhs } => EncodedArenaTrace::AssignEnter {
                    lhs: encode_trace_expr(chk, *lhs, &mut memo),
                    rhs: encode_trace_expr(chk, *rhs, &mut memo),
                },
                D::AssignExit { outcome } => EncodedArenaTrace::AssignExit { outcome: *outcome },
                D::BeforeMkLambda { mvar, args, val } => EncodedArenaTrace::BeforeMkLambda {
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    args: args
                        .iter()
                        .map(|&a| encode_trace_expr(chk, a, &mut memo))
                        .collect(),
                    val: encode_trace_expr(chk, *val, &mut memo),
                },
                D::AssignTypeError { mvar, val } => EncodedArenaTrace::AssignTypeError {
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    val: encode_trace_expr(chk, *val, &mut memo),
                },
                D::CheckTypesEnter {
                    mvar,
                    mvar_ty,
                    val,
                    val_ty,
                } => EncodedArenaTrace::CheckTypesEnter {
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    mvar_ty: encode_trace_expr(chk, *mvar_ty, &mut memo),
                    val: encode_trace_expr(chk, *val, &mut memo),
                    val_ty: encode_trace_expr(chk, *val_ty, &mut memo),
                },
                D::CheckTypesExit { outcome } => {
                    EncodedArenaTrace::CheckTypesExit { outcome: *outcome }
                }
                D::TransparencyBump { from } => EncodedArenaTrace::TransparencyBump { from: *from },
                D::MVarPair {
                    t,
                    t_assign,
                    s,
                    s_assign,
                } => EncodedArenaTrace::MVarPair {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    t_assign: *t_assign,
                    s: encode_trace_expr(chk, *s, &mut memo),
                    s_assign: *s_assign,
                },
                D::Stuck { t, s } => EncodedArenaTrace::DefEqStuck {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::StuckMVar { mvar, ty } => EncodedArenaTrace::StuckMVar {
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                },
                D::Approx {
                    step,
                    mvar,
                    args,
                    val,
                } => EncodedArenaTrace::Approx {
                    step: *step,
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    args: args
                        .iter()
                        .map(|&a| encode_trace_expr(chk, a, &mut memo))
                        .collect(),
                    val: encode_trace_expr(chk, *val, &mut memo),
                },
                D::HintQuery { t, s } => EncodedArenaTrace::HintQuery {
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::HintCandEnter { name, t, s } => EncodedArenaTrace::HintCandEnter {
                    name: chk.ctx.name_obj(&chk.st, *name),
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::HintSucceeded { name } => EncodedArenaTrace::HintSucceeded {
                    name: chk.ctx.name_obj(&chk.st, *name),
                },
                D::HintCandExit { ok, t, s } => EncodedArenaTrace::HintCandExit {
                    ok: *ok,
                    t: encode_trace_expr(chk, *t, &mut memo),
                    s: encode_trace_expr(chk, *s, &mut memo),
                },
                D::BindingEnter { binders } => EncodedArenaTrace::BindingEnter {
                    binders: encode_traced_vars(chk, binders, &mut memo),
                },
                D::BindingExit => EncodedArenaTrace::BindingExit,
                D::CheckEnter => EncodedArenaTrace::CheckEnter,
                D::CheckExit { e, ok } => EncodedArenaTrace::CheckExit {
                    e: encode_trace_expr(chk, *e, &mut memo),
                    ok: *ok,
                },
            },
            A::Level(ev) => match ev {
                L::Enter { lhs, rhs } => EncodedArenaTrace::LevelEnter {
                    lhs: encode_level(chk, *lhs),
                    rhs: encode_level(chk, *rhs),
                },
                L::Exit { ok } => EncodedArenaTrace::LevelExit { ok: *ok },
                L::Step { prefix, lhs, rhs } => EncodedArenaTrace::LevelStep {
                    prefix,
                    lhs: encode_level(chk, *lhs),
                    rhs: encode_level(chk, *rhs),
                },
                L::Stuck { lhs, rhs } => EncodedArenaTrace::LevelStuck {
                    lhs: encode_level(chk, *lhs),
                    rhs: encode_level(chk, *rhs),
                },
            },
        })
        .collect()
}

fn msg_exprs_list(es: &[Expr]) -> lean_types::lean::message::MessageData {
    let mut l = lean_types::List::nil();
    for e in es.iter().rev() {
        l = lean_types::List::cons(crate::core::rt::message::of_expr(e), l);
    }
    crate::core::rt::message::of_list(l)
}

/// A metavariable the engine made, as a message shows it.
pub(super) struct TraceMVar {
    id: lean_types::lean::expr::MVarId,
    index: u64,
    ty: Expr,
    user_name: Name,
}

impl TraceMVar {
    /// `made`, named `n`.
    fn of(
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        made: slean_meta_arena::Made,
        n: NameId,
        memo: &mut FxHashMap<ExprId, Expr>,
    ) -> TraceMVar {
        use lean_types::lean::expr::MVarIdApi as _;
        TraceMVar {
            id: lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            index: made.index,
            ty: encode_trace_expr(chk, made.ty, memo),
            user_name: chk.ctx.name_obj(&chk.st, made.user_name),
        }
    }
}

/// Encodes every expression metavariable created during a traced arena call along with its
/// declared type (so Lean's delaborator knows its function arity and does not insert spurious `@`
/// on `?m a b`; `tests/elab/815b.lean`).
pub(super) fn encode_trace_mvars(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Vec<TraceMVar> {
    let mut memo = FxHashMap::default();
    let made = chk.ctx.arena.created_mvar_indices().iter();
    let made = made.filter_map(|&made| match chk.st.expr_view(made.term) {
        TExprView::MVar(n) => Some(TraceMVar::of(chk, made, n, &mut memo)),
        _ => None,
    });
    made.collect()
}

/// The universe metavariables that a traced native run made, with their numbers.
pub(super) fn encode_trace_lmvars(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Vec<(lean_types::lean::level::LevelMVarId, u64)> {
    use lean_types::lean::level::LevelMVarIdApi as _;
    let made = chk.ctx.arena.created_level_indices().iter();
    let known = made.filter_map(|&(l, idx)| match chk.st.level_view(l) {
        TLevelView::MVar(n) => Some((
            lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            idx,
        )),
        _ => None,
    });
    known.collect()
}

pub(super) fn replay_arena_trace_with_mvars(
    m: &mut MetaM<'_>,
    evs: &[EncodedArenaTrace],
    trace_mvars: Vec<TraceMVar>,
    trace_lmvars: Vec<(lean_types::lean::level::LevelMVarId, u64)>,
) -> crate::meta::imports::MetaResult<()> {
    if evs.is_empty() {
        return Ok(());
    }
    let trace_mctx = trace_mctx(m, trace_mvars, trace_lmvars);
    let mut idx = 0;
    m.with_mctx(trace_mctx, |m| replay_arena_trace(m, evs, &mut idx))
}

/// Meta's metavariable context with the metavariables a traced native run made declared (at the
/// current local context), for its messages.
pub(super) fn trace_mctx(
    m: &mut MetaM<'_>,
    trace_mvars: Vec<TraceMVar>,
    trace_lmvars: Vec<(lean_types::lean::level::LevelMVarId, u64)>,
) -> lean_types::lean::metavar_context::MetavarContext {
    let mut trace_mctx = m.mctx();
    let lctx_tr = m.lctx().clone();
    let insts_tr = m.local_instances().clone();
    for x in trace_mvars {
        if crate::data::vocab::metavar_context::find_decl_q(&trace_mctx, &x.id)
            .get()
            .is_none()
        {
            trace_mctx = trace_mctx.with_mvar_counter(lean_obj::Nat::from_u64(x.index));
            trace_mctx = crate::data::vocab::metavar_context::add_expr_mvar_decl(
                trace_mctx,
                x.id,
                x.user_name,
                lctx_tr.clone(),
                insts_tr.clone(),
                x.ty,
                lean_types::lean::metavar_context::MetavarKind::Natural,
                lean_obj::Nat::small(0),
            );
        }
    }
    for (id, idx) in trace_lmvars {
        use crate::data::vocab::metavar_context::{add_level_mvar_decl, find_level_index_q};
        if find_level_index_q(&trace_mctx, &id).get().is_none() {
            trace_mctx = trace_mctx.with_lmvar_counter(lean_obj::Nat::from_u64(idx));
            trace_mctx = add_level_mvar_decl(trace_mctx, id);
        }
    }
    trace_mctx
}

/// `evs` without the failed check it ends with, which Meta's own `check` traces again as it finds the
/// message.
pub(super) fn drop_failed_check(evs: &mut Vec<EncodedArenaTrace>) {
    let start = (0..evs.len()).find(|&i| {
        matches!(evs[i], EncodedArenaTrace::CheckEnter) && check_end(evs, i + 1) + 1 == evs.len()
    });
    if let Some(i) = start {
        evs.truncate(i);
    }
}

/// Where the [`EncodedArenaTrace::CheckExit`] of the check entered before `from` is.
fn check_end(evs: &[EncodedArenaTrace], from: usize) -> usize {
    let mut open = 0;
    let end = evs[from..].iter().position(|ev| match ev {
        EncodedArenaTrace::CheckEnter => {
            open += 1;
            false
        }
        EncodedArenaTrace::CheckExit { .. } if open == 0 => true,
        EncodedArenaTrace::CheckExit { .. } => {
            open -= 1;
            false
        }
        _ => false,
    });
    end.map_or(evs.len(), |i| from + i)
}

/// The node `Meta.appBuilder` (`withAppBuilderTrace f xs`), its events from `idx` on.
fn replay_app_builder(
    m: &mut MetaM<'_>,
    evs: &[EncodedArenaTrace],
    idx: &mut usize,
    f: &MessageData,
    xs: &[Option<Expr>],
) -> crate::meta::imports::MetaResult<()> {
    use crate::core::rt::message::{of_expr, of_list, of_str};
    use crate::core::rt::trace::{
        TraceResultKind, add_trace, is_tracing_enabled_for, with_trace_node,
    };
    use crate::meta::app_builder::{C_APP_BUILDER, C_APP_BUILDER_ERROR, C_APP_BUILDER_RESULT};
    let xs = xs.iter().rev().fold(lean_types::List::nil(), |l, x| {
        let x = x
            .as_ref()
            .map_or_else(|| of_str("<not-available>"), of_expr);
        lean_types::List::cons(x, l)
    });
    with_trace_node(
        m,
        C_APP_BUILDER.get(),
        // (whether there's an application at its end)
        |made| match made {
            Ok(true) => TraceResultKind::Success,
            _ => TraceResultKind::Error,
        },
        |_, _| Ok(crate::m!("f: ", f.clone(), ", xs: ", of_list(xs))),
        |m| {
            replay_arena_trace(m, evs, idx)?;
            let Some(EncodedArenaTrace::AppBuilderExit(end)) = evs.get(*idx) else {
                return Ok(false);
            };
            *idx += 1;
            let ex = match end {
                AppBuilt::Made(e) => {
                    if is_tracing_enabled_for(m.inner(), C_APP_BUILDER_RESULT.get()) {
                        add_trace(m, C_APP_BUILDER_RESULT.get(), of_expr(e))?;
                    }
                    return Ok(true);
                }
                AppBuilt::Ended => return Ok(false),
                AppBuilt::Threw(ex) => ex.take(),
            };
            if is_tracing_enabled_for(m.inner(), C_APP_BUILDER_ERROR.get()) {
                let mctx = m.mctx();
                let msg = lean_obj::except::try_catch(
                    m,
                    |m| match ex {
                        Some(ex) => super::throw_exception(m, ex),
                        None => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                    },
                    |_, ex| Ok(crate::core::rt::imports::exception_to_message_data(ex)),
                );
                m.modify_mctx(|_| mctx);
                add_trace(m, C_APP_BUILDER_ERROR.get(), msg?)?;
            }
            Ok(false)
        },
        true,
        "",
    )
    .map(|_| ())
}

pub(super) fn replay_arena_trace(
    m: &mut MetaM<'_>,
    evs: &[EncodedArenaTrace],
    idx: &mut usize,
) -> crate::meta::imports::MetaResult<()> {
    use crate::core::rt::message::{self, indent_expr};
    use crate::core::rt::trace::{
        TraceM as _, add_trace, bool_trace_result, default_trace_result, is_tracing_enabled_for,
        option_trace_result, with_trace_node, with_trace_node_before, with_trace_node_prime,
    };
    use crate::core::rt::views::Format;
    use crate::m;
    use crate::meta::basic::expr_array;
    use slean_meta_arena::synth::SynthTraceOutcome as O;

    while *idx < evs.len() {
        match &evs[*idx] {
            EncodedArenaTrace::AppBuilderEnter(f, xs) => {
                *idx += 1;
                replay_app_builder(m, evs, idx, f, xs)?;
            }
            EncodedArenaTrace::AppBuilderExit(_) => return Ok(()),
            EncodedArenaTrace::Subst(msg) => {
                *idx += 1;
                add_trace(m, TR_SUBST.get(), msg.clone())?;
            }
            EncodedArenaTrace::SubstGoal { when, vars, ty } => {
                *idx += 1;
                replay_subst_goal(m, when, vars, ty)?;
            }
            EncodedArenaTrace::Instances(vals) => {
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_INSTANCES.get()) {
                    add_trace(
                        m,
                        TR_INSTANCES.get(),
                        message::of_array_expr(&expr_array(vals)),
                    )?;
                }
            }
            EncodedArenaTrace::SubgoalEnter { key, has_instances } => {
                let key = key.clone();
                let has_instances = *has_instances;
                *idx += 1;
                with_trace_node_prime(
                    m,
                    TR_SYNTH.get(),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        if matches!(evs.get(*idx), Some(EncodedArenaTrace::SubgoalExit)) {
                            *idx += 1;
                        }
                        let msg = if has_instances {
                            m!("new goal ", key.clone())
                        } else {
                            m!("no instances for ", key.clone())
                        };
                        Ok(((), msg))
                    },
                    true,
                    "",
                )?;
            }
            EncodedArenaTrace::ApplyEnter { inst, ty } => {
                let inst = inst.clone();
                let ty = ty.clone();
                *idx += 1;
                let _: crate::meta::imports::MetaResult<Option<()>> = with_trace_node(
                    m,
                    TR_APPLY.get(),
                    option_trace_result,
                    |_, _| Ok(m!("apply ", inst.clone(), " to ", ty.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::ApplyExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(Some(())),
                            O::Fail => Ok(None),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::TryResolveEnter { mvar_ty, inst_ty } => {
                let mvar_ty = mvar_ty.clone();
                let inst_ty = inst_ty.clone();
                *idx += 1;
                let _: crate::meta::imports::MetaResult<Option<()>> = with_trace_node(
                    m,
                    TR_TRY_RESOLVE.get(),
                    option_trace_result,
                    |_, _| Ok(m!(mvar_ty.clone(), " ≟ ", inst_ty.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::TryResolveExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(Some(())),
                            O::Fail => Ok(None),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::SkipMVarAnswer(e) => {
                let e = e.clone();
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_SYNTH.get()) {
                    add_trace(
                        m,
                        TR_SYNTH.get(),
                        m!("skip answer containing metavariables ", e),
                    )?;
                }
            }
            EncodedArenaTrace::AnswerTooBig { ty, size, max } => {
                let ty = ty.clone();
                let (size, max) = (*size, *max);
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_ANSWER.get()) {
                    let cross = crate::meta::imports::cross_emoji();
                    let line = message::of_format(Format::line());
                    add_trace(
                        m,
                        TR_ANSWER.get(),
                        m!(
                            cross.as_str().to_string(),
                            " ",
                            ty,
                            line,
                            "(size: ",
                            size,
                            " ≥ ",
                            max,
                            ")"
                        ),
                    )?;
                }
            }
            EncodedArenaTrace::AnswerEnter { ty } => {
                let ty = ty.clone();
                *idx += 1;
                with_trace_node(
                    m,
                    TR_ANSWER.get(),
                    default_trace_result,
                    |_, _| Ok(m!(ty.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        if matches!(evs.get(*idx), Some(EncodedArenaTrace::AnswerExit)) {
                            *idx += 1;
                        }
                        Ok(())
                    },
                    true,
                    "",
                )?;
            }
            EncodedArenaTrace::NewAnswer { size, val } => {
                let (size, val) = (*size, val.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_NEW_ANSWER.get()) {
                    add_trace(m, TR_NEW_ANSWER.get(), m!("size: ", size, ", val: ", val))?;
                }
            }
            EncodedArenaTrace::UnusedArgs {
                ty,
                reduced,
                transformer,
            } => {
                let (ty, reduced, transformer) = (ty.clone(), reduced.clone(), transformer.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_UNUSED_ARGS.get()) {
                    add_trace(
                        m,
                        TR_UNUSED_ARGS.get(),
                        m!(
                            ty,
                            "\nhas unused arguments, reduced type",
                            indent_expr(&reduced),
                            "\nTransformer",
                            indent_expr(&transformer)
                        ),
                    )?;
                }
            }
            EncodedArenaTrace::ResumeEnter {
                answer_ty,
                subgoal_ty,
                goal_ty,
            } => {
                let (a, s, g) = (answer_ty.clone(), subgoal_ty.clone(), goal_ty.clone());
                *idx += 1;
                with_trace_node(
                    m,
                    TR_RESUME.get(),
                    default_trace_result,
                    |_, _| {
                        Ok(m!(
                            "propagating ",
                            a.clone(),
                            " to subgoal ",
                            s.clone(),
                            " of ",
                            g.clone()
                        ))
                    },
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        if matches!(evs.get(*idx), Some(EncodedArenaTrace::ResumeExit)) {
                            *idx += 1;
                        }
                        Ok(())
                    },
                    true,
                    "",
                )?;
            }
            EncodedArenaTrace::ResumeSize { size } => {
                let size = *size;
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_RESUME.get()) {
                    add_trace(m, TR_RESUME.get(), m!("size: ", size))?;
                }
            }
            EncodedArenaTrace::NestedEnter { ty } => {
                let ty = ty.clone();
                *idx += 1;
                let _: crate::meta::imports::MetaResult<Option<()>> = with_trace_node(
                    m,
                    TR_SYNTH.get(),
                    crate::core::rt::trace::option_trace_result,
                    |_, _| Ok(m!(ty.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::NestedExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => slean_meta_arena::synth::SynthTraceOutcome::Ok,
                        };
                        match outcome {
                            slean_meta_arena::synth::SynthTraceOutcome::Ok => Ok(Some(())),
                            slean_meta_arena::synth::SynthTraceOutcome::Fail => Ok(None),
                            slean_meta_arena::synth::SynthTraceOutcome::Stuck => {
                                crate::meta::basic_misc::throw_is_def_eq_stuck()
                            }
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::NestedResult { val, cached } => {
                let (val, cached) = (val.clone(), *cached);
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_SYNTH.get()) {
                    let vmsg = match val {
                        Some(v) => m!(v),
                        None => m!("<not-available>"),
                    };
                    let msg = if cached {
                        m!("result ", vmsg, " (cached)")
                    } else {
                        m!("result ", vmsg)
                    };
                    add_trace(m, TR_SYNTH.get(), msg)?;
                }
            }
            EncodedArenaTrace::Cache { ty, cached } => {
                let (ty, cached) = (ty.clone(), *cached);
                *idx += 1;
                let cls = crate::meta::synth_instance::C_CACHE.get();
                if is_tracing_enabled_for(m.inner(), cls) {
                    add_trace(m, cls, m!(if cached { "cached: " } else { "new: " }, ty))?;
                }
            }
            EncodedArenaTrace::ResultMismatch { result_ty, ty } => {
                let (result_ty, ty) = (indent_expr(result_ty), indent_expr(ty));
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_SYNTH.get()) {
                    let cross = message::of_text_string(crate::meta::imports::cross_emoji());
                    let msg = m!(
                        cross,
                        " result type",
                        result_ty,
                        "\nis not definitionally equal to",
                        ty
                    );
                    add_trace(m, TR_SYNTH.get(), msg)?;
                }
            }
            EncodedArenaTrace::SynthPending(_) | EncodedArenaTrace::SynthPendingTooDeep => {
                let msg = match &evs[*idx] {
                    EncodedArenaTrace::SynthPending(e) => m!("synthPending ", e.clone()),
                    _ => m!("too many nested synthPending invocations"),
                };
                *idx += 1;
                let cls = crate::meta::synth_instance::C_SYNTH_PENDING.get();
                if is_tracing_enabled_for(m.inner(), cls) {
                    add_trace(m, cls, msg)?;
                }
            }
            EncodedArenaTrace::DefEqEnter { t, s, transparency } => {
                let (t, s, tr) = (t.clone(), s.clone(), *transparency);
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ.get(),
                    bool_trace_result,
                    |m| {
                        let print = crate::data::data::options::get(m.options(), crate::lean_globals::lean::meta::expr_def_eq::TRACE_META_IS_DEF_EQ_PRINT_TRANSPARENCY.get());
                        if print {
                            Ok(m!(
                                "[",
                                transparency_str(tr),
                                "] ",
                                t.clone(),
                                " =?= ",
                                s.clone()
                            ))
                        } else {
                            Ok(m!(t.clone(), " =?= ", s.clone()))
                        }
                    },
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::DefEqExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(true),
                            O::Fail => Ok(false),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::OnFailureEnter { t, s } => {
                let (t, s) = (t.clone(), s.clone());
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ_ON_FAILURE.get(),
                    bool_trace_result,
                    |_| Ok(m!(t.clone(), " =?= ", s.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::OnFailureExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(true),
                            O::Fail => Ok(false),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::DeltaEnter { t, s } => {
                let (t, s) = (t.clone(), s.clone());
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ_DELTA.get(),
                    bool_trace_result,
                    |_| Ok(m!(t.clone(), " =?= ", s.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::DeltaExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(true),
                            O::Fail => Ok(false),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::DeltaUnfold { kind, name } => {
                let (kind, name) = (*kind, name.clone());
                *idx += 1;
                let cls = match kind {
                    slean_meta_arena::trace::DeltaUnfoldKind::Left => TR_IS_DEF_EQ_UNFOLD_L.get(),
                    slean_meta_arena::trace::DeltaUnfoldKind::Right => TR_IS_DEF_EQ_UNFOLD_R.get(),
                    slean_meta_arena::trace::DeltaUnfoldKind::LeftRight => {
                        TR_IS_DEF_EQ_UNFOLD_LR.get()
                    }
                };
                if is_tracing_enabled_for(m.inner(), cls) {
                    add_trace(m, cls, m!(name))?;
                }
            }
            EncodedArenaTrace::AssignEnter { lhs, rhs } => {
                let (lhs, rhs) = (lhs.clone(), rhs.clone());
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ_ASSIGN.get(),
                    bool_trace_result,
                    |_| Ok(m!(lhs.clone(), " := ", rhs.clone())),
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::AssignExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(true),
                            O::Fail => Ok(false),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::BeforeMkLambda { mvar, args, val } => {
                let (mv, args, val) = (mvar.clone(), args.clone(), val.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_BEFORE_MK_LAMBDA.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_BEFORE_MK_LAMBDA.get(),
                        m!(mv, " ", msg_exprs_list(&args), " := ", val),
                    )?;
                }
            }
            EncodedArenaTrace::AssignTypeError { mvar, val } => {
                let (mv, val) = (mvar.clone(), val.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_TYPE_ERROR.get()) {
                    add_trace(m, TR_IS_DEF_EQ_TYPE_ERROR.get(), m!(mv, " := ", val))?;
                }
            }
            EncodedArenaTrace::CheckTypesEnter {
                mvar,
                mvar_ty,
                val,
                val_ty,
            } => {
                let (mv, mty, v, vty) =
                    (mvar.clone(), mvar_ty.clone(), val.clone(), val_ty.clone());
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ_CHECK_TYPES.get(),
                    bool_trace_result,
                    |_| {
                        Ok(m!(
                            "(",
                            mv.clone(),
                            " : ",
                            mty.clone(),
                            ") := (",
                            v.clone(),
                            " : ",
                            vty.clone(),
                            ")"
                        ))
                    },
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let outcome = match evs.get(*idx) {
                            Some(EncodedArenaTrace::CheckTypesExit { outcome }) => {
                                *idx += 1;
                                *outcome
                            }
                            _ => O::Fail,
                        };
                        match outcome {
                            O::Ok => Ok(true),
                            O::Fail => Ok(false),
                            O::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::TransparencyBump { from } => {
                let from = *from;
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_TRANSPARENCY.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_TRANSPARENCY.get(),
                        m!(
                            "raising transparency ",
                            transparency_str(from),
                            " → implicit"
                        ),
                    )?;
                }
            }
            EncodedArenaTrace::MVarPair {
                t,
                t_assign,
                s,
                s_assign,
            } => {
                let (t, ta, s, sa) = (t.clone(), *t_assign, s.clone(), *s_assign);
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ.get()) {
                    let tag = |b: bool| if b { "[assignable]" } else { "[nonassignable]" };
                    add_trace(
                        m,
                        TR_IS_DEF_EQ.get(),
                        m!(t, " ", tag(ta), " =?= ", s, " ", tag(sa)),
                    )?;
                }
            }
            EncodedArenaTrace::DefEqStuck { t, s } => {
                let (t, s) = (t.clone(), s.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_STUCK.get()) {
                    add_trace(m, TR_IS_DEF_EQ_STUCK.get(), m!(t, " =?= ", s))?;
                }
            }
            EncodedArenaTrace::StuckMVar { mvar, ty } => {
                let (mv, ty) = (mvar.clone(), ty.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_STUCK_MVAR.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_STUCK_MVAR.get(),
                        m!("found stuck MVar ", mv, " : ", ty),
                    )?;
                }
            }
            EncodedArenaTrace::Approx {
                step,
                mvar,
                args,
                val,
            } => {
                use slean_meta_arena::trace::Approx;
                *idx += 1;
                let (class, before, args) = match step {
                    Approx::FirstOrder => (TR_IS_DEF_EQ_FO_APPROX.get(), "", Some(args)),
                    Approx::Const => (TR_IS_DEF_EQ_CONST_APPROX.get(), "", Some(args)),
                    Approx::Prefix => (TR_IS_DEF_EQ.get(), "processConstApprox.go ", Some(args)),
                    Approx::Assign => (TR_IS_DEF_EQ_CONST_APPROX.get(), "", None),
                };
                if is_tracing_enabled_for(m.inner(), class) {
                    let left = match args {
                        Some(args) => m!(before, mvar.clone(), " ", msg_exprs_list(args)),
                        None => m!(mvar.clone()),
                    };
                    add_trace(m, class, m!(left, " := ", val.clone()))?;
                }
            }
            EncodedArenaTrace::HintQuery { t, s } => {
                let (t, s) = (t.clone(), s.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_HINT.get()) {
                    add_trace(m, TR_IS_DEF_EQ_HINT.get(), m!(t, " =?= ", s))?;
                }
            }
            EncodedArenaTrace::HintCandEnter { name, t, s } => {
                let (name, t0, s0) = (name.clone(), t.clone(), s.clone());
                *idx += 1;
                let after = std::cell::RefCell::new((t0, s0));
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node(
                    m,
                    TR_IS_DEF_EQ_HINT.get(),
                    bool_trace_result,
                    |_, _| {
                        let (t, s) = after.borrow().clone();
                        Ok(m!("hint ", name.clone(), " at ", t, " =?= ", s))
                    },
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let ok = match evs.get(*idx) {
                            Some(EncodedArenaTrace::HintCandExit { ok, t, s }) => {
                                *idx += 1;
                                *after.borrow_mut() = (t.clone(), s.clone());
                                *ok
                            }
                            _ => false,
                        };
                        Ok(ok)
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::BindingEnter { binders } => {
                *idx += 1;
                let lctx = traced_lctx(m.lctx().clone(), binders);
                m.with_lctx(lctx, |m| {
                    replay_arena_trace(m, evs, idx)?;
                    if matches!(evs.get(*idx), Some(EncodedArenaTrace::BindingExit)) {
                        *idx += 1;
                    }
                    Ok(())
                })?;
            }
            EncodedArenaTrace::CheckEnter => {
                *idx += 1;
                let end = check_end(evs, *idx);
                let Some(EncodedArenaTrace::CheckExit { e, ok }) = evs.get(end) else {
                    return Ok(());
                };
                if *ok {
                    with_trace_node(
                        m,
                        TR_CHECK.get(),
                        default_trace_result,
                        |_, _| Ok(m!(e.clone())),
                        |m| replay_arena_trace(m, evs, idx),
                        true,
                        "",
                    )?;
                } else {
                    // Meta's own `check` traces itself, with the message of its exception.
                    let all = lean_types::init::meta_types::TransparencyMode::All;
                    lean_obj::except::try_catch(
                        m,
                        |m| crate::meta::check::check(m, e, all).map(drop),
                        |_, _| Ok(()),
                    )?;
                }
                *idx = end + 1;
            }
            EncodedArenaTrace::HintSucceeded { name } => {
                let name = name.clone();
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_HINT.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_HINT.get(),
                        m!(name, " succeeded, applying constraints"),
                    )?;
                }
            }
            EncodedArenaTrace::LevelEnter { lhs, rhs } => {
                let (lhs, rhs) = (lhs.clone(), rhs.clone());
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_LEVEL_DEF_EQ.get(),
                    bool_trace_result,
                    |m| {
                        let msg = m!(lhs.clone(), " =?= ", rhs.clone());
                        crate::meta::synth_instance::with_options_unrestricted_meta(
                            m,
                            |o| {
                                crate::core::rt::imports::options_set_bool(
                                    o,
                                    TR_PP_INSTANTIATE_MVARS.get().clone(),
                                    false,
                                )
                            },
                            &|m| m.add_message_context(msg.clone()),
                        )
                    },
                    |m| {
                        replay_arena_trace(m, evs, idx)?;
                        let ok = match evs.get(*idx) {
                            Some(EncodedArenaTrace::LevelExit { ok }) => {
                                *idx += 1;
                                *ok
                            }
                            _ => Some(false),
                        };
                        match ok {
                            Some(b) => Ok(b),
                            None => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    },
                    true,
                    "",
                );
            }
            EncodedArenaTrace::LevelStep { prefix, lhs, rhs } => {
                let (prefix, lhs, rhs) = (*prefix, lhs.clone(), rhs.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_LEVEL_DEF_EQ_STEP.get()) {
                    let msg = if prefix.is_empty() {
                        m!(lhs, " := ", rhs)
                    } else {
                        m!(prefix, lhs, " := ", rhs)
                    };
                    add_trace(m, TR_IS_LEVEL_DEF_EQ_STEP.get(), msg)?;
                }
            }
            EncodedArenaTrace::LevelStuck { lhs, rhs } => {
                let (lhs, rhs) = (lhs.clone(), rhs.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_LEVEL_DEF_EQ_STUCK.get()) {
                    add_trace(m, TR_IS_LEVEL_DEF_EQ_STUCK.get(), m!(lhs, " =?= ", rhs))?;
                }
            }
            EncodedArenaTrace::SubgoalExit
            | EncodedArenaTrace::ApplyExit { .. }
            | EncodedArenaTrace::TryResolveExit { .. }
            | EncodedArenaTrace::AnswerExit
            | EncodedArenaTrace::NestedExit { .. }
            | EncodedArenaTrace::ResumeExit
            | EncodedArenaTrace::DefEqExit { .. }
            | EncodedArenaTrace::OnFailureExit { .. }
            | EncodedArenaTrace::DeltaExit { .. }
            | EncodedArenaTrace::AssignExit { .. }
            | EncodedArenaTrace::CheckTypesExit { .. }
            | EncodedArenaTrace::HintCandExit { .. }
            | EncodedArenaTrace::BindingExit
            | EncodedArenaTrace::CheckExit { .. }
            | EncodedArenaTrace::LevelExit { .. } => break,
        }
    }
    Ok(())
}

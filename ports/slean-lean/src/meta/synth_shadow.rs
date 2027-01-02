//! What slean-meta-arena's `synth` asks of Lean's side when it answers a type class query (spec 023
//! FR83): the instance index, the class facts, the limits, Meta's cache of resolutions as the question
//! found it and what it gets with the answer; and the trace a question leaves, as Lean's.

use super::*;
use crate::meta::synth_instance::cache::NewEntry;
use lean_types::lean::core_m::RecordedDepsApi;
use lean_types::lean::environment::DeclChangeLogApi;
use lean_types::lean::meta::basic::{
    SynthInstanceCacheEntry, SynthInstanceCacheKey, SynthInstanceCacheKeyApi,
};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use slean_base::regions::Kept;
use slean_meta_arena::synth::{
    AbstractResult, CachedAnswer, InstanceEntry, Lasts, NormSt, PreprocessKind, Query, SynthHost,
};

names! {
    N_EXPONENTIATION_THRESHOLD = "exponentiation.threshold";
    N_SHIFT_LEFT_THRESHOLD = "shiftLeft.threshold";
}

names! {
    N_TC = "_tc";
    N_SLEAN_TR = "_slean_tr";
}

/// The question's type class resolution state the engine reads through [`SynthHost`].
pub(crate) struct SynthState {
    canon: bool,
    env: lean_types::lean::environment::LeanEnvironment,
    erased: Obj,
    exporting: bool,
    globals: DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
    memo: SynthMemo,
    steps: u64,
    /// The thread's heartbeats where the last step that the running search took began.
    step_began: u64,
    /// `synthInstance.maxHeartbeats` (times 1000; 0: no limit).
    max_heartbeats: u64,
    /// `synthInstance.maxSize`: a nested resolution's maximum answer size.
    max_size: Natural,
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
    /// its address is the answers' identity), with the erased set; and the step that asked: a step
    /// that lists what it asks (spec 027 FR75) asks itself.
    exported_env: Option<(Obj, u64)>,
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
    state static KEPT_TIERS: std::cell::RefCell<Option<Kept<Box<LeanTiers>>>> = std::cell::RefCell::new(None);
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
            .map(Natural::from)
            .collect::<Vec<Natural>>()
            .into(),
    }
}

fn state<'c>(chk: &'c mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> &'c mut SynthState {
    chk.ctx
        .synth
        .as_mut()
        .expect("a type class resolution question")
}

/// `mctx.getDecl m` of a metavariable that nobody declared: Lean's `panic!` is reported, and it goes on with the default.
pub(super) fn undeclared(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
) -> Option<lean_types::lean::metavar_context::MetavarDecl> {
    let TExprView::MVar(n) = chk.st.expr_view(m) else {
        return None;
    };
    let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
    let mctx = chk.ctx.dec.mctx.clone()?;
    chk.ctx.undeclared_met += 1;
    Some(crate::data::vocab::metavar_context::get_decl(&mctx, &id))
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

    fn query_starts(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        state(chk).lean.asked = true;
        std::mem::replace(&mut chk.ctx.is_recording, true)
    }

    fn query_ends(chk: &mut slean_meta_arena::Checker<'_, Self>, recorded: bool) {
        chk.ctx.is_recording = recorded;
    }

    fn check_system(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<()> {
        // `SynthInstance.checkSystem` (spec 023 FR39), its heartbeats charged natively.
        let s = state(chk);
        s.steps += 1;
        let max = s.max_heartbeats;
        let stop = if chk.ctx.interrupted() {
            slean_meta_arena::DefEqStop::Interrupted
        } else if chk.ctx.heartbeats_past(max) {
            slean_meta_arena::DefEqStop::SynthHeartbeats
        } else {
            // (Not where the search ends here: that step isn't taken, and the one before it was the last.)
            state(chk).step_began = slean_leanobj::abi::heartbeats();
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
        let start = slean_leanobj::abi::heartbeats();
        let outer = std::mem::replace(&mut chk.ctx.init_heartbeats, start);
        let step = std::mem::replace(&mut state(chk).step_began, start);
        let r = k(chk);
        chk.ctx.init_heartbeats = outer;
        let s = state(chk);
        let (began, max) = (std::mem::replace(&mut s.step_began, step), s.max_heartbeats);
        // Lean counts more for the same steps, so its search may have ended at its limit before the last step of this one, whose
        // length nothing bounds but the elaboration's limit. That step isn't held against the elaboration, however it ended: the
        // search has taken its limit and no more. But where the step began long before the limit, Lean's search is in it, too, and
        // there the elaboration ends. (An eighth: of 36,377 searches on Mathlib none took 8 times as much in Lean, the most 7.8.)
        if max != 0 && began.saturating_sub(start) >= max / 8 {
            let most = start.saturating_add(max).saturating_add(1);
            slean_leanobj::abi::set_heartbeats(slean_leanobj::abi::heartbeats().min(most));
        }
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
        let (env, step) = (s.env.as_obj().clone(), slean_base::step::now());
        let same = |(of, by): &(Obj, u64)| of.ptr_eq(&env) && (step == 0 || *by == step);
        let kept = if s.exporting {
            let same = s.memo.exported_env.as_ref().is_some_and(same);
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
            if !s.memo.exported_env.as_ref().is_some_and(same) {
                s.memo.hidden_exported.clear();
                s.memo.exported_env = Some((env.clone(), step));
            }
            s.memo.hidden_exported.insert(name, h);
        } else {
            s.memo.hidden.insert(name, h);
        }
        h
    }

    fn search_threw(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        goal: ExprId,
        e: Box<slean_meta_arena::Stop>,
    ) -> Box<slean_meta_arena::Stop> {
        // No limit pending: the search ended stuck, or with an exception that is no runtime one
        // (the innermost search's error among them).
        let limit = chk.ctx.defeq_stop.get().filter(|stop| stop.is_runtime());
        let Some(limit) = limit else {
            return e;
        };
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
        if let Some(d) = chk.ctx.arena.decl(m) {
            return (d.depth == chk.ctx.arena.depth).then_some((d.ty, d.user_name));
        }
        let d = undeclared(chk, m)?;
        (Natural::from(d.depth()) == chk.ctx.arena.depth).then(|| {
            let ty = chk.ctx.dec.expr(&mut chk.st, d.r#type().as_obj());
            (ty, chk.ctx.dec.name(&mut chk.st, d.user_name().as_obj()))
        })
    }

    fn undeclared_met(chk: &slean_meta_arena::Checker<'_, Self>) -> u32 {
        chk.ctx.undeclared_met
    }

    fn out_level_param_positions(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Vec<Cut>> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let pos = crate::env::class::get_out_level_param_positions_q(chk.ctx.env.clone(), &n);
        pos.get().map(|a| a.iter().map(Nat::cut).collect())
    }

    fn max_result_size(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Natural {
        state(chk).max_size.clone()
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

    fn lasts(slot: &Slot) -> Lasts {
        // (the entry for the type alone outlives the declaration that made it)
        match (&slot.raw, &slot.shared) {
            (_, Some(_)) => Lasts::Always,
            (Some(_), None) => Lasts::WithItsVariables,
            (None, None) => Lasts::Never,
        }
    }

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
            Some(depth) => depth.clone(),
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
    let mut mvars = Vec::with_capacity(a.mvars.len());
    for &mv in &a.mvars {
        mvars.push(encode(chk, mv)?);
    }
    let expr = encode(chk, a.expr)?;
    Some(Some(
        lean_types::lean::meta::basic::AbstractMVarsResult::mk(
            lean_obj::LArray::from_vec(params),
            lean_obj::LArray::from_vec(mvars),
            expr,
        ),
    ))
}

/// The exception of a type class search that a limit ended (`SynthInstance.main`'s handler), which Meta throws after the
/// question (spec 023 FR106).
#[derive(Clone)]
pub(crate) struct SearchError {
    limit: slean_meta_arena::DefEqStop,
    goal: EngineTerm,
}

impl SearchError {
    pub(super) fn throw<T>(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<T> {
        use crate::meta::imports as lean;
        let SearchError { limit, goal } = self;
        goal.within(m, |m, goal| {
            let limit = |m: &mut MetaM<'_>| {
                super::throw_stop(m, limit)?;
                unreachable!("a limit's exception")
            };
            lean_obj::except::try_catch_runtime(m, limit, |m, ex| {
                let msg = crate::m!(
                    "failed to synthesize",
                    crate::core::rt::message::indent_expr(&goal),
                    "\n",
                    crate::core::rt::imports::exception_to_message_data(ex),
                    lean::use_diagnostic_msg()
                );
                lean::throw_error_meta(m, msg)
            })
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
#[derive(Clone)]
pub(crate) struct EngineTerm {
    e: Expr,
    /// The free variables (id, name, type), each after those its type mentions.
    locals: Vec<(lean_types::lean::expr::FVarId, Name, Expr)>,
    mvars: Vec<TraceMVar>,
    lmvars: Vec<(lean_types::lean::level::LevelMVarId, lean_obj::Nat)>,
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
                    let name = chk.ctx.name_obj(&chk.st, d.name);
                    self.locals.push((trace_fvar_id(chk, i), name, ty));
                }
            }
            TExprView::MVar(n) => {
                if let Some(made) = chk.ctx.arena.made(e).cloned() {
                    self.declare(chk, made.ty, memo, seen);
                    self.mvars.push(TraceMVar::of(chk, &made, n, memo));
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
                if let Some((_, number)) = made.iter().find(|(m, _)| *m == l) {
                    let id = chk.ctx.name_obj(&chk.st, n);
                    let id = lean_types::lean::level::LevelMVarId::mk(id);
                    if !self.lmvars.iter().any(|(known, _)| *known == id) {
                        self.lmvars.push((id, number.into()));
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
        for (id, name, ty) in self.locals {
            lctx = crate::data::vocab::local_context::mk_local_decl(
                lctx,
                id,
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

    /// The same in a new `Meta.State` under the options `opts`: nothing was searched for there but what the environment knows.
    pub(super) fn new(opts: &lean_types::lean::data::options::Options) -> Self {
        Self {
            transient: crate::meta::basic_state::empty_synth_instance_cache(),
            synth_pending_depth: lean_obj::Nat::small(0),
            option_flags: crate::env::core_m::option_flags_of_options(opts),
            tracing: false,
            exporting: false,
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
}

impl SynthSeed {
    /// For a question under the options `opts`, with Meta's cache as it finds it.
    pub(super) fn new(
        opts: &lean_types::lean::data::options::Options,
        cache: LazyLeanTiers,
    ) -> Box<SynthSeed> {
        Box::new(SynthSeed {
            opts: synth_options(opts),
            lean: None,
            lazy_lean: Some(cache),
        })
    }

    /// The question goes on in the environment `env`, which code of Lean's it called left: Meta's
    /// entries are checked against it from here on, as `findCachedResult?` checks them against the
    /// current one.
    pub(super) fn set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        if let Some(l) = self.lean.as_mut() {
            l.env = env;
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
        let found =
            super::looked_up(|| cache::find_entry(&self.transient, &self.env, &self.opts, key))?;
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
        KEPT_TIERS.with_fresh(|k| *k.borrow_mut() = Some(Kept::new(self)));
    }

    /// [`LeanTiers::flush`] of what [`LeanTiers::keep`] kept, if anything.
    pub(crate) fn flush_kept(m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        let kept = KEPT_TIERS.with_fresh(|k| k.borrow_mut().take());
        match kept.and_then(Kept::into_held) {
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
                cache::insert_persistent(m, &e);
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
#[derive(Clone)]
pub(crate) struct SynthOptions {
    pub(crate) canon: bool,
    pub(crate) max_size: Natural,
    pub(crate) max_heartbeats: u64,
    /// `debug.synthInstance.checkCacheHits`
    checks_hits: bool,
}

/// The resolution options under `opts` (kept for the last options object: a question reads them
/// each time).
pub(crate) fn synth_options(opts: &lean_types::lean::data::options::Options) -> SynthOptions {
    slean_base::session_cache! {
        static LAST: std::cell::RefCell<Option<(Obj, SynthOptions)>> =
            const { std::cell::RefCell::new(None) };
    }
    if let Some(r) = LAST.with_fresh(|l| {
        l.borrow()
            .as_ref()
            .filter(|(o, _)| o.ptr_eq(opts.as_obj()))
            .map(|(_, r)| r.clone())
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
        max_size: (&max_size).into(),
        max_heartbeats: hb.saturating_u64(),
    };
    LAST.with_fresh(|l| *l.borrow_mut() = Some((opts.as_obj().clone(), r.clone())));
    r
}

/// `synthPendingImp m` in a question other than a resolution ([`resolution`]).
pub(super) fn synth_pending_outside(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
) -> slean_meta_arena::R<bool> {
    resolution(chk, |chk| slean_meta_arena::synth::synth_pending(chk, m))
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
        slean_meta_arena::synth::try_synth_instance(chk, ty)
    })
}

/// `synthInstanceCore? ty maxResultSize?`, asked by Meta itself.
pub(super) fn synth_instance_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
    max_result_size: Option<Natural>,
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
) -> slean_meta_arena::R<Vec<(ExprId, std::rc::Rc<[Natural]>)>> {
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
        step_began: 0,
        max_heartbeats: seed.opts.max_heartbeats,
        max_size: seed.opts.max_size.clone(),
        // Meta's cache, its entries kept across the question's resolutions.
        lean,
        checks_hits: seed.opts.checks_hits,
    }));
    let r = k(chk);
    if let Some(s) = chk.ctx.synth.take() {
        seed.lean = Some(s.lean);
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

/// `withFreshCache` begins in a run of `simp`, which has `Meta`'s cache of resolutions from its start: nothing is in the transient one.
/// (The environment's, its persistent tier, is no part of `Meta.Cache`.) What was there, and how many entries wait for `Meta`.
pub(super) fn begin_fresh(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> (crate::meta::synth_instance::cache::Cache, usize) {
    let l = pending_tiers(chk).expect("a run of `simp`");
    let nothing = crate::meta::basic_state::empty_synth_instance_cache();
    (
        std::mem::replace(&mut l.transient, nothing),
        l.pending.len(),
    )
}

/// `withFreshCache` ends, which began with these: of what was filed since, only the environment keeps what it got.
pub(super) fn end_fresh(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    (before, waiting): (crate::meta::synth_instance::cache::Cache, usize),
) {
    let l = pending_tiers(chk).expect("a run of `simp`");
    l.transient = before;
    for (entry, tier) in l.pending.split_off(waiting) {
        if tier != Tier::Transient {
            l.insert(entry, Tier::Persistent);
        }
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
    /// Its raw key.
    raw: Option<SynthInstanceCacheKey>,
    /// Its type alone: the key, and the normalization of its variables, which the local instances the
    /// answer rests on extend. A query without metavariables' only.
    shared: Option<(SynthInstanceCacheKey, NormSt)>,
}

/// The local instances `insts`, as Meta's.
fn encode_local_insts(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    insts: &[(NameId, ExprId)],
) -> Option<lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>> {
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
    let insts = insts.iter().map(|&(c, f)| {
        let f = encode(chk, f)?;
        Some(LocalInstance::mk(chk.ctx.name_obj(&chk.st, c), f))
    });
    Some(lean_obj::LArray::from_vec(insts.collect::<Option<_>>()?))
}

/// The terms `es`, as Meta's.
fn encode_exprs(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    es: &[ExprId],
) -> Option<lean_obj::LArray<Expr>> {
    let es = es.iter().map(|&e| encode(chk, e));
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
    let pending_depth = chk.ctx.pending.for_lean(q.synth_pending_depth());
    k.with_type(ty)
        .with_synth_pending_depth(pending_depth)
        .with_max_result_size(q.max_result_size().into())
}

/// `synthInstanceCore?`'s `rawKey`, in which a variable that the engine opened has the name that Meta's has. The local instances are
/// those of where the engine stands (a pending metavariable's are its declaration's, not the question's: `synthPending`
/// resolves under `withLCtx mvarDecl.lctx mvarDecl.localInstances`). (None for a term that Lean has no object for.)
fn raw_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
) -> Option<SynthInstanceCacheKey> {
    use lean_types::lean::meta::basic::SynthInstanceCacheKeyApi as _;
    // (Lean has the type and the instances as they are here.)
    let _off = super::OffTheCount::from_here();
    let ty = arena_codec::encode_own_key(chk, q.key())?;
    let insts = encode_local_insts(chk, q.local_insts())?;
    Some(key_of(chk, q, ty).with_local_insts(insts))
}

/// `synthInstanceCore?`'s `baseKey?` and `typeSt?`: a query without metavariables by its type alone,
/// and the normalization of its variables (computed on the arena: the search's own variables are named by
/// position like the question's).
fn shared_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    q: &Query,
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
    let ty = encode(chk, base.norm_type);
    let types = encode_exprs(chk, &base.types);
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
                        encode_local_insts(chk, &n.canon_local_insts)?,
                        encode_exprs(chk, &n.types)?,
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
    let raw = raw_key(chk, q);
    if let Some(e) = raw.as_ref().and_then(|k| state(chk).lean.find(k)) {
        return Ok(Ok(decode_entry_answer(chk, &e, &[])));
    }
    // A query found under the key as it is isn't normalized.
    let shared = shared_key(chk, q)?;
    let hit = match &shared {
        Some((k, st)) => find_relevant(chk, k, st, q)?,
        None => None,
    };
    // (That's new in Lean, too, where all of it counts. Here only the list of instances does.)
    let Some((e, xs)) = hit else {
        return Ok(Err(Slot { raw, shared }));
    };
    // (it's the answer as it stands there)
    if let (Some(raw), Some(names)) = (raw, encode_exprs(chk, &xs)) {
        let r = e.result_q().get().map(|r| {
            r.clone()
                .with_expr(crate::meta::imports::expr_instantiate_rev(r.expr(), &names))
        });
        let r = lean_types::Option::from_option(r);
        let entry = SynthInstanceCacheEntry::mk(e.deps().clone(), r);
        let filed = NewEntry::Raw(raw, entry.clone());
        state(chk).lean.insert(filed, Tier::Transient);
        return Ok(Ok(decode_entry_answer(chk, &entry, &[])));
    }
    Ok(Ok(decode_entry_answer(chk, &e, &xs)))
}

/// What an entry of Meta's cache answers, with what it rests on: decoded where the engine is, then instantiated with the
/// closure's variables `xs` where its result is abstracted over them.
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
        let expr = super::simp_native::foreign::under_binders(chk, r.expr());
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
        // (The answer to the query is the object that the cache has: `Sym`'s tables go by the address. One with a variable
        // that the engine opened is no object of its term: another question gives that number to another variable.)
        if let (Some(a), Some(v)) = (&a.value, &r)
            && !chk.st.expr(a.expr).has_own_fvar()
        {
            use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
            chk.ctx.dec.record_rev(a.expr, v.expr().as_obj());
        }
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
        let canon = encode_local_insts(chk, &n.canon_local_insts);
        let types = encode_exprs(chk, &n.types);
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
// What the engine's own variables and metavariables are in a message ([`super::traced`]).

/// The variable `i` that the engine opened: with the name that `Meta`'s has. Where it took none for it, since nobody was to
/// see what it did there, one of its own.
pub(super) fn trace_fvar_id(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    i: u32,
) -> lean_types::lean::expr::FVarId {
    let name = taken_fvar_name(chk, i).unwrap_or_else(|| own_fvar_name(i));
    lean_types::lean::expr::FVarId::mk(name)
}

/// The name that the engine took from `Meta`'s generator for its variable `i`.
pub(super) fn taken_fvar_name(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    i: u32,
) -> Option<Name> {
    use slean_meta_arena::ArenaCtx as _;
    let idx = chk.ctx.mctx().fvar_ngen.get(&i)?;
    let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
    Some(Name::num(prefix, idx.into()))
}

/// The name of the engine's variable `i` where it took none: one that instance search opened has a name of its own.
pub(super) fn own_fvar_name(i: u32) -> Name {
    use slean_meta_arena::synth::TC_FVAR;
    let (prefix, i) = match i & FOREIGN_FVAR == 0 && i & TC_FVAR != 0 {
        true => (N_TC.get(), i & !TC_FVAR),
        false => (N_SLEAN_TR.get(), i),
    };
    Name::num(prefix.clone(), lean_obj::Nat::from_u64(i.into()))
}

/// A metavariable the engine made, as a message shows it.
#[derive(Clone)]
pub(super) struct TraceMVar {
    id: lean_types::lean::expr::MVarId,
    index: lean_obj::Nat,
    ty: Expr,
    user_name: Name,
    /// Its place among those that there were ([`slean_meta_arena::Made`]).
    pub(super) place: usize,
}

impl TraceMVar {
    /// `made`, named `n`.
    fn of(
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        made: &slean_meta_arena::Made,
        n: NameId,
        memo: &mut FxHashMap<ExprId, Expr>,
    ) -> TraceMVar {
        use lean_types::lean::expr::MVarIdApi as _;
        TraceMVar {
            id: lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            index: (&made.index).into(),
            ty: encode_trace_expr(chk, made.ty, memo),
            user_name: chk.ctx.name_obj(&chk.st, made.user_name),
            place: made.place,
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
    let made = made.filter_map(|made| match chk.st.expr_view(made.term) {
        TExprView::MVar(n) => Some(TraceMVar::of(chk, made, n, &mut memo)),
        _ => None,
    });
    made.collect()
}

/// The universe metavariables that a traced native run made, with their numbers.
pub(super) fn encode_trace_lmvars(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Vec<(lean_types::lean::level::LevelMVarId, lean_obj::Nat)> {
    use lean_types::lean::level::LevelMVarIdApi as _;
    let made = chk.ctx.arena.created_level_indices().iter();
    let known = made.filter_map(|(l, number)| match chk.st.level_view(*l) {
        TLevelView::MVar(n) => Some((
            lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            number.into(),
        )),
        _ => None,
    });
    known.collect()
}

/// Meta's metavariable context with the metavariables a traced native run made declared (at the
/// current local context), for its messages.
pub(super) fn trace_mctx(
    m: &mut MetaM<'_>,
    trace_mvars: Vec<TraceMVar>,
    trace_lmvars: Vec<(lean_types::lean::level::LevelMVarId, lean_obj::Nat)>,
) -> lean_types::lean::metavar_context::MetavarContext {
    let mctx = m.mctx();
    m.with_mctx(mctx, |m| {
        for x in trace_mvars {
            declare_mvar(m, x);
        }
        declare_lmvars(m, trace_lmvars);
        m.mctx()
    })
}

/// Declares a metavariable that the engine made, at the current local context, if it isn't there yet.
pub(super) fn declare_mvar(m: &mut MetaM<'_>, x: TraceMVar) {
    use crate::data::vocab::metavar_context::{add_expr_mvar_decl, find_decl_q};
    let (lctx, insts) = (m.lctx().clone(), m.local_instances().clone());
    m.modify_mctx(|mctx| {
        if find_decl_q(&mctx, &x.id).get().is_some() {
            return mctx;
        }
        add_expr_mvar_decl(
            mctx.with_mvar_counter(x.index),
            x.id,
            x.user_name,
            lctx,
            insts,
            x.ty,
            lean_types::lean::metavar_context::MetavarKind::Natural,
            lean_obj::Nat::small(0),
        )
    });
}

/// Declares the universe metavariables that the engine made, with their numbers.
pub(super) fn declare_lmvars(
    m: &mut MetaM<'_>,
    made: Vec<(lean_types::lean::level::LevelMVarId, lean_obj::Nat)>,
) {
    use crate::data::vocab::metavar_context::{add_level_mvar_decl, find_level_index_q};
    for (id, idx) in made {
        m.modify_mctx(|mctx| match find_level_index_q(&mctx, &id).get() {
            Some(_) => mctx,
            None => {
                let mctx = mctx.with_lmvar_counter(idx);
                add_level_mvar_decl(mctx, id)
            }
        });
    }
}

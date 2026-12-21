//! Native type class resolution (spec 023 FR83): each outermost `SynthInstance.main` (the new
//! metavariable context depth already entered) is answered by slean-meta-arena's `synth` engine.
//! The question is decoded into the thread's persistent overlay (the context before the search,
//! its unassigned metavariables, the local instances, the name generator), the engine runs, and
//! its answer (`AbstractMVarsResult`) is encoded back, the name generator advanced past the names
//! it took. Where it declines, Lean's search answers. With `SLEAN_DEBUG=synth-shadow`, Lean's
//! search answers every question and the native answer is compared with it (counts at exit);
//! `SLEAN_DEBUG=synth-shadow-steps` adds the engine's steps to the differing samples.

use super::*;
use lean_types::compat::{CompatTrieView as ObjTrieView, discr_trie_force, discr_trie_view};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key as ObjKey, KeyView, Trie};
use slean_meta_arena::discr::{Key, LitKey, TrieSource, TrieView};
use slean_meta_arena::synth::{AbstractResult, InstanceEntry, SynthHost};

crate::static_name! {
    N_EXPONENTIATION_THRESHOLD = "exponentiation.threshold";
}

/// Heartbeats charged per term the native search makes (spec 001 FR5's heuristic): Lean's search
/// allocates about 9 heartbeats per term the native one makes (Mathlib's Order/Field/Basic: 6.1M
/// heartbeats, 690K terms), and charging less than half of it keeps a search's count below Lean's
/// while a runaway one, whose terms grow, still meets `synthInstance.maxHeartbeats` in step.
const HEARTBEATS_PER_TERM: u64 = 4;

/// Heartbeats charged per step besides those for its terms: a search whose terms are all shared
/// (e.g. an infinite typeclass loop like `tcloop.lean`) meets `synthInstance.maxHeartbeats`
/// natively in linear time without needing an Obj fallback (spec 023 FR39, spec 001 FR5).
const HEARTBEATS_PER_STEP: u64 = 500;

crate::static_name! {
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
    TR_IS_LEVEL_DEF_EQ = "Meta.isLevelDefEq";
    TR_IS_LEVEL_DEF_EQ_STEP = "Meta.isLevelDefEq.step";
    TR_IS_LEVEL_DEF_EQ_STUCK = "Meta.isLevelDefEq.stuck";
    TR_PRINT_TRANSPARENCY = "trace.Meta.isDefEq.printTransparency";
    TR_PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
    N_TC = "_tc";
    N_SLEAN_TR = "_slean_tr";
}

/// The question's type class resolution state the engine reads through [`SynthHost`].
pub(crate) struct SynthState {
    pub(super) local_insts: Vec<(NameId, ExprId)>,
    scope: std::rc::Rc<[u32]>,
    pub(super) user_names: FxHashMap<ExprId, NameId>,
    canon: bool,
    env: lean_types::lean::environment::LeanEnvironment,
    erased: Obj,
    exporting: bool,
    globals: DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
    tree: Option<InstTree>,
    steps: u64,
    /// The heartbeat count when the search started, and `synthInstance.maxHeartbeats` (times
    /// 1000; 0: no limit).
    heartbeats_start: u64,
    max_heartbeats: u64,
    /// The elaboration's cancellation token (`Core.checkInterrupted`).
    cancel: Option<lean_types::init::system::cancel_token::CancelToken>,
    /// The overlay's terms at the last step (the terms made since are charged).
    terms: usize,
    /// `synthInstance.maxSize`: a nested resolution's maximum answer size.
    max_size: usize,
    /// The nested resolutions' answers whose keys have metavariables (this resolution's only).
    nested_open: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, u8),
    >,
    /// The nested resolutions' answers whose keys mention the engine's own variables
    /// ([`slean_meta_arena::synth::NestedTier::Telescope`]), from [`SynthSeed::nested_telescope`]
    /// and back: kept across the question's resolutions.
    nested_telescope: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, u8),
    >,
    /// The keys this question added to the kept nested answers ([`SynthHost::nested_insert`]).
    nested_new: Vec<slean_meta_arena::synth::NestedKey>,
    /// Meta's resolution cache as the question found it, for its nested queries
    /// ([`SynthHost::lean_cache_find`]), and what it gets with the question's answer; `None` for a
    /// resolution inside another question ([`synth_pending_outside`]).
    pub(super) lean: Option<Box<LeanTiers>>,
    /// Whether `diagnostics` is enabled (record tried global instance declarations).
    diag: bool,
    /// Global instance names tried during this query (flushed to `Meta.recordInstance`).
    diag_instances: Vec<NameId>,
    /// Whether `trace.Meta.synthInstance*` event recording is enabled for this query.
    tracing: bool,
    /// Whether `trace.Meta.isDefEq*` / `trace.Meta.isLevelDefEq*` recording is enabled.
    pub(super) defeq_tracing: bool,
    /// Recorded chronological `SynthInstance` / `isDefEq` / `isLevelDefEq` trace events.
    pub(super) trace: Vec<slean_meta_arena::trace::ArenaTraceEvent>,
    /// Why `check_system` stopped the search (`maxHeartbeats`, `Core.maxHeartbeats`, or cancel).
    stop: Option<SynthStop>,
    /// The first type `getInstances` was asked for that is not a class ([`SynthHost::not_a_class`]).
    not_a_class: Option<ExprId>,
}

/// Meta's resolution cache for a question's nested queries (`findCachedResult?`, `cacheResult`):
/// its transient tier when the question started and its persistent tier (the environment's), the
/// key components the question fixes, and the entries its nested queries add.
pub(crate) struct LeanTiers {
    /// The transient tier, with the entries this question added.
    transient: crate::meta::synth_instance::cache::Cache,
    /// The environment: its persistent tier, and the stamps of the entries' dependencies.
    env: lean_types::lean::environment::LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    /// The question's raw key: the local instances, option flags, tracing and exporting of its
    /// nested queries' keys.
    base_key: lean_types::lean::meta::basic::SynthInstanceCacheKey,
    /// The queries the cache did not hold whose searches run, innermost last (a query's search makes
    /// queries of its own): each one's key, its raw cache key (where Meta could name its variables)
    /// and its normalized cache key with the closure's variables, for its answer
    /// ([`SynthHost::lean_cache_add`]).
    missed: Missed<(
        Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
        Option<(
            lean_types::lean::meta::basic::SynthInstanceCacheKey,
            Vec<ExprId>,
        )>,
        slean_meta_arena::synth::PreprocessKind,
    )>,
    /// What Meta's cache gets with the question's answer, in order (`insertCacheEntry key entry
    /// persist`).
    pending: Vec<(
        lean_types::lean::meta::basic::SynthInstanceCacheKey,
        lean_types::lean::meta::basic::SynthInstanceCacheEntry,
        bool,
    )>,
    /// The options the entries the question used recorded, beyond the engine's reads.
    extra_reads: Vec<Name>,
}

/// The instance index's tree, its root decoded once per question, its nodes on request.
pub(crate) struct InstTree {
    /// Lean's tree: the root map is searched with the key encoded (Lean's hash map), decoded
    /// whole only for a star query.
    d: DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
    unknown_fvars: u32,
    /// What earlier questions on this arena decoded of the same tree.
    memo: SynthMemo,
}

/// The instance tree as decoded on the thread's arena, kept across questions while the arena
/// (its names) and the tree object stay the same: decoded nodes by object, root lookups by key,
/// and which instances are hidden (erased).
#[derive(Default)]
pub(crate) struct SynthMemo {
    /// The tree's root map object (kept alive: its address is the memo's identity).
    tree: Option<Obj>,
    nodes: FxHashMap<usize, (Obj, std::rc::Rc<TrieView<Obj, InstanceEntry>>)>,
    /// The children of the nodes with many, by key (by the node's address).
    child_index: FxHashMap<usize, FxHashMap<Key, usize>>,
    roots: FxHashMap<Key, Option<Obj>>,
    root_all: Option<Vec<(Key, Obj)>>,
    /// `getUnify`'s candidates by [`unify_key`] (they depend on the key, the tree and the
    /// unfolding decisions recorded with them).
    unify: FxHashMap<ExprId, UnifyEntry>,
    /// The erased-instances set object the hidden answers are for.
    erased: Option<Obj>,
    hidden: FxHashMap<NameId, bool>,
    /// Exporting, which instances the exported environment `exported_env` hides too (kept alive:
    /// its address is the answers' identity), with the erased set.
    exported_env: Option<Obj>,
    hidden_exported: FxHashMap<NameId, bool>,
    /// `getInstances`' global candidates by [`unify_key`], with the environment in which
    /// they last held ([`SynthHost::instances_memo_get`]).
    instances: slean_meta_arena::FxHashMap<
        ExprId,
        (std::rc::Rc<[slean_meta_arena::synth::GlobalInstance]>, Obj),
    >,
    /// The nested resolutions' answers ([`SynthHost::nested_cache`]) while `nested_stamp` holds
    /// (by address): kept across questions, as Meta's resolution cache keeps them.
    nested: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, u8),
    >,
    /// The environment's `trackedGen` and `declChangeLog` size (while they stay, no environment
    /// dependency of an answer changed: `validEnvDeps`), and the options the answers read that the
    /// keys do not hold (`canonInstances`, `maxSynthPendingDepth`), and whether the environment
    /// is exporting (which instances are visible, a key component of Lean's).
    nested_stamp: Option<(u64, u64, bool, u32, bool)>,
    /// Meta's resolution cache key of the last question answered here, which Meta's cache holds
    /// after it: a question whose Meta state does not hold it has another resolution cache (a new
    /// command's, which starts empty, an elaboration task's, which has its own copy, or one
    /// `Meta.modifyEnv` emptied), not the one these nested answers were kept with.
    pub(super) marker: Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
    /// The question ([`SynthSeed::id`]) whose resolutions last used these nested answers: its Meta
    /// state is the one they were kept with while it lasts, as Meta's cache keeps its answers
    /// across the question's resolutions (simp's discharges, each a resolution of its own: spec 023
    /// FR89).
    pub(super) question: Option<u64>,
}

impl SynthMemo {
    /// What holds for a question with the erased instances `erased` and the stamp `stamp`
    /// ([`SynthMemo::nested_stamp`]): hidden answers and `getInstances`' candidates stay while the
    /// erased set is the same, nested answers while the stamp is and the question's Meta state is the
    /// one they were kept with (`same_meta`: [`SynthMemo::marker`]).
    fn refresh(&mut self, erased: &Obj, stamp: (u64, u64, bool, u32, bool), same_meta: bool) {
        if self.erased.as_ref().map(|e| e.addr()) != Some(erased.addr()) {
            self.hidden.clear();
            self.hidden_exported.clear();
            self.instances.clear();
            self.erased = Some(erased.clone());
        }
        if self.nested_stamp != Some(stamp) || !same_meta {
            self.nested.clear();
            self.nested_stamp = Some(stamp);
        }
    }
}

/// [`SynthMemo::nested_stamp`] for a question in `chk`'s environment and options.
fn nested_stamp(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    canon: bool,
) -> (u64, u64, bool, u32, bool) {
    use slean_meta_arena::ArenaCtx as _;
    let env = &chk.ctx.env;
    (
        crate::env::environment::tracked_gen(env)
            .to_u64()
            .unwrap_or(u64::MAX),
        env.decl_change_log().size().to_u64().unwrap_or(u64::MAX),
        canon,
        chk.ctx.config().max_synth_pending_depth,
        env.is_exporting(),
    )
}

slean_base::session_cache! {
    /// What [`LeanTiers::keep`] kept for [`LeanTiers::flush_kept`]: its question's environment.
    /// spec 003 FR22: the bound session's (a question ending without a flush left it in a plain
    /// thread-local, its session's environment kept by an idle worker).
    static KEPT_TIERS: std::cell::RefCell<Option<Box<LeanTiers>>> = std::cell::RefCell::new(None);
}

pub(super) fn decode_key(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    k: &ObjKey,
    unknown_fvars: &mut u32,
) -> Key {
    match k.view() {
        KeyView::Const { a0, a1 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Const(n, a1.to_u64().unwrap_or(u64::MAX) as u32)
        }
        KeyView::Fvar { a0, a1 } => {
            let arity = a1.to_u64().unwrap_or(u64::MAX) as u32;
            let pos = chk
                .ctx
                .dec
                .fvar_objs
                .iter()
                .position(|o| <lean_types::lean::expr::FVarId as Value>::cast_ref(o) == a0);
            let id = match pos {
                Some(i) => chk.st.mk_fvar(FVarId(FOREIGN_FVAR | i as u32)),
                None => {
                    // A free variable the question does not have: a key no term of it gives.
                    *unknown_fvars += 1;
                    chk.st.mk_fvar(FVarId((1 << 29) | *unknown_fvars))
                }
            };
            Key::FVar(id, arity)
        }
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => {
                let v = match val.to_u64() {
                    Some(v) => slean_term::BigUint::from(v),
                    None => slean_term::BigUint::parse_bytes(val.to_string().as_bytes(), 10)
                        .unwrap_or_default(),
                };
                Key::Lit(LitKey::Nat(v))
            }
            lean_types::lean::expr::LiteralView::StrVal { val } => {
                Key::Lit(LitKey::Str(chk.st.intern_str(val.as_str())))
            }
        },
        KeyView::Star => Key::Star,
        KeyView::Other => Key::Other,
        KeyView::Arrow => Key::Arrow,
        KeyView::Proj { a0, a1, a2 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Proj(
                n,
                a1.to_u64().unwrap_or(u64::MAX) as u32,
                a2.to_u64().unwrap_or(u64::MAX) as u32,
            )
        }
    }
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
        priority: e.priority().to_u64().unwrap_or(u64::MAX) as u32,
        synth_order: e
            .synth_order()
            .iter()
            .map(|n| n.to_u64().unwrap_or(u64::MAX) as u32)
            .collect::<Vec<u32>>()
            .into(),
    }
}

impl InstTree {
    fn new(
        d: &DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
        mut memo: SynthMemo,
    ) -> InstTree {
        let root = d.as_obj().clone();
        if memo.tree.as_ref().map(|t| t.addr()) != Some(root.addr()) {
            memo.nodes.clear();
            memo.child_index.clear();
            memo.roots.clear();
            memo.unify.clear();
            memo.instances.clear();
            memo.root_all = None;
            memo.tree = Some(root);
        }
        InstTree {
            d: d.clone(),
            unknown_fvars: 0,
            memo,
        }
    }
}

/// Lean's key for `k` (`None` for a free variable the question did not decode: no root key
/// of Lean's tree is it).
pub(super) fn encode_key(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    k: &Key,
) -> Option<ObjKey> {
    use lean_types::lean::expr::{Literal, LiteralApi as _};
    use lean_types::lean::meta::discr_tree::types::KeyApi as _;
    let nat = |n: u32| lean_obj::Nat::small(n as usize);
    Some(match k {
        Key::Const(n, a) => ObjKey::r#const(chk.ctx.name_obj(&chk.st, *n), nat(*a)),
        Key::FVar(x, a) => {
            let TExprView::FVar(FVarId(i)) = chk.st.expr_view(*x) else {
                return None;
            };
            if i & FOREIGN_FVAR == 0 {
                return None;
            }
            let o = chk.ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize)?;
            ObjKey::fvar(
                <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone(),
                nat(*a),
            )
        }
        Key::Lit(LitKey::Nat(v)) => ObjKey::lit(Literal::nat_val(lean_obj::Nat::from_limbs(
            &v.to_u64_digits(),
        ))),
        Key::Lit(LitKey::Str(s)) => {
            ObjKey::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(*s))))
        }
        Key::Star => ObjKey::star(),
        Key::Other => ObjKey::other(),
        Key::Arrow => ObjKey::arrow(),
        Key::Proj(n, i, a) => ObjKey::proj(chk.ctx.name_obj(&chk.st, *n), nat(*i), nat(*a)),
    })
}

impl TrieSource<MetaCtx<'_>> for InstTree {
    type Node = Obj;
    type Value = InstanceEntry;

    fn root_find(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        k: &Key,
    ) -> Option<Obj> {
        if let Some(r) = self.memo.roots.get(k) {
            return r.clone();
        }
        let r =
            encode_key(chk, k).and_then(|ok| self.d.root().find(&ok).map(|c| c.as_obj().clone()));
        self.memo.roots.insert(k.clone(), r.clone());
        r
    }

    fn root_all(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ) -> Vec<(Key, Obj)> {
        if self.memo.root_all.is_none() {
            let mut entries: Vec<(ObjKey, Obj)> = Vec::new();
            self.d
                .root()
                .foldl((), |(), k, c| entries.push((k.clone(), c.as_obj().clone())));
            let mut unknown = self.unknown_fvars;
            let all = entries
                .into_iter()
                .map(|(k, c)| (decode_key(chk, &k, &mut unknown), c))
                .collect();
            self.unknown_fvars = unknown;
            self.memo.root_all = Some(all);
        }
        self.memo.root_all.clone().expect("decoded above")
    }

    fn view(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        n: &Obj,
    ) -> std::rc::Rc<TrieView<Obj, InstanceEntry>> {
        type T = Trie<lean_types::lean::meta::instances::InstanceEntry>;
        if let Some((_, v)) = self.memo.nodes.get(&n.addr()) {
            return v.clone();
        }
        let t = discr_trie_force(<T as Value>::cast_ref(n));
        let v = match discr_trie_view(&t) {
            ObjTrieView::Chain { key, child } => {
                let k = decode_key(chk, key, &mut self.unknown_fvars);
                TrieView::Chain(k, child.as_obj().clone())
            }
            ObjTrieView::Node { vs, children } => {
                let vs = vs.iter().map(|e| decode_entry(chk, e)).collect();
                let cs = children
                    .iter()
                    .map(|kc| {
                        let k = decode_key(chk, kc.fst(), &mut self.unknown_fvars);
                        (k, kc.snd().as_obj().clone())
                    })
                    .collect();
                TrieView::Node(vs, cs)
            }
        };
        let v = std::rc::Rc::new(v);
        self.memo.nodes.insert(n.addr(), (n.clone(), v.clone()));
        v
    }

    fn find_child(
        &mut self,
        _chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        n: &Obj,
        view: &TrieView<Obj, InstanceEntry>,
        k: &Key,
    ) -> Option<Obj> {
        let TrieView::Node(_, cs) = view else {
            return None;
        };
        if cs.len() <= 8 {
            return cs.iter().find(|(ck, _)| ck == k).map(|(_, c)| c.clone());
        }
        let index = self.memo.child_index.entry(n.addr()).or_insert_with(|| {
            cs.iter()
                .enumerate()
                .map(|(i, (ck, _))| (ck.clone(), i))
                .collect()
        });
        index.get(k).map(|&i| cs[i].1.clone())
    }
}

fn state<'c>(chk: &'c mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> &'c mut SynthState {
    chk.ctx
        .synth
        .as_mut()
        .expect("a type class resolution question")
}

impl SynthHost for MetaCtx<'_> {
    fn check_system(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_kernel::R<()> {
        // `SynthInstance.checkSystem` (spec 023 FR39): charges heartbeats natively and records
        // timeout / interruption in `s.stop` so `native_main` reports Lean's exact runtime error.
        let s = state(chk);
        s.steps += 1;
        let terms = chk.st.num_local_exprs();
        let s = state(chk);
        lean_obj::charge(
            HEARTBEATS_PER_STEP + HEARTBEATS_PER_TERM * terms.saturating_sub(s.terms) as u64,
        );
        s.terms = terms;
        if s.steps % 64 == 0
            && s.cancel
                .as_ref()
                .is_some_and(slean_init::system::init::system::cancel_token::is_set)
        {
            s.stop = Some(SynthStop::Interrupted);
            return slean_meta_arena::decline("synthInstance: interrupted");
        }
        if s.max_heartbeats != 0
            && slean_leanobj::abi::heartbeats().saturating_sub(s.heartbeats_start)
                > s.max_heartbeats
        {
            s.stop = Some(SynthStop::SynthHeartbeats);
            return slean_meta_arena::decline("synthInstance: maxHeartbeats");
        }

        // The elaboration's own limit (`Core.checkMaxHeartbeats`), which a resolution nested in a
        // long comparison meets too.
        if chk.ctx.past_heartbeat_limit() {
            state(chk).stop = Some(SynthStop::CoreHeartbeats);
            return slean_meta_arena::decline("synthInstance: the elaboration's maxHeartbeats");
        }
        Ok(())
    }

    fn canon_instances(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        state(chk).canon
    }

    fn instances_key(chk: &mut slean_meta_arena::Checker<'_, Self>, ty: ExprId) -> Option<ExprId> {
        unify_key(chk, ty)
    }

    fn global_instances(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
        key: Option<ExprId>,
    ) -> slean_kernel::R<Vec<InstanceEntry>> {
        let Some(mut tree) = state(chk).tree.take() else {
            // Nested resolution triggered during `get_unify` (e.g. smart unfolding's `synthPending`
            // on a match inside a type argument): run against a fresh `InstTree` handle over the
            // same global discrimination tree without aliasing the outer lookup's memo.
            let globals = state(chk).globals.clone();
            let mut tmp = InstTree::new(&globals, SynthMemo::default());
            return slean_meta_arena::discr::with_fresh_caches(|| {
                slean_meta_arena::discr::get_unify(chk, &mut tmp, ty)
            });
        };
        // Not kept exporting, as the instances' memo ([`SynthHost::instances_memo_get`]): the
        // exported environment lacks the module's private constants, whose lookup throws there.
        // Nor for a key with a `let` variable ([`mentions_let_fvar`]).
        let key = key.filter(|&k| !state(chk).exporting && !mentions_let_fvar(chk, k));
        let r = if let Some(k) = key
            && unify_holds(chk, &mut tree.memo, k)
        {
            Ok(tree.memo.unify[&k].result.clone())
        } else {
            // The unfolding decisions it rests on recorded (`UNFOLD_LOG`), the enclosing
            // recording put back when it returns or unwinds (spec 044 FR3).
            let recording = slean_base::scoped::replace(&UNFOLD_LOG, Some(Vec::new()));
            let r = if key.is_some() {
                slean_meta_arena::discr::with_fresh_caches(|| {
                    slean_meta_arena::discr::get_unify(chk, &mut tree, ty)
                })
            } else {
                slean_meta_arena::discr::get_unify(chk, &mut tree, ty)
            };
            let log = recording.finish().unwrap_or_default();
            if let Some(k) = key
                && let Ok(es) = &r
            {
                tree.memo.unify.insert(
                    k,
                    UnifyEntry {
                        result: es.clone(),
                        unfolds: log.into(),
                        env: chk.ctx.env.as_obj().clone(),
                    },
                );
            }
            r
        };
        state(chk).tree = Some(tree);
        r
    }

    fn instance_hidden(chk: &mut slean_meta_arena::Checker<'_, Self>, name: NameId) -> bool {
        // Erased instances, and exporting the ones the exported environment lacks: answers kept
        // with the erased set they are for, and exporting with the environment.
        let s = state(chk);
        let env = s.env.as_obj().clone();
        if let Some(t) = s.tree.as_ref() {
            let kept = if s.exporting {
                t.memo
                    .exported_env
                    .as_ref()
                    .filter(|e| e.ptr_eq(&env))
                    .and_then(|_| t.memo.hidden_exported.get(&name))
            } else {
                t.memo.hidden.get(&name)
            };
            if let Some(&h) = kept {
                return h;
            }
        }
        let n = chk.ctx.name_obj(&chk.st, name);
        let s = state(chk);
        let h = crate::meta::imports::name_set_contains(&s.erased, &n)
            || (s.exporting && !crate::meta::imports::environment_contains(&s.env, &n, true));
        if let Some(t) = s.tree.as_mut() {
            if s.exporting {
                if !t.memo.exported_env.as_ref().is_some_and(|e| e.ptr_eq(&env)) {
                    t.memo.hidden_exported.clear();
                    t.memo.exported_env = Some(env);
                }
                t.memo.hidden_exported.insert(name, h);
            } else {
                t.memo.hidden.insert(name, h);
            }
        }
        h
    }

    fn not_a_class(chk: &mut slean_meta_arena::Checker<'_, Self>, ty: ExprId) {
        if let Some(s) = chk.ctx.synth.as_mut() {
            s.not_a_class.get_or_insert(ty);
        }
    }

    fn scope(chk: &mut slean_meta_arena::Checker<'_, Self>) -> std::rc::Rc<[u32]> {
        state(chk).scope.clone()
    }

    fn set_scope(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        scope: std::rc::Rc<[u32]>,
    ) -> std::rc::Rc<[u32]> {
        std::mem::replace(&mut state(chk).scope, scope)
    }

    fn mvar_user_name(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId) -> NameId {
        chk.ctx.decode_mvar_self(&mut chk.st, m);
        state(chk)
            .user_names
            .get(&m)
            .copied()
            .unwrap_or(NameId::ANONYMOUS)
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

    fn instances_memo_get(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        key: ExprId,
    ) -> Option<std::rc::Rc<[slean_meta_arena::synth::GlobalInstance]>> {
        if state(chk).exporting || mentions_let_fvar(chk, key) {
            return None;
        }
        let mut tree = state(chk).tree.take()?;
        let r = tree.memo.instances.get(&key).cloned().filter(|(_, env)| {
            env.ptr_eq(chk.ctx.env.as_obj()) || unify_holds(chk, &mut tree.memo, key)
        });
        if r.is_some() {
            let env = chk.ctx.env.as_obj().clone();
            if let Some(e) = tree.memo.instances.get_mut(&key) {
                e.1 = env;
            }
        }
        state(chk).tree = Some(tree);
        r.map(|(v, _)| v)
    }

    fn instances_memo_put(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        key: ExprId,
        v: std::rc::Rc<[slean_meta_arena::synth::GlobalInstance]>,
    ) {
        if mentions_let_fvar(chk, key) {
            return;
        }
        let env = chk.ctx.env.as_obj().clone();
        let s = state(chk);
        if s.exporting {
            return;
        }
        if let Some(t) = s.tree.as_mut() {
            t.memo.instances.insert(key, (v, env));
        }
    }

    fn nested_ready(_chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        // `global_instances` already handles re-entrant `get_unify` calls while `state(chk).tree`
        // is temporarily taken out of `SynthState` (by querying a fresh `InstTree` handle over the
        // same global discrimination tree), and `nested_cache` falls back to `nested_open`
        // (fixes `FLT.Mathlib.RepresentationTheory.Homological.ContCohomology.CupProduct:198`).
        true
    }

    fn nested_insert(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        tier: slean_meta_arena::synth::NestedTier,
        key: slean_meta_arena::synth::NestedKey,
        v: (Option<AbstractResult>, u8),
    ) {
        use slean_meta_arena::synth::NestedTier;
        if tier == NestedTier::Closed && state(chk).tree.is_some() {
            state(chk).nested_new.push(key.clone());
        }
        Self::nested_cache(chk, tier).insert(key, v);
    }

    fn nested_cache<'c>(
        chk: &'c mut slean_meta_arena::Checker<'_, Self>,
        tier: slean_meta_arena::synth::NestedTier,
    ) -> &'c mut slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, u8),
    > {
        use slean_meta_arena::synth::NestedTier;
        let s = state(chk);
        match tier {
            NestedTier::Closed if s.tree.is_some() => {
                &mut s.tree.as_mut().expect("a tree").memo.nested
            }
            NestedTier::Telescope => &mut s.nested_telescope,
            _ => &mut s.nested_open,
        }
    }

    fn lean_cache_find(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        key: ExprId,
        kind: slean_meta_arena::synth::PreprocessKind,
    ) -> slean_kernel::R<Option<(Option<AbstractResult>, u8)>> {
        Ok(lean_cache_find(chk, key, kind))
    }

    fn lean_cache_add(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        key: ExprId,
        r: &Option<AbstractResult>,
        reads: u8,
    ) {
        lean_cache_add(chk, key, r, reads);
    }

    fn level_mvar_at_depth(chk: &mut slean_meta_arena::Checker<'_, Self>, l: LevelId) -> bool {
        chk.ctx.decode_level_mvar_self(&mut chk.st, l);
        chk.ctx.arena.level_depth(l) == chk.ctx.arena.depth
    }

    fn record_instance(chk: &mut slean_meta_arena::Checker<'_, Self>, name: NameId) {
        if chk.ctx.diag_on {
            chk.ctx.diag_instances.borrow_mut().push(name);
        }
        let s = state(chk);
        if s.diag {
            s.diag_instances.push(name);
        }
    }

    fn tracing(chk: &slean_meta_arena::Checker<'_, Self>) -> bool {
        chk.ctx.synth_tracing || chk.ctx.synth.as_ref().is_some_and(|s| s.tracing)
    }

    fn trace_push(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::synth::SynthTraceEvent,
    ) -> usize {
        let v = if let Some(dt) = chk.ctx.defeq_trace.as_mut() {
            dt
        } else {
            &mut state(chk).trace
        };
        let idx = v.len();
        v.push(slean_meta_arena::trace::ArenaTraceEvent::Synth(ev));
        idx
    }

    fn trace_patch(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        idx: usize,
        f: impl FnOnce(&mut slean_meta_arena::synth::SynthTraceEvent),
    ) {
        let v = if let Some(dt) = chk.ctx.defeq_trace.as_mut() {
            dt
        } else {
            &mut state(chk).trace
        };
        if let Some(slean_meta_arena::trace::ArenaTraceEvent::Synth(ev)) = v.get_mut(idx) {
            f(ev);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Counts (`SLEAN_DEBUG=synth-native-stats`).

/// Whether the questions are counted (printed at exit).
fn stats_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("synth-native-stats"))
}

#[derive(Default)]
struct Counts {
    answered: u64,
    declined: u64,
    skipped: u64,
    decline_reasons: FxHashMap<String, u64>,
    /// The most steps a native search took.
    max_steps: u64,
}

static COUNTS: std::sync::Mutex<Option<Counts>> = std::sync::Mutex::new(None);

fn with_counts(f: impl FnOnce(&mut Counts)) {
    if !stats_enabled() {
        return;
    }
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let Some(c) = g.as_ref() else {
                return;
            };
            eprintln!(
                "synth-native: answered {}, declined {}, skipped {} (at most {} steps)",
                c.answered, c.declined, c.skipped, c.max_steps
            );
            let mut rs: Vec<_> = c.decline_reasons.iter().collect();
            rs.sort_by(|a, b| b.1.cmp(a.1));
            for (r, n) in rs.iter().take(15) {
                eprintln!("synth-native declined {n}: {r}");
            }
        })
    });
    let mut g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    f(g.get_or_insert_with(Counts::default))
}

/// Answers `SynthInstance.main ty maxResultSize` natively on `slean-meta-arena::synth`
/// (spec 023 FR36, FR39, FR83; spec 006 FR11 — the old Obj search engine is deleted).
pub(crate) fn native_main(
    m: &mut MetaM<'_>,
    lean_key: &lean_types::lean::meta::basic::SynthInstanceCacheKey,
    key_ty: &Expr,
    ty: &Expr,
    max_result_size: usize,
    before: lean_types::lean::metavar_context::MetavarContext,
    ngen_before: lean_types::init::meta_types::NameGenerator,
) -> crate::meta::imports::MetaResult<Native> {
    if !super::super::xdecl_census::on() {
        return native_main_inner(
            m,
            lean_key,
            key_ty,
            ty,
            max_result_size,
            before,
            ngen_before,
        );
    }
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let lctx = m.lctx().clone();
    let insts: Vec<Expr> = m
        .local_instances()
        .iter()
        .map(|li| li.fvar().clone())
        .collect();
    let mut exprs: Vec<&Expr> = vec![key_ty];
    exprs.extend(insts.iter());
    let depth = m.ctx().synth_pending_depth().to_small().unwrap_or(0) as u64;
    let (exact, shape, closed) = super::super::xdecl_census::keys(64, &exprs, depth, &lctx);
    let t = std::time::Instant::now();
    let r = native_main_inner(
        m,
        lean_key,
        key_ty,
        ty,
        max_result_size,
        before,
        ngen_before,
    );
    let env_id = m.inner().with_state(|s| s.env().as_obj().addr());
    super::super::xdecl_census::record_env(
        "synth",
        exact,
        shape,
        closed,
        t.elapsed().as_nanos() as u64,
        env_id,
    );
    r
}

fn native_main_inner(
    m: &mut MetaM<'_>,
    lean_key: &lean_types::lean::meta::basic::SynthInstanceCacheKey,
    key_ty: &Expr,
    ty: &Expr,
    max_result_size: usize,
    before: lean_types::lean::metavar_context::MetavarContext,
    ngen_before: lean_types::init::meta_types::NameGenerator,
) -> crate::meta::imports::MetaResult<Native> {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let opts = synth_options(&m.inner().options());
    let same_meta = {
        use slean_rt::containers::PersistentHashMapExt as _;
        let marker = super::top_synth_marker();
        marker.is_some_and(|k| m.with_state(|s| s.cache().synth_instance().contains(&k)))
    };
    let cancel = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.inner().ctx().to_cold().cancel_tk_q().get().cloned()
    };
    let (synth_tracing, defeq_tracing) = {
        use crate::core::rt::trace::is_tracing_enabled_for;
        use lean_types::lean::data::options::OptionsApi as _;
        if !m.inner().options().has_trace() {
            (false, false)
        } else {
            let synth_tr = is_tracing_enabled_for(m.inner(), TR_SYNTH.get())
                || is_tracing_enabled_for(m.inner(), TR_INSTANCES.get())
                || is_tracing_enabled_for(m.inner(), TR_APPLY.get())
                || is_tracing_enabled_for(m.inner(), TR_TRY_RESOLVE.get())
                || is_tracing_enabled_for(m.inner(), TR_ANSWER.get())
                || is_tracing_enabled_for(m.inner(), TR_NEW_ANSWER.get())
                || is_tracing_enabled_for(m.inner(), TR_UNUSED_ARGS.get())
                || is_tracing_enabled_for(m.inner(), TR_RESUME.get());
            let defeq_tr = is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_ON_FAILURE.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_DELTA.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_UNFOLD_L.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_UNFOLD_R.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_UNFOLD_LR.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_ASSIGN.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_TRANSPARENCY.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_STUCK.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_STUCK_MVAR.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_FO_APPROX.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_CONST_APPROX.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_HINT.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_LEVEL_DEF_EQ.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_LEVEL_DEF_EQ_STEP.get())
                || is_tracing_enabled_for(m.inner(), TR_IS_LEVEL_DEF_EQ_STUCK.get());
            (synth_tr, defeq_tr)
        }
    };
    let diag_on = m.inner().is_diagnostics_enabled();
    let ngen_after = m.inner().with_state(|s| s.ngen().idx().clone());
    let globals = crate::meta::imports::get_global_instances_index(m.inner_mut())?;
    let erased = crate::meta::imports::get_erased_instances(m.inner_mut())?;
    let env = m.env();
    let exporting = env.is_exporting();
    let kenv = m.inner().with_state(|s| {
        let base = s
            .env()
            .as_obj()
            .ctor()
            .expect("an environment")
            .field(0)
            .clone();
        base.ctor().expect("a visibility map").field(0).clone()
    });
    let kenv = slean_kernel_lean::environment::Environment::from_obj(kenv);
    let lctx = m.lctx().clone();
    // Warm `Persist` slot (up to 2 kept per thread, so re-entrant calls from native `simp`
    // closures reuse a warm arena + decoded `DiscrTree` instead of rebuilding from scratch).
    let mut persist = super::take_persist(&lctx);
    let Persist {
        arena,
        dec: pdec,
        session,
        imported,
        kept: kept_caches,
        synth_memo,
        meta_locals,
        spare_mctx,
        ..
    } = &mut *persist;
    let mut ctx = new_meta_ctx(m, pdec, spare_mctx);
    let lean_tiers = LeanTiers::of(m, lean_key.clone());
    // spec 001 DEC-9: promoted runs skip MetaTiers (which only mirrors Obj inferType/funInfo
    // caches to reproduce exact `Core.ngen` counts).
    ctx.meta_tiers = None;
    let local_insts: Vec<(Name, Expr)> = m
        .local_instances()
        .iter()
        .map(|li| (li.class_name().clone(), li.fvar().clone()))
        .collect();
    ctx.synth = Some(Box::new(SynthState {
        local_insts: Vec::new(),
        scope: Default::default(),
        user_names: FxHashMap::default(),
        canon: opts.canon,
        env: env.clone(),
        erased,
        exporting,
        globals: globals.clone(),
        tree: None,
        steps: 0,
        heartbeats_start: slean_leanobj::abi::heartbeats(),
        max_heartbeats: opts.max_heartbeats.unwrap_or(0),
        cancel,
        terms: 0,
        max_size: opts.max_size,
        nested_open: Default::default(),
        nested_telescope: Default::default(),
        nested_new: Vec::new(),
        lean: Some(lean_tiers),
        diag: diag_on,
        diag_instances: Vec::new(),
        tracing: synth_tracing,
        defeq_tracing,
        trace: Vec::new(),
        stop: None,
        not_a_class: None,
    }));
    let menv = crate::env::environment::set_recording_deps(ctx.env.clone(), false);
    let fallback = move |n: &Obj| -> Option<Obj> {
        crate::env::environment::find_meta(&menv, <Name as Value>::cast_ref(n), false)
            .map(|c| c.into_obj())
    };
    enum Out {
        Answered,
        Declined(String),
        Skipped,
    }
    let _locals_guard = super::guard_persist_locals(meta_locals);
    // The native answer, encoded (when promoted).
    let mut promoted: Option<Option<lean_types::lean::meta::basic::AbstractMVarsResult>> = None;
    let mut promoted_stuck = false;
    let mut promoted_stop: Option<SynthStop> = None;
    // `getInstances` threw `type class instance expected` on the question's own goal.
    let mut promoted_not_a_class = false;
    // The search met a constant the environment does not have (`getUnfoldableConst?` throws).
    let mut promoted_unknown_constant: Option<Name> = None;
    // The generator's index after the native search, where its answer stands (or it ended stuck).
    let mut native_ngen: Option<u64> = None;
    let mut too_big = false;
    let mut diag_names: Vec<Name> = Vec::new();
    let mut diag_unfolds: Vec<(Name, u64)> = Vec::new();
    let mut axiom_names: Vec<Name> = Vec::new();
    let mut trace_out: Vec<EncodedArenaTrace> = Vec::new();
    let mut trace_mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)> = Vec::new();
    let mut trace_lmvars: Vec<lean_types::lean::level::LevelMVarId> = Vec::new();
    let mut reads = 0u8;
    // What the native answer leaves in Meta's resolution cache, and the options its entries read.
    let mut lean_out: Option<Box<LeanTiers>> = None;
    let mut meta_out: Option<Box<meta_tiers::MetaTiers>> = None;
    let out = slean_kernel_lean::nbe_bridge::with_persistent_meta_checker(
        &kenv,
        &fallback,
        arena,
        ctx,
        |chk, kept| {
            if !kept {
                chk.ctx.dec.reset(lctx.clone());
                // The isDefEq shadow's session and imported memos, and the instance tree's memo,
                // were on the emptied overlay (their ids mean nothing now).
                *session = None;
                *imported = Default::default();
                *kept_caches = None;
                *synth_memo = None;
            }
            let mut ran = false;
            // The imported constants' memos, kept between questions with the arena (the isDefEq
            // glue's [`ImportedMemo`]).
            *chk.ctx.imported.borrow_mut() = std::mem::take(imported);
            let out = (|| {
                chk.ctx.dec.begin(lctx.clone(), Some(before.clone()));
                chk.ctx.dec.allow_foreign_fvars = true;
                let Some(tid) = chk.ctx.dec.expr(&mut chk.st, ty.as_obj()) else {
                    return Out::Skipped;
                };
                let Some(kid) = chk.ctx.dec.expr(&mut chk.st, key_ty.as_obj()) else {
                    return Out::Skipped;
                };
                let mut li = Vec::new();
                for (c, fv) in &local_insts {
                    let Some(fid) = chk.ctx.dec.expr(&mut chk.st, fv.as_obj()) else {
                        return Out::Skipped;
                    };
                    let cid = chk.ctx.name_id(&mut chk.st, c);
                    li.push((cid, fid));
                }
                let lazy = state(chk).lean.is_some();
                if !lazy {
                    let mut roots = vec![tid];
                    roots.extend(li.iter().map(|&(_, f)| f));
                    chk.ctx.dec.collect_limit = None;
                    let collected = chk.ctx.dec.collect(&mut chk.st, &roots);
                    if collected.is_none() {
                        return Out::Skipped;
                    }
                }
                // The unification hints' tree (cached by `env.base()` pointer).
                chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
                // The question's local context, ordered as Lean's (the decoded free variables numbered
                // as decoded, the others after them): new metavariables of the ambient context get it.
                let scope = chk.ctx.dec.lctx_list(&mut chk.st, &lctx);
                let mut mdecls = Vec::with_capacity(chk.ctx.dec.mvars.len());
                let mut ids = Vec::new();
                let mut user_names = FxHashMap::default();
                for i in std::mem::take(&mut chk.ctx.dec.mvars) {
                    let (mlctx, mscope) = chk.ctx.dec.lctx_scope(&mut chk.st, &i.lctx);
                    user_names.insert(i.term, i.user_name);
                    mdecls.push(slean_meta_arena::MVarDecl {
                        term: i.term,
                        ty: i.ty,
                        lctx: mlctx,
                        scope: mscope,
                        kind: match i.kind {
                            0 => slean_meta_arena::MVarKind::Natural,
                            1 => slean_meta_arena::MVarKind::Synthetic,
                            _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                        },
                        depth: i.depth,
                        num_scope_args: i.num_scope_args,
                        instance_typed: i.instance_typed,
                    });
                    ids.push((i.term, i.id));
                }
                let ldecls = std::mem::take(&mut chk.ctx.dec.lmvars)
                    .into_iter()
                    .map(|i| slean_meta_arena::LMVarDecl {
                        level: i.level,
                        depth: i.depth,
                    })
                    .collect();
                let (depth, level_assign_depth) = (
                    before.depth().to_u64().unwrap_or(0) as u32,
                    before.level_assign_depth().to_u64().unwrap_or(0) as u32,
                );
                chk.ctx.dec.sync_fvar_decls_len();
                ran = true;
                // The previous question's session (the loader's constants, the names, closed
                // FunInfos) continues while Meta's environment is the same.
                continue_session(chk, session);
                *chk.ctx.arena = slean_meta_arena::MCtx::new(
                    depth,
                    level_assign_depth,
                    mdecls,
                    ldecls,
                    std::mem::take(&mut chk.ctx.dec.eassigned),
                    std::mem::take(&mut chk.ctx.dec.lassigned),
                );
                if lazy {
                    chk.ctx.arena.has_lazy_expr_assigns =
                        !chk.ctx.dec.e_assign_empty.1 || !chk.ctx.dec.d_assign_empty.1;
                    chk.ctx.arena.has_lazy_level_assigns = !chk.ctx.dec.l_assign_empty.1;
                }
                for (m, da) in std::mem::take(&mut chk.ctx.dec.delayed_assigns) {
                    chk.ctx.arena.add_delayed(m, da);
                }
                chk.ctx.mvar_ids = ids;
                // The context new metavariables of `isDefEqBinding`'s and the hints' telescopes extend.
                chk.ctx.arena.base_lctx = scope.clone();
                let prefix = chk.ctx.name_id(&mut chk.st, ngen_before.name_prefix());
                chk.ctx.arena.ngen = slean_meta_arena::NameGen {
                    prefix,
                    idx: ngen_before.idx().to_u64().unwrap_or(0),
                };
                chk.ctx.arena.mvar_counter = before.mvar_counter().to_u64().unwrap_or(0);
                // What earlier questions on this exact arena overlay decoded of the instance tree.
                let mut memo = synth_memo.take().filter(|_| kept).unwrap_or_default();
                let erased = state(chk).erased.clone();
                let stamp = nested_stamp(chk, opts.canon);
                memo.refresh(&erased, stamp, same_meta);
                let tree = InstTree::new(&globals, memo);
                {
                    let s = state(chk);
                    s.local_insts = li;
                    s.scope = scope;
                    s.user_names = user_names;
                    s.tree = Some(tree);
                }
                state(chk).terms = chk.st.num_local_exprs();
                let prev_unfolds = if diag_on {
                    chk.unfolds.replace(Default::default())
                } else {
                    None
                };
                let r = slean_meta_arena::synth::main_cached(chk, kid, tid, max_result_size);
                if diag_on {
                    let cur = chk.unfolds.take();
                    chk.unfolds = prev_unfolds;
                    if let Some(map) = cur {
                        diag_unfolds = map
                            .into_iter()
                            .map(|(n, c)| (chk.ctx.name_obj(&chk.st, n), c))
                            .collect();
                    }
                }
                let r = match r {
                    Ok(r) => r,
                    Err(e) => {
                        if slean_meta_arena::is_stuck(&e) {
                            promoted_stuck = true;
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        if let Some(stop) = state(chk).stop {
                            promoted_stop = Some(stop);
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        if state(chk).not_a_class == Some(tid) {
                            promoted_not_a_class = true;
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        super::note_unknown_constant(chk, &e);
                        if let Some(c) = chk.ctx.unknown_const.take() {
                            promoted_unknown_constant = Some(chk.ctx.name_obj(&chk.st, c));
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        return Out::Declined(e.msg.clone());
                    }
                };
                let Some(enc) = encode_result(chk, &r) else {
                    return Out::Declined("encode: the answer".to_string());
                };
                promoted = Some(enc);
                native_ngen = Some(chk.ctx.arena.ngen.idx);
                Out::Answered
            })();
            *imported = std::mem::take(&mut *chk.ctx.imported.borrow_mut());
            reads = chk.ctx.recorded_reads.get();
            let (diag_ids, trace_evs) = if let Some(s) = chk.ctx.synth.as_mut() {
                let steps = s.steps;
                with_counts(|c| c.max_steps = c.max_steps.max(steps));
                (
                    std::mem::take(&mut s.diag_instances),
                    std::mem::take(&mut s.trace),
                )
            } else {
                (Vec::new(), Vec::new())
            };
            if !diag_ids.is_empty() {
                diag_names = diag_ids
                    .into_iter()
                    .map(|n| chk.ctx.name_obj(&chk.st, n))
                    .collect();
            }
            {
                let ax = std::mem::take(&mut *chk.ctx.unfold_axioms.borrow_mut());
                if !ax.is_empty() {
                    axiom_names = ax
                        .into_iter()
                        .map(|n| chk.ctx.name_obj(&chk.st, n))
                        .collect();
                }
            }
            if !trace_evs.is_empty() {
                trace_out = encode_arena_trace(chk, &trace_evs);
                trace_mvars = encode_trace_mvars(chk);
                trace_lmvars = chk
                    .ctx
                    .arena
                    .all_lmvars()
                    .iter()
                    .filter_map(|d| match chk.st.level_view(d.level) {
                        TLevelView::MVar(n) => Some(lean_types::lean::level::LevelMVarId::mk(
                            chk.ctx.name_obj(&chk.st, n),
                        )),
                        _ => None,
                    })
                    .collect();
            }
            if ran {
                *session = Some(GlueSession::take(chk));
            }
            let answered = matches!(out, Out::Answered);
            lean_out = chk.ctx.synth.as_mut().and_then(|s| s.lean.take());
            meta_out = chk.ctx.meta_tiers.take();
            if let Some(s) = chk.ctx.synth.as_mut() {
                let new = std::mem::take(&mut s.nested_new);
                if !answered && let Some(t) = s.tree.as_mut() {
                    for k in &new {
                        t.memo.nested.remove(k);
                    }
                }
            }
            if let Some(mut t) = chk.ctx.synth.as_mut().and_then(|s| s.tree.take()) {
                if answered {
                    t.memo.marker = Some(lean_key.clone());
                }
                *synth_memo = Some(t.memo);
            }
            too_big = chk.st.num_local_exprs() > ARENA_EXPRS_MAX
                || chk.ctx.dec.roots.len() > ARENA_ROOTS_MAX;
            out
        },
    );
    drop(_locals_guard);
    if !too_big {
        super::put_persist(persist);
    }
    let declined = match &out {
        Out::Answered => None,
        Out::Declined(why) => Some(why.clone()),
        Out::Skipped => Some("its question is not one the arena decodes".to_string()),
    };
    with_counts(|c| match out {
        Out::Answered => c.answered += 1,
        Out::Declined(why) => {
            c.declined += 1;
            *c.decline_reasons.entry(why).or_insert(0) += 1;
        }
        Out::Skipped => c.skipped += 1,
    });
    // spec 023 FR83: the Obj search engine is deleted, so a resolution the engine declines has no
    // other answer: an internal error, not `none` (a failure to synthesize, without a word).
    if let Some(why) = declined {
        let msg = crate::core::rt::message::of_text_string(lean_obj::LString::new(&format!(
            "internal error: the native type class resolution declined: {why} (spec 023 FR83)"
        )));
        return crate::meta::imports::throw_error_meta(m, msg);
    }
    if promoted.is_some()
        || promoted_stuck
        || promoted_not_a_class
        || promoted_unknown_constant.is_some()
    {
        record_search_deps(m.inner_mut(), reads)?;
        for name in diag_names {
            crate::meta::imports::record_instance(m, name)?;
        }
        for (name, count) in diag_unfolds {
            for _ in 0..count {
                crate::meta::basic_state::record_unfold(m, name.clone());
            }
        }
        for name in axiom_names {
            crate::meta::basic_state::record_unfold_axiom(m, name);
        }
        if !trace_out.is_empty() {
            replay_arena_trace_with_mvars(m, &trace_out, trace_mvars, trace_lmvars, &[])?;
        }
        if let Some(l) = lean_out {
            l.flush(m)?;
        }
        if let Some(t) = meta_out {
            t.flush(m);
        }
    }
    if let Some(idx) = native_ngen
        && idx > ngen_after.to_u64().unwrap_or(0)
    {
        m.inner_mut().state().update(|s| {
            let g = s.ngen().clone().with_idx(lean_obj::Nat::from_u64(idx));
            s.with_ngen(g)
        });
    }
    if let Some(stop) = promoted_stop {
        return Ok(Native::Stop(stop));
    }
    if promoted_stuck {
        return Ok(Native::Stuck);
    }
    if promoted_not_a_class {
        return Ok(Native::NotAClass);
    }
    if let Some(n) = promoted_unknown_constant {
        return Ok(Native::UnknownConstant(n));
    }
    Ok(Native::Answer(promoted.flatten()))
}

/// Lean's universe level for `l` (the inverse of the decoding: names as Lean's).
fn encode_level(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    l: LevelId,
) -> lean_types::lean::level::Level {
    use lean_types::lean::level::{Level, LevelApi as _};
    match chk.st.level_view(l) {
        TLevelView::Zero => Level::zero(),
        TLevelView::Succ(a) => Level::succ(encode_level(chk, a)),
        TLevelView::Max(a, b) => Level::max(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::IMax(a, b) => Level::imax(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::Param(n) => Level::param(chk.ctx.name_obj(&chk.st, n)),
        TLevelView::MVar(n) => Level::mvar(lean_types::lean::level::LevelMVarId::mk(
            chk.ctx.name_obj(&chk.st, n),
        )),
    }
}

/// Lean's expression for a function head the FunInfo cache is keyed by: a constant, a decoded
/// free variable or a decoded metavariable (`None` otherwise: Lean's cache cannot hold it).
fn encode_head(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, f: ExprId) -> Option<Expr> {
    match chk.st.expr_view(f) {
        TExprView::Const(c, ls) => {
            let us: Vec<lean_types::lean::level::Level> = chk
                .st
                .levels(ls)
                .iter()
                .map(|&l| encode_level(chk, l))
                .collect();
            Some(Expr::r#const(
                chk.ctx.name_obj(&chk.st, c),
                lean_types::List::from_vec(us),
            ))
        }
        TExprView::FVar(FVarId(i)) if i == slean_meta_arena::synth::WILD_FVAR => {
            use lean_types::lean::expr::FVarIdApi as _;
            Some(Expr::fvar(lean_types::lean::expr::FVarId::mk(Name::str(
                Name::anonymous(),
                lean_obj::LString::new("__wild__"),
            ))))
        }
        TExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => {
            let o = chk.ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize)?;
            Some(Expr::fvar(
                <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone(),
            ))
        }
        TExprView::MVar(n) => {
            use lean_types::lean::expr::MVarIdApi as _;
            match chk.ctx.mvar_ids.iter().find(|(t, _)| *t == f) {
                Some((_, id)) => Some(Expr::mvar(id.clone())),
                // One the engine made: its name is the generator's.
                None => Some(Expr::mvar(lean_types::lean::expr::MVarId::mk(
                    chk.ctx.name_obj(&chk.st, n),
                ))),
            }
        }
        _ => None,
    }
}

/// Lean's expression for `e`: names, levels and decoded free variables and metavariables as
/// Lean's (`None` for a term with checker-local free variables or metadata).
fn encode_expr(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    encode_expr_from(chk, e, memo)
}

/// [`encode_expr`], a term the question's decoder `dec` decoded written back as the object it was
/// decoded from, as Lean's answer holds the question's objects (spec 002 FR27: the `.olean` writer
/// merges equal terms, not equal big numbers held by distinct objects).
fn encode_expr_from(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    use lean_types::lean::expr::{BinderInfo as LBI, ExprApi as _, Literal, LiteralApi as _};
    if let Some(x) = memo.get(&e) {
        return Some(x.clone());
    }
    if let Some(o) = chk.ctx.dec.original(e) {
        return Some(o);
    }
    let bi = |b: TBinderInfo| match b {
        TBinderInfo::Default => LBI::Default,
        TBinderInfo::Implicit => LBI::Implicit,
        TBinderInfo::StrictImplicit => LBI::StrictImplicit,
        TBinderInfo::InstImplicit => LBI::InstImplicit,
    };
    let r = match chk.st.expr_view(e) {
        TExprView::BVar(i) => Expr::bvar(lean_obj::Nat::small(i as usize)),
        TExprView::FVar(_) | TExprView::MVar(_) | TExprView::Const(..) => encode_head(chk, e)?,
        TExprView::Sort(l) => Expr::sort(encode_level(chk, l)),
        TExprView::App(f, a) => Expr::app(
            encode_expr_from(chk, f, memo)?,
            encode_expr_from(chk, a, memo)?,
        ),
        TExprView::Lam(n, d, b, i) => Expr::lam(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr_from(chk, d, memo)?,
            encode_expr_from(chk, b, memo)?,
            bi(i),
        ),
        TExprView::Pi(n, d, b, i) => Expr::forall_e(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr_from(chk, d, memo)?,
            encode_expr_from(chk, b, memo)?,
            bi(i),
        ),
        TExprView::Let(n, t, v, b, nondep) => Expr::let_e(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr_from(chk, t, memo)?,
            encode_expr_from(chk, v, memo)?,
            encode_expr_from(chk, b, memo)?,
            nondep,
        ),
        TExprView::NatSmall(v) => Expr::lit(Literal::nat_val(lean_obj::Nat::from_u64(v))),
        TExprView::NatBig(n) => {
            let limbs = chk.st.nat(n).to_u64_digits();
            Expr::lit(Literal::nat_val(lean_obj::Nat::from_limbs(&limbs)))
        }
        TExprView::Str(s) => Expr::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(s)))),
        TExprView::Proj(n, i, x) => Expr::proj(
            chk.ctx.name_obj(&chk.st, n),
            lean_obj::Nat::small(i as usize),
            encode_expr_from(chk, x, memo)?,
        ),
        TExprView::MData(m, b) => Expr::mdata(
            super::encode_mdata(chk, m)?,
            encode_expr_from(chk, b, memo)?,
        ),
    };
    memo.insert(e, r.clone());
    Some(r)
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
        mvars.push(encode_expr_from(chk, mv, &mut memo)?);
    }
    let expr = encode_expr_from(chk, a.expr, &mut memo)?;
    Some(Some(
        lean_types::lean::meta::basic::AbstractMVarsResult::mk(
            lean_obj::LArray::from_vec(params),
            lean_obj::LArray::from_vec(mvars),
            expr,
        ),
    ))
}

/// Runtime stop condition hit inside native `SynthInstance.checkSystem` (spec 023 FR39).
#[derive(Clone, Copy, Debug)]
pub(crate) enum SynthStop {
    SynthHeartbeats,
    CoreHeartbeats,
    Interrupted,
}

/// A promoted question's native outcome.
pub(crate) enum Native {
    Answer(Option<lean_types::lean::meta::basic::AbstractMVarsResult>),
    /// `isDefEqStuck`, thrown as Lean's.
    Stuck,
    /// Heartbeat limit or cancellation hit natively.
    Stop(SynthStop),
    /// The goal's type is not a class: `getInstances` throws Lean's `type class instance
    /// expected`.
    NotAClass,
    /// The search met a constant the environment does not have: Lean's `Unknown constant`.
    UnknownConstant(Name),
}

/// Whether `e` is Meta's `isDefEqStuck` exception.
pub(crate) fn is_lean_stuck(e: &lean_types::lean::exception::Exception) -> bool {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi as _;
    match e.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == crate::lean_globals::lean::meta::basic::IS_DEF_EQ_STUCK_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}

/// What a question other than a resolution keeps to run `synthPending` natively: Meta's
/// metavariable context (a pending metavariable's local instances are its declaration's) and
/// the options a resolution reads.
/// Lightweight capture of the fields needed to materialize [`LeanTiers`] lazily inside
/// `resolution_in` (only ~0.9% of `isDefEq`/`whnf` questions ever run typeclass resolution, so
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
        base_local_instances: Option<
            &lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
        >,
    ) -> Box<LeanTiers> {
        use lean_types::lean::data::options::Options;
        use lean_types::lean::meta::basic::SynthInstanceCacheKey;
        let base_key = SynthInstanceCacheKey::mk(
            base_local_instances.cloned().unwrap_or_default(),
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
            missed: Missed(Vec::new()),
            pending: Vec::new(),
            extra_reads: Vec::new(),
        })
    }
}

/// What a question outside a resolution (`isDefEq`, `whnf`) needs if it resolves a pending
/// metavariable (`synthPending`): the metavariable context before it started (the local instances
/// of a metavariable the question decoded come from its declaration there), the local instances of
/// the question's own context (a metavariable the engine made lives there), and the options a
/// resolution reads.
pub(crate) struct SynthSeed {
    pub(crate) mctx: lean_types::lean::metavar_context::MetavarContext,
    pub(crate) opts: SynthOptions,
    /// Local instances of the question's `base_lctx`, used when resolving instance metavariables
    /// minted inside the arena (e.g. Stage 4c `elab_term` / `elab_app_args`).
    pub(crate) base_local_instances:
        Option<lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>>,
    /// Meta's resolution cache for the resolutions' nested queries, and what they leave there
    /// ([`LeanTiers`]), across the question's resolutions.
    pub(crate) lean: Option<Box<LeanTiers>>,
    /// Deferred [`LeanTiers`] seed materialized only if `resolution_in` is actually entered.
    pub(crate) lazy_lean: Option<LazyLeanTiers>,
    /// The nested answers keyed by the engine's own variables ([`SynthState::nested_telescope`]),
    /// across the question's resolutions.
    pub(crate) nested_telescope: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, u8),
    >,
    /// The question's identity ([`SynthSeed::next_id`]): [`SynthMemo::question`].
    pub(crate) id: u64,
}

impl SynthSeed {
    /// A new question's identity.
    pub(crate) fn next_id() -> u64 {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }
}

impl LeanTiers {
    /// Meta's resolution cache as a question in `m` finds it, the raw keys' components `base_key`.
    pub(crate) fn of(
        m: &MetaM<'_>,
        base_key: lean_types::lean::meta::basic::SynthInstanceCacheKey,
    ) -> Box<LeanTiers> {
        Box::new(LeanTiers {
            transient: m.with_state(|s| s.cache().synth_instance().clone()),
            env: m.env(),
            opts: m.options().clone(),
            base_key,
            missed: Missed(Vec::new()),
            pending: Vec::new(),
            extra_reads: Vec::new(),
        })
    }

    pub(crate) fn is_empty_output(&self) -> bool {
        self.pending.is_empty() && self.extra_reads.is_empty()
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

    /// Applies to Meta's cache, in `m`, what the native searches left for it: their entries, and
    /// the options the entries they used read.
    pub(crate) fn flush(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        for n in &self.extra_reads {
            crate::meta::synth_instance::get_recorded_option_raw(m.inner_mut(), n)?;
        }
        for (k, e, persist) in self.pending {
            crate::meta::synth_instance::cache::insert_cache_entry(m, k, e, persist)?;
        }
        Ok(())
    }
}

/// Measurement only (Area #3 piece 1, shadow mode): the nested Meta-cache events of the native
/// search running, in order.
pub(crate) enum ReplayEvent {
    Lookup(
        Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
        Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
        Option<lean_types::lean::meta::basic::SynthInstanceCacheEntry>,
    ),
    Add(
        lean_types::lean::meta::basic::SynthInstanceCacheKey,
        lean_types::lean::meta::basic::SynthInstanceCacheEntry,
        bool,
    ),
}

thread_local! {
    pub(crate) static REPLAY_EVENTS: std::cell::RefCell<Option<Vec<ReplayEvent>>> =
        const { std::cell::RefCell::new(None) };
}

fn replay_push(e: ReplayEvent) {
    REPLAY_EVENTS.with(|r| {
        if let Some(v) = r.borrow_mut().as_mut() {
            v.push(e)
        }
    });
}

/// The options a resolution reads: `instances.canon`, `synthInstance.maxSize`, and
/// `synthInstance.maxHeartbeats` (times 1000; `None` when below Lean's default: Lean's search
/// runs under it, spec 023 FR39).
#[derive(Clone, Copy)]
pub(crate) struct SynthOptions {
    pub(crate) canon: bool,
    pub(crate) max_size: usize,
    pub(crate) max_heartbeats: Option<u64>,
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
    let (canon_name, canon_default) = crate::meta::imports::canon_instances_option();
    let canon = crate::data::data::options::get_bool(opts, &canon_name, canon_default);
    let (name, default) = crate::meta::imports::synth_instance_max_size_option();
    let max_size = crate::data::data::options::get_nat(opts, &name, default as u64)
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    let (hb_name, hb_default) = crate::meta::imports::synth_instance_max_heartbeats_option();
    let hb = crate::data::data::options::get_nat(opts, &hb_name, hb_default as u64)
        .to_u64()
        .unwrap_or(u64::MAX);
    let r = SynthOptions {
        canon,
        max_size,
        // `0` in Lean means unlimited heartbeats; all budgets run natively (FR39).
        max_heartbeats: Some(hb.saturating_mul(1000)),
    };
    LAST.with_fresh(|l| *l.borrow_mut() = Some((opts.as_obj().clone(), r)));
    r
}

/// Runs `f` with a single `SynthState` open for `base_lctx` (`seed.base_local_instances`), so a
/// multi-node Stage 4c `elab_term` tree resolves all its instance metavariables without rebuilding
/// `local_insts` / `InstTree` / `SYNTH_MEMO` on every `synth_pending` call.
pub(super) fn with_base_synth<R>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> R,
) -> R {
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let Some(mut seed) = chk.ctx.synth_seed.take() else {
        return f(chk);
    };
    let can_open = seed.opts.max_heartbeats.is_some() && seed.base_local_instances.is_some();
    if !can_open {
        chk.ctx.synth_seed = Some(seed);
        return f(chk);
    }
    let mut local_insts = Vec::new();
    let mut ok = true;
    if let Some(base_li) = &seed.base_local_instances {
        for li in base_li.iter() {
            let ExprView::Fvar { fvar_id } = li.fvar().view() else {
                ok = false;
                break;
            };
            let want = chk
                .ctx
                .name_id(&mut chk.st, <Name as Value>::cast_ref(fvar_id.as_obj()));
            let mut found = None;
            for k in 0..chk.ctx.dec.fvar_objs.len() {
                let o = chk.ctx.dec.fvar_objs[k].clone();
                if chk.ctx.name_id(&mut chk.st, <Name as Value>::cast_ref(&o)) == want {
                    found = Some(k as u32);
                    break;
                }
            }
            let Some(k) = found else {
                ok = false;
                break;
            };
            let cls = chk.ctx.name_id(&mut chk.st, li.class_name());
            local_insts.push((cls, chk.st.mk_fvar(FVarId(FOREIGN_FVAR | k))));
        }
    }
    if !ok {
        chk.ctx.synth_seed = Some(seed);
        return f(chk);
    }
    let scope = chk.ctx.arena.base_lctx.clone();
    let env = chk.ctx.env.clone();
    let (globals, erased) = {
        use lean_types::lean::meta::instances::InstancesApi as _;
        let s = crate::meta::instances::instances_state(&env);
        (s.discr_tree().clone(), s.erased().clone())
    };
    let mut memo = chk.ctx.synth_memo.take().unwrap_or_default();
    let stamp = nested_stamp(chk, seed.opts.canon);
    // The nested answers this question's earlier resolutions kept hold too.
    let same_meta = memo.question == Some(seed.id) || {
        use slean_rt::containers::PersistentHashMapExt as _;
        match (&memo.marker, seed.lean.as_ref()) {
            (Some(k), Some(l)) => l.transient.contains(k),
            _ => false,
        }
    };
    memo.refresh(&erased, stamp, same_meta);
    memo.question = Some(seed.id);
    let exporting = env.is_exporting();
    chk.ctx.synth = Some(Box::new(SynthState {
        local_insts,
        scope,
        user_names: FxHashMap::default(),
        canon: seed.opts.canon,
        env,
        erased,
        exporting,
        globals: globals.clone(),
        tree: Some(InstTree::new(&globals, memo)),
        steps: 0,
        heartbeats_start: slean_leanobj::abi::heartbeats(),
        max_heartbeats: seed.opts.max_heartbeats.unwrap_or(0),
        cancel: None,
        terms: chk.st.num_local_exprs(),
        max_size: seed.opts.max_size,
        nested_open: Default::default(),
        nested_telescope: std::mem::take(&mut seed.nested_telescope),
        nested_new: Vec::new(),
        lean: seed.lean.take(),
        diag: false,
        diag_instances: Vec::new(),
        tracing: false,
        defeq_tracing: false,
        trace: Vec::new(),
        stop: None,
        not_a_class: None,
    }));
    let r = f(chk);
    if let Some(mut s) = chk.ctx.synth.take() {
        let last_marker = s
            .lean
            .as_ref()
            .and_then(|l| l.pending.last().map(|(k, _, _)| k.clone()));
        seed.lean = s.lean.take();
        seed.nested_telescope = std::mem::take(&mut s.nested_telescope);
        if let Some(mut t) = s.tree {
            if let Some(k) = last_marker {
                t.memo.marker = Some(k);
            }
            chk.ctx.synth_memo = Some(t.memo);
        }
    }
    chk.ctx.synth_seed = Some(seed);
    r
}

/// `synthPendingImp m` (`pending`), or the elaborator's `synthesizeInstMVarCore m`, in a question
/// other than a resolution: a resolution state in `m`'s context (`mvarId.withContext`: its
/// declaration's local context and local instances, for a metavariable the question decoded), the
/// engine's `synthPending` ([`slean_meta_arena::synth::synth_inst_mvar`]) in it.
pub(super) fn synth_pending_outside(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: ExprId,
    pending: bool,
) -> slean_kernel::R<bool> {
    let synth = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>| {
        if pending {
            slean_meta_arena::synth::synth_pending(chk, m)
        } else {
            slean_meta_arena::synth::synth_inst_mvar(chk, m)
        }
    };
    // Fast path: caller (e.g. `with_base_synth` during Stage 4c `elab_term`) already opened a
    // `SynthState` for `base_lctx` -> reuse it directly (or filter `local_insts` when `m` is an
    // engine-created auxiliary metavariable whose `lctx` is a subset of `base_lctx`, e.g. from
    // `assign::check_mvar`).
    chk.ctx.decode_mvar_self(&mut chk.st, m);
    if let Some(s) = chk.ctx.synth.as_mut() {
        if let Some(d) = chk.ctx.arena.decl(m).cloned() {
            if *d.lctx == *s.scope {
                s.steps = 0;
                s.heartbeats_start = slean_leanobj::abi::heartbeats();
                s.terms = chk.st.num_local_exprs();
                return synth(chk);
            }
            if d.lctx.iter().all(|k| s.scope.contains(k)) {
                let saved_insts = s.local_insts.clone();
                let saved_scope = s.scope.clone();
                s.local_insts.retain(|&(_, fv)| match chk.st.expr_view(fv) {
                    slean_term::ExprView::FVar(slean_term::FVarId(i)) => {
                        d.lctx.contains(&(i & !FOREIGN_FVAR))
                    }
                    _ => false,
                });
                s.scope = d.lctx;
                s.steps = 0;
                s.heartbeats_start = slean_leanobj::abi::heartbeats();
                s.terms = chk.st.num_local_exprs();
                let res = synth(chk);
                if let Some(s2) = chk.ctx.synth.as_mut() {
                    s2.local_insts = saved_insts;
                    s2.scope = saved_scope;
                }
                return res;
            }
        }
    }
    if chk.ctx.synth_seed.is_none() {
        return slean_meta_arena::default_synth_pending(chk, m);
    }
    resolution_in(chk, Some(m), synth)
}

/// `trySynthInstance ty` in a question other than a resolution, at the current position: the
/// question's context and local instances, then the engine's open binders and those of them whose
/// types are classes. `synthInstance?`'s configuration, a stuck search no answer
/// (`LOption.undef`, which its callers take as a failure).
pub(super) fn synth_instance_outside(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    if chk.ctx.synth_seed.is_none() {
        return slean_meta_arena::decline("synthInstance: no resolution state");
    }
    resolution_in(chk, None, |chk| {
        use slean_meta_arena::ArenaCtx as _;
        let cfg = slean_meta_arena::synth::synth_instance_config(chk.ctx.config());
        match MetaCtx::with_config(chk, cfg, |chk| {
            slean_meta_arena::synth::synth_instance(chk, ty)
        }) {
            Ok(r) => Ok(r),
            Err(e) if slean_meta_arena::is_stuck(&e) => Ok(None),
            Err(e) => Err(e),
        }
    })
}

/// Runs `k` in a resolution state for metavariable `m`'s context (`None`: the question's own
/// context), Meta's cache and the instance tree's memo lent to it.
fn resolution_in<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    m: Option<ExprId>,
    k: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> slean_kernel::R<T>,
) -> slean_kernel::R<T> {
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    if let Some(m) = m {
        chk.ctx.decode_mvar_self(&mut chk.st, m);
    }
    let mut seed = chk.ctx.synth_seed.take().expect("a resolution seed");
    if seed.lean.is_none()
        && let Some(ll) = seed.lazy_lean.take()
    {
        seed.lean = Some(ll.materialize(
            &chk.ctx.env,
            &chk.ctx.options,
            seed.base_local_instances.as_ref(),
        ));
    }
    let r = (|| {
        if seed.opts.max_heartbeats.is_none() {
            return slean_meta_arena::decline(
                "synthPending: synthInstance.maxHeartbeats below Lean's default",
            );
        }
        let lean_id = m.and_then(|m| {
            chk.ctx
                .mvar_ids
                .iter()
                .find(|(t, _)| *t == m)
                .map(|(_, id)| id.clone())
        });
        // The local instances of the engine's own binders in the metavariable's context, after
        // the question's.
        let mut binder_insts: Vec<(NameId, ExprId)> = Vec::new();
        let lean_insts: Vec<lean_types::lean::metavar_context::LocalInstance> = match lean_id {
            Some(id) => {
                let Some(d) = crate::meta::meta_basic::mctx_find_decl(&seed.mctx, &id) else {
                    return slean_meta_arena::decline("synthPending: an undeclared metavariable");
                };
                d.local_instances().iter().cloned().collect()
            }
            // A metavariable the engine made: Lean's declaration has the local instances of the
            // context it was made in, the question's own when that is the question's context.
            None => {
                let Some(base) = seed.base_local_instances.as_ref() else {
                    return slean_meta_arena::decline(
                        "synthPending: a metavariable the engine made",
                    );
                };
                // Under the engine's binders (`withLocalDecl`): the metavariable's declaration, or
                // the current position (no metavariable), also has the binders whose types are
                // classes (`withNewLocalInstances`), in order.
                {
                    let lctx = match m {
                        Some(m) => match chk.ctx.arena.decl(m) {
                            Some(d) => d.lctx.clone(),
                            None => {
                                return slean_meta_arena::decline(
                                    "synthPending: an undeclared metavariable",
                                );
                            }
                        },
                        None => chk.ctx.arena.current_lctx(),
                    };
                    let base_lctx = chk.ctx.arena.base_lctx.clone();
                    let keep_base = if *lctx == *base_lctx {
                        base.iter().cloned().collect()
                    } else {
                        for &code in lctx.iter() {
                            if code & slean_meta_arena::LOCAL_FVAR != 0 {
                                let x =
                                    chk.st.mk_fvar(FVarId(code & !slean_meta_arena::LOCAL_FVAR));
                                let Some(decl) = chk.local_decl(x) else {
                                    return slean_meta_arena::decline(
                                        "synthPending: an undeclared binder of the engine's",
                                    );
                                };
                                if let Some(cls) = slean_meta_arena::synth::is_class(chk, decl.ty)?
                                {
                                    binder_insts.push((cls, x));
                                }
                            }
                        }
                        if lctx.starts_with(&base_lctx) {
                            base.iter().cloned().collect()
                        } else {
                            let base_vec: Vec<_> = base.iter().cloned().collect();
                            super::ensure_local_insts_collected(chk, &base_vec);
                            use lean_types::lean::expr::ExprView as EV;
                            use lean_types::lean::metavar_context::LocalInstanceApi as _;
                            base_vec
                                .into_iter()
                                .filter(|li| match li.fvar().view() {
                                    EV::Fvar { fvar_id } => chk
                                        .ctx
                                        .dec
                                        .fvar_objs
                                        .iter()
                                        .position(|o| {
                                            <lean_types::lean::expr::FVarId as Value>::cast_ref(o)
                                                == fvar_id
                                        })
                                        .is_some_and(|k| lctx.contains(&(k as u32))),
                                    _ => false,
                                })
                                .collect()
                        }
                    };
                    keep_base
                }
            }
        };
        super::ensure_local_insts_collected(chk, &lean_insts);
        let mut local_insts = Vec::new();
        for li in lean_insts.iter() {
            let ExprView::Fvar { fvar_id } = li.fvar().view() else {
                return slean_meta_arena::decline("synthPending: a local instance not a variable");
            };
            let want = chk
                .ctx
                .name_id(&mut chk.st, <Name as Value>::cast_ref(fvar_id.as_obj()));
            let found = chk
                .ctx
                .dec
                .fvar_names
                .get(&want)
                .copied()
                .filter(|&k| (k as usize) < chk.ctx.dec.fvar_objs.len());
            let Some(k) = found else {
                return slean_meta_arena::decline(
                    "synthPending: a local instance the question did not decode",
                );
            };
            let cls = chk.ctx.name_id(&mut chk.st, li.class_name());
            local_insts.push((cls, chk.st.mk_fvar(FVarId(FOREIGN_FVAR | k))));
        }
        local_insts.extend(binder_insts);
        let scope = match m {
            Some(m) => match chk.ctx.arena.decl(m) {
                Some(d) => d.lctx.clone(),
                None => {
                    return slean_meta_arena::decline("synthPending: an undeclared metavariable");
                }
            },
            None => chk.ctx.arena.current_lctx(),
        };
        let env = chk.ctx.env.clone();
        let (globals, erased) = {
            use lean_types::lean::meta::instances::InstancesApi as _;
            let s = crate::meta::instances::instances_state(&env);
            (s.discr_tree().clone(), s.erased().clone())
        };
        let mut memo = chk.ctx.synth_memo.take().unwrap_or_default();
        let stamp = nested_stamp(chk, seed.opts.canon);
        // The kept nested answers hold while the question's Meta cache is the one they were kept
        // with ([`SynthMemo::marker`]).
        // The nested answers this question's earlier resolutions kept hold too.
        let same_meta = memo.question == Some(seed.id) || {
            use slean_rt::containers::PersistentHashMapExt as _;
            match (&memo.marker, seed.lean.as_ref()) {
                (Some(k), Some(l)) => l.transient.contains(k),
                _ => false,
            }
        };
        memo.refresh(&erased, stamp, same_meta);
        memo.question = Some(seed.id);
        let exporting = env.is_exporting();
        chk.ctx.synth = Some(Box::new(SynthState {
            local_insts,
            scope,
            user_names: FxHashMap::default(),
            canon: seed.opts.canon,
            env,
            erased,
            exporting,
            globals: globals.clone(),
            tree: Some(InstTree::new(&globals, memo)),
            steps: 0,
            heartbeats_start: slean_leanobj::abi::heartbeats(),
            max_heartbeats: seed.opts.max_heartbeats.unwrap_or(0),
            cancel: None,
            terms: chk.st.num_local_exprs(),
            max_size: seed.opts.max_size,
            nested_open: Default::default(),
            nested_telescope: std::mem::take(&mut seed.nested_telescope),
            nested_new: Vec::new(),
            // Meta's cache, its entries kept across the question's resolutions.
            lean: seed.lean.take(),
            diag: false,
            diag_instances: Vec::new(),
            tracing: false,
            defeq_tracing: false,
            trace: Vec::new(),
            stop: None,
            not_a_class: None,
        }));
        let r = k(chk);
        if let Some(mut s) = chk.ctx.synth.take() {
            seed.lean = s.lean.take();
            seed.nested_telescope = std::mem::take(&mut s.nested_telescope);
            if let Some(t) = s.tree {
                chk.ctx.synth_memo = Some(t.memo);
            }
        }
        r
    })();
    chk.ctx.synth_seed = Some(seed);
    r
}

/// `getUnify`'s candidates for a metavariable-free type, the unfolding decisions they rest on
/// (transparency, at a matcher, constant, unfolds: [`log_unfold`]), and the environment in which
/// they last held.
pub(crate) struct UnifyEntry {
    result: Vec<InstanceEntry>,
    unfolds: std::rc::Rc<[(crate::meta::basic::TransparencyMode, bool, NameId, bool)]>,
    env: Obj,
}

thread_local! {
    /// The unfolding decisions made while a `getUnify` is recorded.
    static UNFOLD_LOG: std::cell::RefCell<Option<Vec<(crate::meta::basic::TransparencyMode, bool, NameId, bool)>>> =
        const { std::cell::RefCell::new(None) };
}

/// Records an unfolding decision while a `getUnify` is recorded (MetaCtx's `unfold_ok`).
pub(crate) fn log_unfold(
    t: crate::meta::basic::TransparencyMode,
    at_matcher: bool,
    n: NameId,
    b: bool,
) {
    UNFOLD_LOG.with(|l| {
        if let Some(v) = l.borrow_mut().as_mut() {
            v.push((t, at_matcher, n, b));
        }
    });
}

/// Whether the kept `getUnify` candidates for `ty` hold in the question's environment: the one
/// they were made in, or one where every unfolding decision they rest on is the same (reducibility
/// can change from one environment to the next).
/// The key of `getUnify`'s memo ([`SynthMemo::unify`]) for `ty`: `ty` itself without
/// metavariables; with them, `ty` with each expression metavariable as the star it reads as
/// (`getUnifyKeyArgs` under `isDefEqStuckEx`, a resolution's setting: an unassigned
/// metavariable is `.star`, and its only other reads, `isDefEqStuck` at a reducible head, a
/// matcher's discriminant or a recursor, ask whether a term has one) and each level with
/// metavariables as one placeholder (no key reads a level; unfolding substitutes them). The
/// answer rests on the unfolding decisions recorded with it. `None` (no memo) outside
/// `isDefEqStuckEx`, where a metavariable's key depends on its depth and kind, and when a
/// delayed-assigned metavariable is present (the engine declines on reducing one).
fn unify_key(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, ty: ExprId) -> Option<ExprId> {
    use slean_meta_arena::ArenaCtx as _;
    if !chk.st.expr(ty).has_mvar() {
        return Some(ty);
    }
    if !chk.ctx.config().is_def_eq_stuck_ex {
        return None;
    }
    /// A free variable id no context or table key reaches.
    const STAR: u32 = slean_meta_arena::synth::TC_FVAR | (slean_meta_arena::synth::TC_FVAR - 1);
    fn go(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
        memo: &mut FxHashMap<ExprId, ExprId>,
    ) -> Option<ExprId> {
        if !chk.st.expr(e).has_mvar() {
            return Some(e);
        }
        if let Some(&r) = memo.get(&e) {
            return Some(r);
        }
        let level = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, u: LevelId| {
            if chk.st.level(u).has_mvar() {
                chk.st.mk_param(NameId::ANONYMOUS)
            } else {
                u
            }
        };
        let r = match chk.st.expr_view(e) {
            TExprView::MVar(_) => {
                if chk.ctx.dec.delayed.contains(&e) {
                    return None;
                }
                chk.st.mk_fvar(FVarId(STAR))
            }
            TExprView::Const(c, ls) => {
                let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
                let us: Vec<LevelId> = us.into_iter().map(|u| level(chk, u)).collect();
                let ls = chk.st.intern_levels(&us);
                chk.st.mk_const(c, ls)
            }
            TExprView::Sort(u) => {
                let u = level(chk, u);
                chk.st.mk_sort(u)
            }
            TExprView::App(f, a) => {
                let (f, a) = (go(chk, f, memo)?, go(chk, a, memo)?);
                chk.st.mk_app(f, a)
            }
            TExprView::Let(x, t, v, b, nondep) => {
                let t = go(chk, t, memo)?;
                let v = go(chk, v, memo)?;
                let b = go(chk, b, memo)?;
                chk.st.mk_let(x, t, v, b, nondep)
            }
            TExprView::Pi(x, d, b, bi) => {
                let (d, b) = (go(chk, d, memo)?, go(chk, b, memo)?);
                chk.st.mk_pi(x, d, b, bi)
            }
            TExprView::Lam(x, d, b, bi) => {
                let (d, b) = (go(chk, d, memo)?, go(chk, b, memo)?);
                chk.st.mk_lam(x, d, b, bi)
            }
            TExprView::MData(m, b) => {
                let b = go(chk, b, memo)?;
                chk.st.mk_mdata(m, b)
            }
            TExprView::Proj(s, i, b) => {
                let b = go(chk, b, memo)?;
                chk.st.mk_proj(s, i, b)
            }
            _ => e,
        };
        memo.insert(e, r);
        Some(r)
    }
    go(chk, ty, &mut FxHashMap::default())
}

/// Whether `e` mentions a `let` variable of the question's local context. What Meta's
/// discrimination tree finds for such a term (`getUnify` unfolds the variable) holds only while
/// the variable's value does, and the decoder's number for it outlives a name generator restarted
/// to give its `FVarId` to another variable (Lean's tests/elab/tc_cache_persist_fvar: a variable in
/// one command, a `let` variable with value `Nat` in the next): the candidates' memos keep nothing
/// for it.
fn mentions_let_fvar(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> bool {
    use slean_meta_arena::ReduceCtx as _;
    if !chk.st.expr(e).has_fvar() {
        return false;
    }
    let mut stack = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            TExprView::FVar(fv) => {
                if fv.0 & FOREIGN_FVAR != 0 && chk.ctx.foreign_is_let(&mut chk.st, fv) {
                    return true;
                }
            }
            TExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            TExprView::Lam(_, d, b, _) | TExprView::Pi(_, d, b, _) => {
                stack.push(d);
                stack.push(b);
            }
            TExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            TExprView::MData(_, b) | TExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    false
}

fn unify_holds(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    memo: &mut SynthMemo,
    ty: ExprId,
) -> bool {
    let Some(e) = memo.unify.get_mut(&ty) else {
        return false;
    };
    if e.env.ptr_eq(chk.ctx.env.as_obj()) {
        return true;
    }
    let holds = e.unfolds.iter().all(|&(t, m, n, b)| {
        let name = chk.ctx.name_obj(&chk.st, n);
        crate::meta::get_unfoldable_const::can_unfold_name_env(&chk.ctx.env, t, m, &name) == b
    });
    if holds {
        e.env = chk.ctx.env.as_obj().clone();
    }
    holds
}

/// The dependencies Lean's search records as it reads them (src/Lean/Meta/Basic.lean's
/// `SynthInstanceCacheEntry`), recorded for a native search from the reads it noted where Lean's
/// makes them (`reads`, [`slean_meta_arena::RecordedRead`] bits): the options looked up through
/// `getRecordedOption` (`backward.synthInstance.canonInstances`, `synthInstance.maxSize`,
/// `maxSynthPendingDepth`, `exponentiation.threshold`) and the unification hints' generation, so
/// its cache entry depends on what Lean's would (spec 023 FR38, FR10).
pub(crate) fn record_search_deps(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    reads: u8,
) -> crate::meta::imports::MetaResult<()> {
    use slean_meta_arena::RecordedRead as Read;
    let read = |r: Read| reads & r as u8 != 0;
    let mut names = Vec::new();
    if read(Read::CanonInstances) {
        names.push(crate::meta::imports::canon_instances_option().0);
    }
    if read(Read::MaxSize) {
        names.push(crate::meta::imports::synth_instance_max_size_option().0);
    }
    if read(Read::MaxSynthPendingDepth) {
        names.push(crate::meta::imports::max_synth_pending_depth_option().0);
    }
    if read(Read::ExponentiationThreshold) {
        names.push(N_EXPONENTIATION_THRESHOLD.get().clone());
    }
    for name in names {
        crate::meta::synth_instance::get_recorded_option_raw(c, &name)?;
    }
    if read(Read::UnificationHints) {
        crate::meta::unification_hint::record_hints_access(c)?;
    }
    Ok(())
}

/// The resolution cache entries the native searches have filed for Meta so far: the mark
/// [`env_rollback`] goes back to ([`slean_meta_arena::ArenaCtx::env_mark`]).
pub(crate) fn env_mark(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> usize {
    pending_tiers(chk).map_or(0, |l| l.pending.len())
}

/// `checkpointDefEq`'s `s.restore` ([`slean_meta_arena::ArenaCtx::env_rollback`]): the entries
/// filed since `mark` leave Meta's environment (its persistent tier, which `restore` resets) and
/// stay in its transient cache (which `restore` keeps).
pub(crate) fn env_rollback(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, mark: usize) {
    if let Some(l) = pending_tiers(chk) {
        for (_, _, persist) in l.pending.iter_mut().skip(mark) {
            *persist = false;
        }
    }
}

/// The [`LeanTiers`] the native searches running file into: the resolution's, else (between the
/// resolutions an `isDefEq` question runs) the question's.
fn pending_tiers<'a>(
    chk: &'a mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Option<&'a mut LeanTiers> {
    if chk.ctx.synth.as_ref().is_some_and(|s| s.lean.is_some()) {
        return chk.ctx.synth.as_mut()?.lean.as_deref_mut();
    }
    chk.ctx.synth_seed.as_mut()?.lean.as_deref_mut()
}

/// [`SynthHost::lean_cache_find`]: Meta's `findCachedResult?` for a nested query's raw key (where
/// Meta can name its variables), then for its `SynthNorm` key (computed on the arena: the search's
/// own variables are named by position like the question's), whose entry, re-instantiated, also
/// goes under the raw key as `synthInstanceCore?` puts it; the entry's value decoded, with the reads
/// it rests on. `None` where Meta's cache has no entry, or one the engine cannot take (with
/// metavariables, or over a variable the question did not decode).
fn lean_cache_find(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    key: ExprId,
    kind: slean_meta_arena::synth::PreprocessKind,
) -> Option<(Option<AbstractResult>, u8)> {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        AbstractMVarsResultApi as _, SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _,
        SynthInstanceCacheKeyApi as _,
    };
    let depth = slean_meta_arena::ArenaCtx::config(&chk.ctx).synth_pending_depth;
    let max = <MetaCtx as SynthHost>::max_result_size(chk);
    let insts = <MetaCtx as slean_meta_arena::ArenaCtx>::local_instances(chk).clone();
    let mut memo = FxHashMap::default();
    // The raw key: Meta's key where the query and its local instances are the question's terms,
    // with the query's own local instances (a pending metavariable's are its declaration's, not
    // the question's: `synthPending` resolves under `withLCtx mvarDecl.lctx
    // mvarDecl.localInstances`).
    let raw_ty = if insts
        .iter()
        .all(|&(_, f)| matches!(chk.st.expr_view(f), TExprView::FVar(FVarId(i)) if i & slean_meta_arena::ctx::FOREIGN_FVAR != 0))
    {
        let ty = encode_expr(chk, key, &mut memo);
        let local_insts: Option<Vec<lean_types::lean::metavar_context::LocalInstance>> = insts
            .iter()
            .map(|&(c, f)| {
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                Some(lean_types::lean::metavar_context::LocalInstance::mk(
                    chk.ctx.name_obj(&chk.st, c),
                    encode_expr(chk, f, &mut memo)?,
                ))
            })
            .collect();
        ty.zip(local_insts)
    } else {
        None
    };
    // Only a query without metavariables is normalized (`normalizeContext?`).
    let norm = (kind == slean_meta_arena::synth::PreprocessKind::NoMVars)
        .then(|| slean_meta_arena::synth::synth_norm(chk, key, &insts))
        .flatten();
    let norm_key = match &norm {
        Some(n) => {
            let ty = encode_expr(chk, n.norm_type, &mut memo);
            let types: Option<Vec<Expr>> = n
                .types
                .iter()
                .map(|&t| encode_expr(chk, t, &mut memo))
                .collect();
            let canon: Option<Vec<lean_types::lean::metavar_context::LocalInstance>> = n
                .canon_local_insts
                .iter()
                .map(|&(c, f)| {
                    use lean_types::lean::metavar_context::LocalInstanceApi as _;
                    Some(lean_types::lean::metavar_context::LocalInstance::mk(
                        chk.ctx.name_obj(&chk.st, c),
                        encode_expr(chk, f, &mut memo)?,
                    ))
                })
                .collect();
            match (ty, types, canon) {
                (Some(ty), Some(types), Some(canon)) => Some((ty, types, canon)),
                _ => None,
            }
        }
        None => None,
    };
    let idx2fvar = norm.map(|n| n.idx2fvar).unwrap_or_default();
    // The closure's variables as Meta's (all the question's) for the raw key's re-instantiated
    // entry.
    let lean_idx2fvar: Option<Vec<Expr>> = raw_ty.as_ref().and_then(|_| {
        idx2fvar
            .iter()
            .map(|&x| encode_expr(chk, x, &mut memo))
            .collect()
    });
    let l = state(chk).lean.as_mut()?;
    let env = l.env.clone();
    let with_depth = |k: lean_types::lean::meta::basic::SynthInstanceCacheKey| {
        k.with_synth_pending_depth(lean_obj::Nat::from_u64(depth as u64))
            .with_max_result_size(lean_obj::Nat::small(max))
    };
    let raw_key = raw_ty.map(|(t, local_insts)| {
        with_depth(
            l.base_key
                .clone()
                .with_local_insts(lean_obj::LArray::from_vec(local_insts))
                .with_type(t),
        )
    });
    let cache_key = norm_key.map(|(ty, types, canon)| {
        with_depth(
            l.base_key
                .clone()
                .with_local_insts(lean_obj::LArray::from_vec(canon))
                .with_type(ty)
                .with_norm_f_var_types(lean_obj::LArray::from_vec(types)),
        )
    });
    // `findCachedResult? rawKey`, then the normalized key's (a `.noMVars` query's).
    // A search the cache keeps as stuck (spec 023 FR84) is the engine's to make again.
    let not_stuck =
        |e: &SynthInstanceCacheEntry| !e.result_q().get().is_some_and(cache::is_stuck_value);
    let raw_hit = raw_key
        .as_ref()
        .and_then(|k| cache::find_entry(&l.transient, &env, &l.opts, k))
        .filter(not_stuck);
    let (entry, normalized) = match raw_hit {
        Some(e) => (e, false),
        None => match cache_key
            .as_ref()
            .and_then(|k| cache::find_entry(&l.transient, &env, &l.opts, k))
            .filter(not_stuck)
        {
            Some(e) => (e, true),
            None => {
                replay_push(ReplayEvent::Lookup(
                    raw_key.clone(),
                    cache_key.clone(),
                    None,
                ));
                l.missed.push(
                    key,
                    (raw_key, cache_key.map(|k| (k, idx2fvar.clone())), kind),
                );
                return None;
            }
        },
    };
    replay_push(ReplayEvent::Lookup(
        raw_key.clone(),
        cache_key.clone(),
        Some(entry.clone()),
    ));
    // A normalized hit, re-instantiated, also goes under the raw key.
    if normalized && let (Some(rk), Some(xs)) = (&raw_key, &lean_idx2fvar) {
        let xs = lean_obj::LArray::from_vec(xs.clone());
        let r = entry.result_q().get().map(|r| {
            r.clone()
                .with_expr(crate::meta::imports::expr_instantiate_rev(r.expr(), &xs))
        });
        let e =
            SynthInstanceCacheEntry::mk(entry.deps().clone(), lean_types::Option::from_option(r));
        l.transient = cache::insert_entry(l.transient.clone(), rk.clone(), e.clone());
        replay_push(ReplayEvent::Add(rk.clone(), e.clone(), false));
        l.pending.push((rk.clone(), e, false));
    }
    let reads = deps_reads(&mut l.extra_reads, entry.deps());
    let Some(r) = entry.result_q().get().cloned() else {
        return Some((None, reads));
    };
    // Decoded with the question's decoder (its variables all decoded; a metavariable by its name, an
    // abstracted one as an opening takes it: by its count), then instantiated with the closure's
    // variables where the entry is the normalized key's.
    let ids = crate::data::util::collect_fvars::collect_fvars(
        crate::lean_globals::lean::util::collect_f_vars::DEFAULT
            .get()
            .clone(),
        r.expr().clone(),
    );
    let known = ids.fvar_ids().iter().all(|id| {
        use lean_types::lean::expr::FVarIdApi as _;
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        chk.ctx.dec.fvar_names.contains_key(&n)
    });
    let e = if known {
        chk.ctx.dec.expr(&mut chk.st, r.expr().as_obj())
    } else {
        None
    };
    let mvars: Option<Vec<ExprId>> = r
        .mvars()
        .iter()
        .map(|m| chk.ctx.dec.expr(&mut chk.st, m.as_obj()))
        .collect();
    let mut e = e?;
    let mvars = mvars?;
    if normalized {
        e = chk.instantiate_rev(e, &idx2fvar);
    }
    let param_names = r
        .param_names()
        .iter()
        .map(|n| chk.ctx.name_id(&mut chk.st, n))
        .collect();
    Some((
        Some(AbstractResult {
            param_names,
            num_mvars: mvars.len(),
            mvars,
            expr: e,
        }),
        reads,
    ))
}

/// [`SynthHost::lean_cache_add`]: `cacheResult` for the answer `r` of the query `key`, which
/// [`lean_cache_find`] missed, into the question's view of Meta's cache and its pending
/// entries: under the raw key (where Meta can name the query's variables) and, abstracted over
/// the closure, under the normalized key.
fn lean_cache_add(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    key: ExprId,
    r: &Option<AbstractResult>,
    reads: u8,
) {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    // The query's own miss: the innermost with its key (a search that failed left the misses of the
    // queries it was making, which go with it).
    let Some(l) = state(chk).lean.as_mut() else {
        return;
    };
    let Some((raw_key, norm, kind)) = l.missed.take(key) else {
        return;
    };
    let kind = {
        use crate::meta::imports::PreprocessKind as P;
        use slean_meta_arena::synth::PreprocessKind as K;
        (match kind {
            K::NoMVars => P::NoMVars,
            K::MVarsNoOutputParams => P::MvarsNoOutputParams,
            K::MVarsOutputParams => P::MvarsOutputParams,
        }) as u8
    };
    // `cacheValue? kind abstResult? result?`: a closed answer as itself.
    let value = |a: Option<lean_types::lean::meta::basic::AbstractMVarsResult>| {
        let result = a
            .as_ref()
            .filter(|a| a.mvars().len() == 0 && a.param_names().len() == 0)
            .map(|a| a.expr().clone());
        cache::cache_value_q(
            kind,
            &lean_types::Option::from_option(a),
            lean_types::Option::from_option(result),
        )
    };
    // The question's single decoder writes back the terms it decoded as their objects.
    let raw = raw_key.and_then(|k| Some((k, value(encode_result(chk, r)?))));
    let norm = norm.and_then(|(k, xs)| {
        let abstracted = r.as_ref().map(|a| AbstractResult {
            expr: chk.abstract_fvars(a.expr, &xs),
            ..a.clone()
        });
        Some((k, value(encode_result(chk, &abstracted)?)))
    });
    let Some(l) = state(chk).lean.as_mut() else {
        return;
    };
    let env = l.env.clone();
    let deps = nested_deps(&env, &l.opts, reads);
    for (k, e, persist) in cache::cache_entries_of(deps, raw, norm, kind) {
        l.transient = cache::insert_entry(l.transient.clone(), k.clone(), e.clone());
        replay_push(ReplayEvent::Add(k.clone(), e.clone(), persist));
        l.pending.push((k, e, persist));
    }
}

/// The dependencies a nested query records (`synthInstanceCore?`'s recording): the options it read
/// (`reads`), the instance extension's generation and the hints' (when read), and the
/// environment's stamp.
fn nested_deps(
    env: &lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    reads: u8,
) -> lean_types::lean::core_m::RecordedDeps {
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_meta_arena::RecordedRead as Read;
    let read = |r: Read| reads & r as u8 != 0;
    let mut names = Vec::new();
    if read(Read::CanonInstances) {
        names.push(crate::meta::imports::canon_instances_option().0);
    }
    if read(Read::MaxSize) {
        names.push(crate::meta::imports::synth_instance_max_size_option().0);
    }
    if read(Read::MaxSynthPendingDepth) {
        names.push(crate::meta::imports::max_synth_pending_depth_option().0);
    }
    if read(Read::ExponentiationThreshold) {
        names.push(N_EXPONENTIATION_THRESHOLD.get().clone());
    }
    let mut exts = vec![crate::meta::imports::instance_extension_env_extension()];
    if read(Read::UnificationHints) {
        exts.push(crate::meta::unification_hint::hints_env_extension());
    }
    use lean_types::ProdApi as _;
    let gens: Vec<lean_types::Prod<lean_obj::Nat, lean_obj::Nat>> = exts
        .iter()
        .filter_map(|x| {
            let i = x.gen_idx_q().get().cloned()?;
            let g = crate::env::environment::env_ext_get_gen_at(env, &i);
            Some(lean_types::Prod::new(i, g))
        })
        .collect();
    lean_types::lean::core_m::RecordedDeps::mk(
        lean_obj::LArray::from_vec(names),
        opts.clone(),
        lean_obj::LArray::from_vec(gens),
        crate::meta::imports::environment_tracked_gen(env),
        env.decl_change_log().size().clone(),
        env.const_gen().clone(),
    )
}

/// The reads a Meta cache entry's dependencies `deps` stand for: the options the engine reads and
/// the hints' generation, and the other options it read, added to `extra`.
fn deps_reads(extra: &mut Vec<Name>, deps: &lean_types::lean::core_m::RecordedDeps) -> u8 {
    use lean_types::lean::core_m::RecordedDepsApi as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_meta_arena::RecordedRead as Read;
    let mut reads = 0u8;
    for n in deps.options().iter() {
        let bit = if *n == crate::meta::imports::canon_instances_option().0 {
            Read::CanonInstances
        } else if *n == crate::meta::imports::synth_instance_max_size_option().0 {
            Read::MaxSize
        } else if *n == crate::meta::imports::max_synth_pending_depth_option().0 {
            Read::MaxSynthPendingDepth
        } else if n == N_EXPONENTIATION_THRESHOLD.get() {
            Read::ExponentiationThreshold
        } else {
            if !extra.contains(n) {
                extra.push(n.clone());
            }
            continue;
        };
        reads |= bit as u8;
    }
    let hints = crate::meta::unification_hint::hints_env_extension()
        .gen_idx_q()
        .get()
        .cloned();
    if hints.is_some_and(|h| deps.ext_gens().iter().any(|d| *d.fst() == h)) {
        reads |= Read::UnificationHints as u8;
    }
    reads
}

/// The queries missing from Meta's cache whose searches run, innermost last: a query's search makes
/// queries of its own, each answered before the query that made it ([`LeanTiers::missed`]).
struct Missed<T>(Vec<(ExprId, T)>);

impl<T> Missed<T> {
    fn push(&mut self, key: ExprId, miss: T) {
        self.0.push((key, miss));
    }

    /// The miss of the query `key`, answered now: the innermost with its key. The misses after it
    /// (queries of a search that failed, never answered) go with it.
    fn take(&mut self, key: ExprId) -> Option<T> {
        let at = self.0.iter().rposition(|m| m.0 == key)?;
        self.0.drain(at..).next().map(|m| m.1)
    }
}

// ---------------------------------------------------------------------------------------------
// Unified `trace.Meta.{synthInstance,isDefEq,isLevelDefEq}*` encoding and replay into `MetaM`
// (spec 023 FR36, FR79).

pub(super) fn arena_trace_flags(m: &MetaM<'_>) -> (bool, bool) {
    if !m.inner().options().has_trace() {
        return (false, false);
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
        TR_IS_LEVEL_DEF_EQ.get(),
        TR_IS_LEVEL_DEF_EQ_STEP.get(),
        TR_IS_LEVEL_DEF_EQ_STUCK.get(),
    ]
    .into_iter()
    .any(|cls| crate::core::rt::trace::is_tracing_enabled_for(c, cls));
    (synth_tr, defeq_tr)
}

pub(super) enum EncodedArenaTrace {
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
        binders: Vec<(u32, Name, Expr)>,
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
    FoApprox {
        mvar: Expr,
        args: Vec<Expr>,
        val: Expr,
    },
    ConstApprox {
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

pub(super) fn encode_trace_expr(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Expr {
    use lean_types::lean::expr::{
        BinderInfo as LBI, ExprApi as _, FVarIdApi as _, Literal, LiteralApi as _, MVarIdApi as _,
    };
    if let Some(o) = chk.ctx.dec.original(e) {
        return o;
    }
    if let Some(x) = memo.get(&e) {
        return x.clone();
    }
    let bi = |b: TBinderInfo| match b {
        TBinderInfo::Default => LBI::Default,
        TBinderInfo::Implicit => LBI::Implicit,
        TBinderInfo::StrictImplicit => LBI::StrictImplicit,
        TBinderInfo::InstImplicit => LBI::InstImplicit,
    };
    let name = |n: NameId| chk.ctx.name_obj(&chk.st, n);
    let r = match chk.st.expr_view(e) {
        TExprView::BVar(i) => Expr::bvar(lean_obj::Nat::small(i as usize)),
        TExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => {
            match chk.ctx.dec.fvar_objs.get((i & !FOREIGN_FVAR) as usize) {
                Some(o) => {
                    Expr::fvar(<lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone())
                }
                None => Expr::fvar(trace_fvar_id(i)),
            }
        }
        TExprView::FVar(FVarId(i)) if i & slean_meta_arena::synth::TC_FVAR != 0 => {
            Expr::fvar(lean_types::lean::expr::FVarId::mk(Name::num(
                N_TC.get().clone(),
                lean_obj::Nat::from_u64((i & !slean_meta_arena::synth::TC_FVAR) as u64),
            )))
        }
        TExprView::FVar(FVarId(i)) => Expr::fvar(trace_fvar_id(i)),
        TExprView::MData(m, b) => match encode_mdata(chk, m) {
            Some(kv) => Expr::mdata(kv, encode_trace_expr(chk, b, memo)),
            None => encode_trace_expr(chk, b, memo),
        },
        TExprView::MVar(n) => Expr::mvar(lean_types::lean::expr::MVarId::mk(name(n))),
        TExprView::Sort(l) => Expr::sort(encode_level(chk, l)),
        TExprView::Const(c, ls) => {
            let us: Vec<lean_types::lean::level::Level> = chk
                .st
                .levels(ls)
                .iter()
                .map(|&l| encode_level(chk, l))
                .collect();
            Expr::r#const(name(c), lean_types::List::from_vec(us))
        }
        TExprView::App(f, a) => Expr::app(
            encode_trace_expr(chk, f, memo),
            encode_trace_expr(chk, a, memo),
        ),
        TExprView::Lam(n, d, b, i) => Expr::lam(
            name(n),
            encode_trace_expr(chk, d, memo),
            encode_trace_expr(chk, b, memo),
            bi(i),
        ),
        TExprView::Pi(n, d, b, i) => Expr::forall_e(
            name(n),
            encode_trace_expr(chk, d, memo),
            encode_trace_expr(chk, b, memo),
            bi(i),
        ),
        TExprView::Let(n, t, v, b, nondep) => Expr::let_e(
            name(n),
            encode_trace_expr(chk, t, memo),
            encode_trace_expr(chk, v, memo),
            encode_trace_expr(chk, b, memo),
            nondep,
        ),
        TExprView::NatSmall(v) => Expr::lit(Literal::nat_val(lean_obj::Nat::from_u64(v))),
        TExprView::NatBig(n) => {
            let limbs = chk.st.nat(n).to_u64_digits();
            Expr::lit(Literal::nat_val(lean_obj::Nat::from_limbs(&limbs)))
        }
        TExprView::Str(s) => Expr::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(s)))),
        TExprView::Proj(n, i, x) => Expr::proj(
            name(n),
            lean_obj::Nat::from_u64(i as u64),
            encode_trace_expr(chk, x, memo),
        ),
    };
    memo.insert(e, r.clone());
    r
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

pub(super) fn encode_arena_trace(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    evs: &[slean_meta_arena::trace::ArenaTraceEvent],
) -> Vec<EncodedArenaTrace> {
    use slean_meta_arena::level::LevelTraceEvent as L;
    use slean_meta_arena::synth::SynthTraceEvent as E;
    use slean_meta_arena::trace::{ArenaTraceEvent as A, DefEqTraceEvent as D};
    let mut memo = FxHashMap::default();
    evs.iter()
        .map(|ev| match ev {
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
                E::TryResolveEnter {
                    binders,
                    mvar_ty,
                    inst_ty,
                } => EncodedArenaTrace::TryResolveEnter {
                    binders: binders
                        .iter()
                        .map(|&(id, n, ty)| {
                            (
                                id,
                                chk.ctx.name_obj(&chk.st, n),
                                encode_trace_expr(chk, ty, &mut memo),
                            )
                        })
                        .collect(),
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
                D::FoApprox { mvar, args, val } => EncodedArenaTrace::FoApprox {
                    mvar: encode_trace_expr(chk, *mvar, &mut memo),
                    args: args
                        .iter()
                        .map(|&a| encode_trace_expr(chk, a, &mut memo))
                        .collect(),
                    val: encode_trace_expr(chk, *val, &mut memo),
                },
                D::ConstApprox { mvar, args, val } => EncodedArenaTrace::ConstApprox {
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
                    binders: binders
                        .iter()
                        .map(|&(id, n, ty)| {
                            (
                                id,
                                chk.ctx.name_obj(&chk.st, n),
                                encode_trace_expr(chk, ty, &mut memo),
                            )
                        })
                        .collect(),
                },
                D::BindingExit => EncodedArenaTrace::BindingExit,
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

/// Encodes every expression metavariable created during a traced arena call along with its
/// declared type (so Lean's delaborator knows its function arity and does not insert spurious `@`
/// on `?m a b`; `tests/elab/815b.lean`).
pub(super) fn encode_trace_mvars(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Vec<(lean_types::lean::expr::MVarId, u64, Expr)> {
    use lean_types::lean::expr::MVarIdApi as _;
    let mut memo = FxHashMap::default();
    chk.ctx
        .arena
        .created_mvar_indices()
        .iter()
        .filter_map(|&(term, idx, ty_id)| match chk.st.expr_view(term) {
            TExprView::MVar(n) => {
                let ty = encode_trace_expr(chk, ty_id, &mut memo);
                Some((
                    lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
                    idx,
                    ty,
                ))
            }
            _ => None,
        })
        .collect()
}

pub(super) fn replay_arena_trace_with_mvars(
    m: &mut MetaM<'_>,
    evs: &[EncodedArenaTrace],
    trace_mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)>,
    trace_lmvars: Vec<lean_types::lean::level::LevelMVarId>,
    user_names: &[(lean_types::lean::expr::MVarId, Name)],
) -> crate::meta::imports::MetaResult<()> {
    if evs.is_empty() {
        return Ok(());
    }
    let trace_mctx = trace_mctx(m, trace_mvars, trace_lmvars, user_names);
    let mut idx = 0;
    m.with_mctx(trace_mctx, |m| replay_arena_trace(m, evs, &mut idx))
}

/// Meta's metavariable context with the metavariables a traced native run made declared (at the
/// current local context, named as `user_names` says), for its messages.
pub(super) fn trace_mctx(
    m: &mut MetaM<'_>,
    trace_mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)>,
    trace_lmvars: Vec<lean_types::lean::level::LevelMVarId>,
    user_names: &[(lean_types::lean::expr::MVarId, Name)],
) -> lean_types::lean::metavar_context::MetavarContext {
    let mut trace_mctx = m.mctx();
    let lctx_tr = m.lctx().clone();
    let insts_tr = m.local_instances().clone();
    for (id, idx, ty) in trace_mvars {
        if crate::data::vocab::metavar_context::find_decl_q(&trace_mctx, &id)
            .get()
            .is_none()
        {
            trace_mctx = trace_mctx.with_mvar_counter(lean_obj::Nat::from_u64(idx));
            // A telescope's metavariable is named by its binder (`forallMetaTelescope`).
            let user_name = user_names
                .iter()
                .find(|(u, _)| *u == id)
                .map_or_else(Name::anonymous, |(_, n)| n.clone());
            trace_mctx = crate::data::vocab::metavar_context::add_expr_mvar_decl(
                trace_mctx,
                id,
                user_name,
                lctx_tr.clone(),
                insts_tr.clone(),
                ty,
                lean_types::lean::metavar_context::MetavarKind::Natural,
                lean_obj::Nat::small(0),
            );
        }
    }
    for id in trace_lmvars {
        trace_mctx = crate::data::vocab::metavar_context::add_level_mvar_decl(trace_mctx, id);
    }
    trace_mctx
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
            EncodedArenaTrace::TryResolveEnter {
                binders,
                mvar_ty,
                inst_ty,
            } => {
                let binders = binders.clone();
                let mvar_ty = mvar_ty.clone();
                let inst_ty = inst_ty.clone();
                *idx += 1;
                let run =
                    |m: &mut MetaM<'_>, idx: &mut usize| -> crate::meta::imports::MetaResult<()> {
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
                        Ok(())
                    };
                if binders.is_empty() {
                    run(m, idx)?;
                } else {
                    let mut lctx = m.lctx().clone();
                    for (id, name, ty) in binders {
                        lctx = crate::data::vocab::local_context::mk_local_decl(
                            lctx,
                            trace_fvar_id(id),
                            name,
                            ty,
                            lean_types::lean::expr::BinderInfo::Default,
                            lean_types::lean::local_context::LocalDeclKind::Default,
                        );
                    }
                    m.with_lctx(lctx, |m| run(m, idx))?;
                }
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
            EncodedArenaTrace::DefEqEnter { t, s, transparency } => {
                let (t, s, tr) = (t.clone(), s.clone(), *transparency);
                *idx += 1;
                let _: crate::meta::imports::MetaResult<bool> = with_trace_node_before(
                    m,
                    TR_IS_DEF_EQ.get(),
                    bool_trace_result,
                    |m| {
                        let print = crate::data::data::options::get_bool(
                            m.options(),
                            TR_PRINT_TRANSPARENCY.get(),
                            false,
                        );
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
            EncodedArenaTrace::FoApprox { mvar, args, val } => {
                let (mv, args, val) = (mvar.clone(), args.clone(), val.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_FO_APPROX.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_FO_APPROX.get(),
                        m!(mv, " ", msg_exprs_list(&args), " := ", val),
                    )?;
                }
            }
            EncodedArenaTrace::ConstApprox { mvar, args, val } => {
                let (mv, args, val) = (mvar.clone(), args.clone(), val.clone());
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_IS_DEF_EQ_CONST_APPROX.get()) {
                    add_trace(
                        m,
                        TR_IS_DEF_EQ_CONST_APPROX.get(),
                        m!(mv, " ", msg_exprs_list(&args), " := ", val),
                    )?;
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
                let binders = binders.clone();
                *idx += 1;
                let mut lctx = m.lctx().clone();
                for (id, name, ty) in binders {
                    lctx = crate::data::vocab::local_context::mk_local_decl(
                        lctx,
                        trace_fvar_id(id),
                        name,
                        ty,
                        lean_types::lean::expr::BinderInfo::Default,
                        lean_types::lean::local_context::LocalDeclKind::Default,
                    );
                }
                m.with_lctx(lctx, |m| {
                    replay_arena_trace(m, evs, idx)?;
                    if matches!(evs.get(*idx), Some(EncodedArenaTrace::BindingExit)) {
                        *idx += 1;
                    }
                    Ok(())
                })?;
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
            | EncodedArenaTrace::LevelExit { .. } => break,
        }
    }
    Ok(())
}

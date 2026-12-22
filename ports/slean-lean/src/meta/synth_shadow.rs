//! Native type class resolution (spec 023 FR83): each outermost `SynthInstance.main` (the new
//! metavariable context depth already entered) is answered by slean-meta-arena's `synth` engine.
//! The question is decoded into the thread's persistent overlay (the context before the search,
//! its unassigned metavariables, the local instances, the name generator), the engine runs, and
//! its answer (`AbstractMVarsResult`) is encoded back, the name generator advanced past the names
//! it took. Where it declines, Lean's search answers. With `SLEAN_DEBUG=synth-shadow`, Lean's
//! search answers every question and the native answer is compared with it (counts at exit);
//! `SLEAN_DEBUG=synth-shadow-steps` adds the engine's steps to the differing samples.

use super::*;
use crate::meta::discr_tree::types::{TrieCase as ObjTrieView, discr_trie_force, discr_trie_view};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key as ObjKey, KeyView, Trie};
use slean_meta_arena::discr::{Key, LitKey, TrieSource, TrieView};
use slean_meta_arena::synth::{AbstractResult, InstanceEntry, SynthHost};

crate::static_name! {
    N_EXPONENTIATION_THRESHOLD = "exponentiation.threshold";
    N_SHIFT_LEFT_THRESHOLD = "shiftLeft.threshold";
}

/// Heartbeats charged per term the native search makes (spec 001 FR5's heuristic): Lean's search
/// allocates about 9 heartbeats per term the native one makes (Mathlib's Order/Field/Basic: 6.1M
/// heartbeats, 690K terms), and charging less than half of it keeps a search's count below Lean's
/// while a runaway one, whose terms grow, still meets `synthInstance.maxHeartbeats` in step.
const HEARTBEATS_PER_TERM: u64 = 4;

/// Heartbeats charged per step besides those for its terms: a search whose terms are all shared
/// (e.g. an infinite typeclass loop like `tcloop.lean`) meets `synthInstance.maxHeartbeats`
/// natively in linear time without needing an Obj fallback (spec 023 FR39, spec 001 FR5). Below
/// what a Lean step allocates besides its terms: in a chain of instance applications (`A 20050`
/// from `instance [A n] : A n.succ`, two steps a link) Lean spends about 528 heartbeats a link,
/// and 500 a step made the native search twice as dear, a timeout where Lean fails cleanly.
const HEARTBEATS_PER_STEP: u64 = 150;

crate::static_name! {
    TR_SYNTH = "Meta.synthInstance";
    TR_INSTANCES = "Meta.synthInstance.instances";
    TR_APPLY = "Meta.synthInstance.apply";
    TR_TRY_RESOLVE = "Meta.synthInstance.tryResolve";
    TR_ANSWER = "Meta.synthInstance.answer";
    TR_NEW_ANSWER = "Meta.synthInstance.newAnswer";
    TR_UNUSED_ARGS = "Meta.synthInstance.unusedArgs";
    TR_RESUME = "Meta.synthInstance.resume";
    TR_CACHE = "Meta.synthInstance.cache";
    TR_SYNTH_PENDING = "Meta.synthPending";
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
    /// `synthInstance.maxHeartbeats` (times 1000; 0: no limit).
    max_heartbeats: u64,
    /// The overlay's terms at the last step (the terms made since are charged).
    terms: usize,
    /// `synthInstance.maxSize`: a nested resolution's maximum answer size.
    max_size: usize,
    /// The nested resolutions' answers whose keys have metavariables (this resolution's only).
    nested_open: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, Deps),
    >,
    /// The nested resolutions' answers whose keys mention the engine's own variables
    /// ([`slean_meta_arena::synth::NestedTier::Telescope`]), from [`SynthSeed::nested_telescope`]
    /// and back: kept across the question's resolutions.
    nested_telescope: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, Deps),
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
    /// The first type `getInstances` was asked for that is not a class ([`SynthHost::not_a_class`]).
    not_a_class: Option<ExprId>,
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
#[derive(Default)]
pub(crate) struct LeanDeps {
    reads: u8,
    classes: Vec<Name>,
}

impl LeanDeps {
    /// What the question `chk` answers noted so far.
    pub(crate) fn noted(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> LeanDeps {
        chk.ctx.deps.borrow().in_lean(chk)
    }

    /// The options it read.
    fn options(&self) -> Vec<Name> {
        use slean_meta_arena::RecordedRead as Read;
        let mut names = Vec::new();
        for (read, name) in [
            (
                Read::CanonInstances,
                crate::meta::imports::canon_instances_option().0,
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

/// A nested query's entry for Meta's resolution cache: its key's in `raw`, or its type's in
/// `shared`.
enum NewEntry {
    Raw(
        lean_types::lean::meta::basic::SynthInstanceCacheKey,
        lean_types::lean::meta::basic::SynthInstanceCacheEntry,
    ),
    Shared(
        lean_types::lean::meta::basic::SynthInstanceCacheKey,
        lean_types::lean::meta::basic::SynthInstanceSharedEntry,
    ),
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

/// A nested query whose search runs: what its answer is filed under ([`LeanTiers::missed`]).
struct Miss {
    /// Its raw key, where Meta can name its variables.
    raw: Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
    /// Its type alone: the key, and the normalization of its variables, which the local instances
    /// the answer rests on extend. A query without metavariables' only.
    shared: Option<(
        lean_types::lean::meta::basic::SynthInstanceCacheKey,
        slean_meta_arena::synth::NormSt,
    )>,
    kind: slean_meta_arena::synth::PreprocessKind,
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
    /// queries of its own), for their answers ([`SynthHost::lean_cache_add`]).
    missed: Missed<Miss>,
    /// What Meta's cache gets with the question's answer, in order, and whether its persistent tier
    /// does too (`modifySynthCache f persist`).
    pending: Vec<(NewEntry, bool)>,
    /// The raw key of the last entry in [`LeanTiers::pending`] that has one ([`SynthMemo::marker`]).
    last_raw: Option<lean_types::lean::meta::basic::SynthInstanceCacheKey>,
    /// The options the entries the question used recorded, beyond the engine's reads.
    extra_reads: Vec<Name>,
    /// Whether the question made a query ([`SynthHost::query_starts`]).
    asked: bool,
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
    /// The erased-instances set object the hidden answers are for.
    erased: Option<Obj>,
    hidden: FxHashMap<NameId, bool>,
    /// Exporting, which instances the exported environment `exported_env` hides too (kept alive:
    /// its address is the answers' identity), with the erased set.
    exported_env: Option<Obj>,
    hidden_exported: FxHashMap<NameId, bool>,
    /// The nested resolutions' answers ([`SynthHost::nested_cache`]) while `nested_stamp` and
    /// `nested_options` hold: kept across questions, as Meta's resolution cache keeps them.
    nested: slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        (Option<AbstractResult>, Deps),
    >,
    /// The environment's `trackedGen` and `declChangeLog` size (while they stay, no environment
    /// dependency of an answer changed: `validEnvDeps`), and whether the environment is exporting
    /// (which instances are visible, a key component of Lean's).
    nested_stamp: Option<(u64, u64, bool)>,
    /// The options object the nested answers were found under (kept alive: its address tells it).
    /// Lean's keys hold the option flags and whether the search is traced, and its entries every
    /// other option the search read (spec 023 FR97).
    nested_options: Option<Obj>,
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
    /// What holds for a question in `ctx` with the erased instances `erased`: hidden answers stay
    /// while the erased set is the same, and nested answers while the environment and the options
    /// object are and the question's Meta state is the one they were kept with (`same_meta`:
    /// [`SynthMemo::marker`]).
    fn refresh(&mut self, ctx: &MetaCtx<'_>, erased: &Obj, same_meta: bool) {
        if self.erased.as_ref().map(|e| e.addr()) != Some(erased.addr()) {
            self.hidden.clear();
            self.hidden_exported.clear();
            self.erased = Some(erased.clone());
        }
        let env = &ctx.env;
        let stamp = (
            crate::env::environment::tracked_gen(env)
                .to_u64()
                .unwrap_or(u64::MAX),
            env.decl_change_log().size().to_u64().unwrap_or(u64::MAX),
            env.is_exporting(),
        );
        let same_options = self
            .nested_options
            .as_ref()
            .is_some_and(|o| o.ptr_eq(&ctx.options));
        if !same_meta || !same_options || self.nested_stamp != Some(stamp) {
            self.nested.clear();
            self.nested_stamp = Some(stamp);
            self.nested_options = Some(ctx.options.clone());
        }
    }
}

slean_base::session_cache! {
    /// What [`LeanTiers::keep`] kept for [`LeanTiers::flush_kept`]: its question's environment.
    /// spec 003 FR22: the bound session's (a question ending without a flush left it in a plain
    /// thread-local, its session's environment kept by an idle worker).
    state static KEPT_TIERS: std::cell::RefCell<Option<Box<LeanTiers>>> = std::cell::RefCell::new(None);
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
                Key::Lit(LitKey::Nat(super::big_uint(val)))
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
        priority: super::priority(e.priority()),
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
            _ => unreachable!("discr_trie_force returns Chain or Node"),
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
        if let Some(l) = &mut state(chk).lean {
            l.asked = true;
        }
    }

    fn check_system(chk: &mut slean_meta_arena::Checker<'_, Self>) -> slean_kernel::R<()> {
        // `SynthInstance.checkSystem` (spec 023 FR39), its heartbeats charged natively.
        let s = state(chk);
        s.steps += 1;
        let terms = chk.st.num_local_exprs();
        let s = state(chk);
        lean_obj::charge(
            HEARTBEATS_PER_STEP + HEARTBEATS_PER_TERM * terms.saturating_sub(s.terms) as u64,
        );
        s.terms = terms;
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
    ) -> slean_kernel::R<Vec<InstanceEntry>> {
        let Some(mut tree) = state(chk).tree.take() else {
            // Nested resolution triggered during `get_unify` (e.g. smart unfolding's `synthPending`
            // on a match inside a type argument): run against a fresh `InstTree` handle over the
            // same global discrimination tree without aliasing the outer lookup's memo.
            let globals = state(chk).globals.clone();
            let mut tmp = InstTree::new(&globals, SynthMemo::default());
            return slean_meta_arena::discr::get_unify(chk, &mut tmp, ty);
        };
        let r = slean_meta_arena::discr::get_unify(chk, &mut tree, ty);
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
        v: (Option<AbstractResult>, Deps),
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
        (Option<AbstractResult>, Deps),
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
    ) -> slean_kernel::R<Option<(Option<AbstractResult>, Deps)>> {
        Ok(lean_cache_find(chk, key, kind))
    }

    fn lean_cache_add(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        key: ExprId,
        value: &Option<AbstractResult>,
        deps: &Deps,
    ) {
        lean_cache_add(chk, key, value, deps);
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
    static ON: crate::sync::OnceLock<bool> = crate::sync::OnceLock::new();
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

static COUNTS: crate::sync::Mutex<Option<Counts>> = crate::sync::Mutex::new(None);

fn with_counts(f: impl FnOnce(&mut Counts)) {
    if !stats_enabled() {
        return;
    }
    static HOOKED: crate::sync::Once = crate::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let Some(c) = g.as_ref() else {
                return;
            };
            slean_base::eprintln!(
                "synth-native: answered {}, declined {}, skipped {} (at most {} steps)",
                c.answered,
                c.declined,
                c.skipped,
                c.max_steps
            );
            let mut rs: Vec<_> = c.decline_reasons.iter().collect();
            rs.sort_by(|a, b| b.1.cmp(a.1));
            for (r, n) in rs.iter().take(15) {
                slean_base::eprintln!("synth-native declined {n}: {r}");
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
    use lean_types::init::meta_types::NameGeneratorApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let opts = synth_options(&m.inner().options());
    let same_meta = {
        use lean_types::lean::meta::basic::SynthInstanceCacheApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let marker = super::top_synth_marker();
        marker.is_some_and(|k| m.with_state(|s| s.cache().synth_instance().raw().contains(&k)))
    };
    let (synth_tracing, defeq_tracing) = arena_trace_flags(m);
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
    // spec 001 DEC-9: a search follows Meta's inference cache only for the types whose inference
    // takes names; under `diagnostics`, the caches whose misses count unfoldings (spec 027 FR43).
    ctx.meta_tiers = Some(meta_tiers::MetaTiers::of(m, false, diag_on));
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
        max_heartbeats: opts.max_heartbeats.unwrap_or(0),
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
        not_a_class: None,
    }));
    let fallback = ctx.constants();
    enum Out {
        Answered,
        Declined(String),
        Skipped,
    }
    let _locals_guard = super::guard_persist_locals(meta_locals);
    // The native answer, encoded (when promoted).
    let mut promoted: Option<Option<lean_types::lean::meta::basic::AbstractMVarsResult>> = None;
    let mut promoted_stuck = false;
    let mut promoted_stop: Option<slean_meta_arena::DefEqStop> = None;
    let mut promoted_failed: Option<super::InferFailed> = None;
    // `getInstances` threw `type class instance expected` on the question's own goal.
    let mut promoted_not_a_class = false;
    // The search met a constant the environment does not have (`getUnfoldableConst?` throws).
    let mut promoted_thrown: Option<Native> = None;
    // The generator's index after the native search, where its answer stands (or it ended stuck).
    let mut native_ngen: Option<u64> = None;
    let mut too_big = false;
    let mut diag_names: Vec<Name> = Vec::new();
    let mut diag_unfolds: Vec<(Name, u64)> = Vec::new();
    let mut axiom_names: Vec<Name> = Vec::new();
    let mut trace_out: Vec<EncodedArenaTrace> = Vec::new();
    let mut trace_mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)> = Vec::new();
    let mut trace_lmvars: Vec<lean_types::lean::level::LevelMVarId> = Vec::new();
    let mut deps = LeanDeps::default();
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
                let tid = chk.ctx.dec.expr(&mut chk.st, ty.as_obj());
                let kid = chk.ctx.dec.expr(&mut chk.st, key_ty.as_obj());
                let mut li = Vec::new();
                for (c, fv) in &local_insts {
                    let fid = chk.ctx.dec.expr(&mut chk.st, fv.as_obj());
                    let cid = chk.ctx.name_id(&mut chk.st, c);
                    li.push((cid, fid));
                }
                let lazy = state(chk).lean.is_some();
                if !lazy {
                    let mut roots = vec![tid];
                    roots.extend(li.iter().map(|&(_, f)| f));
                    chk.ctx.dec.collect(&mut chk.st, &roots);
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
                memo.refresh(&chk.ctx, &erased, same_meta);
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
                        promoted_stop = chk.ctx.defeq_stop.take();
                        promoted_failed = super::infer_throw(chk, &e);
                        if promoted_stop.is_some() || promoted_failed.is_some() {
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        if state(chk).not_a_class == Some(tid) {
                            promoted_not_a_class = true;
                            native_ngen = Some(chk.ctx.arena.ngen.idx);
                            return Out::Answered;
                        }
                        super::note_thrown(chk, &e);
                        promoted_thrown = super::take_thrown(chk)
                            .map(Native::Thrown)
                            .or_else(|| super::infer_throw(chk, &e).map(Native::InferFailed));
                        if promoted_thrown.is_some() {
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
            deps = LeanDeps::noted(chk);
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
    // What the search recorded, however it ended: an exception is thrown after it, below.
    record_search_deps(m.inner_mut(), deps)?;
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
    if let Some(idx) = native_ngen
        && idx > ngen_after.to_u64().unwrap_or(0)
    {
        m.inner_mut().state().update(|s| {
            let g = s.ngen().clone().with_idx(lean_obj::Nat::from_u64(idx));
            s.with_ngen(g)
        });
    }
    if let Some(stop) = promoted_stop {
        super::throw_stop(m, stop)?;
    }
    if let Some((t, lctx)) = promoted_failed {
        return m.with_lctx(lctx, |m| super::throw_infer(m, t));
    }
    if promoted_stuck {
        return Ok(Native::Stuck);
    }
    if promoted_not_a_class {
        return Ok(Native::NotAClass);
    }
    if let Some(t) = promoted_thrown {
        return Ok(t);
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
            super::proj_index(chk, i)?,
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

/// A promoted question's native outcome.
pub(crate) enum Native {
    Answer(Option<lean_types::lean::meta::basic::AbstractMVarsResult>),
    /// `isDefEqStuck`, thrown as Lean's.
    Stuck,
    /// The goal's type is not a class: `getInstances` throws Lean's `type class instance
    /// expected`.
    NotAClass,
    /// The search met a constant where Meta throws.
    Thrown(super::Thrown<Name>),
    /// An inference of the search failed.
    InferFailed(super::InferFailed),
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
            last_raw: None,
            extra_reads: Vec::new(),
            asked: false,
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
        (Option<AbstractResult>, Deps),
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
            last_raw: None,
            extra_reads: Vec::new(),
            asked: false,
        })
    }

    pub(crate) fn is_empty_output(&self) -> bool {
        self.pending.is_empty() && self.extra_reads.is_empty() && !self.marks()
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
    pub(crate) fn flush(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        if self.marks() {
            m.inner_mut().state().update(|s| {
                let env = crate::env::environment::mark_recording_start(s.env().clone());
                s.with_env(env)
            });
        }
        for n in &self.extra_reads {
            crate::meta::synth_instance::get_recorded_option_raw(m.inner_mut(), n)?;
        }
        for (e, persist) in self.pending {
            crate::meta::synth_instance::cache::modify_synth_cache(m, persist, |c| e.insert(c));
        }
        Ok(())
    }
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
    use crate::core::rt::options::nat_of;
    let max_size = nat_of(opts, crate::meta::imports::synth_instance_max_size_option());
    let hb = crate::meta::synth_instance::get_max_heartbeats(opts);
    let r = SynthOptions {
        canon,
        max_size: max_size.saturating_usize(),
        // `0` in Lean means unlimited heartbeats; all budgets run natively (FR39).
        max_heartbeats: Some(hb.to_u64().unwrap_or(u64::MAX)),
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
    // The nested answers this question's earlier resolutions kept hold too.
    let same_meta = memo.question == Some(seed.id) || {
        use lean_types::lean::meta::basic::SynthInstanceCacheApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        match (&memo.marker, seed.lean.as_ref()) {
            (Some(k), Some(l)) => l.transient.raw().contains(k),
            _ => false,
        }
    };
    memo.refresh(&chk.ctx, &erased, same_meta);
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
        max_heartbeats: seed.opts.max_heartbeats.unwrap_or(0),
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
        not_a_class: None,
    }));
    let r = f(chk);
    if let Some(mut s) = chk.ctx.synth.take() {
        let last_marker = s.lean.as_ref().and_then(|l| l.last_raw.clone());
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
        // Lean's declaration of a metavariable the question came with. One made since is not in the
        // question's context, known to Lean's code or not (a closure the native `simp` calls sees
        // the engine's, and makes some): the engine's declaration says where it was made.
        let declared = m.and_then(|m| {
            let (_, id) = chk.ctx.mvar_ids.iter().find(|(t, _)| *t == m)?;
            crate::meta::meta_basic::mctx_find_decl(&seed.mctx, id)
        });
        // The local instances of the engine's own binders in the metavariable's context, after
        // the question's.
        let mut binder_insts: Vec<(NameId, ExprId)> = Vec::new();
        let lean_insts: Vec<lean_types::lean::metavar_context::LocalInstance> = match declared {
            Some(d) => d.local_instances().iter().cloned().collect(),
            // Lean's declaration would have the local instances of the context it was made in, the
            // question's own when that is the question's context.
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
        // The kept nested answers hold while the question's Meta cache is the one they were kept
        // with ([`SynthMemo::marker`]).
        // The nested answers this question's earlier resolutions kept hold too.
        let same_meta = memo.question == Some(seed.id) || {
            use lean_types::lean::meta::basic::SynthInstanceCacheApi as _;
            use slean_rt::containers::PersistentHashMapExt as _;
            match (&memo.marker, seed.lean.as_ref()) {
                (Some(k), Some(l)) => l.transient.raw().contains(k),
                _ => false,
            }
        };
        memo.refresh(&chk.ctx, &erased, same_meta);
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
            max_heartbeats: seed.opts.max_heartbeats.unwrap_or(0),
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
pub(crate) fn env_mark(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> usize {
    pending_tiers(chk).map_or(0, |l| l.pending.len())
}

/// `checkpointDefEq`'s `s.restore` ([`slean_meta_arena::ArenaCtx::env_rollback`]): the entries
/// filed since `mark` leave Meta's environment (its persistent tier, which `restore` resets) and
/// stay in its transient cache (which `restore` keeps).
pub(crate) fn env_rollback(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, mark: usize) {
    if let Some(l) = pending_tiers(chk) {
        for (_, persist) in l.pending.iter_mut().skip(mark) {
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

type CacheKey = lean_types::lean::meta::basic::SynthInstanceCacheKey;

/// The local instances `insts`, as Meta's.
fn encode_local_insts(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    insts: &[(NameId, ExprId)],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>> {
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let insts = insts.iter().map(|&(c, f)| {
        Some(lean_types::lean::metavar_context::LocalInstance::mk(
            chk.ctx.name_obj(&chk.st, c),
            encode_expr(chk, f, memo)?,
        ))
    });
    Some(lean_obj::LArray::from_vec(insts.collect::<Option<_>>()?))
}

/// The terms `es`, as Meta's.
fn encode_exprs(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    es: &[ExprId],
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<lean_obj::LArray<Expr>> {
    let es = es.iter().map(|&e| encode_expr(chk, e, memo));
    Some(lean_obj::LArray::from_vec(es.collect::<Option<_>>()?))
}

/// What Meta's cache files a nested query of kind `kind` and key type `key` under: its raw key, where
/// Meta can name its variables, and its type alone, for a query without metavariables
/// (`synthInstanceCore?`'s `rawKey`, `typeSt?` and `baseKey?`).
fn miss_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    key: ExprId,
    kind: slean_meta_arena::synth::PreprocessKind,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Miss> {
    use lean_types::lean::meta::basic::SynthInstanceCacheKeyApi as _;
    let depth = slean_meta_arena::ArenaCtx::config(&chk.ctx).synth_pending_depth;
    let max = <MetaCtx as SynthHost>::max_result_size(chk);
    let base_key = state(chk).lean.as_ref()?.base_key.clone();
    let of = |ty| {
        base_key
            .clone()
            .with_type(ty)
            .with_synth_pending_depth(lean_obj::Nat::from_u64(depth as u64))
            .with_max_result_size(lean_obj::Nat::from_u64(max as u64))
    };
    // With the query's own local instances (a pending metavariable's are its declaration's, not the
    // question's: `synthPending` resolves in the metavariable's context), and all of them the
    // question's own variables.
    let insts = <MetaCtx as slean_meta_arena::ArenaCtx>::local_instances(chk).clone();
    let named = |&(_, f): &(NameId, ExprId)| matches!(chk.st.expr_view(f), TExprView::FVar(FVarId(i)) if i & slean_meta_arena::ctx::FOREIGN_FVAR != 0);
    let raw = if insts.iter().all(named) {
        let ty = encode_expr(chk, key, memo);
        let insts = encode_local_insts(chk, &insts, memo);
        ty.zip(insts).map(|(ty, i)| of(ty).with_local_insts(i))
    } else {
        None
    };
    let shared = if kind == slean_meta_arena::synth::PreprocessKind::NoMVars {
        slean_meta_arena::synth::NormSt::of_type(chk, key).and_then(|st| {
            let base = st.extend_joint(chk, key, &[])?;
            let types = encode_exprs(chk, &base.types, memo)?;
            let k = of(encode_expr(chk, base.norm_type, memo)?)
                .with_local_insts(lean_obj::LArray::new())
                .with_norm_f_var_types(types);
            Some((k, st))
        })
    } else {
        None
    };
    Some(Miss { raw, shared, kind })
}

/// The current context's local instances of the classes `classes`, normalized jointly with the type
/// `key` from its own normalization `st` (`SynthNorm.extendJoint?` of `localInsts.filter`).
fn relevant_norm(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    st: &slean_meta_arena::synth::NormSt,
    key: ExprId,
    classes: &[NameId],
) -> Option<slean_meta_arena::synth::Norm> {
    let insts = <MetaCtx as slean_meta_arena::ArenaCtx>::local_instances(chk).iter();
    let rel: Vec<_> = insts
        .filter(|(c, _)| classes.contains(c))
        .copied()
        .collect();
    st.extend_joint(chk, key, &rel)
}

/// `findRelevantResult?` in the shared entries of `base_key`: the one whose relevant local instances
/// are the current context's, with the closure its result is abstracted over.
fn find_relevant(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    base_key: &CacheKey,
    st: &slean_meta_arena::synth::NormSt,
    key: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<(
    lean_types::lean::meta::basic::SynthInstanceCacheEntry,
    Vec<ExprId>,
)> {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        SynthInstanceCacheEntryApi as _, SynthInstanceRelevantLocalInsts,
        SynthInstanceRelevantLocalInstsApi as _, SynthInstanceSharedEntryApi as _,
    };
    let l = state(chk).lean.as_ref()?;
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
        let at = at.unwrap_or_else(|| {
            let ids = classes.iter().map(|c| chk.ctx.name_id(&mut chk.st, c));
            let ids: Vec<NameId> = ids.collect();
            let ctx = relevant_norm(chk, st, key, &ids).and_then(|n| {
                let rel = SynthInstanceRelevantLocalInsts::mk(
                    classes.clone(),
                    encode_local_insts(chk, &n.canon_local_insts, memo)?,
                    encode_exprs(chk, &n.types, memo)?,
                );
                Some((rel, n.idx2fvar))
            });
            current.push((classes.clone(), ctx));
            current.len() - 1
        });
        if let Some((rel, xs)) = &current[at].1
            && cache::relevant_beq(rel, e.relevant())
        {
            return Some((e.to_synth_instance_cache_entry().clone(), xs.clone()));
        }
    }
    None
}

/// [`SynthHost::lean_cache_find`]: Meta's `findCachedResult?` for a nested query's raw key, then
/// `findRelevantResult?` for its type alone, whose entry, re-instantiated, also goes under the raw key,
/// as `synthInstanceCore?` puts it. The entry's value decoded, with what it rests on; `None` where
/// Meta's cache has no entry, or one the engine cannot take (over a variable the question did not
/// decode): its search runs, and files its answer.
fn lean_cache_find(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    key: ExprId,
    kind: slean_meta_arena::synth::PreprocessKind,
) -> Option<(Option<AbstractResult>, Deps)> {
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        AbstractMVarsResultApi as _, SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _,
    };
    let mut memo = FxHashMap::default();
    let miss = miss_of(chk, key, kind, &mut memo)?;
    let l = state(chk).lean.as_ref()?;
    let raw_hit = miss.raw.as_ref();
    let raw_hit = raw_hit.and_then(|k| cache::find_entry(&l.transient, &l.env, &l.opts, k));
    let hit = match (raw_hit, &miss.shared) {
        (Some(e), _) => Some((e, None)),
        (None, Some((k, st))) => {
            let hit = find_relevant(chk, k, st, key, &mut memo);
            hit.map(|(e, xs)| (e, Some(xs)))
        }
        (None, None) => None,
    };
    let Some((entry, value)) = hit.and_then(|(e, xs)| {
        let value = decode_value(chk, e.result_q().get(), xs.as_deref().unwrap_or(&[]))?;
        if let (Some(k), Some(xs)) = (&miss.raw, &xs)
            && let Some(xs) = encode_exprs(chk, xs, &mut memo)
        {
            let r = e.result_q().get().map(|r| {
                r.clone()
                    .with_expr(crate::meta::imports::expr_instantiate_rev(r.expr(), &xs))
            });
            let r = lean_types::Option::from_option(r);
            let e = SynthInstanceCacheEntry::mk(e.deps().clone(), r);
            file(chk, NewEntry::Raw(k.clone(), e), false);
        }
        Some((e, value))
    }) else {
        state(chk).lean.as_mut()?.missed.push(key, miss);
        return None;
    };
    // The entry's dependencies become the enclosing query's (`RecordedDeps.mergeInto`).
    let deps = deps_of(chk, entry.deps());
    Some((value, deps))
}

/// Puts `e` into the question's view of Meta's cache, and Meta's with its answer.
fn file(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: NewEntry, persist: bool) {
    if let Some(l) = state(chk).lean.as_mut() {
        l.transient = e.insert(l.transient.clone());
        if let NewEntry::Raw(k, _) = &e {
            l.last_raw = Some(k.clone());
        }
        l.pending.push((e, persist));
    }
}

/// A Meta cache entry's value, decoded with the question's decoder (a metavariable by its name, an
/// abstracted one as an opening takes it: by its count), the variables `xs` in place of those its
/// result is abstracted over. `None` over a variable the question did not decode.
fn decode_value(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: Option<&lean_types::lean::meta::basic::AbstractMVarsResult>,
    xs: &[ExprId],
) -> Option<Option<AbstractResult>> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let Some(r) = r else {
        return Some(None);
    };
    let ids = crate::data::util::collect_fvars::collect_fvars(
        crate::data::util::collect_fvars::inst_empty_collection_state(),
        r.expr().clone(),
    );
    let known = ids.fvar_ids().iter().all(|id| {
        use lean_types::lean::expr::FVarIdApi as _;
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        chk.ctx.dec.fvar_names.contains_key(&n)
    });
    if !known {
        return None;
    }
    let e = chk.ctx.dec.expr(&mut chk.st, r.expr().as_obj());
    let mvars = r.mvars().iter();
    let mvars = mvars.map(|m| chk.ctx.dec.expr(&mut chk.st, m.as_obj()));
    let mvars: Vec<ExprId> = mvars.collect();
    let names = r.param_names().iter();
    let param_names = names.map(|n| chk.ctx.name_id(&mut chk.st, n)).collect();
    Some(Some(AbstractResult {
        param_names,
        num_mvars: mvars.len(),
        mvars,
        expr: chk.instantiate_rev(e, xs),
    }))
}

/// [`SynthHost::lean_cache_add`]: `cacheResult`, then `cacheRelevantResult`, for the value `value` of
/// the query `key`, which [`lean_cache_find`] missed and whose answer rests on `deps`.
fn lean_cache_add(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    key: ExprId,
    value: &Option<AbstractResult>,
    deps: &Deps,
) {
    use crate::meta::imports::PreprocessKind as P;
    use crate::meta::synth_instance::cache;
    use lean_types::lean::meta::basic::{
        SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _, SynthInstanceRelevantLocalInsts,
        SynthInstanceRelevantLocalInstsApi as _, SynthInstanceSharedEntry,
        SynthInstanceSharedEntryApi as _,
    };
    use slean_meta_arena::synth::PreprocessKind as K;
    // The query's own miss: the innermost with its key (a search that failed left the misses of the
    // queries it was making, which go with it).
    let Some(l) = state(chk).lean.as_mut() else {
        return;
    };
    let Some(Miss { raw, shared, kind }) = l.missed.take(key) else {
        return;
    };
    let kind = match kind {
        K::NoMVars => P::NoMVars,
        K::MVarsNoOutputParams => P::MvarsNoOutputParams,
        K::MVarsOutputParams => P::MvarsOutputParams,
    } as u8;
    let (env, opts) = (l.env.clone(), l.opts.clone());
    let log = cache::entry_deps(&recorded_deps(&env, &opts, deps.in_lean(chk)));
    // The question's single decoder writes back the terms it decoded as their objects.
    if let Some(k) = raw
        && let Some(r) = encode_result(chk, value)
    {
        let r = lean_types::Option::from_option(r);
        let persist = cache::raw_persists(kind, &k, &r);
        let e = SynthInstanceCacheEntry::mk(log.clone(), r);
        file(chk, NewEntry::Raw(k, e), persist);
    }
    if let Some((k, st)) = shared
        && let Some(n) = relevant_norm(chk, &st, key, &deps.classes)
    {
        let mut memo = FxHashMap::default();
        let abstracted = value.as_ref().map(|a| AbstractResult {
            expr: chk.abstract_fvars(a.expr, &n.idx2fvar),
            ..a.clone()
        });
        // A result mentioning other free variables is not determined by the key.
        let open = abstracted
            .as_ref()
            .is_some_and(|a| chk.st.expr(a.expr).has_fvar());
        let canon = encode_local_insts(chk, &n.canon_local_insts, &mut memo);
        let types = encode_exprs(chk, &n.types, &mut memo);
        if !open
            && let Some(r) = encode_result(chk, &abstracted)
            && let (Some(canon), Some(types)) = (canon, types)
        {
            let classes = deps.in_lean(chk).classes;
            let relevant = SynthInstanceRelevantLocalInsts::mk(
                lean_obj::LArray::from_vec(classes),
                canon,
                types,
            );
            let persist = abstracted.is_none_or(|a| a.is_closed());
            let e = SynthInstanceCacheEntry::mk(log, lean_types::Option::from_option(r));
            let e = SynthInstanceSharedEntry::mk(e, relevant);
            file(chk, NewEntry::Shared(k, e), persist);
        }
    }
}

/// `deps` as a nested query's log (`synthInstanceCore?`'s recording, in `env` under `opts`).
fn recorded_deps(
    env: &lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    deps: LeanDeps,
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
        deps.note_read(if *n == crate::meta::imports::canon_instances_option().0 {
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
            if let Some(l) = state(chk).lean.as_mut()
                && !l.extra_reads.contains(n)
            {
                l.extra_reads.push(n.clone());
            }
            continue;
        });
    }
    let hints = crate::meta::unification_hint::hints_env_extension();
    let hints = hints.gen_idx_q().get().cloned();
    if hints.is_some_and(|h| log.ext_gens().iter().any(|d| *d.fst() == h)) {
        deps.note_read(Read::UnificationHints);
    }
    deps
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

/// Whether a native question in `m` records its searches' trace, and its unifications' and checks'.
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
        TR_CACHE.get(),
        TR_SYNTH_PENDING.get(),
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
    NestedCache {
        ty: Expr,
        cached: bool,
    },
    Pending {
        mvar: Option<Expr>,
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
            super::proj_index(chk, i).unwrap_or_else(|| lean_obj::Nat::small(i as usize)),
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
                E::NestedCache { ty, cached } => EncodedArenaTrace::NestedCache {
                    ty: encode_trace_expr(chk, *ty, &mut memo),
                    cached: *cached,
                },
                E::Pending { mvar } => EncodedArenaTrace::Pending {
                    mvar: mvar.map(|m| encode_trace_expr(chk, m, &mut memo)),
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
        use crate::data::vocab::metavar_context::{add_level_mvar_decl, find_level_index_q};
        if find_level_index_q(&trace_mctx, &id).get().is_none() {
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
            EncodedArenaTrace::NestedCache { ty, cached } => {
                let ty = ty.clone();
                let what = if *cached { "cached: " } else { "new: " };
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_CACHE.get()) {
                    add_trace(m, TR_CACHE.get(), m!(what, ty))?;
                }
            }
            EncodedArenaTrace::Pending { mvar } => {
                let msg = match mvar.clone() {
                    Some(mvar) => m!("synthPending ", mvar),
                    None => m!("too many nested synthPending invocations"),
                };
                *idx += 1;
                if is_tracing_enabled_for(m.inner(), TR_SYNTH_PENDING.get()) {
                    add_trace(m, TR_SYNTH_PENDING.get(), msg)?;
                }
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
                    let r = crate::meta::check::check(m, e, all);
                    if let Err(ex) = r
                        && !crate::meta::meta_basic::caught(&ex)
                    {
                        return Err(ex);
                    }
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

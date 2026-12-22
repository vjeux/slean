//! The native Meta engine of slean on `slean-term` (Step 3 Phase 3.1.d,
//! slean/step3-phase31d-plan.md): the metavariables a question decoded, what the engine
//! assigned them with an undo trail ([`MCtx::checkpoint`], [`MCtx::rollback`]), and Meta's
//! definitional equality with metavariables over them ([`defeq::is_def_eq`]).
//!
//! The engine is Lean v4.36.0's Meta (`src/Lean/Meta/ExprDefEq.lean`, `LevelDefEq.lean`,
//! `Offset.lean`, `FunInfo.lean`, and [`inst`], `instantiateMVars` of
//! `src/Lean/MetavarContext.lean`; Copyright (c) 2019-2024 Microsoft Corporation and Lean FRO,
//! LLC, Apache 2.0), step for step where metavariables are involved, so that it assigns what
//! Meta would. A step outside its subset (instance synthesis, unification hints, postponed
//! universe constraints, auxiliary metavariables, delayed assignments) declines: the caller
//! answers the question the Lean way.
//!
//! Nothing here knows Lean's objects: whoever decodes a question into the checker's overlay
//! describes its metavariables ([`MVarDecl`], [`LMVarDecl`]) and implements [`ArenaCtx`].

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod assign;
pub use assign::checked_assign;
pub mod check;
pub mod checker;
pub mod corpus;
pub mod ctx;
pub mod defeq;
pub mod discr;
pub mod elab;
mod elab_app;
pub mod elab_binders;
pub mod elab_lval;
mod elab_op;
pub mod funinfo;
pub mod grind;
pub mod infer;
pub mod level;
pub mod offset;
pub mod rewrite;
pub mod rules;
pub mod simp;
pub mod simp_arith;
pub mod synth;
pub mod trace;

pub use checker::{CRef, Caches, Checker, CheckerSeed, Counted, Counts, Session};
pub use ctx::{Kernel, ReduceCtx};
use num_bigint::BigUint;
pub use rustc_hash::{FxHashMap, FxHashSet};
use slean_kernel::{Failure, KernelError, R};
use slean_term::{ExprId, ExprView, LevelId, LevelView, NameId, Terms as _, TermsMut as _};

/// The priority of an instance or a simp theorem: a `Nat`, of any size (a word is less than a `Big`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Priority {
    Word(u64),
    /// Past 64 bits.
    Big(Box<BigUint>),
}

/// `eval_prio default`.
pub const DEFAULT_PRIORITY: Priority = Priority::Word(1000);

/// What `synthesizeInstMVarCore`'s `trySynthInstance` (Lean/Elab/Term/TermElabM.lean) answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstSynth {
    /// `.some`: the instance.
    Found(ExprId),
    /// `.undef`: the search is stuck on metavariables, tried again later.
    Stuck,
    /// `.none`: no instance, Lean's `failed to synthesize` error.
    Failed,
}

/// [`ArenaCtx::synth_inst_value`]'s default: the search through a fresh metavariable of `m`'s type
/// ([`ArenaCtx::synth_inst_mvar`]), one more than Lean's `mvarCounter` counts; it cannot tell a
/// stuck search from a failed one: either is [`InstSynth::Failed`].
pub fn default_synth_inst_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<InstSynth> {
    let Some(d) = chk.ctx.mctx().decl(m).cloned() else {
        return Ok(InstSynth::Failed);
    };
    let ty = inst(chk, d.ty);
    let probe =
        chk.ctx
            .mctx_mut()
            .mk_fresh_expr_mvar_in(&mut chk.st, ty, MVarKind::Synthetic, d.lctx, 0);
    Ok(if C::synth_inst_mvar(chk, probe)? {
        InstSynth::Found(inst(chk, probe))
    } else {
        InstSynth::Failed
    })
}

/// Meta's `TransparencyMode`, in its order (`TransparencyMode.lt`: `none < reducible < instances
/// < implicit < default < all`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Transparency {
    /// Nothing unfolds.
    None,
    /// `@[reducible]` constants.
    Reducible,
    /// Reducible and `@[instance_reducible]` constants.
    Instances,
    /// Reducible, `@[instance_reducible]` and `@[implicit_reducible]` constants.
    Implicit,
    /// Everything but `@[irreducible]` constants.
    Default,
    /// Everything.
    All,
}

/// Meta's `ProjReductionKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProjMode {
    /// `no`
    No,
    /// `yes`: the structure reduced by `whnfCore`.
    Yes,
    /// `yesWithDelta`: by `whnf`.
    YesWithDelta,
    /// `yesWithDeltaI`: by `whnfAtMostI`.
    YesWithDeltaI,
}

/// The part of Meta's `Config` (and `Context`) definitional equality reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    /// `transparency`
    pub transparency: Transparency,
    /// `beta`, `iota`, `zeta`, `zetaHave`, `zetaDelta`, `zetaUnused`
    pub beta: bool,
    /// See `beta`.
    pub iota: bool,
    /// See `beta`.
    pub zeta: bool,
    /// See `beta`.
    pub zeta_have: bool,
    /// See `beta`.
    pub zeta_delta: bool,
    /// See `beta`.
    pub zeta_unused: bool,
    /// `proj`
    pub proj: ProjMode,
    /// `etaStruct`: 0 `all`, 1 `notClasses`, 2 `none`.
    pub eta_struct: u8,
    /// `proofIrrelevance`
    pub proof_irrelevance: bool,
    /// `assignSyntheticOpaque`
    pub assign_synthetic_opaque: bool,
    /// `foApprox`, `constApprox`, `quasiPatternApprox`
    pub fo_approx: bool,
    /// `ctxApprox`
    pub ctx_approx: bool,
    /// See `fo_approx`.
    pub const_approx: bool,
    /// See `fo_approx`.
    pub quasi_pattern_approx: bool,
    /// `isDefEqStuckEx`
    pub is_def_eq_stuck_ex: bool,
    /// `unificationHints`
    pub unification_hints: bool,
    /// `offsetCnstrs`
    pub offset_cnstrs: bool,
    /// `univApprox` (the configuration's: whether `processPostponed` may approximate; the
    /// context's own is [`Config::univ_approx`]).
    pub config_univ_approx: bool,
    /// `canUnfoldPredicateConfig`: whether `canUnfoldAtMatcher` says what unfolds (`whnfMatcher`
    /// reduces a `match`'s scrutinee), not `canUnfoldDefault`.
    pub can_unfold_at_matcher: bool,
    /// The context's `inTypeClassResolution`.
    pub in_type_class_resolution: bool,
    /// The context's `univApprox`.
    pub univ_approx: bool,
    /// `Meta.Context.synthPendingDepth`: `synthPending` answers `false` without synthesizing
    /// above [`Config::max_synth_pending_depth`].
    pub synth_pending_depth: u32,
    /// The `maxSynthPendingDepth` option.
    pub max_synth_pending_depth: u32,
}

impl Config {
    /// `Config.toKey` (`src/Lean/Meta/Basic.lean`): the key Meta's caches file results under
    /// (`configKey`).
    pub fn lean_key(&self) -> u64 {
        // `TransparencyMode`'s constructors: all, default, reducible, instances, none, implicit.
        let transparency: u64 = match self.transparency {
            Transparency::All => 0,
            Transparency::Default => 1,
            Transparency::Reducible => 2,
            Transparency::Instances => 3,
            Transparency::None => 4,
            Transparency::Implicit => 5,
        };
        let b = |x: bool| x as u64;
        transparency
            | b(self.fo_approx) << 3
            | b(self.ctx_approx) << 4
            | b(self.quasi_pattern_approx) << 5
            | b(self.const_approx) << 6
            | b(self.is_def_eq_stuck_ex) << 7
            | b(self.unification_hints) << 8
            | b(self.proof_irrelevance) << 9
            | b(self.assign_synthetic_opaque) << 10
            | b(self.offset_cnstrs) << 11
            | b(self.iota) << 12
            | b(self.beta) << 13
            | b(self.zeta) << 14
            | b(self.zeta_delta) << 15
            | b(self.config_univ_approx) << 16
            | (self.eta_struct as u64) << 17
            | (self.proj as u64) << 19
            | b(self.zeta_have) << 21
            | b(self.zeta_unused) << 22
            | b(self.can_unfold_at_matcher) << 23
    }

    /// What `withConfigWithKey c` sees: it replaces the whole `Meta.Config`, so every field of it
    /// is at Lean's default (`src/Lean/Meta/Basic.lean`, `structure Config`); the context's
    /// fields stay.
    pub fn with_meta_defaults(self) -> Config {
        Config {
            transparency: Transparency::Default,
            beta: true,
            iota: true,
            zeta: true,
            zeta_have: true,
            zeta_delta: true,
            zeta_unused: true,
            proj: ProjMode::YesWithDelta,
            eta_struct: 0,
            proof_irrelevance: true,
            assign_synthetic_opaque: false,
            fo_approx: false,
            ctx_approx: false,
            const_approx: false,
            quasi_pattern_approx: false,
            is_def_eq_stuck_ex: false,
            unification_hints: true,
            offset_cnstrs: true,
            config_univ_approx: true,
            can_unfold_at_matcher: false,
            ..self
        }
    }

    /// What the checker's reduction and definitional equality caches depend on, packed: all of
    /// Meta's `Config` ([`Config::lean_key`], 24 bits: a reduction asks `isDefEq`, which assigns a
    /// unification hint's metavariables by the approximations) and `inTypeClassResolution`.
    pub fn reduction_key(&self) -> u32 {
        self.lean_key() as u32 | (self.in_type_class_resolution as u32) << 24
    }

    /// The context's `univApprox`.
    pub fn univ_approx(&self) -> bool {
        self.univ_approx
    }
}

/// The option flags definitional equality reads (`getOptionFlags`, `backward.*`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags {
    /// `backward.isDefEq.respectTransparency`
    pub respect_transparency: bool,
    /// `backward.isDefEq.implicitBump`
    pub implicit_bump: bool,
    /// `backward.isDefEq.respectTransparency.types`
    pub respect_transparency_types: bool,
    /// `backward.isDefEq.respectTransparency.instanceSearchTypes`
    pub respect_transparency_instance_search_types: bool,
    /// `backward.isDefEq.lazyWhnfCore`
    pub lazy_whnf_core: bool,
    /// `backward.isDefEq.lazyProjDelta`
    pub lazy_proj_delta: bool,
    /// `backward.isDefEq.throwOnStuckAfterApp`
    pub throw_on_stuck_after_app: bool,
    /// `backward.whnf.reducibleClassField`
    pub reducible_class_field: bool,
}

/// Meta's `MetavarKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MVarKind {
    /// `natural`
    Natural,
    /// `synthetic`
    Synthetic,
    /// `syntheticOpaque`
    SyntheticOpaque,
}

/// `ProjectionFunctionInfo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjInfo {
    /// The structure's constructor.
    pub ctor: NameId,
    /// Its number of parameters.
    pub num_params: u32,
    /// The field's index.
    pub i: u32,
    /// The structure is a class.
    pub from_class: bool,
}

thread_local! {
    static TRACE: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Runs `f` recording the engine's steps (a debugging aid of the shadow): its result and the
/// steps, at most `limit` of them.
pub fn with_trace<T>(limit: usize, f: impl FnOnce() -> T) -> (T, Vec<String>) {
    TRACE.with(|t| *t.borrow_mut() = Some(Vec::with_capacity(limit.min(1024))));
    let r = f();
    let mut v = TRACE.with(|t| t.borrow_mut().take()).unwrap_or_default();
    v.truncate(limit);
    (r, v)
}

/// Whether steps are being recorded.
pub(crate) fn tracing() -> bool {
    TRACE.with(|t| t.borrow().is_some())
}

/// Ensures expression metavariable `m` is decoded into `MCtx` (on-demand via
/// [`ArenaCtx::decode_mvar`]); fast path is a single `by_term` lookup.
#[inline]
pub(crate) fn ensure_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) {
    if chk.ctx.mctx().decl(m).is_none() {
        C::decode_mvar(chk, m);
    }
}

/// Ensures universe metavariable `l` is decoded into `MCtx` (on-demand via
/// [`ArenaCtx::decode_level_mvar`]); fast path is a single `by_level` lookup.
#[inline]
pub(crate) fn ensure_level_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) {
    if !chk.ctx.mctx().has_level_decl(l) {
        C::decode_level_mvar(chk, l);
    }
}

/// `MVarId.isAssignable` for metavariable `m` under the current configuration (an unknown one is
/// not).
/// A variable of the checker's for a binder Meta opens with `mkFreshFVarId` (a `let` variable
/// with `value`): the name it takes from Meta's generator skipped ([`MCtx::skip_name`]), and its
/// index noted ([`MCtx::fvar_ngen`]), so that the variable is named as Meta's is wherever a term
/// names it: a local hypothesis's origin, `Expr.lt`'s order of atoms, a term handed to Lean (the
/// type of the auxiliary metavariable `isDefEqMVarSelf` declares under `isDefEqBinding`'s
/// binders, which the answer's write-back declares in Meta's context, spec 027 FR20).
pub(crate) fn fresh_local<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    bi: slean_term::BinderInfo,
    value: Option<ExprId>,
) -> ExprId {
    let idx = chk.ctx.mctx().next_name_idx();
    chk.ctx.mctx_mut().skip_name();
    let x = match value {
        Some(v) => chk.mk_let_decl(n, ty, v),
        None => chk.mk_local_decl(n, ty, bi),
    };
    if let (Some(i), ExprView::FVar(slean_term::FVarId(k))) = (idx, chk.st.expr_view(x)) {
        chk.ctx.mctx_mut().fvar_ngen.insert(k, i);
    }
    x
}

pub(crate) fn is_assignable<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> bool {
    ensure_mvar(chk, m);
    let aso = chk.ctx.config().assign_synthetic_opaque;
    let mctx = chk.ctx.mctx();
    mctx.decl(m)
        .is_some_and(|d| !mctx.read_only_or_synthetic_opaque(d, aso))
}

/// `withNewMCtxDepth k` (Lean/Meta/Basic.lean, `allowLevelAssignments := false`): `k` one depth
/// deeper (`incDepth`: the outer depths' metavariables, universe ones too, read-only), then the
/// metavariable context put back as it was saved (`finally` restores `mctx`): what `k` assigned
/// or made is gone, even an outer metavariable `checkAssignment`'s `assignToConstFun` assigned;
/// its answer, instantiated before, stays.
pub(crate) fn with_new_mctx_depth<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    let cp = chk.ctx.mctx().checkpoint();
    let (depth, level_depth) = {
        let m = chk.ctx.mctx();
        (m.depth, m.level_assign_depth)
    };
    {
        let m = chk.ctx.mctx_mut();
        m.depth = depth + 1;
        m.level_assign_depth = depth + 1;
    }
    chk.ctx.enter_mctx_depth();
    let r = k(chk);
    chk.ctx.leave_mctx_depth();
    let m = chk.ctx.mctx_mut();
    m.rollback(cp);
    m.depth = depth;
    m.level_assign_depth = level_depth;
    r
}

/// Records a step (when tracing).
pub(crate) fn trace(msg: impl FnOnce() -> String) {
    TRACE.with(|t| {
        if let Some(v) = t.borrow_mut().as_mut()
            && v.len() < 4096
        {
            v.push(msg());
        }
    });
}

/// A question the engine cannot answer as Lean would (outside its subset), with a reason made at
/// run time: the caller answers it the Lean way.
pub fn decline_with<T>(why: String) -> R<T> {
    trace(|| format!("DECLINE {why}"));
    Err(Box::new(KernelError {
        failure: Failure::Decline,
        msg: why,
        detail: None,
    }))
}

/// [`decline_with`] with a fixed reason.
pub fn decline<T>(why: &'static str) -> R<T> {
    trace(|| format!("DECLINE {why}"));
    Err(Box::new(KernelError {
        failure: Failure::Decline,
        msg: why.to_string(),
        detail: None,
    }))
}

/// The constants the `Nat` offset and literal reductions look at, by name ([`ArenaCtx::nat_heads`]),
/// fronted by a 128-bit Bloom filter so non-`Nat` constants reject in 2 instructions without
/// touching the hash table.
#[derive(Clone)]
pub struct NatHeads {
    bloom: u128,
    map: std::rc::Rc<FxHashMap<NameId, &'static str>>,
}

impl NatHeads {
    /// Builds a Bloom-filtered lookup table from `(NameId, &'static str)` entries.
    pub fn from_entries(entries: impl IntoIterator<Item = (NameId, &'static str)>) -> Self {
        let mut bloom = 0u128;
        let mut map = FxHashMap::default();
        for (id, name) in entries {
            bloom |= Self::bit(id);
            map.insert(id, name);
        }
        Self {
            bloom,
            map: std::rc::Rc::new(map),
        }
    }

    #[inline]
    fn bit(id: NameId) -> u128 {
        1u128 << ((id.0.wrapping_mul(0x9e37_79b9) >> 25) & 127)
    }

    /// Looks up `id` in the `Nat` head table (`None` for 80%+ of non-`Nat` names without hashing).
    #[inline]
    pub fn get(&self, id: NameId) -> Option<&'static str> {
        if (self.bloom & Self::bit(id)) == 0 {
            return None;
        }
        self.map.get(&id).copied()
    }
}

/// The bit of a checker's own free variable's code in a local context ([`MVarDecl::lctx`]).
pub const LOCAL_FVAR: u32 = 1 << 30;

/// The message of Meta's `isDefEqStuck` exception ([`throw_stuck`]).
pub const STUCK: &str = "isDefEqStuck";

/// `Meta.throwIsDefEqStuck`: definitional equality is stuck on a metavariable under
/// `isDefEqStuckEx` (type class resolution). It unwinds like a decline and is caught where Meta
/// catches it ([`is_stuck`]): `isDefEqApp`'s fallback, `trySynthInstance`.
pub fn throw_stuck<T>() -> R<T> {
    trace(|| "STUCK".to_string());
    Err(Box::new(KernelError {
        failure: Failure::Decline,
        msg: STUCK.to_string(),
        detail: None,
    }))
}

/// Whether `e` is Meta's `isDefEqStuck` exception ([`throw_stuck`]).
pub fn is_stuck(e: &KernelError) -> bool {
    e.failure == Failure::Decline && e.msg == STUCK
}

/// The marker of a Lean exception that code of Lean's the engine ran (a closure) threw: its host
/// keeps the exception. It unwinds the engine as a decline does, but Lean's `try … catch` points
/// catch it, a runtime exception (`maxHeartbeats`, `maxRecDepth`) apart ([`thrown`]).
const THROWN: &str = "a Lean exception";
const THROWN_RUNTIME: &str = "a Lean runtime exception";

/// [`THROWN`]'s error, a runtime exception's under `runtime`.
pub fn lean_exception(runtime: bool) -> Box<KernelError> {
    trace(|| "THROWN".to_string());
    Box::new(KernelError {
        failure: Failure::Decline,
        msg: if runtime { THROWN_RUNTIME } else { THROWN }.to_string(),
        detail: None,
    })
}

/// `Some(runtime)` where `e` is a Lean exception its host keeps ([`lean_exception`]).
pub fn thrown(e: &KernelError) -> Option<bool> {
    if e.failure != Failure::Decline {
        return None;
    }
    match e.msg.as_str() {
        THROWN => Some(false),
        THROWN_RUNTIME => Some(true),
        _ => None,
    }
}

/// Whether `try … catch _` catches `e`: a Lean exception that is no runtime one (the host forgets the
/// one it kept), an inference that failed (its record dropped), or a stuck `isDefEq`. The engine's
/// own declines are no exceptions of Lean's.
pub fn caught<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: &KernelError) -> bool {
    if thrown(e) == Some(false) {
        C::forget_exception(chk);
        return true;
    }
    let failure = &mut chk.ctx.mctx_mut().infer_failure;
    failure.take_if(|(_, why)| *why == e.msg).is_some() || is_stuck(e)
}

/// A traversal's record of the terms it visited, made only after its first visits: most
/// traversals are small, and a node visited twice before the record exists is visited again,
/// which a check that only reads the term may afford.
pub(crate) struct LazySeen<K: Pooled> {
    visits: u32,
    seen: Option<FxHashSet<K>>,
}

/// A key of [`LazySeen`]: its records come from a pool of the thread's emptied ones, whose room
/// a large traversal grew (no allocation and rehashing again at each traversal).
pub(crate) trait Pooled: std::hash::Hash + Eq + Sized + 'static {
    fn with_pool<R>(f: impl FnOnce(&mut Vec<FxHashSet<Self>>) -> R) -> R;
}

thread_local! {
    static SEEN_POOL: std::cell::RefCell<Vec<FxHashSet<ExprId>>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static SEEN_PAIR_POOL: std::cell::RefCell<Vec<FxHashSet<(ExprId, ExprId)>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

impl Pooled for ExprId {
    fn with_pool<R>(f: impl FnOnce(&mut Vec<FxHashSet<Self>>) -> R) -> R {
        SEEN_POOL.with(|p| f(&mut p.borrow_mut()))
    }
}

impl Pooled for (ExprId, ExprId) {
    fn with_pool<R>(f: impl FnOnce(&mut Vec<FxHashSet<Self>>) -> R) -> R {
        SEEN_PAIR_POOL.with(|p| f(&mut p.borrow_mut()))
    }
}

/// Stack-allocated application argument buffer (zero heap allocation for applications of <= 12
/// arguments, covering >99% of Lean terms in `defeq`, `checker`, `infer`, `synth`, and `discr`).
pub type SpineArgs = smallvec::SmallVec<[ExprId; 12]>;

/// A set of names, one bit each by id (the base store's ids and an overlay's apart): membership is
/// one load, where a hash set probes. Emptied by clearing only the words it set.
#[derive(Default)]
pub(crate) struct IdBits {
    base: Vec<u64>,
    local: Vec<u64>,
    /// The words set since the last [`IdBits::clear`] (local ones with the top bit).
    touched: Vec<u32>,
}

impl IdBits {
    #[inline]
    fn word(n: NameId) -> (bool, usize, u64) {
        let i = n.index();
        (n.is_local(), i >> 6, 1u64 << (i & 63))
    }

    /// Whether `n` is in the set.
    #[inline]
    pub(crate) fn contains(&self, n: NameId) -> bool {
        let (local, w, bit) = Self::word(n);
        let v = if local { &self.local } else { &self.base };
        v.get(w).is_some_and(|x| x & bit != 0)
    }

    /// Adds `n`.
    pub(crate) fn insert(&mut self, n: NameId) {
        let (local, w, bit) = Self::word(n);
        let v = if local {
            &mut self.local
        } else {
            &mut self.base
        };
        if v.len() <= w {
            v.resize(w + 1, 0);
        }
        if v[w] == 0 {
            self.touched
                .push(w as u32 | if local { 1 << 31 } else { 0 });
        }
        v[w] |= bit;
    }

    /// Removes `n`.
    pub(crate) fn remove(&mut self, n: NameId) {
        let (local, w, bit) = Self::word(n);
        let v = if local {
            &mut self.local
        } else {
            &mut self.base
        };
        if let Some(x) = v.get_mut(w) {
            *x &= !bit;
        }
    }

    /// Empties the set, its room kept.
    pub(crate) fn clear(&mut self) {
        for t in self.touched.drain(..) {
            let w = (t & !(1 << 31)) as usize;
            let v = if t >> 31 != 0 {
                &mut self.local
            } else {
                &mut self.base
            };
            if let Some(x) = v.get_mut(w) {
                *x = 0;
            }
        }
    }
}

/// Splits an application spine into `(head, args)` in a single pass directly into [`SpineArgs`].
#[inline]
pub fn app_spine_small<T: slean_term::Terms>(st: &T, mut e: ExprId) -> (ExprId, SpineArgs) {
    let mut args = SpineArgs::new();
    loop {
        let nd = st.expr(e);
        if nd.kind() != slean_term::ExprKind::App {
            break;
        }
        args.push(nd.app_arg());
        e = nd.app_fn();
    }
    args.reverse();
    (e, args)
}

/// Returns `(head, arity)` of application `e` with zero allocation.
#[inline]
pub(crate) fn app_head_arity<T: slean_term::Terms>(st: &T, mut e: ExprId) -> (ExprId, usize) {
    let mut n = 0usize;
    while st.expr(e).kind() == slean_term::ExprKind::App {
        e = st.expr(e).app_fn();
        n += 1;
    }
    (e, n)
}

impl<K: Pooled> LazySeen<K> {
    /// Visits made before the record exists.
    const UNRECORDED: u32 = 64;
    /// The most records a pool keeps, and the largest room a kept one may have.
    const POOLED: usize = 4;
    const POOLED_ROOM: usize = 1 << 16;

    pub(crate) fn new() -> Self {
        LazySeen {
            visits: 0,
            seen: None,
        }
    }

    /// Whether `k` is to be visited: always during the first visits, then once.
    pub(crate) fn first(&mut self, k: K) -> bool {
        self.visits += 1;
        if self.visits <= Self::UNRECORDED {
            return true;
        }
        self.seen
            .get_or_insert_with(|| K::with_pool(|p| p.pop()).unwrap_or_default())
            .insert(k)
    }
}

impl<K: Pooled> Drop for LazySeen<K> {
    fn drop(&mut self) {
        if let Some(mut s) = self.seen.take()
            && s.capacity() <= Self::POOLED_ROOM
        {
            s.clear();
            K::with_pool(|p| {
                if p.len() < Self::POOLED {
                    p.push(s);
                }
            });
        }
    }
}

thread_local! {
    static MEMO_POOL: std::cell::RefCell<Vec<FxHashMap<ExprId, ExprId>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// A rebuilding traversal's memo (a term visited, its result), made only after its first
/// visits as [`LazySeen`]'s record is, from a pool of the thread's emptied memos: a memo made for
/// each traversal hashed every node of a small one and grew and rehashed again in a large one
/// (`inst` and `instantiate_level_params`: 2.3% of Mathlib's Data/Matrix/Basic). A term visited
/// twice before the memo exists is rebuilt twice, to the same term.
pub(crate) struct LazyMemo {
    visits: u32,
    memo: Option<FxHashMap<ExprId, ExprId>>,
}

impl LazyMemo {
    pub(crate) fn new() -> Self {
        LazyMemo {
            visits: 0,
            memo: None,
        }
    }

    /// The result recorded for `e`.
    #[inline]
    pub(crate) fn get(&self, e: ExprId) -> Option<ExprId> {
        self.memo.as_ref().and_then(|m| m.get(&e).copied())
    }

    /// Records `r` as `e`'s result, once the first visits are past.
    #[inline]
    pub(crate) fn insert(&mut self, e: ExprId, r: ExprId) {
        self.visits += 1;
        if self.visits <= LazySeen::<ExprId>::UNRECORDED {
            return;
        }
        self.memo
            .get_or_insert_with(|| MEMO_POOL.with(|p| p.borrow_mut().pop()).unwrap_or_default())
            .insert(e, r);
    }
}

impl Drop for LazyMemo {
    fn drop(&mut self) {
        if let Some(mut m) = self.memo.take()
            && m.capacity() <= LazySeen::<ExprId>::POOLED_ROOM
        {
            m.clear();
            MEMO_POOL.with(|p| {
                let mut p = p.borrow_mut();
                if p.len() < LazySeen::<ExprId>::POOLED {
                    p.push(m);
                }
            });
        }
    }
}

/// Which of Lean's local contexts, with its local instances, declares a local context's foreign
/// variables: the number its host gave it. Two contexts of one home declare a variable they both
/// have alike.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Home(pub u32);

impl Home {
    /// The question's own local context.
    pub const QUESTION: Home = Home(0);
}

/// A local context with its local instances: its free variables in order (`LocalContext` order:
/// what `isSubPrefixOf` compares), by code (a foreign variable's index, without [`FOREIGN_FVAR`], a
/// variable of the checker's with [`LOCAL_FVAR`]), and where the foreign ones are declared.
///
/// A small one (`<= 24` variables) looks a variable up in the list, a larger one in a set made when
/// first asked, which its clones share.
#[derive(Clone, Debug, Default)]
pub struct Lctx {
    codes: std::rc::Rc<[u32]>,
    set: Option<std::rc::Rc<std::cell::OnceCell<FxHashSet<u32>>>>,
    home: Home,
    /// Whether it lacks variables of its home (`LocalContext.erase`).
    partial: bool,
    /// The local instances of the checker's own variables, each class and variable's code; those of
    /// the foreign ones are its home's.
    insts: Option<std::rc::Rc<[(NameId, u32)]>>,
    /// Whether its home's local instances are none of its (`withLCtx lctx {}`).
    bare: bool,
}

impl Lctx {
    /// The local context of the variables `codes`: all of the home `home`, and binders of the
    /// checker's after them.
    #[inline]
    pub fn new(codes: std::rc::Rc<[u32]>, home: Home) -> Self {
        let set = (codes.len() > 24).then(Default::default);
        Lctx {
            codes,
            set,
            home,
            partial: false,
            insts: None,
            bare: false,
        }
    }

    /// The local context without local instances (`withLCtx lctx {}`).
    pub fn without_insts(&self) -> Self {
        Lctx {
            insts: None,
            bare: true,
            ..self.clone()
        }
    }

    /// Whether its home's local instances are none of its.
    #[inline]
    pub fn bare(&self) -> bool {
        self.bare
    }

    /// With the local instances `insts` of the checker's variables.
    pub fn with_insts(self, insts: &[(NameId, u32)]) -> Self {
        let insts = (!insts.is_empty()).then(|| insts.into());
        Lctx { insts, ..self }
    }

    /// The local instances of the checker's own variables ([`Lctx::with_insts`]).
    pub fn insts(&self) -> &[(NameId, u32)] {
        self.insts.as_deref().unwrap_or_default()
    }

    /// The same variables, declared in `home`.
    #[inline]
    pub fn at(&self, home: Home) -> Self {
        Lctx {
            home,
            ..self.clone()
        }
    }

    /// Where its foreign variables are declared.
    #[inline]
    pub fn home(&self) -> Home {
        self.home
    }

    /// Whether it lacks variables of its home.
    #[inline]
    pub fn partial(&self) -> bool {
        self.partial
    }

    /// Whether it has the variable `k`.
    #[inline]
    pub fn contains(&self, k: &u32) -> bool {
        match &self.set {
            None => self.codes.contains(k),
            Some(set) => set
                .get_or_init(|| self.codes.iter().copied().collect())
                .contains(k),
        }
    }

    /// Whether `other` has the same variables, declared alike.
    #[inline]
    pub fn is(&self, other: &Lctx) -> bool {
        self.home == other.home
            && (std::rc::Rc::ptr_eq(&self.codes, &other.codes) || self.codes == other.codes)
            && self.insts() == other.insts()
            && self.bare == other.bare
    }

    /// The local context with the checker's variables `own` after it, `insts` their local instances.
    pub fn extended(&self, own: &[u32], insts: &[(NameId, u32)]) -> Self {
        let codes = self.codes.iter().chain(own).copied().collect();
        Lctx {
            partial: self.partial,
            bare: self.bare,
            ..Lctx::new(codes, self.home)
        }
        .with_insts(insts)
    }

    /// The local context without the variables `erased` (`LocalContext.erase`).
    pub fn without(&self, erased: &[u32]) -> Self {
        let left = self.codes.iter().filter(|k| !erased.contains(k));
        let lacks = |k: &u32| k & LOCAL_FVAR == 0 && self.contains(k);
        let insts = self.insts().iter().filter(|(_, k)| !erased.contains(k));
        Lctx {
            partial: self.partial || erased.iter().any(lacks),
            bare: self.bare,
            ..Lctx::new(left.copied().collect(), self.home)
        }
        .with_insts(&insts.copied().collect::<Vec<_>>())
    }
}

impl std::ops::Deref for Lctx {
    type Target = [u32];
    #[inline]
    fn deref(&self) -> &[u32] {
        &self.codes
    }
}

/// Where the engine stood ([`MCtx::enter`]): a local context and the binders opened in it.
pub struct Position {
    base: Lctx,
    open: Vec<u32>,
    insts: Vec<(NameId, u32)>,
    current: Option<(Vec<u32>, Lctx)>,
}

/// An unassigned expression metavariable of a question.
#[derive(Clone, Debug)]
pub struct MVarDecl {
    /// The metavariable as a term of the checker's overlay.
    pub term: ExprId,
    /// Its type.
    pub ty: ExprId,
    /// Its local context.
    pub lctx: Lctx,
    /// Its kind.
    pub kind: MVarKind,
    /// Its depth (`MetavarDecl.depth`): read-only unless the context's ([`MCtx::depth`]).
    pub depth: u32,
    /// `numScopeArgs`
    pub num_scope_args: u32,
    /// Its type is a class (`MVarId.isInstanceTyped`).
    pub instance_typed: bool,
    /// Its name for the user (`MetavarDecl.userName`), anonymous for the engine's own.
    pub user_name: NameId,
}

/// A delayed metavariable assignment (`DelayedMetavarAssignment` in `Lean.MetavarContext`):
/// morally `mvar := fun fvars => pending`, resolved once `pending` has no remaining expression
/// metavariables.
#[derive(Clone, Debug)]
pub struct DelayedAssign {
    /// Free variables abstracted once `pending` is closed.
    pub fvars: Vec<ExprId>,
    /// The pending metavariable holding the delayed body.
    pub pending: ExprId,
}

/// An unassigned universe metavariable of a question.
#[derive(Clone, Copy, Debug)]
pub struct LMVarDecl {
    /// The metavariable as a level of the checker's overlay.
    pub level: LevelId,
    /// Its depth (`LMVarId.getLevel`): read-only below [`MCtx::level_assign_depth`].
    pub depth: u32,
}

/// A metavariable context's number, its own among every context the process makes (each
/// `default` takes the next): a reduction kept for one context's generation is never read in
/// another's ([`MCtx::reduction_generation`]).
#[derive(Debug)]
struct MCtxId(u64);

impl Default for MCtxId {
    fn default() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        MCtxId(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

/// `PostponedEntry`: a universe level constraint `lhs =?= rhs` the engine postponed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Postponed {
    /// The left level.
    pub lhs: LevelId,
    /// The right level.
    pub rhs: LevelId,
    /// `ctx?`: the sides of the `isDefEq` it was met in ([`MCtx::def_eq_ctx`]).
    pub ctx: Option<(ExprId, ExprId)>,
}

/// The answers in one of Meta's `isDefEq` caches: by the two terms (up to `Expr.eqv`, the one with the
/// smaller number first) and the configuration's key.
pub type DefEqAnswers = FxHashMap<(ExprId, ExprId, u64), bool>;

/// One of Meta's `isDefEq` caches as a question finds and leaves it (spec 027 FR59).
#[derive(Default, Debug)]
pub struct DefEqCache {
    /// What the question put there since it last emptied it.
    own: DefEqAnswers,
    /// What earlier questions left there, until this one empties it.
    before: Option<std::rc::Rc<DefEqAnswers>>,
    /// Whether the question changed it.
    changed: bool,
}

impl DefEqCache {
    /// The question starts with what earlier ones left there.
    pub fn begin(&mut self, before: Option<std::rc::Rc<DefEqAnswers>>) {
        self.before = before;
    }

    /// The question ends: what is there now, `None` where it changed nothing. `table` gives an empty
    /// table for the next one.
    pub fn end(&mut self, table: impl FnOnce() -> DefEqAnswers) -> Option<DefEqAnswers> {
        let before = self.before.take();
        if !std::mem::take(&mut self.changed) {
            return None;
        }
        if self.own.is_empty() && before.is_none() {
            return Some(DefEqAnswers::default());
        }
        let mut left = std::mem::replace(&mut self.own, table());
        for (&k, &r) in before.iter().flat_map(|b| b.iter()) {
            left.entry(k).or_insert(r);
        }
        Some(left)
    }

    fn get(&self, k: &(ExprId, ExprId, u64)) -> Option<bool> {
        let r = self.own.get(k);
        r.or_else(|| self.before.as_ref()?.get(k)).copied()
    }

    fn insert(&mut self, k: (ExprId, ExprId, u64), r: bool) {
        self.changed = true;
        self.own.insert(k, r);
    }

    fn empty(&mut self) {
        self.changed = true;
        self.before = None;
        self.own.clear();
    }
}

/// The metavariable context of one question: its metavariables (append-only), what was assigned
/// before the engine ran (the base) and what the engine assigned, newest last.
#[derive(Default, Debug)]
pub struct MCtx {
    /// `MetavarContext.depth`
    pub depth: u32,
    /// `MetavarContext.levelAssignDepth`
    pub level_assign_depth: u32,
    mvars: Vec<MVarDecl>,
    lmvars: Vec<LMVarDecl>,
    by_term: FxHashMap<ExprId, usize>,
    by_level: FxHashMap<LevelId, usize>,
    /// The metavariables the engine made, by index (in order).
    created: Vec<u32>,
    created_levels: Vec<u32>,
    /// `(term, mvarCounter, ty)` of every expression metavariable created during this session
    /// (append-only, for `trace.Meta.synthInstance` / `trace.Meta.isDefEq` pretty-printing as
    /// `?m.<index>` with its declared function arity even after rollback).
    created_indices: Vec<(ExprId, u64, ExprId)>,
    /// When true, Meta's base `MetavarContext` may hold undecoded expression/delayed assignments
    /// or universe level assignments, so `nothing_assigned()` / `no_level_assigned()` stay false.
    pub has_lazy_expr_assigns: bool,
    /// See [`MCtx::has_lazy_expr_assigns`].
    pub has_lazy_level_assigns: bool,
    /// What was assigned before the engine ran (the base): never rolled back nor restored, so
    /// that it may grow during a question ([`MCtx::add_decl`]).
    base_evalue: FxHashMap<ExprId, ExprId>,
    base_lvalue: FxHashMap<LevelId, LevelId>,
    /// Delayed metavariable assignments (`mctx.dAssignment`) decoded for the question.
    delayed: FxHashMap<ExprId, DelayedAssign>,
    /// What the engine assigned.
    evalue: FxHashMap<ExprId, ExprId>,
    lvalue: FxHashMap<LevelId, LevelId>,
    /// Postponed universe level constraints (`Meta.State.postponed`) added by the engine, in order.
    postponed: Vec<Postponed>,
    /// The innermost `isDefEq`'s two sides (`Meta.Context.defEqCtx?`), `None` when it is the one
    /// the question was asked in.
    pub def_eq_ctx: Option<(ExprId, ExprId)>,
    /// The metavariables the engine assigned, in order, and those whose values its
    /// `instantiateMVars` replaced by their instantiation ([`MCtx::compress`], a base one's
    /// included): [`MCtx::rollback`] undoes a suffix, each entry putting back the value it
    /// replaced (`eprev`, `None`: none of the engine's at this depth); `enext` records the written
    /// value so [`MCtx::restore`] / [`MCtx::exchange`] can replay deltas across the snapshot
    /// version tree in O(delta) without cloning hash maps.
    etrail: Vec<ExprId>,
    eprev: Vec<Option<ExprId>>,
    enext: Vec<ExprId>,
    ltrail: Vec<LevelId>,
    lprev: Vec<Option<LevelId>>,
    lnext: Vec<LevelId>,
    /// Meta's name generator (`Core.State.ngen`): global to the question, never rolled back
    /// nor restored with a snapshot (names are never reused across branches).
    pub ngen: NameGen,
    /// `mvarCounter`, restored with a snapshot (a `MetavarContext` field).
    pub mvar_counter: u64,
    /// `Meta.Cache.defEqPerm`: it outlives rollbacks and snapshots, and every `isDefEq` empties it
    /// (`resetDefEqPermCaches`).
    pub(crate) def_eq_perm: DefEqCache,
    /// `Meta.Cache.defEqTrans`: emptied by every `checkpointDefEq`.
    pub(crate) def_eq_trans: DefEqCache,
    /// The question's local context (codes, [`MVarDecl::lctx`]): with the binders the engine
    /// opened since ([`MCtx::current_lctx`]), a new metavariable's at the current position.
    pub base_lctx: Lctx,
    pub(crate) open_locals: Vec<u32>,
    /// The open binders whose types are classes (`withNewLocalInstances`), each class and variable's
    /// code, in order.
    pub(crate) open_insts: Vec<(NameId, u32)>,
    /// [`MCtx::current_lctx`] for the binders open when it was made.
    current: std::cell::RefCell<Option<(Vec<u32>, Lctx)>>,
    instance_typed: FxHashSet<ExprId>,
    /// The engine's instance-typed marks, in order ([`MCtx::rollback`] undoes a suffix, as
    /// `checkpointDefEq` restores `instanceTypedMVars` with the rest of the context).
    itrail: Vec<ITrail>,
    /// What the engine had assigned and marked outside the innermost new depth
    /// ([`MCtx::freeze`]), the fields above holding only what was done since: it does not change
    /// while the depth lasts, so a snapshot taken there copies only the search's own work.
    frozen: Option<Box<Layer>>,
    /// How many layers are frozen (a snapshot belongs to the depth it was taken at).
    layers: u32,
    /// Current node in the persistent snapshot version tree for this depth (`None` until the first
    /// `snapshot` at this depth; its root is the empty state when this depth began).
    snap_head: Option<std::rc::Rc<SnapNode>>,
    /// Trail lengths corresponding to `snap_head` (`0` when `snap_head` is `None`).
    snap_etrail: usize,
    snap_ltrail: usize,
    snap_itrail: usize,
    /// Inside a computation Meta does not make (what Meta's cache holds, worked out again): its
    /// telescopes take no names ([`MCtx::skip_name`]).
    pub(crate) silent: u32,
    /// Inside a computation Meta makes on a miss of one of its caches ([`lean_miss`]): the depth,
    /// and the names the outermost ones took.
    pub(crate) miss_depth: u32,
    pub(crate) miss_names: u64,
    /// The assignments' generation: it moves whenever an assignment, a rollback, a snapshot put
    /// back or a new base value may change what [`inst`] gives ([`MCtx::compress`], which saves
    /// an instantiation, gives the same and leaves it).
    assign_gen: u64,
    /// This context among every one the process makes ([`MCtx::reduction_generation`]).
    id: MCtxId,
    /// What moves, besides [`MCtx::assign_gen`], when a reduction may give another term: a
    /// saved instantiation ([`MCtx::compress`]: a value read again reads the instantiated one)
    /// and a delayed assignment found ([`MCtx::add_delayed`]).
    side_gen: u64,
    /// [`inst`]'s results, kept from call to call within a generation ([`InstMemo`]).
    inst_memo: InstMemo,
    /// The index in Meta's name generator of the name of each variable the engine opened for a
    /// binder through `simp`'s `withLocalDecl`, by its number: Meta's `FVarId` is the generator's
    /// prefix with it.
    pub fvar_ngen: FxHashMap<u32, u64>,
    /// The last of Meta's `inferType` failures the question met, with the decline it made
    /// (spec 027 FR41): what Meta throws there.
    pub infer_failure: Option<(InferFailure, &'static str)>,
}

/// One of Meta's `inferType` failures (Lean v4.36.0 `src/Lean/Meta/InferType.lean`), its terms on
/// the arena: what Meta throws when a native `inferType` declines there.
#[derive(Clone, Copy, Debug)]
pub enum InferFailure {
    /// `throwFunctionExpected (mkAppRange f 0 (i+1) args)`.
    FunctionExpected(ExprId),
    /// `throwIncorrectNumberOfLevels c us`: the constant at the levels.
    IncorrectLevels(ExprId),
    /// `inferProjType`'s "invalid projection": the projection and its structure's type.
    InvalidProjection(ExprId, ExprId),
    /// `throwTypeExpected type`.
    TypeExpected(ExprId),
    /// "unexpected bound variable".
    LooseBVar(ExprId),
    /// `throwUnknownConstant c`.
    UnknownConstant(NameId),
    /// `FVarId.throwUnknown`: the free variable.
    UnknownFVar(ExprId),
    /// `throwUnknownMVar`: the metavariable.
    UnknownMVar(ExprId),
    /// `throwAppBuilderException op "invalid motive"` (`mkEqNDRec`, `mkEqRec`): the constant to
    /// apply and the motive.
    InvalidMotive(&'static str, ExprId),
}

/// [`inst`]'s memo: each term's instantiation with the generation it holds for
/// ([`MCtx::assign_gen`]), an instantiation recorded as its own (no assigned metavariable is left
/// in it). Meta instantiates the same terms again and again (each `isExprDefEqAux` both sides,
/// for its cache key, nested in the comparison of their parents): within a generation each is
/// worked out once (spec 027 FR25).
#[derive(Default, Debug)]
pub(crate) struct InstMemo {
    generation: u64,
    /// What the first pass makes of a term, and whether it leaves a delayed assignment in it for
    /// the second.
    map: FxHashMap<ExprId, (ExprId, bool, u64)>,
    /// What the second pass makes of a term of the first's.
    resolved: FxHashMap<ExprId, (ExprId, u64)>,
    /// Whether the terms the first pass met so far leave the second something to do.
    delayed: bool,
    /// Whether the second pass saved a value.
    saved: bool,
    /// The second pass's terms, and pending metavariables, known to be left without a metavariable,
    /// or not ([`resolvable`]); of one call.
    resolvable: FxHashMap<ExprId, bool>,
    /// The nodes with metavariables the current call visits, a term the memo holds counting one
    /// (spec 001 FR5's charge).
    visits: u64,
}

impl InstMemo {
    /// The most entries the memo keeps before it starts over (stale generations' included).
    const ROOM: usize = 1 << 16;

    /// A call of [`inst`] starts, in `generation`.
    fn begin(&mut self, generation: u64) {
        if self.map.len() > Self::ROOM {
            self.map.clear();
        }
        if self.resolved.len() > Self::ROOM {
            self.resolved.clear();
        }
        self.generation = generation;
        self.delayed = false;
        self.saved = false;
        self.visits = 0;
    }

    /// `e`'s instantiation in this generation, the visit counted: the first pass's, or the second's
    /// (`DELAYED`) of a term of the first's.
    #[inline]
    fn get<const DELAYED: bool>(&mut self, e: ExprId) -> Option<ExprId> {
        let r = if DELAYED {
            let &(r, g) = self.resolved.get(&e)?;
            (g == self.generation).then_some(r)
        } else {
            let &(r, delayed, g) = self.map.get(&e)?;
            (g == self.generation).then(|| {
                self.delayed |= delayed;
                r
            })
        };
        self.visits += u64::from(r.is_some());
        r
    }

    #[inline]
    fn insert<const DELAYED: bool>(&mut self, e: ExprId, r: ExprId) {
        if DELAYED {
            self.resolved.insert(e, (r, self.generation));
            return;
        }
        let entry = (r, self.delayed, self.generation);
        self.map.insert(e, entry);
        if r != e {
            self.map.insert(r, entry);
        }
    }
}

/// Runs `f`, a computation Meta makes on a miss of its `inferType` or `funInfo` cache: the
/// names it takes are counted ([`MCtx::miss_names`]) for answers replayed once its results are
/// in the cache.
pub(crate) fn lean_miss<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    let depth = chk.ctx.mctx().miss_depth;
    let idx = chk.ctx.mctx().ngen.idx;
    chk.ctx.mctx_mut().miss_depth = depth + 1;
    let r = f(chk);
    let m = chk.ctx.mctx_mut();
    m.miss_depth = depth;
    if depth == 0 {
        m.miss_names += m.ngen.idx - idx;
    }
    r
}

/// Runs `f` for an answer Meta's caches already hold, or the engine's alone: it takes none of the
/// generator's names and counts nothing under `diagnostics`.
pub(crate) fn silently<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    chk.ctx.mctx_mut().silent += 1;
    let counts = chk.counts.take();
    let r = f(chk);
    chk.counts = counts;
    chk.ctx.mctx_mut().silent -= 1;
    r
}

/// Meta's `NameGenerator`: `_uniq.N` names in `mkFreshId` order.
#[derive(Clone, Copy, Debug, Default)]
pub struct NameGen {
    /// `namePrefix`
    pub prefix: NameId,
    /// `idx`: the next name's number.
    pub idx: u64,
}

/// Persistent node in an [`MCtx`] snapshot version tree: each edge stores only the trail delta
/// since `parent`, so taking, cloning, and switching between snapshots in `SynthInstance` is
/// O(delta) / O(distance to LCA) with zero hash-map copies (turning `O(N^2)` search snapshots into
/// `O(N)`).
#[derive(Debug)]
struct SnapNode {
    parent: Option<std::rc::Rc<SnapNode>>,
    depth: u32,
    layers: u32,
    etrail: Box<[ExprId]>,
    eprev: Box<[Option<ExprId>]>,
    enext: Box<[ExprId]>,
    ltrail: Box<[LevelId]>,
    lprev: Box<[Option<LevelId>]>,
    lnext: Box<[LevelId]>,
    itrail: Box<[ITrail]>,
    postponed: Box<[Postponed]>,
    mvar_counter: u64,
    created: Created,
}

impl SnapNode {
    fn root(layers: u32, mvar_counter: u64, created: Created) -> std::rc::Rc<Self> {
        std::rc::Rc::new(Self {
            parent: None,
            depth: 0,
            layers,
            etrail: Box::new([]),
            eprev: Box::new([]),
            enext: Box::new([]),
            ltrail: Box::new([]),
            lprev: Box::new([]),
            lnext: Box::new([]),
            itrail: Box::new([]),
            postponed: Box::new([]),
            mvar_counter,
            created,
        })
    }
}

/// What [`MCtx::snapshot`] saves: an `O(1)`-cloneable handle into the metavariable context's
/// persistent version tree (the name generator and append-only declarations stay shared).
#[derive(Clone, Debug)]
pub struct Snap(std::rc::Rc<SnapNode>);

/// One instance-typed mark of the engine ([`MCtx::mark_instance_typed`]): whether it added the
/// metavariable to the engine's set, and whether it set its declaration's flag.
#[derive(Clone, Copy, Debug)]
struct ITrail {
    mvar: ExprId,
    added: bool,
    flagged: bool,
}

/// A frozen layer of an [`MCtx`] ([`MCtx::freeze`]): what the engine had assigned and marked
/// when a new depth began, and the layers below it.
#[derive(Debug)]
struct Layer {
    evalue: FxHashMap<ExprId, ExprId>,
    lvalue: FxHashMap<LevelId, LevelId>,
    etrail: Vec<ExprId>,
    eprev: Vec<Option<ExprId>>,
    enext: Vec<ExprId>,
    ltrail: Vec<LevelId>,
    lprev: Vec<Option<LevelId>>,
    lnext: Vec<LevelId>,
    instance_typed: FxHashSet<ExprId>,
    itrail: Vec<ITrail>,
    postponed: Vec<Postponed>,
    snap_head: Option<std::rc::Rc<SnapNode>>,
    snap_etrail: usize,
    snap_ltrail: usize,
    snap_itrail: usize,
    /// Whether this layer or one below has an expression (a universe) assignment.
    any_expr: bool,
    any_level: bool,
    below: Option<Box<Layer>>,
}

/// What [`MCtx::thaw`] puts back: the counter and the made metavariables of the context the
/// depth began in.
#[derive(Debug)]
#[must_use]
pub struct Frozen {
    mvar_counter: u64,
    created: Created,
}

/// How many metavariables and universe metavariables the engine had made ([`MCtx::created_mvars`]):
/// a restored context forgets the ones made since (Meta's `SavedState.restore` puts the whole
/// `MetavarContext` back, its declarations and `mvarCounter` with it), so that the question's
/// write-back declares only the ones Meta would have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Created {
    mvars: usize,
    levels: usize,
}

impl Snap {
    /// How many metavariables the engine had made when the snapshot was taken.
    pub fn created(&self) -> Created {
        self.0.created
    }
}

/// A point [`MCtx::rollback`] goes back to.
#[derive(Clone, Copy, Debug)]
pub struct Checkpoint {
    etrail: usize,
    ltrail: usize,
    itrail: usize,
    postponed: usize,
    mvar_counter: u64,
    created: Created,
    snap_depth: u32,
}

impl MCtx {
    /// A context at `depth` and `level_assign_depth` of the given metavariables and their base
    /// assignments (what was assigned before the engine ran: never rolled back).
    pub fn new(
        depth: u32,
        level_assign_depth: u32,
        mvars: Vec<MVarDecl>,
        lmvars: Vec<LMVarDecl>,
        evalue: impl IntoIterator<Item = (ExprId, ExprId)>,
        lvalue: impl IntoIterator<Item = (LevelId, LevelId)>,
    ) -> Self {
        let by_term = mvars.iter().enumerate().map(|(i, d)| (d.term, i)).collect();
        let by_level = lmvars
            .iter()
            .enumerate()
            .map(|(i, d)| (d.level, i))
            .collect();
        MCtx {
            depth,
            level_assign_depth,
            mvars,
            lmvars,
            by_term,
            by_level,
            base_evalue: evalue.into_iter().collect(),
            base_lvalue: lvalue.into_iter().collect(),
            ..Default::default()
        }
    }

    /// Meta's `isDefEq` caches, `defEqPerm` and `defEqTrans`.
    pub fn def_eq_caches(&mut self) -> [&mut DefEqCache; 2] {
        [&mut self.def_eq_perm, &mut self.def_eq_trans]
    }

    /// Resets this `MCtx` for a fresh question while reusing its warm heap buffers (capped so one
    /// huge question never pins excess memory) and issuing a brand-new `MCtxId`.
    pub fn reset_for_question(
        &mut self,
        depth: u32,
        level_assign_depth: u32,
        base_lctx: Lctx,
        ngen: Option<NameGen>,
    ) {
        const CAP: usize = 1024;
        macro_rules! clear_vec {
            ($v:expr) => {
                if $v.capacity() > CAP {
                    $v = Vec::new();
                } else {
                    $v.clear();
                }
            };
        }
        macro_rules! clear_map {
            ($m:expr) => {
                if $m.capacity() > CAP {
                    $m = Default::default();
                } else {
                    $m.clear();
                }
            };
        }
        self.depth = depth;
        self.level_assign_depth = level_assign_depth;
        clear_vec!(self.mvars);
        clear_vec!(self.lmvars);
        clear_map!(self.by_term);
        clear_map!(self.by_level);
        clear_vec!(self.created);
        clear_vec!(self.created_levels);
        clear_vec!(self.created_indices);
        self.has_lazy_expr_assigns = false;
        self.has_lazy_level_assigns = false;
        clear_map!(self.base_evalue);
        clear_map!(self.base_lvalue);
        clear_map!(self.delayed);
        clear_map!(self.evalue);
        clear_map!(self.lvalue);
        clear_vec!(self.postponed);
        self.def_eq_ctx = None;
        clear_vec!(self.etrail);
        clear_vec!(self.eprev);
        clear_vec!(self.enext);
        clear_vec!(self.ltrail);
        clear_vec!(self.lprev);
        clear_vec!(self.lnext);
        self.ngen = ngen.unwrap_or_default();
        self.mvar_counter = 0;
        self.infer_failure = None;
        for cache in [&mut self.def_eq_perm, &mut self.def_eq_trans] {
            clear_map!(cache.own);
            cache.before = None;
            cache.changed = false;
        }
        self.base_lctx = base_lctx;
        clear_vec!(self.open_locals);
        clear_vec!(self.open_insts);
        *self.current.get_mut() = None;
        clear_map!(self.instance_typed);
        clear_vec!(self.itrail);
        self.frozen = None;
        self.layers = 0;
        self.snap_head = None;
        self.snap_etrail = 0;
        self.snap_ltrail = 0;
        self.snap_itrail = 0;
        self.silent = 0;
        self.miss_depth = 0;
        self.miss_names = 0;
        self.assign_gen = 0;
        self.id = MCtxId::default();
        self.side_gen = 0;
        self.inst_memo.generation = 0;
        clear_map!(self.inst_memo.map);
        clear_map!(self.inst_memo.resolved);
        self.inst_memo.visits = 0;
        clear_map!(self.fvar_ngen);
    }

    /// The metavariables the engine assigned (not the base), in order.
    pub fn engine_assigned(&self) -> &[ExprId] {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        &self.etrail
    }

    /// The universe metavariables the engine assigned (not the base), in order.
    pub fn engine_assigned_levels(&self) -> &[LevelId] {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        &self.ltrail
    }

    /// The universe level constraints the engine postponed (`postponeIsLevelDefEq`), in order.
    pub fn engine_postponed(&self) -> &[Postponed] {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        &self.postponed
    }

    /// Records a postponed universe level constraint (`postponeIsLevelDefEq lhs rhs`).
    pub fn postpone_level(&mut self, lhs: LevelId, rhs: LevelId) {
        let ctx = self.def_eq_ctx;
        self.postponed.push(Postponed { lhs, rhs, ctx });
    }

    /// Number of postponed universe level constraints recorded so far at the current depth.
    pub fn num_postponed(&self) -> usize {
        self.postponed.len()
    }

    /// Takes the postponed universe level constraints at the current depth (`getResetPostponed`).
    pub(crate) fn take_postponed(&mut self) -> Vec<Postponed> {
        std::mem::take(&mut self.postponed)
    }

    /// Prepends `saved` before any newly postponed constraints (`checkpointDefEq`'s `append`).
    pub(crate) fn restore_prepend_postponed(&mut self, mut saved: Vec<Postponed>) {
        if saved.is_empty() {
            return;
        }
        saved.append(&mut self.postponed);
        self.postponed = saved;
    }

    /// Restores `saved` as the postponed list (on `checkpointDefEq` rollback).
    pub(crate) fn set_postponed(&mut self, saved: Vec<Postponed>) {
        self.postponed = saved;
    }

    /// The metavariables the engine made, in order.
    pub fn created_mvars(&self) -> impl Iterator<Item = &MVarDecl> {
        self.created.iter().map(|&i| &self.mvars[i as usize])
    }

    /// `(term, mvarCounter, ty)` of every expression metavariable created on this `MCtx` (append-only).
    pub fn created_mvar_indices(&self) -> &[(ExprId, u64, ExprId)] {
        &self.created_indices
    }

    /// All universe metavariable declarations on this `MCtx` (append-only).
    pub fn all_lmvars(&self) -> &[LMVarDecl] {
        &self.lmvars
    }

    /// The universe metavariables the engine made, in order.
    pub fn created_lmvars(&self) -> impl Iterator<Item = &LMVarDecl> {
        self.created_levels
            .iter()
            .map(|&i| &self.lmvars[i as usize])
    }

    /// Records a delayed metavariable assignment decoded from Meta's context.
    pub fn add_delayed(&mut self, m: ExprId, d: DelayedAssign) {
        self.delayed.insert(m, d);
        self.side_gen += 1;
    }

    /// spec 027 FR32: the state a reduction of a term with metavariables reads, as a key: equal
    /// keys, the same context with the same assignments, values and delayed assignments, so the
    /// same reduction ([`Checker::whnf`] keeps such results for it).
    pub fn reduction_generation(&self) -> [u64; 3] {
        [self.id.0, self.assign_gen, self.side_gen]
    }

    /// The delayed assignment for `m`, if any.
    pub fn delayed(&self, m: ExprId) -> Option<&DelayedAssign> {
        self.delayed.get(&m)
    }

    /// Whether `m` has a delayed assignment (`MVarId.isDelayedAssigned`).
    pub fn is_delayed_assigned(&self, m: ExprId) -> bool {
        self.delayed.contains_key(&m)
    }

    /// A metavariable of the question found during it (decoded on demand), with its value
    /// before the engine ran: part of the base.
    pub fn add_decl(&mut self, d: MVarDecl, base: Option<ExprId>) {
        if let Some(v) = base {
            self.base_evalue.insert(d.term, v);
            self.assign_gen += 1;
        }
        self.by_term.insert(d.term, self.mvars.len());
        self.mvars.push(d);
    }

    /// A universe metavariable of the question found during it, with its value before the
    /// engine ran: part of the base.
    pub fn add_level_decl(&mut self, d: LMVarDecl, base: Option<LevelId>) {
        if let Some(v) = base {
            self.base_lvalue.insert(d.level, v);
            self.assign_gen += 1;
        }
        self.by_level.insert(d.level, self.lmvars.len());
        self.lmvars.push(d);
    }

    /// `LocalContext.isSubPrefixOf a b except`: the free variables of `a` but those of `except`
    /// are a subsequence of `b`'s, in order.
    pub fn lctx_sub_prefix(a: &[u32], b: &[u32], except: &[u32]) -> bool {
        let mut j = 0;
        for &x in a {
            if except.contains(&x) {
                continue;
            }
            loop {
                if j >= b.len() {
                    return false;
                }
                j += 1;
                if b[j - 1] == x {
                    break;
                }
            }
        }
        true
    }

    /// The open binders' local instances, in order: each class and variable's code.
    pub fn open_insts(&self) -> &[(NameId, u32)] {
        &self.open_insts
    }

    /// The binders the engine opened, in order (their variables' local-context codes): what a
    /// host hands to Lean with a term under them.
    pub fn open_locals(&self) -> &[u32] {
        &self.open_locals
    }

    /// The local context at the current position: the question's, then the binders the engine
    /// opened (`isDefEqBinding`).
    pub fn current_lctx(&self) -> Lctx {
        if self.open_locals.is_empty() {
            return self.base_lctx.clone();
        }
        let mut current = self.current.borrow_mut();
        if let Some((open, l)) = &*current
            && *open == self.open_locals
        {
            if *l.insts() != *self.open_insts {
                return l.clone().with_insts(&self.open_insts);
            }
            return l.clone();
        }
        let l = self.base_lctx.extended(&self.open_locals, &self.open_insts);
        *current = Some((self.open_locals.clone(), l.clone()));
        l
    }

    /// Makes `lctx` the local context at the current position; [`MCtx::leave`] goes back.
    pub fn enter(&mut self, lctx: &Lctx) -> Position {
        // The checker's own variables are the binders open there, after the foreign ones.
        let foreign = lctx.iter().take_while(|k| *k & LOCAL_FVAR == 0).count();
        let (base, open) = lctx.split_at(foreign);
        let (base, open) = match open.is_empty() {
            true => (lctx.clone(), Vec::new()),
            false => (Lctx::new(base.into(), lctx.home), open.to_vec()),
        };
        let base = Lctx {
            partial: lctx.partial,
            bare: lctx.bare,
            insts: None,
            ..base
        };
        let current = (!open.is_empty()).then(|| (open.clone(), lctx.clone()));
        Position {
            base: std::mem::replace(&mut self.base_lctx, base),
            open: std::mem::replace(&mut self.open_locals, open),
            insts: std::mem::replace(&mut self.open_insts, lctx.insts().to_vec()),
            current: std::mem::replace(self.current.get_mut(), current),
        }
    }

    /// Goes back to where [`MCtx::enter`] was called.
    pub fn leave(&mut self, outer: Position) {
        self.base_lctx = outer.base;
        self.open_locals = outer.open;
        self.open_insts = outer.insts;
        *self.current.get_mut() = outer.current;
    }

    /// `MVarId.isReadOnly`: its depth is not the context's.
    pub fn read_only(&self, d: &MVarDecl) -> bool {
        d.depth != self.depth
    }

    /// `MVarId.isReadOnlyOrSyntheticOpaque` under Meta's `assignSyntheticOpaque` setting.
    pub fn read_only_or_synthetic_opaque(
        &self,
        d: &MVarDecl,
        assign_synthetic_opaque: bool,
    ) -> bool {
        self.read_only(d)
            || (matches!(d.kind, MVarKind::SyntheticOpaque) && !assign_synthetic_opaque)
    }

    /// The metavariables the context has, in creation order.
    pub fn decls(&self) -> &[MVarDecl] {
        &self.mvars
    }

    /// The declaration of metavariable `e`.
    pub fn decl(&self, e: ExprId) -> Option<&MVarDecl> {
        self.by_term.get(&e).map(|&i| &self.mvars[i])
    }

    /// The index of metavariable `e`'s declaration.
    pub fn decl_index(&self, e: ExprId) -> Option<usize> {
        self.by_term.get(&e).copied()
    }

    /// Metavariable `e`'s value: what the engine assigned, or the base.
    pub fn value(&self, e: ExprId) -> Option<ExprId> {
        if let Some(&v) = self.evalue.get(&e) {
            return Some(v);
        }
        let mut l = self.frozen.as_deref();
        while let Some(f) = l
            && f.any_expr
        {
            if let Some(&v) = f.evalue.get(&e) {
                return Some(v);
            }
            l = f.below.as_deref();
        }
        self.base_evalue.get(&e).copied()
    }

    /// Universe metavariable `l`'s value: what the engine assigned, or the base.
    pub fn level_value(&self, l: LevelId) -> Option<LevelId> {
        if let Some(&v) = self.lvalue.get(&l) {
            return Some(v);
        }
        let mut f = self.frozen.as_deref();
        while let Some(layer) = f
            && layer.any_level
        {
            if let Some(&v) = layer.lvalue.get(&l) {
                return Some(v);
            }
            f = layer.below.as_deref();
        }
        self.base_lvalue.get(&l).copied()
    }

    /// Whether nothing is assigned.
    pub fn nothing_assigned(&self) -> bool {
        !self.has_lazy_expr_assigns
            && !self.has_lazy_level_assigns
            && self.evalue.is_empty()
            && self.lvalue.is_empty()
            && self.base_evalue.is_empty()
            && self.base_lvalue.is_empty()
            && self
                .frozen
                .as_deref()
                .is_none_or(|f| !f.any_expr && !f.any_level)
    }

    /// Whether no universe metavariable is assigned.
    fn no_level_assigned(&self) -> bool {
        !self.has_lazy_level_assigns
            && self.lvalue.is_empty()
            && self.base_lvalue.is_empty()
            && self.frozen.as_deref().is_none_or(|f| !f.any_level)
    }

    /// The assigned expression metavariables, oldest first.
    pub fn assigned(&self) -> &[ExprId] {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        &self.etrail
    }

    fn ensure_snap_root(&mut self) -> std::rc::Rc<SnapNode> {
        if let Some(h) = &self.snap_head {
            return h.clone();
        }
        let root = SnapNode::root(
            self.layers,
            0,
            Created {
                mvars: 0,
                levels: 0,
            },
        );
        self.snap_head = Some(root.clone());
        self.snap_etrail = 0;
        self.snap_ltrail = 0;
        self.snap_itrail = 0;
        root
    }

    /// The metavariable context as it is now, for [`MCtx::restore`] / [`MCtx::exchange`] in any
    /// order. Records only the delta since the previous snapshot on the version tree (`O(delta)`,
    /// zero hash-map copies).
    pub fn snapshot(&mut self) -> Snap {
        let head = self.ensure_snap_root();
        let created = self.created_mark();
        if self.etrail.len() == self.snap_etrail
            && self.ltrail.len() == self.snap_ltrail
            && self.itrail.len() == self.snap_itrail
            && self.postponed.as_slice() == &*head.postponed
            && self.mvar_counter == head.mvar_counter
            && created == head.created
        {
            return Snap(head);
        }
        let node = std::rc::Rc::new(SnapNode {
            depth: head.depth + 1,
            parent: Some(head),
            layers: self.layers,
            etrail: self.etrail[self.snap_etrail..].into(),
            eprev: self.eprev[self.snap_etrail..].into(),
            enext: self.enext[self.snap_etrail..].into(),
            ltrail: self.ltrail[self.snap_ltrail..].into(),
            lprev: self.lprev[self.snap_ltrail..].into(),
            lnext: self.lnext[self.snap_ltrail..].into(),
            itrail: self.itrail[self.snap_itrail..].into(),
            postponed: self.postponed.as_slice().into(),
            mvar_counter: self.mvar_counter,
            created,
        });
        self.snap_etrail = self.etrail.len();
        self.snap_ltrail = self.ltrail.len();
        self.snap_itrail = self.itrail.len();
        self.snap_head = Some(node.clone());
        Snap(node)
    }

    /// How many metavariables the engine has made so far ([`MCtx::forget_created`]).
    pub fn created_mark(&self) -> Created {
        Created {
            mvars: self.created.len(),
            levels: self.created_levels.len(),
        }
    }

    /// Forgets the metavariables made since `mark`: their declarations stay (nothing mentions
    /// them), but the question no longer counts them as made.
    pub fn forget_created(&mut self, mark: Created) {
        self.created.truncate(mark.mvars);
        self.created_levels.truncate(mark.levels);
    }

    fn undo_trails_to(&mut self, e_to: usize, l_to: usize, i_to: usize) {
        while self.etrail.len() > e_to {
            let (Some(m), Some(prev), _) = (self.etrail.pop(), self.eprev.pop(), self.enext.pop())
            else {
                break;
            };
            match prev {
                Some(v) => self.evalue.insert(m, v),
                None => self.evalue.remove(&m),
            };
        }
        while self.ltrail.len() > l_to {
            let (Some(l), Some(prev), _) = (self.ltrail.pop(), self.lprev.pop(), self.lnext.pop())
            else {
                break;
            };
            match prev {
                Some(v) => self.lvalue.insert(l, v),
                None => self.lvalue.remove(&l),
            };
        }
        for t in self.itrail.drain(i_to..).rev() {
            if t.added {
                self.instance_typed.remove(&t.mvar);
            }
            if t.flagged
                && let Some(&i) = self.by_term.get(&t.mvar)
            {
                self.mvars[i].instance_typed = false;
            }
        }
    }

    fn checkout(&mut self, target: &Snap, forget_created: bool) {
        debug_assert_eq!(target.0.layers, self.layers, "a snapshot of another depth");
        // 1. Undo uncommitted edits since `snap_head`.
        let (se, sl, si) = (self.snap_etrail, self.snap_ltrail, self.snap_itrail);
        let uncommitted =
            self.etrail.len() > se || self.ltrail.len() > sl || self.itrail.len() > si;
        if uncommitted {
            self.undo_trails_to(se, sl, si);
        }
        let head = self.ensure_snap_root();
        let mut changed = uncommitted;
        if !std::rc::Rc::ptr_eq(&head, &target.0) {
            changed = true;
            // 2. Walk `cur` and `tgt` up to their LCA in the version tree.
            let mut cur = head.clone();
            let mut tgt = target.0.clone();
            let mut undo: Vec<std::rc::Rc<SnapNode>> = Vec::new();
            let mut redo: Vec<std::rc::Rc<SnapNode>> = Vec::new();
            while cur.depth > tgt.depth {
                let p = cur.parent.clone().expect("version tree parent");
                undo.push(cur);
                cur = p;
            }
            while tgt.depth > cur.depth {
                let p = tgt.parent.clone().expect("version tree parent");
                redo.push(tgt);
                tgt = p;
            }
            while !std::rc::Rc::ptr_eq(&cur, &tgt) {
                let cp = cur.parent.clone().expect("version tree parent");
                let tp = tgt.parent.clone().expect("version tree parent");
                undo.push(cur);
                redo.push(tgt);
                cur = cp;
                tgt = tp;
            }
            // 3. Undo nodes on `head -> LCA`.
            for node in &undo {
                let e_to = self.etrail.len() - node.etrail.len();
                let l_to = self.ltrail.len() - node.ltrail.len();
                let i_to = self.itrail.len() - node.itrail.len();
                self.undo_trails_to(e_to, l_to, i_to);
            }
            // 4. Replay nodes on `LCA -> target`.
            for node in redo.iter().rev() {
                for ((&m, &prev), &next) in node
                    .etrail
                    .iter()
                    .zip(node.eprev.iter())
                    .zip(node.enext.iter())
                {
                    self.evalue.insert(m, next);
                    self.etrail.push(m);
                    self.eprev.push(prev);
                    self.enext.push(next);
                }
                for ((&l, &prev), &next) in node
                    .ltrail
                    .iter()
                    .zip(node.lprev.iter())
                    .zip(node.lnext.iter())
                {
                    self.lvalue.insert(l, next);
                    self.ltrail.push(l);
                    self.lprev.push(prev);
                    self.lnext.push(next);
                }
                for &t in node.itrail.iter() {
                    if t.added {
                        self.instance_typed.insert(t.mvar);
                    }
                    if t.flagged
                        && let Some(&i) = self.by_term.get(&t.mvar)
                    {
                        self.mvars[i].instance_typed = true;
                    }
                    self.itrail.push(t);
                }
            }
            self.snap_head = Some(target.0.clone());
            self.snap_etrail = self.etrail.len();
            self.snap_ltrail = self.ltrail.len();
            self.snap_itrail = self.itrail.len();
        }
        self.assign_gen += 1;
        let _ = changed;
        self.postponed.clear();
        self.postponed.extend_from_slice(&target.0.postponed);
        self.mvar_counter = target.0.mvar_counter;
        if forget_created {
            self.forget_created(target.0.created);
        }
    }

    /// Switches the active metavariable context to `snap` without taking a snapshot of the old
    /// state or forgetting created metavariables (used by `SynthInstance`'s DFS search loop so
    /// consecutive operations on the same or adjacent snapshots take O(1) instead of walking back
    /// to the root on every call, and preserves [`InstMemo`] when already at `snap`).
    pub fn switch_to(&mut self, snap: &Snap) {
        debug_assert_eq!(snap.0.layers, self.layers, "a snapshot of another depth");
        let (se, sl, si) = (self.snap_etrail, self.snap_ltrail, self.snap_itrail);
        let uncommitted =
            self.etrail.len() > se || self.ltrail.len() > sl || self.itrail.len() > si;
        if !uncommitted
            && self
                .snap_head
                .as_ref()
                .is_some_and(|h| std::rc::Rc::ptr_eq(h, &snap.0))
        {
            self.postponed.clear();
            self.postponed.extend_from_slice(&snap.0.postponed);
            self.mvar_counter = snap.0.mvar_counter;
            return;
        }
        self.checkout(snap, false);
    }

    /// Goes back to `snap` (made by [`MCtx::snapshot`] on this context).
    pub fn restore(&mut self, snap: &Snap) {
        self.checkout(snap, true);
    }

    /// Puts `snap`'s state in place and answers the current one ([`MCtx::restore`] and
    /// [`MCtx::snapshot`] at once, without copying hash maps).
    pub fn exchange(&mut self, snap: Snap) -> Snap {
        let prev = self.snapshot();
        self.checkout(&snap, false);
        prev
    }

    /// `withNewMCtxDepth`'s start: what the engine has assigned and marked so far goes in a
    /// frozen layer (`O(1)`), which nothing changes until [`MCtx::thaw`] puts it back, and the
    /// context goes on from nothing assigned over it (the counter and the made metavariables
    /// carry on).
    pub fn freeze(&mut self) -> Frozen {
        let (mvar_counter, created) = (self.mvar_counter, self.created_mark());
        let below = self.frozen.take();
        let (below_expr, below_level) = below
            .as_deref()
            .map_or((false, false), |f| (f.any_expr, f.any_level));
        let layer = Layer {
            any_expr: below_expr || !self.evalue.is_empty(),
            any_level: below_level || !self.lvalue.is_empty(),
            evalue: std::mem::take(&mut self.evalue),
            lvalue: std::mem::take(&mut self.lvalue),
            etrail: std::mem::take(&mut self.etrail),
            eprev: std::mem::take(&mut self.eprev),
            enext: std::mem::take(&mut self.enext),
            ltrail: std::mem::take(&mut self.ltrail),
            lprev: std::mem::take(&mut self.lprev),
            lnext: std::mem::take(&mut self.lnext),
            instance_typed: std::mem::take(&mut self.instance_typed),
            itrail: std::mem::take(&mut self.itrail),
            postponed: std::mem::take(&mut self.postponed),
            snap_head: self.snap_head.take(),
            snap_etrail: std::mem::take(&mut self.snap_etrail),
            snap_ltrail: std::mem::take(&mut self.snap_ltrail),
            snap_itrail: std::mem::take(&mut self.snap_itrail),
            below,
        };
        self.frozen = Some(Box::new(layer));
        self.layers += 1;
        Frozen {
            mvar_counter,
            created,
        }
    }

    /// `withNewMCtxDepth`'s end: the context [`MCtx::freeze`] froze put back as it was (what was
    /// assigned and marked since dropped, the counter back), and the metavariables made since
    /// forgotten ([`MCtx::forget_created`]).
    pub fn thaw(&mut self, frozen: Frozen) {
        self.assign_gen += 1;
        for t in self.itrail.drain(..).rev() {
            if t.flagged
                && let Some(&i) = self.by_term.get(&t.mvar)
            {
                self.mvars[i].instance_typed = false;
            }
        }
        let layer = *self.frozen.take().expect("a frozen layer");
        self.evalue = layer.evalue;
        self.lvalue = layer.lvalue;
        self.etrail = layer.etrail;
        self.eprev = layer.eprev;
        self.enext = layer.enext;
        self.ltrail = layer.ltrail;
        self.lprev = layer.lprev;
        self.lnext = layer.lnext;
        self.instance_typed = layer.instance_typed;
        self.itrail = layer.itrail;
        self.postponed = layer.postponed;
        self.snap_head = layer.snap_head;
        self.snap_etrail = layer.snap_etrail;
        self.snap_ltrail = layer.snap_ltrail;
        self.snap_itrail = layer.snap_itrail;
        self.frozen = layer.below;
        self.layers -= 1;
        self.mvar_counter = frozen.mvar_counter;
        self.forget_created(frozen.created);
    }

    /// A fresh name from the generator (`mkFreshId`).
    pub fn fresh_name(&mut self, st: &mut slean_term::Local<'_>) -> NameId {
        let n = st.mk_name_num(self.ngen.prefix, self.ngen.idx);
        name_site(self.ngen.idx);
        self.ngen.idx += 1;
        n
    }

    /// The generator's index, the names the outermost misses of Meta's caches took so far
    /// ([`lean_miss`]), and whether names taken now count for a replay (outside such a miss and
    /// outside a computation Meta does not make): [`crate::ctx::ReduceCtx::name_counter`].
    pub fn name_counter(&self) -> (u64, u64, bool) {
        (
            self.ngen.idx,
            self.miss_names,
            self.miss_depth == 0 && self.silent == 0,
        )
    }

    /// Takes `n` names again ([`MCtx::skip_name`] each): a cached reduction Meta recomputes.
    pub fn replay_names(&mut self, n: u32) {
        for _ in 0..n {
            self.skip_name();
        }
    }

    /// The `n` names a computation took whose result Meta's own cache keeps, counted as taken on
    /// a miss of Meta's caches ([`MCtx::miss_names`]) where names count:
    /// [`crate::ctx::ReduceCtx::lean_cached_names`].
    pub fn lean_cached_names(&mut self, n: u32) {
        if self.miss_depth == 0 && self.silent == 0 {
            self.miss_names += u64::from(n);
        }
    }

    /// The index of the name [`MCtx::skip_name`] takes next (Meta's name is the generator's
    /// prefix with it), none when names are not taken (`silent`).
    pub fn next_name_idx(&self) -> Option<u64> {
        (self.silent == 0).then_some(self.ngen.idx)
    }

    /// The name `mkFreshFVarId` takes from the generator for a free variable the checker numbers
    /// itself: the names after it are Meta's.
    pub fn skip_name(&mut self) {
        if self.silent > 0 {
            return;
        }
        name_site(self.ngen.idx);
        self.ngen.idx += 1;
    }

    /// `mkAuxMVar lctx ty numScopeArgs`: a natural metavariable at the current depth.
    pub(crate) fn mk_fresh_aux_mvar(
        &mut self,
        st: &mut slean_term::Local<'_>,
        ty: ExprId,
        lctx: Lctx,
        num_scope_args: u32,
    ) -> ExprId {
        self.mk_fresh_expr_mvar_in(st, ty, MVarKind::Natural, lctx, num_scope_args)
    }

    /// `mkFreshExprMVarAt lctx ty kind` at the current depth: `lctx` the foreign free variables of
    /// its local context, in order.
    pub fn mk_fresh_expr_mvar<C: ReduceCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        ty: ExprId,
        kind: MVarKind,
        lctx: Lctx,
        num_scope_args: u32,
    ) -> ExprId {
        self.mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, num_scope_args)
    }

    pub(crate) fn mk_fresh_expr_mvar_in(
        &mut self,
        st: &mut slean_term::Local<'_>,
        ty: ExprId,
        kind: MVarKind,
        lctx: Lctx,
        num_scope_args: u32,
    ) -> ExprId {
        let n = self.fresh_name(st);
        let term = st.mk_mvar(n);
        let mvar_index = self.mvar_counter;
        self.mvar_counter += 1;
        self.created.push(self.mvars.len() as u32);
        self.created_indices.push((term, mvar_index, ty));
        self.by_term.insert(term, self.mvars.len());
        self.mvars.push(MVarDecl {
            term,
            ty,
            lctx,
            kind,
            depth: self.depth,
            num_scope_args,
            instance_typed: false,
            user_name: NameId::ANONYMOUS,
        });
        term
    }

    /// `mkFreshLevelMVar` at the current depth.
    pub fn mk_fresh_level_mvar<C: ReduceCtx>(&mut self, chk: &mut Checker<'_, C>) -> LevelId {
        self.mk_fresh_level_mvar_in(&mut chk.st)
    }

    pub(crate) fn mk_fresh_level_mvar_in(&mut self, st: &mut slean_term::Local<'_>) -> LevelId {
        let (prefix, depth) = (self.ngen.prefix, self.depth);
        let idx = self.reserve_names(1);
        self.mk_reserved_level_mvar_in(st, prefix, idx, depth)
    }

    /// Takes `n` names from the generator for universe metavariables made later
    /// ([`MCtx::mk_reserved_level_mvar_in`]): the names after them are the ones Meta's take, as if
    /// the metavariables were made now. Answers the first name's index.
    pub fn reserve_names(&mut self, n: u32) -> u64 {
        let base = self.ngen.idx;
        for i in 0..u64::from(n) {
            name_site(base + i);
        }
        self.ngen.idx += u64::from(n);
        base
    }

    /// `mkFreshLevelMVar` under a name [`MCtx::reserve_names`] took (the generator's `prefix`
    /// then, index `idx`), at the depth `depth` of the context it was taken in.
    pub(crate) fn mk_reserved_level_mvar_in(
        &mut self,
        st: &mut slean_term::Local<'_>,
        prefix: NameId,
        idx: u64,
        depth: u32,
    ) -> LevelId {
        let n = st.mk_name_num(prefix, idx);
        let level = st.mk_level_mvar(n);
        self.created_levels.push(self.lmvars.len() as u32);
        self.by_level.insert(level, self.lmvars.len());
        self.lmvars.push(LMVarDecl { level, depth });
        level
    }

    /// The metavariables the engine marked instance-typed (`markAsInstanceTyped`).
    pub fn engine_instance_typed(&self) -> impl Iterator<Item = ExprId> + '_ {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        self.instance_typed.iter().copied()
    }

    /// `MVarId.markAsInstanceTyped`
    pub fn mark_instance_typed(&mut self, m: ExprId) {
        let mut l = self.frozen.as_deref();
        let mut held = false;
        while let Some(f) = l {
            held |= f.instance_typed.contains(&m);
            l = f.below.as_deref();
        }
        let added = !held && self.instance_typed.insert(m);
        let flagged = match self.by_term.get(&m) {
            Some(&i) if !self.mvars[i].instance_typed => {
                self.mvars[i].instance_typed = true;
                true
            }
            _ => false,
        };
        if added || flagged {
            self.itrail.push(ITrail {
                mvar: m,
                added,
                flagged,
            });
        }
    }

    /// A point [`MCtx::rollback`] goes back to (Meta's `checkpointDefEq` saves the context).
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            etrail: self.etrail.len(),
            ltrail: self.ltrail.len(),
            itrail: self.itrail.len(),
            postponed: self.postponed.len(),
            mvar_counter: self.mvar_counter,
            created: self.created_mark(),
            snap_depth: self.snap_head.as_deref().map_or(0, |s| s.depth),
        }
    }

    /// Goes back to `cp`: what was assigned since unassigned, what was marked instance-typed since
    /// unmarked, what was postponed since dropped, what was made since forgotten.
    pub fn rollback(&mut self, cp: Checkpoint) {
        if self.etrail.len() > cp.etrail || self.ltrail.len() > cp.ltrail {
            self.assign_gen += 1;
        }
        self.undo_trails_to(cp.etrail, cp.ltrail, cp.itrail);
        while let Some(head) = self.snap_head.as_ref()
            && (head.depth > cp.snap_depth
                || self.snap_etrail > cp.etrail
                || self.snap_ltrail > cp.ltrail
                || self.snap_itrail > cp.itrail)
        {
            self.snap_etrail -= head.etrail.len();
            self.snap_ltrail -= head.ltrail.len();
            self.snap_itrail -= head.itrail.len();
            let p = head.parent.clone();
            self.snap_head = p;
        }
        self.postponed.truncate(cp.postponed);
        self.mvar_counter = cp.mvar_counter;
        self.forget_created(cp.created);
    }

    /// Records `v`, which Lean's code the engine called gave the unassigned metavariable `m` the
    /// engine had declared to it, as `m`'s value (undone by [`MCtx::rollback`] as the engine's
    /// own assignments are).
    pub fn assign_from_lean(&mut self, m: ExprId, v: ExprId) {
        self.assign(m, v);
    }

    /// Records `v`, which Lean's code the engine called gave the unassigned universe
    /// metavariable `m` the engine knows, as `m`'s value (undone by [`MCtx::rollback`] as the
    /// engine's own assignments are).
    pub fn assign_level_from_lean(&mut self, m: LevelId, v: LevelId) {
        self.assign_level(m, v);
    }

    fn assign(&mut self, m: ExprId, v: ExprId) {
        debug_assert!(self.value(m).is_none());
        self.assign_gen += 1;
        self.evalue.insert(m, v);
        self.etrail.push(m);
        self.eprev.push(None);
        self.enext.push(v);
    }

    fn assign_level(&mut self, m: LevelId, v: LevelId) {
        debug_assert!(self.level_value(m).is_none());
        self.assign_gen += 1;
        self.lvalue.insert(m, v);
        self.ltrail.push(m);
        self.lprev.push(None);
        self.lnext.push(v);
    }

    /// The assigned metavariable `m`'s value replaced by its instantiation `v`, as
    /// `instantiateMVars` saves it (C++ `instantiate_mvars`, "to make sure we don't repeat the
    /// work"): a later `whnfCore` of `m` reads `v`. Undone by [`MCtx::rollback`], dropped with
    /// the depth or the snapshot it was made at, and written back with the assignments.
    fn compress(&mut self, m: ExprId, v: ExprId) {
        self.side_gen += 1;
        let prev = self.evalue.insert(m, v);
        self.etrail.push(m);
        self.eprev.push(prev);
        self.enext.push(v);
    }

    /// [`MCtx::compress`] for the universe metavariable `l`.
    fn compress_level(&mut self, l: LevelId, v: LevelId) {
        self.side_gen += 1;
        let prev = self.lvalue.insert(l, v);
        self.ltrail.push(l);
        self.lprev.push(prev);
        self.lnext.push(v);
    }

    pub fn level_assignable(&self, l: LevelId) -> bool {
        self.level_value(l).is_none() && !self.level_read_only(l)
    }

    /// `LMVarId.isReadOnly`: the universe metavariable `l`'s depth is below
    /// `levelAssignDepth` (an unknown one is read-only).
    fn level_read_only(&self, l: LevelId) -> bool {
        self.by_level
            .get(&l)
            .is_none_or(|&i| self.lmvars[i].depth < self.level_assign_depth)
    }

    /// Whether universe metavariable `l` is already declared on this `MCtx`.
    pub fn has_level_decl(&self, l: LevelId) -> bool {
        self.by_level.contains_key(&l)
    }

    /// The depth of universe metavariable `l` (0 when unknown).
    pub fn level_depth(&self, l: LevelId) -> u32 {
        self.by_level.get(&l).map_or(0, |&i| self.lmvars[i].depth)
    }
}

/// The reads a type class resolution's cache entry records as its dependencies (src/Lean/Meta/Basic.lean's
/// `SynthInstanceCacheEntry`), as bits: the options read through `getRecordedOption` and the
/// unification hints' generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RecordedRead {
    /// `backward.synthInstance.canonInstances`.
    CanonInstances = 1,
    /// `synthInstance.maxSize`.
    MaxSize = 2,
    /// `maxSynthPendingDepth`.
    MaxSynthPendingDepth = 4,
    /// `exponentiation.threshold`.
    ExponentiationThreshold = 8,
    /// The unification hints' generation (`getRecordedHints`).
    UnificationHints = 16,
}

/// Why a question stopped, where Lean throws.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefEqStop {
    /// `maxRecDepth` exceeded (`throwMaxRecDepthAt`).
    MaxRecDepth,
    /// `maxHeartbeats` exceeded where Lean asks `checkSystem` with this name.
    MaxHeartbeats(&'static str),
    /// `synthInstance.maxHeartbeats` exceeded (`SynthInstance.checkSystem`).
    SynthHeartbeats,
    /// `CancelToken` set (`interrupted`).
    Interrupted,
}

impl DefEqStop {
    /// `Exception.isRuntime`: a limit's.
    pub fn is_runtime(self) -> bool {
        self != DefEqStop::Interrupted
    }
}

/// Host callbacks required by `slean-meta-arena` (`defeq`, `assign`, `infer`, `synth`, `simp`, `elab`).
pub trait ArenaCtx: ReduceCtx {
    /// The question's metavariable context.
    fn mctx(&self) -> &MCtx;

    /// Whether Meta sees the definition or theorem `c` as unfoldable (`false` when its value is
    /// not exposed to this module: Meta's `getUnfoldableConst?` finds an axiom, records it with
    /// `recordUnfoldAxiom`, and returns `none` without unfolding), or a decline Meta throws as
    /// Lean's `Unknown constant` where its environment does not have `c` at all
    /// (`getUnfoldableConst?` throws it).
    fn check_unfoldable(_chk: &mut Checker<'_, Self>, _c: NameId) -> R<bool>
    where
        Self: Sized,
    {
        Ok(true)
    }

    /// The question's metavariable context, to assign.
    fn mctx_mut(&mut self) -> &mut MCtx;

    /// `withNewMCtxDepth` begins ([`with_new_mctx_depth`]).
    fn enter_mctx_depth(&mut self) {}

    /// `withNewMCtxDepth` ends: where the engine runs code of Lean's, its host puts the metavariable
    /// context that code shares back too, as it was at [`ArenaCtx::enter_mctx_depth`].
    fn leave_mctx_depth(&mut self) {}

    /// Runs `k` in the local context `lctx`, with its local instances (`withLCtx`): the one new
    /// metavariables get, whose home declares the foreign variables.
    fn with_lctx<T>(
        chk: &mut Checker<'_, Self>,
        lctx: &Lctx,
        k: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T
    where
        Self: Sized,
    {
        let outer = chk.ctx.mctx_mut().enter(lctx);
        let r = k(chk);
        chk.ctx.mctx_mut().leave(outer);
        r
    }

    /// The declaration of the free variable `x` in the local context `lctx`, a metavariable's: its
    /// home's (`lctx.getFVar!`), wherever the engine stands.
    fn local_decl_in(
        chk: &mut Checker<'_, Self>,
        _lctx: &Lctx,
        x: ExprId,
    ) -> Option<slean_kernel::error::LocalDecl>
    where
        Self: Sized,
    {
        chk.local_decl(x)
    }

    /// The current configuration.
    fn config(&self) -> Config;

    /// `realizeValue c k` (Lean/Meta/Basic.lean) for `getFunInfoNArgs`'s `key` (`c` at its
    /// levels, the number of arguments): `k` runs in a fresh `Meta.Context` (Lean's default
    /// configuration, no custom `canUnfold?` predicate) on the environment and options `c` was
    /// declared with, and its answer is kept with `c`, for every later question. `full`: a kept
    /// answer without every field is worked out again.
    fn realize_fun_info(
        chk: &mut Checker<'_, Self>,
        _c: NameId,
        _key: (ExprId, u32),
        _full: bool,
        k: impl FnOnce(&mut Checker<'_, Self>) -> R<funinfo::FunInfo>,
    ) -> R<std::rc::Rc<funinfo::FunInfo>> {
        let cfg = chk.ctx.config().with_meta_defaults();
        Self::with_config(chk, cfg, k).map(std::rc::Rc::new)
    }

    /// `f` under configuration `cfg` (the checker's caches answer for the configuration they
    /// were filled under: they are cleared when it changes).
    fn with_config<T>(
        chk: &mut Checker<'_, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T;

    /// The option flags.
    fn flags(&self) -> Flags;

    /// Decodes a metavariable from Meta's `MetavarContext` on demand when the question did not
    /// encounter it syntactically before starting. Returns `true` if `m` now has a declaration.
    fn decode_mvar(_chk: &mut Checker<'_, Self>, _m: ExprId) -> bool {
        false
    }

    /// Decodes a universe metavariable from Meta's `MetavarContext` on demand. Returns `true` if
    /// `l` now has a declaration.
    fn decode_level_mvar(_chk: &mut Checker<'_, Self>, _l: LevelId) -> bool {
        false
    }

    /// `getConstVal c` for a theorem: Meta's `findConstVal?` answers an asynchronous theorem's
    /// header signature, which the declaration the environment ends up with need not have (a
    /// theorem whose syntax ends early is added as `sorry`'s). Its universe parameters and type;
    /// `None`: the loaded constant's.
    fn theorem_signature(
        _chk: &mut Checker<'_, Self>,
        _c: NameId,
    ) -> Option<(Vec<NameId>, ExprId)> {
        None
    }

    /// `isReducible c`
    fn is_reducible(chk: &mut Checker<'_, Self>, c: NameId) -> bool;

    /// `getProjectionFnInfo? c`
    fn projection_info(chk: &mut Checker<'_, Self>, c: NameId) -> Option<ProjInfo>;

    /// `isClass env c` (a structure or inductive registered as a class).
    fn is_class(chk: &mut Checker<'_, Self>, c: NameId) -> bool;

    /// `getOutParamPositions? env c`
    fn out_param_positions(chk: &mut Checker<'_, Self>, c: NameId) -> Option<Vec<u32>>;

    /// `isMatcherCore env c`
    fn is_matcher(chk: &mut Checker<'_, Self>, c: NameId) -> bool;

    /// A matcher's discriminants: `(getFirstDiscrPos, numDiscrs)` of its `MatcherInfo` (`None`
    /// when unknown).
    fn matcher_discrs(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(u32, u32)> {
        None
    }

    /// A matcher's `MatcherInfo.arity` (`numParams + 1 + numDiscrs + numAlts`; `None` when
    /// unknown).
    fn matcher_arity(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<u32> {
        None
    }

    /// `unfoldProjInstWhenInstances? e`
    fn unfold_proj_inst(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<ExprId>>;

    /// Whether the engine follows Meta's own caches (`Meta.Cache.inferType`), whose misses take
    /// the generator's names (a telescope's `mkFreshFVarId`): where it does not, its own caches
    /// decide and its telescopes take none.
    fn follows_lean_caches(&self) -> bool {
        false
    }

    /// Follows Meta's caches from here, or no longer ([`ArenaCtx::follows_lean_caches`]): whether
    /// the question has them.
    fn follow_lean_caches(&mut self, _follow: bool) -> bool {
        false
    }

    /// Whether the engine follows Meta's `funInfo` cache, computing a function's information where
    /// that cache misses: with [`ArenaCtx::follows_lean_caches`], and under `diagnostics`, whose
    /// counts include the unfoldings that computation does (`outParam` in a binder's type).
    fn follows_lean_fun_info(&self) -> bool {
        self.follows_lean_caches()
    }

    /// `Meta.Context.cacheInferType`: whether `checkInferTypeCache` reads and files Meta's
    /// inference cache at all (`Sym`'s inference turns it off).
    fn cache_infer_type(&self) -> bool {
        true
    }

    /// The type Meta's `inferType` cache holds for `e` under the current configuration
    /// (`checkInferTypeCache`'s lookup), as the question found it and with what it filed since.
    fn lean_infer_cached(_chk: &mut Checker<'_, Self>, _e: ExprId) -> Option<ExprId> {
        None
    }

    /// Records that Meta's `inferType` cache gets `e ↦ ty` under the current configuration
    /// (`modifyInferTypeCache`), with the question's answer.
    fn lean_infer_insert(_chk: &mut Checker<'_, Self>, _e: ExprId, _ty: ExprId) {}

    /// Whether `realizeValue` computes values for `c` in a context of its own
    /// (`areRealizationsEnabledForConst`): its names are not the question's.
    fn realizes_values(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        true
    }

    /// What Meta's `getFunInfoNArgs` cache holds for `f` with `n` arguments under the current
    /// configuration (`checkFunInfoCache`'s lookup), as the question found it and with what it
    /// filed since.
    fn lean_fun_info_cached(
        _chk: &mut Checker<'_, Self>,
        _f: ExprId,
        _n: usize,
    ) -> Option<std::rc::Rc<funinfo::FunInfo>> {
        None
    }

    /// Records that Meta's `getFunInfoNArgs` cache gets `info` for `f` with `n` arguments under
    /// the current configuration, with the question's answer.
    fn lean_fun_info_insert(
        _chk: &mut Checker<'_, Self>,
        _f: ExprId,
        _n: usize,
        _info: &std::rc::Rc<funinfo::FunInfo>,
    ) {
    }

    /// The constants the `Nat` offset and literal reductions look at ([`offset`]), interned by an
    /// earlier question on this store (`None`: made again).
    fn nat_heads(_chk: &mut Checker<'_, Self>) -> Option<NatHeads> {
        None
    }

    /// Direct in-place lookup into [`ArenaCtx::nat_heads`] without cloning the table: returns
    /// `Some(hit)` when the table is already populated on this overlay, `None` if uninitialized.
    fn lookup_nat_head(chk: &mut Checker<'_, Self>, c: NameId) -> Option<Option<&'static str>> {
        Self::nat_heads(chk).map(|h| h.get(c))
    }

    /// Keeps [`ArenaCtx::nat_heads`] for the questions after this one.
    fn set_nat_heads(_chk: &mut Checker<'_, Self>, _heads: NatHeads) {}

    /// Direct constructor and field names (in constructor parameter order) for a flat,
    /// non-inherited structure with a non-private constructor (`ElabTerm::StructInst`). Returns
    /// `None` if `struct_name` is not such a structure so the elaborator declines cleanly.
    fn struct_direct_fields(
        _chk: &mut Checker<'_, Self>,
        _struct_name: NameId,
    ) -> Option<(NameId, Vec<NameId>)> {
        None
    }

    /// spec 001 FR5: charges `n` heartbeats for a walk Lean runs over a set or map of the nodes it
    /// visits, allocating per node, which the engine's walk does not allocate for.
    fn charge_heartbeats(&self, n: u64);

    /// spec 001 FR5: `checkSystem` at an `isExprDefEqAux` step: charges the step and declines past
    /// the elaboration's `maxHeartbeats` (Meta then answers, and meets the limit with Lean's own
    /// message), so that a runaway comparison stops as Lean's does.
    fn check_heartbeats(chk: &mut Checker<'_, Self>) -> R<()>;

    /// A `try … catch _` of Lean's caught the Lean exception ([`lean_exception`]) the host keeps:
    /// forget it.
    fn forget_exception(_chk: &mut Checker<'_, Self>) {}

    /// Notes a read Lean records as a dependency of a type class resolution's cache entry
    /// (`getRecordedOption`, `getRecordedHints`), where Lean reads it: a host answering resolutions
    /// records them for its answers (spec 023 FR38, FR10). Nothing by default.
    fn note_recorded_read(&self, _read: RecordedRead) {}

    /// The reads noted so far ([`ArenaCtx::note_recorded_read`]), as [`RecordedRead`] bits.
    fn recorded_reads(&self) -> u8 {
        0
    }

    /// Replaces the reads noted so far (a nested resolution records its own).
    fn set_recorded_reads(&self, _reads: u8) {}

    /// The unification hints whose pattern may match `t`: `getMatch` of the hints' tree
    /// (`tryUnificationHints`' candidates, in Lean's order).
    fn unification_hint_candidates(chk: &mut Checker<'_, Self>, t: ExprId) -> R<Vec<NameId>>;

    /// A name of the engine's own vocabulary (`Nat.add`, `instOfNatNat`, ...) in the overlay:
    /// the host may remember it while the overlay lives.
    fn static_name(chk: &mut Checker<'_, Self>, dotted: &'static str) -> NameId {
        chk.st.mk_name_from_dotted(dotted)
    }

    /// Well-known elaborator names (`Nat`, `OfNat.ofNat`, `autoParam`, `a._@._internal._hyg.0`,
    /// ...): the host may cache this struct once per overlay so `elab_term` interns zero names.
    fn elab_names(chk: &mut Checker<'_, Self>) -> crate::elab::ElabNames {
        crate::elab::ElabNames::intern(&mut chk.st)
    }

    /// Whether Lean has metavariables pending (`pendingMVars`) that the term being elaborated did
    /// not leave: `synthesizeSyntheticMVars` tries those too.
    fn other_pending_mvars(&self) -> bool {
        false
    }

    /// `getDefaultInstances class`: the names of the default instances (`@[default_instance]`) of
    /// `class`.
    fn default_instances(_chk: &mut Checker<'_, Self>, _class: NameId) -> Vec<NameId>
    where
        Self: Sized,
    {
        Vec::new()
    }

    /// `checkExponent n (warning := warn)`: whether `n` is within `exponentiation.threshold`; the host
    /// records the option's read as Meta does, and logs Lean's warning for one past it.
    fn check_exponent(_chk: &mut Checker<'_, Self>, n: &BigUint, _warn: bool) -> bool {
        *n <= BigUint::from(256u32)
    }

    /// `b ^ e` as Lean's runtime computes it (`lean_nat_pow`), which ends the process for an exponent past
    /// 32 bits, unless `b` is 0 or 1.
    fn nat_pow(b: &BigUint, e: &BigUint) -> BigUint {
        b.pow(u32::try_from(e).expect("Nat.pow exponent is too big"))
    }

    /// `n <<< s` as Lean's runtime computes it (`lean_nat_shiftl`), which ends the process for a shift past
    /// 32 bits, unless `n` is 0.
    fn nat_shift_left(n: &BigUint, s: &BigUint) -> BigUint {
        n << u32::try_from(s).expect("Nat.shiftl exponent is too big")
    }

    /// How many messages the question has logged ([`ArenaCtx::check_exponent`]).
    fn log_mark(_chk: &Checker<'_, Self>) -> usize {
        0
    }

    /// `checkpointDefEq`'s `s.restore`: the message log back to `mark` messages (Lean restores
    /// `Core.State.messages`, so a unification that fails takes its warnings with it), but after
    /// an error its `catch` does not see (a [`DefEqStop`]: `Core.tryCatch` lets a runtime exception or an
    /// interrupt through).
    fn log_rollback(_chk: &mut Checker<'_, Self>, _mark: usize) {}

    /// `Meta.synthPending m` (`synthPendingImp`): instance synthesis for a stuck metavariable,
    /// `true` when it assigned `m`. The default declines whenever Lean would run a resolution (the
    /// metavariable may be class-typed) and answers `false` otherwise.
    fn synth_pending(chk: &mut Checker<'_, Self>, m: ExprId) -> R<bool> {
        default_synth_pending(chk, m)
    }

    /// `synthesizeInstMVarCore m`: the elaborator's synthesis of the instance metavariable `m`
    /// (`mkInstMVar`, `synthesizeAppInstMVars`, `synthesizeSyntheticMVars`), `true` when it
    /// assigned `m`. Unlike [`ArenaCtx::synth_pending`], at the current `synthPendingDepth`
    /// ([`crate::synth::synth_inst_mvar`]); a host whose `synth_pending` resolves nothing deeper
    /// keeps the default, which is it.
    fn synth_inst_mvar(chk: &mut Checker<'_, Self>, m: ExprId) -> R<bool> {
        Self::synth_pending(chk, m)
    }

    /// The instance `synthesizeInstMVarCore` synthesizes for the type of the instance metavariable
    /// `m` (its caller unifies the two), without assigning `m`. The default searches through a fresh
    /// metavariable of that type ([`default_synth_inst_value`]).
    fn synth_inst_value(chk: &mut Checker<'_, Self>, m: ExprId) -> R<InstSynth> {
        default_synth_inst_value(chk, m)
    }

    /// `annotation?`'s test of the metadata `m`: `kind := true` and nothing else. A context that
    /// holds Lean's metadata otherwise than by its entries reads it itself.
    fn is_annotation(
        chk: &mut Checker<'_, Self>,
        m: slean_term::MDataId,
        kind: &'static str,
    ) -> bool {
        let kind = Self::static_name(chk, kind);
        matches!(&chk.st.mdata(m).0[..], [(k, slean_term::DataValue::Bool(true))] if *k == kind)
    }

    /// Whether the metadata map `m` is a pattern annotation (`patternAnnotation?`:
    /// `_inaccessible`, `_patWithRef`).
    fn is_pattern_annotation(chk: &mut Checker<'_, Self>, m: slean_term::MDataId) -> bool;

    /// A mark of Meta's environment as it is now, for [`ArenaCtx::env_rollback`]
    /// (`checkpointDefEq`'s `saveState`).
    fn env_mark(_chk: &mut Checker<'_, Self>) -> usize {
        0
    }

    /// `checkpointDefEq`'s `s.restore`, when it answers `false` or throws: Meta's environment back
    /// to `mark`. The persistent resolution cache entries filed since leave it; Meta's transient
    /// cache, which `restore` keeps, still holds them.
    fn env_rollback(_chk: &mut Checker<'_, Self>, _mark: usize) {}

    /// Runtime stop condition hit inside native `isDefEq` (spec 023 FR39, spec 027 FR20).
    fn record_defeq_stop(_chk: &mut Checker<'_, Self>, _stop: DefEqStop) {}

    /// Whether `let` declarations lie between the free variables `a` and `b` in the local
    /// context (`mkLambdaFVarsWithLetDeps.hasLetDeclsInBetween`).
    fn let_decls_between(chk: &mut Checker<'_, Self>, a: ExprId, b: ExprId) -> bool;

    /// Ordered slice of free variables in `lctx` order between `xs[0]` and `xs[last]` (inclusive),
    /// for `mkLambdaFVarsWithLetDeps.addLetDeps` when [`ArenaCtx::let_decls_between`] is true.
    /// Each returned `ExprId` is a free variable with a local declaration in `chk`.
    fn lctx_slice_between(
        _chk: &mut Checker<'_, Self>,
        _a: ExprId,
        _b: ExprId,
    ) -> Option<Vec<ExprId>> {
        None
    }

    /// The projection function of field `i` of structure `induct` (`mkProjFn`), if it has one.
    fn structure_field_projection(
        chk: &mut Checker<'_, Self>,
        induct: NameId,
        i: u32,
    ) -> Option<NameId>;

    /// `getAuxParentProjectionInfo? c`: the child structure's number of parameters, and whether
    /// it is a class.
    fn aux_parent_projection_info(chk: &mut Checker<'_, Self>, c: NameId) -> Option<(u32, bool)>;

    /// `resolveDottedIdentFn`'s lookup of `.field` against an expected type headed by `type_name`:
    /// the constant `type_name ++ field` resolves to, `None` when there is none (the type is
    /// unfolded then). Several candidates, a local recursive call, and what a private name needs
    /// are declined.
    fn resolve_dot_ident(
        _chk: &mut Checker<'_, Self>,
        _type_name: NameId,
        _field: NameId,
    ) -> R<Option<NameId>>
    where
        Self: Sized,
    {
        Ok(None)
    }

    /// Dot notation's environment lookups (`resolveLValAux`, Lean.Elab.App): what `key` names
    /// on a value whose type is headed by the constant `s` (`None`: a function type). Hosts
    /// without an environment decline.
    fn lval_target(
        _chk: &mut Checker<'_, Self>,
        _s: Option<NameId>,
        _key: crate::elab_lval::LValKey,
    ) -> crate::elab_lval::LValLookup {
        crate::elab_lval::LValLookup::Decline
    }

    /// `f` at default transparency (`checkTypesAndAssign` compares types there).
    fn at_default<T>(
        chk: &mut Checker<'_, Self>,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T {
        let mut cfg = chk.ctx.config();
        cfg.transparency = Transparency::Default;
        Self::with_config(chk, cfg, f)
    }

    /// C++ `mdata_data(a) == mdata_data(b)` (`src/kernel/expr_eq_fn.cpp`) of two metadata maps with
    /// different ids: two different maps, as the store interns them, except to a host whose maps
    /// stand for Lean's objects (equal objects can have two ids).
    fn mdata_eq(
        _chk: &Checker<'_, Self>,
        _a: slean_term::MDataId,
        _b: slean_term::MDataId,
    ) -> bool {
        false
    }

    /// A hash of metadata map `m`'s content, the same for the maps [`ArenaCtx::mdata_eq`] finds equal;
    /// `None` where no other map has its content, as the store interns them.
    fn mdata_hash(_chk: &Checker<'_, Self>, _m: slean_term::MDataId) -> Option<u64> {
        None
    }

    /// Whether `trace.Meta.isDefEq*` / `trace.Meta.isLevelDefEq*` event recording is enabled for
    /// this question (false on normal runs: single predicted branch, zero tracing overhead).
    fn defeq_tracing(_chk: &Checker<'_, Self>) -> bool {
        false
    }

    /// Appends a [`crate::trace::DefEqTraceEvent`] when [`ArenaCtx::defeq_tracing`] is true.
    fn defeq_trace_push(_chk: &mut Checker<'_, Self>, _ev: crate::trace::DefEqTraceEvent) {}

    /// Appends a [`crate::level::LevelTraceEvent`] when [`ArenaCtx::defeq_tracing`] is true.
    fn level_trace_push(_chk: &mut Checker<'_, Self>, _ev: crate::level::LevelTraceEvent) {}
}

/// The class of `e` under `Expr.eqv`, which compares binder names and binder infos alike (Lean's
/// `BEq Expr` and `Hashable Expr`, with which type class resolution's tables, answers and cache
/// compare their keys): `e` with every binder anonymous and default, and for each metadata map the
/// first one met of its content ([`ArenaCtx::mdata_eq`]). A key or answer equal to an
/// earlier one up to them finds the earlier one's entry, as in Lean (the binders of the answers
/// it holds are the earlier question's).
pub(crate) fn eqv_key<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    memo: &mut slean_term::EqvMemo,
    e: ExprId,
) -> ExprId {
    // A leaf (`BVar`, `FVar`, `MVar`, `Sort`, `Const`, `NatLit`, `StrLit`) is its own key and is
    // never inserted into `memo`: skip the guaranteed-miss hash probe.
    match chk.st.expr(e).kind() {
        slean_term::ExprKind::BVar
        | slean_term::ExprKind::FVar
        | slean_term::ExprKind::MVar
        | slean_term::ExprKind::Sort
        | slean_term::ExprKind::Const
        | slean_term::ExprKind::NatLit
        | slean_term::ExprKind::StrLit
        | slean_term::ExprKind::Hole => return e,
        _ => {}
    }
    if let Some(r) = memo.get(e) {
        return r;
    }
    // A binder already anonymous and default over keys is its own key.
    let plain = |n: NameId, bi| n == NameId::ANONYMOUS && bi == slean_term::BinderInfo::Default;
    let r = match chk.st.expr_view(e) {
        ExprView::App(f, a) => {
            let (f2, a2) = (eqv_key(chk, memo, f), eqv_key(chk, memo, a));
            if (f2, a2) == (f, a) {
                e
            } else {
                chk.st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, t, b, bi) => {
            let (t2, b2) = (eqv_key(chk, memo, t), eqv_key(chk, memo, b));
            if plain(n, bi) && (t2, b2) == (t, b) {
                e
            } else {
                chk.st
                    .mk_lam(NameId::ANONYMOUS, t2, b2, slean_term::BinderInfo::Default)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let (t2, b2) = (eqv_key(chk, memo, t), eqv_key(chk, memo, b));
            if plain(n, bi) && (t2, b2) == (t, b) {
                e
            } else {
                chk.st
                    .mk_pi(NameId::ANONYMOUS, t2, b2, slean_term::BinderInfo::Default)
            }
        }
        ExprView::Let(n, t, v, b, nondep) => {
            let (t2, v2, b2) = (
                eqv_key(chk, memo, t),
                eqv_key(chk, memo, v),
                eqv_key(chk, memo, b),
            );
            if n == NameId::ANONYMOUS && (t2, v2, b2) == (t, v, b) {
                e
            } else {
                chk.st.mk_let(NameId::ANONYMOUS, t2, v2, b2, nondep)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = eqv_key(chk, memo, x);
            let m2 = memo
                .mdata(m)
                .unwrap_or_else(|| match C::mdata_hash(chk, m) {
                    Some(content) => memo.insert_mdata(m, content, |f| C::mdata_eq(chk, f, m)),
                    None => m,
                });
            if (m2, x2) == (m, x) {
                e
            } else {
                chk.st.mk_mdata(m2, x2)
            }
        }
        ExprView::Proj(s, i, x) => {
            let x2 = eqv_key(chk, memo, x);
            if x2 == x { e } else { chk.st.mk_proj(s, i, x2) }
        }
        // a leaf is its own key, found again without the memo
        _ => return e,
    };
    memo.insert(e, r);
    r
}

/// [`eqv_key`] with the overlay's own memo of classes ([`slean_term::Local::eqv_memo`]), which
/// holds for its terms' lifetime: the `isDefEq` caches and type class resolution key the same
/// terms question after question.
pub(crate) fn eqv_key_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let mut memo = std::mem::take(chk.st.eqv_memo());
    let k = eqv_key(chk, &mut memo, e);
    *chk.st.eqv_memo() = memo;
    k
}

/// `f.betaRev args.reverse (useZeta := zeta)` (`Expr.betaRev`, Lean/Expr.lean; metadata dropped):
/// `f`'s own leading `fun`s (and its `let`s among them, with `zeta`) instantiated with `args`
/// at once, the rest applied. A `fun` an argument brings in is not reduced: `(fun f => f) g a`
/// is `g a` with `g` a `fun`.
pub fn beta_rev<C: ReduceCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    args: &[ExprId],
    zeta: bool,
) -> ExprId {
    if args.is_empty() {
        return f;
    }
    let sz = args.len();
    // `go e i`: `e` is under `i` of `f`'s binders, its loose variables the first `i` arguments.
    let mut e = f;
    let mut i = 0;
    loop {
        match chk.st.expr_view(e) {
            ExprView::Lam(_, _, b, _) => {
                if i + 1 < sz {
                    e = b;
                    i += 1;
                } else {
                    return chk.instantiate_rev(b, args);
                }
            }
            ExprView::Let(_, _, v, b, _) if zeta => e = chk.instantiate_body(b, v),
            ExprView::MData(_, x) => e = x,
            _ => {
                let h = chk.instantiate_rev(e, &args[..i]);
                return chk.st.mk_apps(h, &args[i..]);
            }
        }
    }
}

/// `instantiateLevelMVars` with the context's universe assignments (C++
/// `lean_instantiate_level_mvars`, as `instantiateMVars` instantiates universes).
pub fn inst_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    if !chk.st.level(l).has_mvar() {
        return l;
    }
    chk.mvar_reads += 1;
    if chk.ctx.mctx().no_level_assigned() {
        return l;
    }
    // C++ `update_succ`/`update_max` (`lean_instantiate_level_mvars`): rebuilt only when a
    // child changed, a `max` or `imax` then through the kernel's `mk_max`/`mk_imax`.
    match chk.st.level_view(l) {
        LevelView::MVar(_) => {
            ensure_level_mvar(chk, l);
            match chk.ctx.mctx().level_value(l) {
                Some(v) => {
                    let w = inst_level(chk, v);
                    if w != v {
                        chk.ctx.mctx_mut().compress_level(l, w);
                    }
                    w
                }
                None => l,
            }
        }
        LevelView::Succ(a) => {
            let a2 = inst_level(chk, a);
            if a2 == a { l } else { chk.st.mk_succ(a2) }
        }
        LevelView::Max(a, b) => {
            let (a2, b2) = (inst_level(chk, a), inst_level(chk, b));
            if (a2, b2) == (a, b) {
                l
            } else {
                level::mk_max_kernel(chk, a2, b2)
            }
        }
        LevelView::IMax(a, b) => {
            let (a2, b2) = (inst_level(chk, a), inst_level(chk, b));
            if (a2, b2) == (a, b) {
                l
            } else {
                level::mk_imax_kernel(chk, a2, b2)
            }
        }
        _ => l,
    }
}

/// `elimMVarDeps xs e`'s instantiation (Lean v4.36.0 `src/Lean/MetavarContext.lean`,
/// `MkBinding.elim` and `elimApp`): an assigned expression metavariable is replaced by its value,
/// an assigned head whose value is a `fun` applied with `betaRev` (no zeta); universes stay as
/// they are, assigned or not, so a binder type keeps its universe metavariables as Meta's does.
/// The callers decline the metavariables `elimMVar` would abstract.
pub fn elim_inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if chk.ctx.mctx().nothing_assigned() {
        return e;
    }
    elim_rec(chk, e, &mut LazyMemo::new())
}

/// `MkBinding.visit`/`elim`: `e` itself when nothing under it changed.
fn elim_rec<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, memo: &mut LazyMemo) -> ExprId {
    if !chk.st.expr(e).has_mvar() {
        return e;
    }
    if let Some(r) = memo.get(e) {
        return r;
    }
    let r = match chk.st.expr_view(e) {
        ExprView::App(..) | ExprView::MVar(_) => {
            let mut args = Vec::new();
            let f = chk.st.app_spine(e, &mut args);
            elim_app(chk, e, f, args, memo)
        }
        ExprView::Lam(n, t, b, bi) => {
            let (t2, b2) = (elim_rec(chk, t, memo), elim_rec(chk, b, memo));
            if (t2, b2) == (t, b) {
                e
            } else {
                chk.st.mk_lam(n, t2, b2, bi)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let (t2, b2) = (elim_rec(chk, t, memo), elim_rec(chk, b, memo));
            if (t2, b2) == (t, b) {
                e
            } else {
                chk.st.mk_pi(n, t2, b2, bi)
            }
        }
        ExprView::Let(n, t, v, b, nd) => {
            let (t2, v2, b2) = (
                elim_rec(chk, t, memo),
                elim_rec(chk, v, memo),
                elim_rec(chk, b, memo),
            );
            if (t2, v2, b2) == (t, v, b) {
                e
            } else {
                chk.st.mk_let(n, t2, v2, b2, nd)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = elim_rec(chk, x, memo);
            if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
        }
        ExprView::Proj(sn, i, x) => {
            let x2 = elim_rec(chk, x, memo);
            if x2 == x {
                e
            } else {
                chk.st.mk_proj(sn, i, x2)
            }
        }
        // Sorts and constants keep their universes.
        _ => e,
    };
    memo.insert(e, r);
    r
}

/// `elimApp xs f args`: an assigned head is followed, its value applied with `betaRev` when it is
/// a `fun` (the arguments eliminated first, the result again), else in place of the head.
fn elim_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    f: ExprId,
    mut args: Vec<ExprId>,
    memo: &mut LazyMemo,
) -> ExprId {
    let mut head = f;
    while matches!(chk.st.expr_view(head), ExprView::MVar(_)) {
        ensure_mvar(chk, head);
        let Some(new_f) = chk.ctx.mctx().value(head) else {
            break;
        };
        if matches!(chk.st.expr_view(new_f), ExprView::Lam(..)) {
            for a in args.iter_mut() {
                *a = elim_rec(chk, *a, memo);
            }
            let b = beta_rev(chk, new_f, &args, false);
            return elim_rec(chk, b, memo);
        }
        head = new_f;
    }
    // `mkAppN (← visit xs f) (← args.mapM (visit xs))`, an unassigned head as it is.
    let head2 = if matches!(chk.st.expr_view(head), ExprView::MVar(_)) {
        head
    } else {
        elim_rec(chk, head, memo)
    };
    let mut changed = head2 != f;
    for a in args.iter_mut() {
        let a2 = elim_rec(chk, *a, memo);
        changed |= a2 != *a;
        *a = a2;
    }
    if changed {
        chk.st.mk_apps(head2, &args)
    } else {
        e
    }
}

/// Native `Lean.Meta.whnfDelayedAssigned? f e` (`src/Lean/Meta/WHNF.lean`): expands a
/// delayed-assigned metavariable `f` applied to `e`'s arguments when `d.fvars.len() <= args.len()`
/// and `inst(d.pending)` has no expression metavariables.
pub fn whnf_delayed_assigned<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    e: ExprId,
) -> slean_kernel::R<Option<ExprId>> {
    ensure_mvar(chk, f);
    let Some(d) = chk.ctx.mctx().delayed(f).cloned() else {
        return Ok(None);
    };
    let (_, args) = app_spine_small(&chk.st, e);
    if d.fvars.len() > args.len() {
        return Ok(None);
    }
    let new_val = inst(chk, d.pending);
    if chk.st.expr(new_val).has_expr_mvar() {
        return Ok(None);
    }
    let new_val = chk.abstract_fvars(new_val, &d.fvars);
    let result = chk.instantiate_rev(new_val, &args[..d.fvars.len()]);
    Ok(Some(chk.st.mk_apps(result, &args[d.fvars.len()..])))
}

/// `instantiateMVarsIfMVarApp e` (Lean v4.36.0's `src/Lean/Meta/Basic.lean`), what `match_expr`
/// and `let_expr` do first in `MetaM`: `e` instantiated when a metavariable heads it (not one
/// under metadata). An unassigned head, which no pattern matches, leaves `e` as it is.
pub(crate) fn inst_if_mvar_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if !chk.st.expr(e).has_expr_mvar() {
        return e;
    }
    let h = chk.st.app_head(e);
    if chk.st.expr(h).kind() != slean_term::ExprKind::MVar {
        return e;
    }
    ensure_mvar(chk, h);
    let m = chk.ctx.mctx();
    if m.value(h).is_some() || m.is_delayed_assigned(h) {
        return inst(chk, e);
    }
    e
}

/// `instantiateMVars` with the context's assignments: an assigned head is beta-reduced with
/// its arguments (C++ `apply_beta` with zeta, metadata not preserved), as Meta's is, and
/// universes are instantiated by [`inst_level`]. Two passes, as Lean's ([`inst_rec`]).
pub fn inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if chk.ctx.mctx().nothing_assigned() || !chk.st.expr(e).has_mvar() {
        return e;
    }
    let m = chk.ctx.mctx_mut();
    let mut memo = std::mem::take(&mut m.inst_memo);
    memo.begin(m.assign_gen);
    let mut r = inst_rec::<C, false>(chk, e, &mut memo);
    if memo.delayed {
        memo.resolvable.clear();
        r = inst_rec::<C, true>(chk, r, &mut memo);
    }
    // spec 001 FR5: C++ `instantiateMVars` records each node with metavariables it visits in its
    // cache, which this walk does not allocate for: one heartbeat per node visited, a term the
    // generation's memo holds counting one (counting the nodes under it again overcharged shared
    // terms, past the limits lean4's tests/elab/linearCategory_perf_issue.lean and
    // 4595_slowdown.lean set), which keeps a type class search over a deep term (about 28 per node
    // of `Inhabited (Fin (succⁿ ?x))`) under Lean's count (about 54) and over the bound runaway
    // searches need.
    chk.ctx.charge_heartbeats(memo.visits);
    let m = chk.ctx.mctx_mut();
    // (a pending metavariable's value saved now can be all another one's lacked)
    m.assign_gen += u64::from(memo.saved);
    m.inst_memo = memo;
    r
}

/// What a trace shows of `e`: its instantiation, no value saved (`MessageData` instantiates in a
/// metavariable context of its own).
pub(crate) fn inst_shown<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let before = chk.ctx.mctx().checkpoint();
    let r = inst(chk, e);
    chk.ctx.mctx_mut().rollback(before);
    r
}

/// The value of the metavariable `m` as this pass leaves it, saved as its value; `None` when it has none.
fn inst_value<C: ArenaCtx, const DELAYED: bool>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
    memo: &mut InstMemo,
) -> Option<ExprId> {
    ensure_mvar(chk, m);
    let v = chk.ctx.mctx().value(m)?;
    let w = inst_rec::<C, DELAYED>(chk, v, memo);
    if w != v {
        chk.ctx.mctx_mut().compress(m, w);
        memo.saved |= DELAYED;
    }
    Some(w)
}

/// One of `instantiateMVars`'s two passes (Lean's src/library/instantiate_mvars.cpp): `e` itself when
/// nothing under it changed (`updateApp!` and the like), else interned from its new children.
///
/// The first puts in the values of assigned metavariables and of universes, and saves a metavariable's
/// value as it leaves it. A delayed assignment stays: the value of its pending metavariable is
/// instantiated and saved alone. The second (`DELAYED`) goes over what the first made: a delayed
/// assignment whose pending metavariable is [`resolvable`] gives way to that one's value, which isn't
/// saved; the value of another's is saved with what could be put in. So Meta reads the same values as in
/// Lean later on (`whnf` of an assigned metavariable is its value as saved).
fn inst_rec<C: ArenaCtx, const DELAYED: bool>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    memo: &mut InstMemo,
) -> ExprId {
    let node = chk.st.expr(e);
    if !node.has_mvar() || (DELAYED && !node.has_expr_mvar()) {
        return e;
    }
    if let Some(r) = memo.get::<DELAYED>(e) {
        return r;
    }
    memo.visits += 1;
    let outer = std::mem::replace(&mut memo.delayed, false);
    let r = match chk.st.expr_view(e) {
        // (what the first pass left unassigned)
        ExprView::MVar(_) if DELAYED => e,
        ExprView::MVar(_) => match inst_value::<C, false>(chk, e, memo) {
            Some(w) => w,
            None => {
                if let Some(pending) = chk.ctx.mctx().delayed(e).map(|d| d.pending) {
                    memo.delayed |= inst_value::<C, false>(chk, pending, memo).is_some();
                }
                e
            }
        },
        ExprView::Sort(l) => {
            let l2 = inst_level(chk, l);
            if l2 == l { e } else { chk.st.mk_sort(l2) }
        }
        ExprView::Const(c, ls) => {
            // The universes are copied only once one of them changes.
            let n = chk.st.levels(ls).len();
            let mut w: Option<Vec<LevelId>> = None;
            for i in 0..n {
                let l = chk.st.levels(ls)[i];
                let l2 = inst_level(chk, l);
                if l2 != l && w.is_none() {
                    w = Some(chk.st.levels(ls)[..i].to_vec());
                }
                if let Some(w) = &mut w {
                    w.push(l2);
                }
            }
            match w {
                None => e,
                Some(w) => {
                    let ls = chk.st.intern_levels(&w);
                    chk.st.mk_const(c, ls)
                }
            }
        }
        ExprView::App(..) => {
            let mut args = Vec::new();
            let f = chk.st.app_spine(e, &mut args);
            // The arguments instantiated in place; the first one that changed.
            let mut first_changed = args.len();
            for (i, a) in args.iter_mut().enumerate() {
                let a2 = inst_rec::<C, DELAYED>(chk, *a, memo);
                if a2 != *a {
                    first_changed = first_changed.min(i);
                    *a = a2;
                }
            }
            let is_mvar = matches!(chk.st.expr_view(f), ExprView::MVar(_));
            if is_mvar {
                ensure_mvar(chk, f);
            }
            if DELAYED && is_mvar {
                let d = chk.ctx.mctx().delayed(f).cloned();
                match d.filter(|d| d.fvars.len() <= args.len()) {
                    Some(d) if resolvable_pending(chk, d.pending, &mut memo.resolvable) => {
                        let v = chk.ctx.mctx().value(d.pending).expect("a resolvable one's");
                        let v = inst_rec::<C, true>(chk, v, memo);
                        let abs = chk.abstract_fvars(v, &d.fvars);
                        let (vars, more) = args.split_at(d.fvars.len());
                        let v = chk.instantiate_rev(abs, vars);
                        beta_rev(chk, v, more, true)
                    }
                    d => {
                        if let Some(d) = d {
                            inst_value::<C, true>(chk, d.pending, memo);
                        }
                        rebuild_app(chk, e, f, &args, first_changed)
                    }
                }
            } else if is_mvar && let Some(w) = inst_value::<C, false>(chk, f, memo) {
                beta_rev(chk, w, &args, true)
            } else {
                // (a metavariable without a value: its delayed assignment's is instantiated)
                let f2 = inst_rec::<C, DELAYED>(chk, f, memo);
                // The spine's applications before the first argument that changed are kept.
                let kept = if f2 == f { first_changed } else { 0 };
                rebuild_app(chk, e, f2, &args, kept)
            }
        }
        ExprView::Lam(n, t, b, bi) => {
            let t2 = inst_rec::<C, DELAYED>(chk, t, memo);
            let b2 = inst_rec::<C, DELAYED>(chk, b, memo);
            if (t2, b2) == (t, b) {
                e
            } else {
                chk.st.mk_lam(n, t2, b2, bi)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let t2 = inst_rec::<C, DELAYED>(chk, t, memo);
            let b2 = inst_rec::<C, DELAYED>(chk, b, memo);
            if (t2, b2) == (t, b) {
                e
            } else {
                chk.st.mk_pi(n, t2, b2, bi)
            }
        }
        ExprView::Let(n, t, v, b, nd) => {
            let t2 = inst_rec::<C, DELAYED>(chk, t, memo);
            let v2 = inst_rec::<C, DELAYED>(chk, v, memo);
            let b2 = inst_rec::<C, DELAYED>(chk, b, memo);
            if (t2, v2, b2) == (t, v, b) {
                e
            } else {
                chk.st.mk_let(n, t2, v2, b2, nd)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = inst_rec::<C, DELAYED>(chk, x, memo);
            if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
        }
        ExprView::Proj(sn, i, x) => {
            let x2 = inst_rec::<C, DELAYED>(chk, x, memo);
            if x2 == x {
                e
            } else {
                chk.st.mk_proj(sn, i, x2)
            }
        }
        _ => e,
    };
    memo.insert::<DELAYED>(e, r);
    memo.delayed |= outer;
    r
}

/// The application `e` with the head `f` and the arguments `args`, its first `kept` arguments (and with
/// them its head) unchanged: `e`'s own applications up to there.
fn rebuild_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    f: ExprId,
    args: &[ExprId],
    kept: usize,
) -> ExprId {
    if kept == args.len() {
        return e;
    }
    let mut head = f;
    if kept > 0 {
        head = e;
        for _ in kept..args.len() {
            head = chk.st.expr(head).app_fn();
        }
    }
    chk.st.mk_apps(head, &args[kept..])
}

/// `is_resolvable_pending`: whether the pending metavariable `m` has a value, and that one is
/// [`resolvable`].
fn resolvable_pending<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    m: ExprId,
    known: &mut FxHashMap<ExprId, bool>,
) -> bool {
    if let Some(&r) = known.get(&m) {
        return r;
    }
    ensure_mvar(chk, m);
    let v = chk.ctx.mctx().value(m);
    let r = v.is_some_and(|v| resolvable(chk, v, known));
    known.insert(m, r);
    r
}

/// `is_resolvable_expr`: whether no metavariable is left in `e`, a term of the first pass, once the values
/// of its delayed assignments are put in. An argument of one counts also where its value drops it.
fn resolvable<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    known: &mut FxHashMap<ExprId, bool>,
) -> bool {
    if !chk.st.expr(e).has_expr_mvar() {
        return true;
    }
    let view = chk.st.expr_view(e);
    if matches!(view, ExprView::MVar(_)) {
        return false;
    }
    if let Some(&r) = known.get(&e) {
        return r;
    }
    let r = match view {
        ExprView::App(..) => {
            let mut args = Vec::new();
            let f = chk.st.app_spine(e, &mut args);
            let head = if matches!(chk.st.expr_view(f), ExprView::MVar(_)) {
                ensure_mvar(chk, f);
                let d = chk.ctx.mctx().delayed(f);
                let d = d.filter(|d| d.fvars.len() <= args.len()).map(|d| d.pending);
                d.is_some_and(|pending| resolvable_pending(chk, pending, known))
            } else {
                resolvable(chk, f, known)
            };
            head && args.iter().all(|&a| resolvable(chk, a, known))
        }
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
            resolvable(chk, t, known) && resolvable(chk, b, known)
        }
        ExprView::Let(_, t, v, b, _) => {
            resolvable(chk, t, known) && resolvable(chk, v, known) && resolvable(chk, b, known)
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => resolvable(chk, x, known),
        _ => true,
    };
    known.insert(e, r);
    r
}

/// LOCAL debugging aid: when tracing, the engine frames that took name `idx`.
fn name_site(idx: u64) {
    if !tracing() {
        return;
    }
    let bt = slean_base::panic::backtrace();
    let frames: Vec<&str> = bt
        .lines()
        .filter_map(|l| {
            let l = l.trim();
            let f = l.split_once(": ").map(|(_, f)| f)?;
            (f.starts_with("slean_meta_arena::")
                && !f.contains("name_site")
                && !f.contains("fresh"))
            .then_some(f)
        })
        .take(3)
        .collect();
    trace(|| format!("  NAME {idx} at {}", frames.join(" < ")));
}

/// [`ArenaCtx::synth_pending`]'s default: declined whenever Lean would run a resolution (the
/// metavariable may be class-typed), `false` otherwise.
pub fn default_synth_pending<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    if crate::defeq::synth_pending_declines(chk, m)? {
        return decline("synthPending: an instance synthesis");
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR83: a global candidate's universe metavariables take their names when
    /// `getInstances` finds it, in v4.36's order, and are made under those names, at that depth,
    /// only when the resolution tries it: the same levels the eager `mkFreshLevelMVar`s make.
    #[test]
    fn reserved_names_make_the_levels_fresh_ones_would() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let ctx = || {
            let mut a = MCtx::new(2, 2, Vec::new(), Vec::new(), [], []);
            a.ngen = NameGen { prefix, idx: 7 };
            a
        };
        let mut eager = ctx();
        let made: Vec<LevelId> = (0..3)
            .map(|_| eager.mk_fresh_level_mvar_in(&mut st))
            .collect();
        let mut lazy = ctx();
        let first = lazy.reserve_names(3);
        assert_eq!((first, lazy.ngen.idx), (7, eager.ngen.idx));
        // The second candidate level only, made after the names were taken.
        let l = lazy.mk_reserved_level_mvar_in(&mut st, prefix, first + 1, 2);
        assert_eq!(l, made[1]);
        assert_eq!(lazy.level_depth(l), 2);
        assert!(lazy.level_assignable(l));
        assert_eq!(lazy.created_lmvars().count(), 1);
    }

    /// spec 027 FR22: the names `Checker::ensure` is done with are a set of bits by id, the base
    /// store's and an overlay's apart, emptied by clearing only the words it set.
    #[test]
    fn ensured_names_are_bits_by_id() {
        let mut s = IdBits::default();
        let (a, b) = (NameId(3), NameId(64 * 1000 + 5));
        let l = NameId(slean_term::LOCAL_BIT | 3);
        assert!(!s.contains(a) && !s.contains(l));
        s.insert(a);
        s.insert(b);
        assert!(s.contains(a) && s.contains(b) && !s.contains(l) && !s.contains(NameId(4)));
        s.insert(l);
        assert!(s.contains(l));
        s.remove(a);
        assert!(!s.contains(a) && s.contains(b) && s.contains(l));
        s.clear();
        assert!(!s.contains(b) && !s.contains(l));
        assert!(s.base.iter().chain(&s.local).all(|&w| w == 0));
        s.insert(a);
        assert!(s.contains(a));
    }

    /// spec 027 FR20: a term's key for the `isDefEq` caches is its `Expr.eqv` class (every binder
    /// anonymous and default), a term already in that form its own; the memo of keys keeps only
    /// the terms with children.
    #[test]
    fn eqv_keys_are_the_terms_with_plain_binders() {
        let base = slean_term::Store::new().freeze();
        let env = slean_kernel::Env::new();
        let mut chk = level::new_level_checker(base.local(), None, &env, true, false);
        let chk = &mut chk;
        let x = chk.st.mk_name_from_dotted("x");
        let ty = chk.st.mk_sort(LevelId::ZERO);
        let b0 = chk.st.mk_bvar(0);
        let (implicit, plain) = (
            slean_term::BinderInfo::Implicit,
            slean_term::BinderInfo::Default,
        );
        let named = chk.st.mk_lam(x, ty, b0, implicit);
        let plain_lam = chk.st.mk_lam(NameId::ANONYMOUS, ty, b0, plain);
        let app = chk.st.mk_app(named, ty);
        let plain_app = chk.st.mk_app(plain_lam, ty);
        let pi = chk.st.mk_pi(x, ty, ty, plain);
        let plain_pi = chk.st.mk_pi(NameId::ANONYMOUS, ty, ty, plain);
        let mut memo = slean_term::EqvMemo::default();
        assert_eq!(eqv_key(chk, &mut memo, named), plain_lam);
        assert_eq!(eqv_key(chk, &mut memo, plain_lam), plain_lam);
        assert_eq!(eqv_key(chk, &mut memo, app), plain_app);
        assert_eq!(eqv_key(chk, &mut memo, pi), plain_pi);
        assert_eq!(eqv_key(chk, &mut memo, ty), ty);
        assert_eq!(memo.len(), 4);
        assert!(memo.get(ty).is_none() && memo.get(b0).is_none());
        // the overlay's own memo, kept with its terms and cleared with them
        assert_eq!(eqv_key_of(chk, app), plain_app);
        assert_eq!(chk.st.eqv_memo().len(), 2);
        chk.st.clear_terms();
        assert!(chk.st.eqv_memo().is_empty());
    }

    /// spec 027 FR20: a failed `checkpointDefEq` restores the metavariable context it saved,
    /// `instanceTypedMVars` with it: `rollback` unmarks what was marked instance-typed since its
    /// checkpoint (the declarations' flags too) and keeps the marks made before.
    #[test]
    fn rollback_unmarks_the_instance_typed_metavariables_marked_since() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen { prefix, idx: 1 };
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let m1 = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
        let m2 = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx, 0);
        a.mark_instance_typed(m1);
        let cp = a.checkpoint();
        a.mark_instance_typed(m2);
        a.mark_instance_typed(m1);
        assert!(a.decl(m2).is_some_and(|d| d.instance_typed));
        a.rollback(cp);
        assert!(a.decl(m1).is_some_and(|d| d.instance_typed));
        assert!(a.decl(m2).is_some_and(|d| !d.instance_typed));
        assert_eq!(a.engine_instance_typed().collect::<Vec<_>>(), vec![m1]);
    }

    /// spec 023 FR83: `withNewMCtxDepth` (a nested resolution) puts back the metavariable context
    /// it began with. At the frozen depth the earlier assignments and marks are read through,
    /// what is assigned goes on its own (a snapshot taken there holds only that), and thawing
    /// drops it, puts the counter back and forgets the metavariables made there, the name
    /// generator going on.
    #[test]
    fn a_frozen_depth_reads_through_and_thaws_to_the_context_it_froze() {
        for before in [1, 32] {
            let base = slean_term::Store::new().freeze();
            let mut st = base.local();
            let prefix = st.mk_name_from_dotted("_uniq");
            let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
            a.ngen = NameGen { prefix, idx: 1 };
            let ty = st.mk_sort(LevelId::ZERO);
            let lctx = Lctx::default();
            let mut mk = |a: &mut MCtx| {
                a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0)
            };
            let outer: Vec<ExprId> = (0..before).map(|_| mk(&mut a)).collect();
            let m2 = mk(&mut a);
            for &m in &outer {
                a.assign(m, ty);
            }
            a.mark_instance_typed(outer[0]);
            let counter = a.mvar_counter;
            let frozen = a.freeze();
            assert_eq!(a.value(outer[0]), Some(ty));
            assert!(!a.nothing_assigned());
            let m3 = mk(&mut a);
            a.assign(m2, m3);
            a.mark_instance_typed(outer[0]);
            let snap = a.snapshot();
            // At a frozen depth a snapshot holds only the delta made there.
            assert_eq!(snap.0.etrail.len(), 1);
            assert!(snap.0.itrail.is_empty());
            a.assign(m3, ty);
            a.restore(&snap);
            assert_eq!((a.value(m2), a.value(m3)), (Some(m3), None));
            let idx = a.ngen.idx;
            a.thaw(frozen);
            assert_eq!((a.value(outer[0]), a.value(m2)), (Some(ty), None));
            assert_eq!(a.engine_assigned(), &outer[..]);
            assert_eq!(
                a.engine_instance_typed().collect::<Vec<_>>(),
                vec![outer[0]]
            );
            assert_eq!(a.mvar_counter, counter);
            assert_eq!(a.created_mvars().count(), before + 1);
            assert_eq!(a.ngen.idx, idx);
        }
    }

    /// spec 023 FR83: version-tree snapshots record only deltas and switch across branches in
    /// O(distance to LCA) without cloning hash maps, keeping `engine_assigned`, `value`, and
    /// `instance_typed` exact across arbitrary `snapshot` / `restore` / `exchange` / `rollback`.
    #[test]
    fn version_tree_snapshots_branch_and_switch_in_linear_time() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen { prefix, idx: 1 };
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let root_snap = a.snapshot();
        // Build a 4,000-step chain + branching side-trees (previously O(N^2) hash-map copies).
        let mut snaps = Vec::with_capacity(4_000);
        let mut mvars = Vec::with_capacity(4_000);
        for _ in 0..4_000 {
            let m = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
            a.assign(m, ty);
            mvars.push(m);
            snaps.push(a.snapshot());
        }
        // Switch back to branch midpoint and fork an alternate branch.
        let mid = 2_000;
        let saved = a.exchange(snaps[mid].clone());
        assert_eq!(a.value(mvars[mid]), Some(ty));
        assert_eq!(a.value(mvars[mid + 1]), None);
        assert_eq!(a.engine_assigned().len(), mid + 1);
        let alt = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
        a.mark_instance_typed(alt);
        a.assign(alt, mvars[0]);
        let alt_snap = a.snapshot();
        assert_eq!(a.value(alt), Some(mvars[0]));
        assert!(a.decl(alt).unwrap().instance_typed);
        // Switch back to tip of main chain: `alt` is unassigned and unmarked.
        let _ = a.exchange(saved);
        assert_eq!(a.value(alt), None);
        assert!(!a.decl(alt).unwrap().instance_typed);
        assert_eq!(a.value(mvars[3_999]), Some(ty));
        assert_eq!(a.engine_assigned().len(), 4_000);
        // Switch back to `alt_snap`: `alt` returns with both value and instance_typed mark.
        a.restore(&alt_snap);
        assert_eq!(a.value(alt), Some(mvars[0]));
        assert!(a.decl(alt).unwrap().instance_typed);
        // Checkpoint + snapshot + rollback inside the branch.
        let cp = a.checkpoint();
        let tmp = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx, 0);
        a.assign(tmp, ty);
        let _nested = a.snapshot();
        a.rollback(cp);
        assert_eq!(a.value(tmp), None);
        assert_eq!(a.value(alt), Some(mvars[0]));
        // Restore to root: everything cleared.
        a.restore(&root_snap);
        assert!(a.engine_assigned().is_empty());
        assert_eq!(a.value(mvars[0]), None);
    }

    /// spec 027 FR20: `instantiateMVars` saves an assigned metavariable's instantiated value as
    /// its value (C++ `instantiate_mvars`), a base one's too. A rollback puts back the value it
    /// replaced (newest first, before the assignment it replaced goes), a frozen depth's
    /// replacement goes with the depth, and the write-back's trail names the metavariable.
    #[test]
    fn a_saved_instantiation_is_undone_with_the_checkpoint_and_the_depth() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen { prefix, idx: 1 };
        let mut mk =
            |a: &mut MCtx| a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
        let (m, n, k) = (mk(&mut a), mk(&mut a), mk(&mut a));
        // `?m := ?n`, then `?n := Sort 0`: instantiating `?m` saves `Sort 0` as its value.
        a.assign(m, n);
        let cp = a.checkpoint();
        a.assign(n, ty);
        a.compress(m, ty);
        assert_eq!((a.value(m), a.value(n)), (Some(ty), Some(ty)));
        assert_eq!(a.engine_assigned(), &[m, n, m][..]);
        a.rollback(cp);
        assert_eq!((a.value(m), a.value(n)), (Some(n), None));
        assert_eq!(a.engine_assigned(), &[m][..]);
        // A base value replaced at a frozen depth: read there, gone when the depth ends.
        let mut b = MCtx::new(0, 0, Vec::new(), Vec::new(), [(k, n)], []);
        let frozen = b.freeze();
        b.compress(k, ty);
        assert_eq!(b.value(k), Some(ty));
        b.thaw(frozen);
        assert_eq!(b.value(k), Some(n));
        assert!(b.engine_assigned().is_empty());
    }

    /// spec 027 FR32: the key a reduction of a term with metavariables is kept under moves with
    /// everything such a reduction reads (an assignment, a saved instantiation, a delayed
    /// assignment found, a rollback that undoes, a snapshot put back), not when nothing it reads
    /// changes (a new depth, a rollback with nothing to undo), and is another context's
    /// in another context.
    #[test]
    fn the_reduction_generation_moves_with_what_a_reduction_reads() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        let b = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        assert_ne!(
            a.reduction_generation(),
            b.reduction_generation(),
            "two contexts"
        );
        a.ngen = NameGen { prefix, idx: 1 };
        let mut mk =
            |a: &mut MCtx| a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
        let (m, n, k) = (mk(&mut a), mk(&mut a), mk(&mut a));
        let mut last = a.reduction_generation();
        let mut moved = |a: &MCtx, moves: bool, what: &str| {
            let now = a.reduction_generation();
            assert_eq!(now != last, moves, "{what}");
            last = now;
        };
        let cp = a.checkpoint();
        a.rollback(cp);
        moved(&a, false, "a rollback with nothing to undo");
        a.assign(m, n);
        moved(&a, true, "an assignment");
        let frozen = a.freeze();
        moved(&a, false, "a new depth");
        a.compress(m, ty);
        moved(&a, true, "a saved instantiation");
        a.add_delayed(
            k,
            DelayedAssign {
                fvars: Vec::new(),
                pending: n,
            },
        );
        moved(&a, true, "a delayed assignment found");
        let snap = a.snapshot();
        a.restore(&snap);
        moved(&a, true, "a snapshot put back");
        a.thaw(frozen);
        moved(&a, true, "a depth's end");
    }

    /// spec 027 FR25: [`inst`]'s memo holds within one generation of the assignments. An
    /// assignment, a rollback that undoes one, a snapshot put back, a depth's end and a base value
    /// found during the question each start another; saving an instantiation (`compress`), a
    /// rollback with nothing to undo and a new depth do not. The memo answers only for its
    /// generation, and records an instantiation as its own.
    #[test]
    fn the_instantiation_memo_holds_within_one_generation_of_the_assignments() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let found = st.mk_name_from_dotted("_uniq.99");
        let found = st.mk_mvar(found);
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen { prefix, idx: 1 };
        let mut mk =
            |a: &mut MCtx| a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), 0);
        let (m, n, k) = (mk(&mut a), mk(&mut a), mk(&mut a));
        let mut seen = vec![a.assign_gen];
        let mut moved = |a: &MCtx, moves: bool, what: &str| {
            let last = *seen.last().expect("a generation");
            assert_eq!(a.assign_gen != last, moves, "{what}");
            seen.push(a.assign_gen);
        };
        let cp = a.checkpoint();
        a.rollback(cp);
        moved(&a, false, "a rollback with nothing to undo");
        a.assign(m, n);
        moved(&a, true, "an assignment");
        let frozen = a.freeze();
        moved(&a, false, "a new depth");
        let cp = a.checkpoint();
        a.assign(n, ty);
        moved(&a, true, "an assignment at the new depth");
        a.compress(m, ty);
        moved(&a, false, "a saved instantiation");
        a.rollback(cp);
        moved(&a, true, "a rollback that undoes an assignment");
        let snap = a.snapshot();
        a.restore(&snap);
        moved(&a, true, "a snapshot put back");
        let snap = a.snapshot();
        let _ = a.exchange(snap);
        moved(&a, true, "a snapshot exchanged");
        a.thaw(frozen);
        moved(&a, true, "a depth's end");
        let mut d = a.decl(k).expect("declared").clone();
        d.term = found;
        a.add_decl(d, Some(ty));
        moved(&a, true, "a base value found during the question");
        let mut memo = InstMemo {
            generation: a.assign_gen,
            ..Default::default()
        };
        memo.insert::<false>(m, ty);
        let both = |memo: &mut InstMemo| (memo.get::<false>(m), memo.get::<false>(ty));
        assert_eq!(both(&mut memo), (Some(ty), Some(ty)));
        // spec 001 FR5: a hit counts one visit.
        assert_eq!(memo.visits, 2);
        memo.generation += 1;
        assert_eq!(both(&mut memo), (None, None));
    }

    /// spec 027 FR20: a `SyntheticOpaque` metavariable from an outer `MCtx` depth remains
    /// read-only even when `assignSyntheticOpaque` is enabled (`tests/elab/syntheticOpaqueReadOnly.lean`).
    #[test]
    fn synthetic_opaque_mvar_from_outer_depth_stays_read_only() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let mut a = MCtx::new(0, 0, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen { prefix, idx: 1 };
        let outer =
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::SyntheticOpaque, lctx.clone(), 0);
        a.depth = 1;
        let inner = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::SyntheticOpaque, lctx, 0);
        let d_outer = a.decl(outer).expect("outer decl").clone();
        let d_inner = a.decl(inner).expect("inner decl").clone();
        assert!(a.read_only_or_synthetic_opaque(&d_outer, false));
        assert!(a.read_only_or_synthetic_opaque(&d_outer, true));
        assert!(a.read_only_or_synthetic_opaque(&d_inner, false));
        assert!(!a.read_only_or_synthetic_opaque(&d_inner, true));
    }
}

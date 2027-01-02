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

pub mod ac_lt;
pub mod app_builder;
pub mod assign;
pub mod beats;
pub use assign::checked_assign;
pub mod canonicalizer;
pub mod check;
pub mod checker;
pub mod congr_theorems;
pub mod ctor;
pub mod ctx;
pub mod defeq;
pub mod discr;
pub mod error;
pub mod facts;
pub mod form;
pub mod funinfo;
pub mod grind;
pub mod infer;
pub mod inst_testers;
mod instantiate_mvars;
pub mod lean_map;
pub mod let_to_have;
pub mod level;
pub mod matcher;
pub mod mk_binding;
pub mod offset;
pub mod omega;
pub mod rewrite;
pub mod rules;
pub mod simp;
pub mod simp_arith;
pub mod synth;
mod terms;
#[cfg(test)]
pub(crate) mod test_ctx;
pub mod trace;
pub mod typing;
mod unmade;

pub use unmade::Below;

pub use checker::{CRef, Checker, Counted, Counts, Overlay, Own, Session};
pub use ctx::{ReduceCtx, Setting};
pub use error::{R, Stop, Throw};
pub use facts::{Facts, Rules};
use instantiate_mvars::InstMemo;
pub use instantiate_mvars::{inst, inst_level, inst_shown};
pub use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::NameLit;
use slean_base::number::{Cut, Natural};
use slean_term::{ExprId, ExprView, LevelId, NameId, Shape, Terms as _, TermsMut as _};

/// The priority of an instance or a simp theorem: a `Nat`, of any size (a word is less than a `Big`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Priority {
    /// Of 64 bits.
    Word(u64),
    /// Past 64 bits.
    Big(Box<Natural>),
}

/// `eval_prio default`.
pub const DEFAULT_PRIORITY: Priority = Priority::Word(1000);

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

impl Transparency {
    /// `toString`
    pub fn text(self) -> &'static str {
        match self {
            Transparency::None => "none",
            Transparency::Reducible => "reducible",
            Transparency::Instances => "instances",
            Transparency::Implicit => "implicit",
            Transparency::Default => "default",
            Transparency::All => "all",
        }
    }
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
    /// `stringLitToCtor`: whether a reduction step may take a `String` literal as its constructor
    /// applied, or throws ([`Throw::StringLitToCtor`]).
    pub string_lit_to_ctor: bool,
    /// The context's `inTypeClassResolution`.
    pub in_type_class_resolution: Setting<bool>,
    /// The context's `univApprox`.
    pub univ_approx: Setting<bool>,
    /// `Meta.Context.synthPendingDepth`: `synthPending` answers `false` without synthesizing
    /// above [`Config::max_synth_pending_depth`].
    pub synth_pending_depth: Setting<u32>,
    /// The `maxSynthPendingDepth` option.
    pub max_synth_pending_depth: Setting<u32>,
}

impl Config {
    /// `Config.toKey` (`src/Lean/Meta/Basic.lean`): the key Meta's caches file results under
    /// (`configKey`), 25 bits. Each field is named here, so a new one doesn't compile until somebody has said
    /// whether an answer depends on it.
    pub fn lean_key(&self) -> u64 {
        let &Config {
            transparency,
            beta,
            iota,
            zeta,
            zeta_have,
            zeta_delta,
            zeta_unused,
            proj,
            eta_struct,
            proof_irrelevance,
            assign_synthetic_opaque,
            fo_approx,
            ctx_approx,
            const_approx,
            quasi_pattern_approx,
            is_def_eq_stuck_ex,
            unification_hints,
            offset_cnstrs,
            config_univ_approx,
            can_unfold_at_matcher,
            string_lit_to_ctor,
            // (Who reads one notes it; and see `settings_key`.)
            in_type_class_resolution: Setting { .. },
            univ_approx: Setting { .. },
            synth_pending_depth: Setting { .. },
            max_synth_pending_depth: Setting { .. },
        } = self;
        // `TransparencyMode`'s constructors: all, default, reducible, instances, none, implicit.
        let transparency = match transparency {
            Transparency::All => 0,
            Transparency::Default => 1,
            Transparency::Reducible => 2,
            Transparency::Instances => 3,
            Transparency::None => 4,
            Transparency::Implicit => 5,
        };
        let b = |x: bool| u32::from(x);
        let key = transparency
            | b(fo_approx) << 3
            | b(ctx_approx) << 4
            | b(quasi_pattern_approx) << 5
            | b(const_approx) << 6
            | b(is_def_eq_stuck_ex) << 7
            | b(unification_hints) << 8
            | b(proof_irrelevance) << 9
            | b(assign_synthetic_opaque) << 10
            | b(offset_cnstrs) << 11
            | b(iota) << 12
            | b(beta) << 13
            | b(zeta) << 14
            | b(zeta_delta) << 15
            | b(config_univ_approx) << 16
            | u32::from(eta_struct) << 17
            | (proj as u32) << 19
            | b(zeta_have) << 21
            | b(zeta_unused) << 22
            | b(can_unfold_at_matcher) << 23
            | b(string_lit_to_ctor) << 24;
        key.into()
    }

    /// The [`Setting`]s that change inside a question, 5 bits, all 0 where a question usually starts:
    /// `inTypeClassResolution`, `univApprox`, and `synthPendingDepth`, [`Config::DEEP`] for that and more.
    pub(crate) fn settings_key(&self) -> u32 {
        u32::from(self.in_type_class_resolution.in_key())
            | u32::from(self.univ_approx.in_key()) << 1
            | self.synth_pending_depth.in_key().min(Self::DEEP) << 2
    }

    pub(crate) const DEEP: u32 = 7;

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
            string_lit_to_ctor: true,
            ..self
        }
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
#[derive(Clone, Copy, Debug)]
pub struct ProjInfo {
    /// The structure's constructor.
    pub ctor: NameId,
    /// Its number of parameters.
    pub num_params: Cut,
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

/// `m.isAssignable` of `MetavarContext.lean`: whether the depth of the metavariable `m` is the context's, whatever its kind.
pub(crate) fn is_at_depth<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> bool {
    ensure_mvar(chk, m);
    if let Some(d) = chk.ctx.mctx().decl(m) {
        return d.depth == chk.ctx.mctx().depth;
    }
    C::undeclared_mvar(chk, m) == chk.ctx.mctx().depth
}

/// Ensures universe metavariable `l` is decoded into `MCtx` (on-demand via
/// [`ArenaCtx::decode_level_mvar`]); fast path is a single `by_level` lookup.
#[inline]
pub(crate) fn ensure_level_mvar<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) {
    if !chk.ctx.mctx().has_level_decl(l) {
        C::decode_level_mvar(chk, l);
    }
}

/// A variable of the checker's for a binder Meta opens with `mkFreshFVarId` (a `let` variable
/// with `value`; a `have`'s has none, since `whnfEasyCases` unfolds only a declaration with `nondep := false` and
/// `LocalDecl.value?` hides it): the name it takes from Meta's generator skipped ([`MCtx::skip_name`]), and its
/// index noted ([`MCtx::fvar_ngen`]), so that the variable is named as Meta's is wherever a term
/// names it: a local hypothesis's origin, `Expr.lt`'s order of atoms, a term handed to Lean (the
/// type of the auxiliary metavariable `isDefEqMVarSelf` declares under `isDefEqBinding`'s
/// binders, which the answer's write-back declares in Meta's context, spec 027 FR20), an exception's local context.
pub(crate) fn fresh_local<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    bi: slean_term::BinderInfo,
    value: Option<ExprId>,
) -> ExprId {
    // (The checker's variables have their numbers in the order in which they're opened.)
    synth::make_open(chk);
    let x = match value {
        Some(v) => chk.mk_let_decl(n, ty, v),
        None => chk.mk_local_decl(n, ty, bi),
    };
    take_fvar_name(chk, x);
    x
}

/// The name that Meta's generator gives the variable `x`, just opened, taken and noted ([`fresh_local`]).
pub(crate) fn take_fvar_name<C: ArenaCtx>(chk: &mut Checker<'_, C>, x: ExprId) {
    let idx = chk.ctx.mctx().next_name_idx();
    chk.ctx.mctx_mut().skip_name();
    if let Some(i) = idx {
        note_fvar_name(chk, x, i);
    }
}

/// The name that Meta's generator gave the variable `x` is the one with the number `i`.
pub(crate) fn note_fvar_name<C: ArenaCtx>(chk: &mut Checker<'_, C>, x: ExprId, i: Natural) {
    if let ExprView::FVar(slean_term::FVarId(k)) = chk.st.expr_view(x) {
        chk.ctx.mctx_mut().fvar_ngen.insert(k, i);
    }
}

/// `mvarId.getDecl`: the index of the metavariable `m`'s declaration. It throws where there's none.
pub(crate) fn decl_index<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<usize> {
    ensure_mvar(chk, m);
    match chk.ctx.mctx().decl_index(m) {
        Some(i) => Ok(i),
        None => error::throw(chk, Throw::UndeclaredMVar(m)),
    }
}

/// `!(← mvarId.isReadOnlyOrSyntheticOpaque)`: whether the metavariable `m` may be assigned under the current configuration.
pub(crate) fn is_assignable<C: ArenaCtx>(chk: &mut Checker<'_, C>, m: ExprId) -> R<bool> {
    let i = decl_index(chk, m)?;
    let aso = chk.ctx.config().assign_synthetic_opaque;
    let mctx = chk.ctx.mctx();
    Ok(!mctx.read_only_or_synthetic_opaque(&mctx.decls()[i], aso))
}

/// `withNewMCtxDepth k` (Lean/Meta/Basic.lean, `allowLevelAssignments := false`): `k` one depth
/// deeper (`incDepth`: the outer depths' metavariables, universe ones too, read-only), then the
/// metavariable context and the postponed constraints put back as they were saved (`finally` restores
/// `mctx` and `postponed`): what `k` assigned or made is gone, even an outer metavariable
/// `checkAssignment`'s `assignToConstFun` assigned; its answer, instantiated before, stays.
pub fn with_new_mctx_depth<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    let cp = chk.ctx.mctx().checkpoint();
    let depths = chk.ctx.mctx_mut().enter_depth();
    let postponed = {
        let m = chk.ctx.mctx_mut();
        (m.take_postponed(), m.waiting_lost)
    };
    chk.ctx.enter_mctx_depth();
    let r = k(chk);
    C::leave_mctx_depth(chk);
    let m = chk.ctx.mctx_mut();
    m.rollback(cp);
    (m.postponed, m.waiting_lost) = postponed;
    (m.depth, m.level_assign_depth) = depths;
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

/// A question the engine cannot answer as Lean would, with why ([`Stop::Declined`]).
pub fn decline<T>(why: impl Into<std::borrow::Cow<'static, str>>) -> R<T> {
    let why = why.into();
    trace(|| format!("DECLINE {why}"));
    Err(Box::new(Stop::Declined(why)))
}

/// The constants the `Nat` offset and literal reductions look at, by name ([`ArenaCtx::nat_heads`]),
/// fronted by a 128-bit Bloom filter so non-`Nat` constants reject in 2 instructions without
/// touching the hash table.
#[derive(Clone)]
pub struct NatHeads {
    bloom: u128,
    map: std::rc::Rc<FxHashMap<NameId, &'static offset::NatHead>>,
}

impl NatHeads {
    /// The table of `entries`.
    pub fn from_entries(
        entries: impl IntoIterator<Item = (NameId, &'static offset::NatHead)>,
    ) -> Self {
        let mut bloom = 0u128;
        let mut map = FxHashMap::default();
        for (id, head) in entries {
            bloom |= Self::bit(id);
            map.insert(id, head);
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
    pub fn get(&self, id: NameId) -> Option<&'static offset::NatHead> {
        if (self.bloom & Self::bit(id)) == 0 {
            return None;
        }
        self.map.get(&id).copied()
    }
}

/// The bit of a checker's own free variable's code in a local context ([`MVarDecl::lctx`]). ([`Vars::Key`]'s numbers have
/// it too, but no local context declares one of those.)
pub const LOCAL_FVAR: u32 = 1 << 30;

/// spec 003 FR28: the kinds of free variables that the engine's terms have. Each has numbers of its own, and one more
/// variable than those is an end, not a variable of another kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vars {
    /// The checker's own, by their place in its context.
    Own,
    /// The `_tc.<i>` of a type class query's key.
    Key,
    /// Those that a local context of Lean's declares, by the host's numbers ([`ReduceCtx::FOREIGN_FVARS`]).
    Foreign,
    /// Those that stand for a matcher's alternatives, in its value that is kept with them.
    Placeholder,
}

impl Vars {
    /// The first number of this kind.
    pub const fn first(self) -> u32 {
        match self {
            Vars::Own => 0,
            Vars::Key => synth::TC_FVAR,
            Vars::Foreign => ctx::FOREIGN_FVAR,
            Vars::Placeholder => ctx::FOREIGN_FVAR | 1 << 29,
        }
    }

    /// How many there are of it.
    const fn room(self) -> u32 {
        match self {
            // (the number after them is `synth::WILD_FVAR`)
            Vars::Own => synth::WILD_FVAR,
            Vars::Placeholder | Vars::Foreign => 1 << 29,
            Vars::Key => 1 << 30,
        }
    }

    /// The variable `n` of this kind.
    #[inline]
    pub fn nth(self, n: usize) -> slean_term::FVarId {
        match slean_term::number(n, self.room()) {
            Some(n) => slean_term::FVarId(self.first() | n),
            None => self.none_left(),
        }
    }

    #[cold]
    fn none_left(self) -> ! {
        panic!(
            "more than {} free variables of one kind ({self:?})",
            self.room()
        )
    }
}

/// `Meta.throwIsDefEqStuck` ([`Stop::Stuck`]).
pub fn throw_stuck<T>() -> R<T> {
    trace(|| "STUCK".to_string());
    Err(Box::new(Stop::Stuck))
}

/// Whether `e` is Meta's `isDefEqStuck` exception ([`throw_stuck`]).
pub fn is_stuck(e: &Stop) -> bool {
    matches!(e, Stop::Stuck)
}

/// An exception of Lean's that code the engine ran threw ([`Stop::Lean`]).
pub fn lean_exception(runtime: bool) -> Box<Stop> {
    trace(|| "THROWN".to_string());
    Box::new(Stop::Lean { runtime })
}

/// `Some(runtime)` where `e` is a Lean exception its host keeps ([`lean_exception`]).
pub fn thrown(e: &Stop) -> Option<bool> {
    match e {
        Stop::Lean { runtime } => Some(*runtime),
        _ => None,
    }
}

/// Whether `try … catch _` catches `e`: an exception of Lean's that is no runtime one (the host forgets the
/// one it kept). The engine's own declines are no exceptions of `Meta`'s.
pub fn caught<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: &Stop) -> bool {
    let caught = catches(e);
    if caught && thrown(e).is_some() {
        C::forget_exception(chk);
    }
    caught
}

/// The same, for a `catch` that throws `e` again.
pub(crate) fn catches(e: &Stop) -> bool {
    matches!(
        e,
        Stop::Throws(_) | Stop::Stuck | Stop::Lean { runtime: false }
    )
}

/// Stack-allocated application argument buffer (zero heap allocation for applications of <= 12
/// arguments, covering >99% of Lean terms in `defeq`, `checker`, `infer`, `synth`, and `discr`).
pub type SpineArgs = smallvec::SmallVec<[ExprId; 12]>;

/// A set of names, one bit each by id (the base store's ids and an overlay's apart): membership is
/// one load, where a hash set probes.
#[derive(Default)]
pub(crate) struct IdBits {
    base: Vec<u64>,
    local: Vec<u64>,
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

    /// The same variables with the local instances of `other`, which has some of them.
    pub(crate) fn with_insts_of(&self, other: &Lctx) -> Self {
        Lctx {
            insts: other.insts.clone(),
            bare: other.bare,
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

    /// Its home's part, and the variables of the checker's after it: the binders open there.
    pub fn split_own(&self) -> (Lctx, &[u32]) {
        let foreign = self.iter().take_while(|k| *k & LOCAL_FVAR == 0).count();
        let (base, own) = self.split_at(foreign);
        let codes = match own.is_empty() {
            true => self.codes.clone(),
            false => base.into(),
        };
        let base = Lctx {
            partial: self.partial,
            bare: self.bare,
            ..Lctx::new(codes, self.home)
        };
        (base, own)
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

impl<C: ArenaCtx> Checker<'_, C> {
    /// The local context that the engine works in, without the binders that it opened there: the question's own, or the one that it
    /// went into ([`MCtx::enter`]). The question's is read here, when something first asks for it (spec 027 FR39): most ask for none.
    pub fn base_lctx(&mut self) -> Lctx {
        if let Some(l) = &self.ctx.mctx().base_lctx {
            return l.clone();
        }
        let l = C::question_lctx(self);
        self.ctx.mctx_mut().base_lctx = Some(l.clone());
        l
    }

    /// The local context at the current position, which a new metavariable gets ([`MVarDecl::lctx`]).
    pub fn current_lctx(&mut self) -> Lctx {
        synth::make_open(self);
        let base = self.base_lctx();
        self.ctx.mctx().with_binders(base)
    }

    /// The binders that the engine is under, for whoever looks at them: all of them are made.
    pub fn open_now(&mut self) -> &synth::Open {
        synth::make_open(self);
        &self.ctx.mctx().open
    }
}

/// Where the engine stood ([`MCtx::enter`]): a local context and the binders opened in it.
pub struct Position {
    base: Option<Lctx>,
    open: synth::Open,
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
    pub depth: Natural,
    /// `numScopeArgs`
    pub num_scope_args: Natural,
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
#[derive(Clone, Debug)]
pub struct LMVarDecl {
    /// The metavariable as a level of the checker's overlay.
    pub level: LevelId,
    /// Its depth (`LMVarId.getLevel`): read-only below [`MCtx::level_assign_depth`]. `None` for one that the
    /// question's metavariable context doesn't declare: a program made it up, or its context is gone.
    pub depth: Option<Natural>,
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

/// A metavariable the engine made, as a message shows it, whatever became of it.
#[derive(Clone, Debug)]
pub struct Made {
    /// The metavariable.
    pub term: ExprId,
    /// `MetavarDecl.index`: its number.
    pub index: Natural,
    /// Its type.
    pub ty: ExprId,
    /// `MetavarDecl.userName`: its telescope's binder's, or none.
    pub user_name: NameId,
    /// How many of the engine's there were when it was made: the next one with this number takes its place ([`MCtx::created_mark`]).
    pub place: usize,
    /// Its place among all of the question's metavariables, which only grow.
    at: usize,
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
    pub depth: Natural,
    /// `MetavarContext.levelAssignDepth`
    pub level_assign_depth: Natural,
    mvars: Vec<MVarDecl>,
    lmvars: Vec<LMVarDecl>,
    by_term: FxHashMap<ExprId, usize>,
    by_level: FxHashMap<LevelId, usize>,
    /// The metavariables the engine made, by index (in order).
    created: Vec<u32>,
    created_levels: Vec<u32>,
    /// Every expression metavariable created during this session (append-only, for `trace.Meta.synthInstance` /
    /// `trace.Meta.isDefEq` pretty-printing as `?m.<index>`, or by its name, with its declared function arity even
    /// after rollback).
    created_indices: Vec<Made>,
    /// `(level, lmvarCounter)` of every universe metavariable that the engine made, kept the same way.
    created_level_indices: Vec<(LevelId, Natural)>,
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
    evalue: FxHashMap<ExprId, assign::Value>,
    lvalue: FxHashMap<LevelId, LevelId>,
    /// Postponed universe level constraints (`Meta.State.postponed`) added by the engine, in order.
    postponed: Vec<Postponed>,
    /// Whether those that waited in Meta's state before the question are gone: `checkpointDefEq` takes
    /// them out (`getResetPostponed`), and the exception of a limit passes what puts them back.
    pub waiting_lost: bool,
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
    eprev: Vec<Option<assign::Value>>,
    enext: Vec<assign::Value>,
    ltrail: Vec<LevelId>,
    lprev: Vec<Option<LevelId>>,
    lnext: Vec<LevelId>,
    /// Meta's name generator (`Core.State.ngen`): global to the question, never rolled back
    /// nor restored with a snapshot (names are never reused across branches).
    pub ngen: NameGen,
    /// `mvarCounter` and `lmvarCounter`, restored with a snapshot (fields of `MetavarContext`).
    pub counters: Counters,
    /// `Meta.Cache.defEqPerm`: it outlives rollbacks and snapshots, and every `isDefEq` empties it
    /// (`resetDefEqPermCaches`).
    pub(crate) def_eq_perm: DefEqCache,
    /// `Meta.Cache.defEqTrans`: emptied by every `checkpointDefEq`.
    pub(crate) def_eq_trans: DefEqCache,
    /// The local context that the engine works in, without the binders that it opened there ([`Checker::base_lctx`]). `None`: the
    /// question's own, which nothing has asked for yet.
    base_lctx: Option<Lctx>,
    /// The binders the engine opened: the metavariables made under them are declared there.
    pub(crate) open: synth::Open,
    /// How many contexts the recorded events are in ([`crate::synth::trace_context`]).
    pub(crate) traced_contexts: u32,
    /// [`Checker::current_lctx`] for the binders open when it was made.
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
    /// Inside a computation Meta does not make (what Meta's cache holds, worked out again), or makes in a state of its own
    /// (`realizeValue`): it takes no names ([`MCtx::skip_name`]).
    pub(crate) silent: u32,
    /// The names of the metavariables made there.
    apart: NameGen,
    /// How often `isDefEq` emptied its two caches ([`MCtx::empty_def_eq_caches`]).
    emptied: u64,
    /// What was done so far, besides answering, for what one of Meta's caches keeps ([`lean_miss`]): who comes there again
    /// does nothing of it.
    kept: ctx::Effects,
    /// How much of it is for terms with variables of the open binders, by the latest of these. Nobody finds that again once its
    /// binder is closed: Lean's next variable there has another name.
    kept_open: Vec<(slean_term::FVarId, ctx::Effects)>,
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
    pub fvar_ngen: FxHashMap<u32, Natural>,
    pub(crate) nat_values: NatValues,
}

/// `evalNat`'s values of the question's larger terms without metavariables, each with the number of steps it
/// took. A comparison that unfolds a function on `2 * n` evaluates `2 * (2 * …)` at every step, one longer
/// each time.
#[derive(Default, Debug)]
pub(crate) struct NatValues {
    values: FxHashMap<ExprId, (Natural, u64)>,
    /// The bits of all the values.
    bits: u64,
}

impl NatValues {
    /// The steps below which a term is evaluated again.
    const FEW_STEPS: u64 = 16;
    /// The values that are kept, in bits (64 MiB); past it, it starts again.
    const MAX_BITS: u64 = 1 << 29;

    pub(crate) fn get(&self, e: ExprId) -> Option<&(Natural, u64)> {
        // (most questions keep none)
        if self.values.is_empty() {
            return None;
        }
        self.values.get(&e)
    }

    pub(crate) fn keep(&mut self, e: ExprId, v: &Natural, steps: u64) {
        if steps < Self::FEW_STEPS {
            return;
        }
        self.bits += v.bits() as u64;
        if self.bits > Self::MAX_BITS {
            self.clear();
        }
        self.values.insert(e, (v.clone(), steps));
    }

    fn clear(&mut self) {
        *self = NatValues::default();
    }
}

/// Runs `f`, a computation that Meta makes on a miss of its `inferType`, `funInfo` or `synthInstance` cache, whose key has the
/// terms `key`. Where the cache keeps what it gives (`keeps`), whoever asks again takes none of the names it took
/// ([`ctx::Effects`]).
pub(crate) fn lean_miss<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    key: &[ExprId],
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
    keeps: impl FnOnce(&Checker<'_, C>, &T) -> bool,
) -> R<T> {
    let (start, kept) = chk.ctx.mctx().effects();
    let inside = chk.ctx.mctx().kept_open.len();
    let r = f(chk)?;
    if keeps(chk, &r) {
        let all = chk.ctx.mctx().effects().0.since(start);
        if all != ctx::Effects::default() {
            let latest = key.iter().filter_map(|&e| latest_own(chk, e)).max();
            chk.ctx.mctx_mut().keep_miss((kept, inside), all, latest);
        }
    }
    Ok(r)
}

/// The latest of the checker's own variables in `e`.
fn latest_own<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<slean_term::FVarId> {
    let mut latest = None;
    let own = |_, n: &slean_term::ExprNode| n.has_own_fvar();
    slean_kernel::walk::find(&chk.st, e, own, |x| {
        if let ExprView::FVar(x) = chk.st.expr_view(x) {
            latest = latest.max(Some(x));
        }
        false
    });
    latest
}

/// Runs `f` for an answer Meta's caches already hold, or the engine's alone: it takes none of the
/// generator's names and counts nothing under `diagnostics`.
pub(crate) fn silently<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    let counts = chk.counts.take();
    let r = unnamed(chk, f);
    chk.counts = counts;
    r
}

/// Runs `f` for nobody ([`ReduceCtx::aside`]): it takes no names, whoever would count them, and has `isDefEq` caches of its
/// own. What it makes and assigns is gone at its end.
pub fn unnamed<'a, C: ArenaCtx, T>(
    chk: &mut Checker<'a, C>,
    f: impl FnOnce(&mut Checker<'a, C>) -> T,
) -> T {
    if chk.ctx.mctx().apart.prefix == NameId::ANONYMOUS {
        // (Lean's generator numbers its names, so none of them is one of these.)
        let prefix = chk.ctx.mctx().ngen.prefix;
        let prefix = chk.st.mk_name_str(prefix, "apart");
        chk.ctx.mctx_mut().apart.prefix = prefix;
    }
    let m = chk.ctx.mctx_mut();
    m.silent += 1;
    let caches = m.def_eq_caches().map(std::mem::take);
    let before = m.checkpoint();
    let r = f(chk);
    let m = chk.ctx.mctx_mut();
    m.rollback(before);
    for (cache, before) in m.def_eq_caches().into_iter().zip(caches) {
        *cache = before;
    }
    m.silent -= 1;
    r
}

/// `withFreshCache f`: `Meta`'s caches are empty for `f`, and what they had before is there again after it. So nothing that's known from
/// before answers in `f`, and nothing that it finds out is known after it (spec 027 FR43): where Lean works something out again, the
/// question takes the generator's names for it again.
pub fn with_fresh_cache<'a, C: ArenaCtx, T>(
    chk: &mut Checker<'a, C>,
    f: impl FnOnce(&mut Checker<'a, C>) -> T,
) -> T {
    let mut known = Box::<Facts>::default();
    chk.swap_facts(&mut known);
    let caches = chk.ctx.mctx_mut().def_eq_caches().map(std::mem::take);
    let r = C::with_empty_caches(chk, f);
    for (cache, before) in chk.ctx.mctx_mut().def_eq_caches().into_iter().zip(caches) {
        *cache = before;
    }
    chk.swap_facts(&mut known);
    r
}

/// Meta's `NameGenerator`: `_uniq.N` names in `mkFreshId` order.
#[derive(Clone, Debug, Default)]
pub struct NameGen {
    /// `namePrefix`
    pub prefix: NameId,
    /// `idx`: the next name's number, of any size, as Lean's.
    pub idx: Natural,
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
    eprev: Box<[Option<assign::Value>]>,
    enext: Box<[assign::Value]>,
    ltrail: Box<[LevelId]>,
    lprev: Box<[Option<LevelId>]>,
    lnext: Box<[LevelId]>,
    itrail: Box<[ITrail]>,
    postponed: Box<[Postponed]>,
    counters: Counters,
    created: Created,
}

impl SnapNode {
    fn root(layers: u32, counters: Counters, created: Created) -> std::rc::Rc<Self> {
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
            counters,
            created,
        })
    }
}

impl Drop for SnapNode {
    /// Gives up those that it alone kept, one after another: each inside the one before, a search's would need a stack as deep as
    /// the search was long.
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(mut at) = parent {
            // (one that a branch or a handle keeps too ends it)
            parent = std::rc::Rc::get_mut(&mut at).and_then(|node| node.parent.take());
        }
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
    evalue: FxHashMap<ExprId, assign::Value>,
    lvalue: FxHashMap<LevelId, LevelId>,
    etrail: Vec<ExprId>,
    eprev: Vec<Option<assign::Value>>,
    enext: Vec<assign::Value>,
    ltrail: Vec<LevelId>,
    lprev: Vec<Option<LevelId>>,
    lnext: Vec<LevelId>,
    instance_typed: FxHashSet<ExprId>,
    itrail: Vec<ITrail>,
    postponed: Vec<Postponed>,
    waiting_lost: bool,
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
    counters: Counters,
    created: Created,
}

/// `MetavarContext`'s `mvarCounter` and `lmvarCounter`: the numbers of the next metavariable and of the next universe
/// metavariable, which a message shows (`?m.5`, `?u.5`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    /// `mvarCounter`
    pub mvars: Natural,
    /// `lmvarCounter`
    pub levels: Natural,
}

/// What a universe metavariable that's made later has already ([`MCtx::reserve_levels`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReservedLevel {
    /// Its name: the generator's prefix then, and an index.
    prefix: NameId,
    name: Natural,
    /// Its number (`LevelMetavarDecl.index`).
    number: Natural,
    /// The depth it's made at.
    depth: Natural,
}

impl ReservedLevel {
    /// What the one `i` after it has.
    pub fn after(&self, i: u32) -> ReservedLevel {
        ReservedLevel {
            prefix: self.prefix,
            name: &self.name + Natural::from(i),
            number: &self.number + Natural::from(i),
            depth: self.depth.clone(),
        }
    }
}

/// How many metavariables and universe metavariables the engine had made ([`MCtx::created_mvars`]):
/// a restored context forgets the ones made since (Meta's `SavedState.restore` puts the whole
/// `MetavarContext` back, its declarations and `mvarCounter` with it), so that the question's
/// write-back declares only the ones Meta would have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Created {
    /// The metavariables.
    pub mvars: usize,
    levels: usize,
}

/// A point [`MCtx::rollback`] goes back to.
#[derive(Clone, Debug)]
pub struct Checkpoint {
    etrail: usize,
    ltrail: usize,
    itrail: usize,
    postponed: usize,
    counters: Counters,
    created: Created,
    snap_depth: u32,
}

impl MCtx {
    /// A context at `depth` and `level_assign_depth` of the given metavariables and their base
    /// assignments (what was assigned before the engine ran: never rolled back).
    pub fn new(
        depth: Natural,
        level_assign_depth: Natural,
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
        (depth, level_assign_depth): (Natural, Natural),
        counters: Counters,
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
        clear_vec!(self.created_level_indices);
        self.has_lazy_expr_assigns = false;
        self.has_lazy_level_assigns = false;
        clear_map!(self.base_evalue);
        clear_map!(self.base_lvalue);
        clear_map!(self.delayed);
        clear_map!(self.evalue);
        clear_map!(self.lvalue);
        clear_vec!(self.postponed);
        self.waiting_lost = false;
        self.def_eq_ctx = None;
        clear_vec!(self.etrail);
        clear_vec!(self.eprev);
        clear_vec!(self.enext);
        clear_vec!(self.ltrail);
        clear_vec!(self.lprev);
        clear_vec!(self.lnext);
        self.ngen = ngen.unwrap_or_default();
        self.counters = counters;
        for cache in [&mut self.def_eq_perm, &mut self.def_eq_trans] {
            clear_map!(cache.own);
            cache.before = None;
            cache.changed = false;
        }
        self.base_lctx = None;
        self.open.clear(CAP);
        self.traced_contexts = 0;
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
        self.apart = NameGen::default();
        self.emptied = 0;
        self.kept = ctx::Effects::default();
        clear_vec!(self.kept_open);
        self.assign_gen = 0;
        self.id = MCtxId::default();
        self.side_gen = 0;
        self.inst_memo.clear(CAP);
        clear_map!(self.fvar_ngen);
        self.nat_values.clear();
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
    pub fn take_postponed(&mut self) -> Vec<Postponed> {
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

    /// Whether the engine made the metavariable `m` and has it still: a `withNewMCtxDepth` that ends takes its own along.
    pub fn is_made(&self, m: ExprId) -> bool {
        let made = |&i: &usize| self.created.binary_search(&(i as u32)).is_ok();
        self.by_term.get(&m).is_some_and(made)
    }

    /// The same of a universe metavariable.
    pub fn is_level_made(&self, l: LevelId) -> bool {
        let made = |&i: &usize| self.created_levels.binary_search(&(i as u32)).is_ok();
        self.by_level.get(&l).is_some_and(made)
    }

    /// Every expression metavariable created on this `MCtx` (append-only).
    pub fn created_mvar_indices(&self) -> &[Made] {
        &self.created_indices
    }

    /// The metavariable `m` as the engine made it, whatever became of it since; `None` for one that it didn't make.
    pub fn made(&self, m: ExprId) -> Option<&Made> {
        let at = self.by_term.get(&m)?;
        let made = &self.created_indices;
        Some(&made[made.binary_search_by_key(at, |x| x.at).ok()?])
    }

    /// `(level, lmvarCounter)` of every universe metavariable created on this `MCtx` (append-only).
    pub fn created_level_indices(&self) -> &[(LevelId, Natural)] {
        &self.created_level_indices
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

    /// Every delayed assignment.
    pub fn delayed_assigns(&self) -> impl Iterator<Item = &DelayedAssign> {
        self.delayed.values()
    }

    /// Whether the engine works for an answer that Lean has in its caches, or for one of its own ([`silently`]).
    pub fn is_silent(&self) -> bool {
        self.silent > 0
    }

    /// Whether `m` has a delayed assignment (`MVarId.isDelayedAssigned`).
    pub fn is_delayed_assigned(&self, m: ExprId) -> bool {
        self.delayed.contains_key(&m)
    }

    /// A metavariable of the question found during it (decoded on demand), with its value
    /// before the engine ran: part of the base.
    pub fn add_decl(&mut self, d: MVarDecl, base: Option<ExprId>) {
        // (Else one that the engine made would be found no more: [`MCtx::made`].)
        debug_assert!(!self.by_term.contains_key(&d.term), "declared twice");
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

    /// Forgets what code of Lean's declared in a `withNewMCtxDepth` that ends ([`MCtx::add_decl`], [`MCtx::add_level_decl`]):
    /// a term that names one of these from now on names one that nobody declares, as in Lean, whose context is the one of
    /// before.
    pub fn forget_declared(&mut self, mvars: &[ExprId], levels: &[LevelId]) {
        if mvars.is_empty() && levels.is_empty() {
            return;
        }
        for m in mvars {
            self.by_term.remove(m);
            self.delayed.remove(m);
        }
        for l in levels {
            self.by_level.remove(l);
        }
        self.assign_gen += 1;
        self.side_gen += 1;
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

    /// `base`, the local context that the engine works in, then the binders that it opened (`isDefEqBinding`).
    fn with_binders(&self, base: Lctx) -> Lctx {
        let (locals, insts) = (self.open.locals(), self.open.insts());
        if locals.is_empty() {
            return base;
        }
        let mut current = self.current.borrow_mut();
        if let Some((open, l)) = &*current
            && open == locals
        {
            if *l.insts() != *insts {
                return l.clone().with_insts(insts);
            }
            return l.clone();
        }
        let l = base.extended(locals, insts);
        *current = Some((locals.to_vec(), l.clone()));
        l
    }

    /// Makes `lctx` the local context at the current position; [`MCtx::leave`] goes back.
    pub fn enter(&mut self, lctx: &Lctx) -> Position {
        let (base, open) = lctx.split_own();
        let open = open.to_vec();
        let current = (!open.is_empty()).then(|| (open.clone(), lctx.clone()));
        let open = synth::Open::of(open, lctx.insts().to_vec());
        Position {
            base: self.base_lctx.replace(base),
            open: std::mem::replace(&mut self.open, open),
            current: std::mem::replace(self.current.get_mut(), current),
        }
    }

    /// Goes back to where [`MCtx::enter`] was called.
    pub fn leave(&mut self, outer: Position) {
        self.base_lctx = outer.base;
        self.open = outer.open;
        *self.current.get_mut() = outer.current;
    }

    /// `incDepth`: one deeper, every metavariable so far read-only, universe ones too. The depths before, to be put back.
    pub(crate) fn enter_depth(&mut self) -> (Natural, Natural) {
        let next = &self.depth + Natural::ONE;
        let level = std::mem::replace(&mut self.level_assign_depth, next.clone());
        (std::mem::replace(&mut self.depth, next), level)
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
        if let Some(v) = self.evalue.get(&e) {
            return Some(v.e);
        }
        let mut l = self.frozen.as_deref();
        while let Some(f) = l
            && f.any_expr
        {
            if let Some(v) = f.evalue.get(&e) {
                return Some(v.e);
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
            Counters::default(),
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
            && self.counters == head.counters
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
            counters: self.counters.clone(),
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
        self.counters = target.0.counters.clone();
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
            self.counters = snap.0.counters.clone();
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
        let (counters, created) = (self.counters.clone(), self.created_mark());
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
            waiting_lost: std::mem::take(&mut self.waiting_lost),
            snap_head: self.snap_head.take(),
            snap_etrail: std::mem::take(&mut self.snap_etrail),
            snap_ltrail: std::mem::take(&mut self.snap_ltrail),
            snap_itrail: std::mem::take(&mut self.snap_itrail),
            below,
        };
        self.frozen = Some(Box::new(layer));
        self.layers += 1;
        Frozen { counters, created }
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
        self.waiting_lost = layer.waiting_lost;
        self.snap_head = layer.snap_head;
        self.snap_etrail = layer.snap_etrail;
        self.snap_ltrail = layer.snap_ltrail;
        self.snap_itrail = layer.snap_itrail;
        self.frozen = layer.below;
        self.layers -= 1;
        self.counters = frozen.counters;
        self.forget_created(frozen.created);
    }

    /// Takes the generator's next `n` names, and answers the number of the first. The number only goes up, so that no name
    /// is given twice.
    pub fn take_names(&mut self, n: u32) -> Natural {
        let next = &self.ngen.idx + Natural::from(n);
        let first = std::mem::replace(&mut self.ngen.idx, next);
        name_site(&first, n);
        first
    }

    /// A fresh name for a metavariable (`mkFreshId`).
    pub fn fresh_name(&mut self, st: &mut slean_term::Local<'_>) -> NameId {
        let (prefix, i) = self.mvar_names(1);
        st.mk_name_num_of(prefix, &i)
    }

    /// The names of `n` metavariables, the generator's next ones: their prefix, and the number of the first. Where names aren't taken (`silent`)
    /// they're those of a generator apart.
    fn mvar_names(&mut self, n: u32) -> (NameId, Natural) {
        if self.silent == 0 {
            return (self.ngen.prefix, self.take_names(n));
        }
        let next = &self.apart.idx + Natural::from(n);
        (
            self.apart.prefix,
            std::mem::replace(&mut self.apart.idx, next),
        )
    }

    /// What was done so far besides answering, and how much of it for what Meta's caches keep: [`ctx::ReduceCtx::effects`].
    pub fn effects(&self) -> (ctx::Effects, ctx::Effects) {
        let done = ctx::Effects {
            names: self.ngen.idx.low_u64(),
            emptied: self.emptied,
        };
        (done, self.kept)
    }

    /// What a computation with the effects `all` found is kept, of a term whose latest variable of an open binder is `latest`; `kept`
    /// and `inside`: how much was kept when it began, and how much of it for terms with such variables. All of it is kept, the
    /// misses inside it too; and once `latest`'s binder is closed, only what those found that last longer.
    fn keep_miss(
        &mut self,
        (kept, inside): (ctx::Effects, usize),
        all: ctx::Effects,
        latest: Option<slean_term::FVarId>,
    ) {
        let mut lasting = self.kept.since(kept);
        self.kept = kept.then(all);
        let Some(latest) = latest else {
            self.kept_open.truncate(inside);
            return;
        };
        let mut i = 0;
        self.kept_open.retain(|&(x, effects)| {
            i += 1;
            if i <= inside || x < latest {
                return true;
            }
            lasting = lasting.since(effects);
            false
        });
        self.kept_open.push((latest, all.since(lasting)));
    }

    /// The variables from `first` on are gone, and what Meta's caches have of terms with them ([`MCtx::kept_open`]).
    fn forget_kept(&mut self, first: slean_term::FVarId) {
        let kept = &mut self.kept;
        self.kept_open.retain(|&(x, effects)| {
            if x >= first {
                *kept = kept.since(effects);
            }
            x < first
        });
    }

    /// [`ctx::ReduceCtx::repeat`]
    pub fn repeat(&mut self, effects: ctx::Effects) {
        if effects.names != 0 {
            self.replay_names(effects.names as u32);
        }
        if effects.emptied != 0 {
            self.empty_def_eq_caches();
        }
    }

    /// [`ctx::ReduceCtx::meta_keeps`]
    pub fn meta_keeps(&mut self, effects: ctx::Effects) {
        self.kept = self.kept.then(effects);
    }

    /// `isDefEq` starts: `resetDefEqPermCaches`, and `checkpointDefEq` empties the other.
    pub(crate) fn empty_def_eq_caches(&mut self) {
        for cache in self.def_eq_caches() {
            cache.empty();
        }
        if self.silent == 0 {
            self.emptied += 1;
        }
    }

    /// Takes `n` names again, at once: a cached reduction Meta recomputes. None when names are not taken (`silent`).
    pub fn replay_names(&mut self, n: u32) {
        if self.silent == 0 {
            self.take_names(n);
        }
    }

    /// Takes the names and the numbers of `n` metavariables that nobody sees.
    pub(crate) fn pass_mvars(&mut self, n: u32) {
        if self.silent == 0 {
            self.take_names(n);
            self.counters.mvars = &self.counters.mvars + Natural::from(n);
        }
    }

    /// The index of the name [`MCtx::skip_name`] takes next (Meta's name is the generator's
    /// prefix with it), none when names are not taken (`silent`).
    pub fn next_name_idx(&self) -> Option<Natural> {
        (self.silent == 0).then(|| self.ngen.idx.clone())
    }

    /// The name `mkFreshFVarId` takes from the generator for a free variable the checker numbers
    /// itself: the names after it are Meta's.
    pub fn skip_name(&mut self) {
        self.replay_names(1);
    }

    /// `mkAuxMVar lctx ty numScopeArgs`: a natural metavariable at the current depth.
    pub(crate) fn mk_fresh_aux_mvar(
        &mut self,
        st: &mut slean_term::Local<'_>,
        ty: ExprId,
        lctx: Lctx,
        num_scope_args: Natural,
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
        num_scope_args: Natural,
    ) -> ExprId {
        self.mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, num_scope_args)
    }

    pub(crate) fn mk_fresh_expr_mvar_in(
        &mut self,
        st: &mut slean_term::Local<'_>,
        ty: ExprId,
        kind: MVarKind,
        lctx: Lctx,
        num_scope_args: Natural,
    ) -> ExprId {
        let n = self.fresh_name(st);
        let term = st.mk_mvar(n);
        let next = &self.counters.mvars + Natural::ONE;
        let index = std::mem::replace(&mut self.counters.mvars, next);
        self.created_indices.push(Made {
            term,
            index,
            ty,
            user_name: NameId::ANONYMOUS,
            place: self.created.len(),
            at: self.mvars.len(),
        });
        self.created.push(self.mvars.len() as u32);
        self.by_term.insert(term, self.mvars.len());
        self.mvars.push(MVarDecl {
            term,
            ty,
            lctx,
            kind,
            depth: self.depth.clone(),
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

    /// Names the metavariable just made `n` (`mkFreshExprMVar ty kind n`).
    pub(crate) fn name_last_mvar(&mut self, n: NameId) {
        self.mvars.last_mut().expect("a metavariable").user_name = n;
        let made = self.created_indices.last_mut();
        made.expect("a metavariable").user_name = n;
    }

    pub(crate) fn mk_fresh_level_mvar_in(&mut self, st: &mut slean_term::Local<'_>) -> LevelId {
        let at = self.reserve_levels(1);
        self.mk_reserved_level_mvar_in(st, at)
    }

    /// Takes names from the generator, and numbers, for `n` universe metavariables made later
    /// ([`MCtx::mk_reserved_level_mvar_in`]): what's made after them has what it has in Meta, as if they were made
    /// now. Answers the first one's.
    pub fn reserve_levels(&mut self, n: u32) -> ReservedLevel {
        let next = &self.counters.levels + Natural::from(n);
        let (prefix, name) = self.mvar_names(n);
        ReservedLevel {
            prefix,
            name,
            number: std::mem::replace(&mut self.counters.levels, next),
            depth: self.depth.clone(),
        }
    }

    /// `mkFreshLevelMVar` with what [`MCtx::reserve_levels`] took.
    pub(crate) fn mk_reserved_level_mvar_in(
        &mut self,
        st: &mut slean_term::Local<'_>,
        at: ReservedLevel,
    ) -> LevelId {
        let n = st.mk_name_num_of(at.prefix, &at.name);
        let level = st.mk_level_mvar(n);
        self.created_levels.push(self.lmvars.len() as u32);
        self.created_level_indices.push((level, at.number));
        self.by_level.insert(level, self.lmvars.len());
        self.lmvars.push(LMVarDecl {
            level,
            depth: Some(at.depth),
        });
        level
    }

    /// The metavariables the engine marked instance-typed (`markAsInstanceTyped`), the first made first.
    pub fn engine_instance_typed(&self) -> impl Iterator<Item = ExprId> + '_ {
        debug_assert!(self.frozen.is_none(), "read at a frozen depth");
        let mut all: Vec<ExprId> = self.instance_typed.iter().copied().collect();
        // (each of them is marked over there, in whatever order)
        // order: the numbers themselves
        all.sort_unstable_by_key(|m| m.any_order());
        all.into_iter()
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
            counters: self.counters.clone(),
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
        self.counters = cp.counters;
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

    /// `MVarId.assign`: the value `m` had, if any, comes back with a checkpoint
    /// (`isDefEqMVarSelf` assigns a constant function over one its arguments gave).
    fn assign(&mut self, m: ExprId, v: ExprId) {
        self.assign_value(m, assign::Value::as_it_is(v));
    }

    /// [`MCtx::assign`] of what `checkAssignment` gave.
    fn assign_value(&mut self, m: ExprId, v: assign::Value) {
        self.assign_gen += 1;
        self.set_value(m, v);
    }

    fn set_value(&mut self, m: ExprId, v: assign::Value) {
        let prev = self.evalue.insert(m, v);
        self.etrail.push(m);
        self.eprev.push(prev);
        self.enext.push(v);
    }

    /// Whether the engine gave the metavariable `m` a value that `checkAssignment` made anew ([`assign::Value`]).
    pub fn is_made_anew(&self, m: ExprId) -> bool {
        self.evalue.get(&m).is_some_and(|v| v.made_anew)
    }

    fn assign_level(&mut self, m: LevelId, v: LevelId) {
        self.assign_gen += 1;
        let prev = self.lvalue.insert(m, v);
        self.ltrail.push(m);
        self.lprev.push(prev);
        self.lnext.push(v);
    }

    /// The assigned metavariable `m`'s value replaced by its instantiation `v`, as
    /// `instantiateMVars` saves it (C++ `instantiate_mvars`, "to make sure we don't repeat the
    /// work"): a later `whnfCore` of `m` reads `v`. Undone by [`MCtx::rollback`], dropped with
    /// the depth or the snapshot it was made at, and written back with the assignments.
    fn compress(&mut self, m: ExprId, v: ExprId) {
        self.side_gen += 1;
        // (What the instantiation puts into a value that was made anew is other values' own.)
        self.set_value(m, assign::Value::as_it_is(v));
    }

    /// [`MCtx::compress`] for the universe metavariable `l`.
    fn compress_level(&mut self, l: LevelId, v: LevelId) {
        self.side_gen += 1;
        let prev = self.lvalue.insert(l, v);
        self.ltrail.push(l);
        self.lprev.push(prev);
        self.lnext.push(v);
    }

    /// Whether the universe metavariable `l` was looked up already.
    pub fn has_level_decl(&self, l: LevelId) -> bool {
        self.by_level.contains_key(&l)
    }

    /// The depth of the universe metavariable `l`, `None` where the context doesn't declare it.
    pub fn level_depth(&self, l: LevelId) -> Option<&Natural> {
        self.lmvars[*self.by_level.get(&l)?].depth.as_ref()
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
    /// `shiftLeft.threshold`.
    ShiftLeftThreshold = 32,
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

/// A part of a term ([`ArenaCtx::part_panic`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// `e.appFn!`
    Fn,
    /// `e.appArg!`
    Arg,
    /// `e.bindingDomain!`
    Domain,
    /// `e.bindingBody!`
    Body,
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

    /// The question's local context, which [`Checker::base_lctx`] alone asks for.
    fn question_lctx(_chk: &mut Checker<'_, Self>) -> Lctx
    where
        Self: Sized,
    {
        Lctx::default()
    }

    /// `withNewMCtxDepth` begins ([`with_new_mctx_depth`]).
    fn enter_mctx_depth(&mut self) {}

    /// `withNewMCtxDepth` ends: where the engine runs code of Lean's, its host puts the metavariable
    /// context that code shares back too, as it was at [`ArenaCtx::enter_mctx_depth`].
    fn leave_mctx_depth(_chk: &mut Checker<'_, Self>)
    where
        Self: Sized,
    {
    }

    /// Runs `k` in the local context `lctx`, with its local instances (`withLCtx`): the one new
    /// metavariables get, whose home declares the foreign variables.
    fn with_lctx<'a, T>(
        chk: &mut Checker<'a, Self>,
        lctx: &Lctx,
        k: impl FnOnce(&mut Checker<'a, Self>) -> T,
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

    /// The matcher `c` that [`Self::keep_matcher`] was given; `reducible`: for a transparency below `default`.
    fn known_matcher(
        _chk: &mut Checker<'_, Self>,
        _c: NameId,
        _reducible: bool,
    ) -> Option<std::rc::Rc<matcher::Matcher>> {
        None
    }

    /// Keeps `m` for as long as `c` is what it is, and the overlay lives.
    fn keep_matcher(
        _chk: &mut Checker<'_, Self>,
        _c: NameId,
        _reducible: bool,
        _m: std::rc::Rc<matcher::Matcher>,
    ) {
    }

    /// `f` of the overlay's placeholder variables, whose declaration the context gives ([`ReduceCtx::foreign_local_decl`]).
    fn placeholders<T>(&self, f: impl FnOnce(&mut matcher::Placeholders) -> T) -> T {
        f(&mut Default::default())
    }

    /// `f` under configuration `cfg` (the checker's caches answer for the configuration they
    /// were filled under: they are cleared when it changes).
    fn with_config<'c, T>(
        chk: &mut Checker<'c, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'c, Self>) -> T,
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

    /// `e.appFn!` or `e.appArg!` of an `e` that is no application, `e.bindingDomain!` or `e.bindingBody!` of one that is
    /// no `∀` or `fun`: Lean's `panic!` is reported, and it goes on with the default term, this one.
    fn part_panic(chk: &mut Checker<'_, Self>, _part: Part) -> ExprId {
        let c = chk.st.mk_name_from_dotted("_inhabitedExprDummy");
        chk.st.mk_const(c, slean_term::LevelsId::EMPTY)
    }

    /// `(mctx.getLevelDecl l).depth` of the universe metavariable `l`, which the question's metavariable context doesn't
    /// declare: Lean's `panic!` is reported, and it goes on with a declaration at depth 0.
    fn undeclared_level(_chk: &mut Checker<'_, Self>, _l: LevelId) -> Natural {
        Natural::ZERO
    }

    /// The same for the metavariable `m` (`(mctx.getDecl m).depth`).
    fn undeclared_mvar(_chk: &mut Checker<'_, Self>, _m: ExprId) -> Natural {
        Natural::ZERO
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

    /// `isSubobjectField? env s field`: whether `field` is a subobject field of the structure `s`.
    fn is_subobject_field(_chk: &mut Checker<'_, Self>, _s: NameId, _field: NameId) -> bool {
        false
    }

    /// `mkFreshBinderNameForTactic n`, `intro1`'s name in a goal's local context: under `tactic.hygienic`, `n` with Core's
    /// next macro scope, which it takes; else one that the context doesn't use (`getUnusedName`).
    fn fresh_binder_name(_chk: &mut Checker<'_, Self>, n: NameId) -> R<NameId> {
        Ok(n)
    }

    /// `a[i]!` of an array of terms without an `i`th: Lean's panic is reported, and it goes on with the default term.
    fn out_of_bounds(chk: &mut Checker<'_, Self>) -> ExprId {
        let c = Self::static_name(chk, slean_base::name!("_inhabitedExprDummy"));
        chk.st.mk_const(c, slean_term::LevelsId::EMPTY)
    }

    /// `getOutParamPositions? env c`
    fn out_param_positions(chk: &mut Checker<'_, Self>, c: NameId) -> Option<Vec<Cut>>;

    /// `isMatcherCore env c`
    fn is_matcher(chk: &mut Checker<'_, Self>, c: NameId) -> bool;

    /// A matcher's discriminants: `(getFirstDiscrPos, numDiscrs)` of its `MatcherInfo` (`None`
    /// when unknown).
    fn matcher_discrs(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(Cut, Cut)> {
        None
    }

    /// A matcher's `MatcherInfo.arity` (`numParams + 1 + numDiscrs + numAlts`; `None` when
    /// unknown).
    fn matcher_arity(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Cut> {
        None
    }

    /// `unfoldProjInstWhenInstances? e`
    fn unfold_proj_inst(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<ExprId>>;

    /// `Meta.Context.cacheInferType`: whether `checkInferTypeCache` reads and files Meta's
    /// inference cache at all (`Sym`'s inference turns it off).
    fn cache_infer_type(&self) -> bool {
        true
    }

    /// The type Meta's `inferType` cache holds for `e` under the current configuration
    /// (`checkInferTypeCache`'s lookup), as the question found it.
    fn lean_infer_cached(_chk: &mut Checker<'_, Self>, _e: ExprId) -> Option<ExprId> {
        None
    }

    /// Has Meta's `inferType` cache get `e ↦ ty` under the current configuration
    /// (`modifyInferTypeCache`), with the question's answer: whether it does.
    fn lean_infer_insert(_chk: &mut Checker<'_, Self>, _e: ExprId, _ty: ExprId) -> bool {
        false
    }

    /// Whether `realizeValue` computes values for `c` in a context of its own
    /// (`areRealizationsEnabledForConst`): its names are not the question's.
    fn realizes_values(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        true
    }

    /// What Meta's `getFunInfoNArgs` cache holds for `f` with `n` arguments under the current
    /// configuration (`checkFunInfoCache`'s lookup), as the question found it.
    fn lean_fun_info_cached(
        _chk: &mut Checker<'_, Self>,
        _f: ExprId,
        _n: usize,
    ) -> Option<std::rc::Rc<funinfo::FunInfo>> {
        None
    }

    /// Has Meta's `getFunInfoNArgs` cache get `info` for `f` with `n` arguments under
    /// the current configuration, with the question's answer: whether it does.
    fn lean_fun_info_insert(
        _chk: &mut Checker<'_, Self>,
        _f: ExprId,
        _n: usize,
        _info: &funinfo::FunInfo,
    ) -> bool {
        false
    }

    /// The constants the `Nat` offset and literal reductions look at ([`offset`]), interned by an
    /// earlier question on this store (`None`: made again).
    fn nat_heads(_chk: &mut Checker<'_, Self>) -> Option<NatHeads> {
        None
    }

    /// Direct in-place lookup into [`ArenaCtx::nat_heads`] without cloning the table: returns
    /// `Some(hit)` when the table is already populated on this overlay, `None` if uninitialized.
    fn lookup_nat_head(
        chk: &mut Checker<'_, Self>,
        c: NameId,
    ) -> Option<Option<&'static offset::NatHead>> {
        Self::nat_heads(chk).map(|h| h.get(c))
    }

    /// Keeps [`ArenaCtx::nat_heads`] for the questions after this one.
    fn set_nat_heads(_chk: &mut Checker<'_, Self>, _heads: NatHeads) {}

    /// spec 001 FR5: charges `n` heartbeats for what Lean allocates in a step or a walk and the engine
    /// doesn't, of which it charges [`beats::charged`].
    fn charge_heartbeats(&self, n: u64);

    /// spec 001 FR5: `checkSystem` at an `isExprDefEqAux` step: charges the step and declines past
    /// the elaboration's `maxHeartbeats` (Meta then answers, and meets the limit with Lean's own
    /// message), so that a runaway comparison stops as Lean's does.
    fn check_heartbeats(chk: &mut Checker<'_, Self>) -> R<()>;

    /// `checkSystem place`, after charging `heartbeats` for what Lean's code does before it asks: past the
    /// elaboration's limit, Lean's exception, which names `place`.
    fn check_system_at(
        chk: &mut Checker<'_, Self>,
        heartbeats: u64,
        _place: &'static str,
    ) -> R<()> {
        chk.ctx.charge_heartbeats(heartbeats);
        Self::check_heartbeats(chk)
    }

    /// The index (`LocalDecl.index`) of the declaration of the question's variable `x`; Lean's panic, and 0,
    /// for one without a declaration.
    fn decl_index(_chk: &mut Checker<'_, Self>, _x: slean_term::FVarId) -> Natural {
        Natural::ZERO
    }

    /// A `try … catch _` of Lean's caught the Lean exception ([`lean_exception`]) the host keeps:
    /// forget it.
    fn forget_exception(_chk: &mut Checker<'_, Self>) {}

    /// Notes a read Lean records as a dependency of a type class resolution's cache entry
    /// (`getRecordedOption`, `getRecordedHints`), where Lean reads it: a host answering resolutions
    /// records them for its answers (spec 023 FR38, FR10). Nothing by default.
    fn note_recorded_read(&self, _read: RecordedRead) {}

    /// The unification hints whose pattern may match `t`: `getMatch` of the hints' tree
    /// (`tryUnificationHints`' candidates, in Lean's order).
    fn unification_hint_candidates(chk: &mut Checker<'_, Self>, t: ExprId) -> R<Vec<NameId>>;

    /// `checkExponent n (warning := warn)`: whether `2 ^ n` is safe to evaluate, by `exponentiation.threshold`
    /// and [`rules::fits_the_runtime`]; the host records the option's read as Meta does, and logs Lean's warning
    /// for one that is not.
    fn check_exponent(_chk: &mut Checker<'_, Self>, n: &Natural, _warn: bool) -> bool {
        *n <= Natural::from(256u32)
    }

    /// `checkShiftLeft a n`: whether `a <<< n` is safe to evaluate, by `shiftLeft.threshold`, as
    /// [`ArenaCtx::check_exponent`].
    fn check_shift_left(_chk: &mut Checker<'_, Self>, a: &Natural, n: &Natural) -> bool {
        *a == Natural::ZERO || *n <= Natural::from(65536u32)
    }

    /// `b ^ e` as Lean's runtime computes it (`lean_nat_pow`), which ends the process for an exponent past
    /// 32 bits, unless `b` is 0 or 1.
    fn nat_pow(b: &Natural, e: &Natural) -> Natural {
        b.pow(e.to_u32().expect("Nat.pow exponent is too big") as usize)
    }

    /// `n <<< s` as Lean's runtime computes it (`lean_nat_shiftl`), which ends the process for a shift past
    /// 32 bits, unless `n` is 0.
    fn nat_shift_left(n: &Natural, s: &Natural) -> Natural {
        if *n == Natural::ZERO {
            return Natural::ZERO;
        }
        n << s.to_u32().expect("Nat.shiftl exponent is too big") as usize
    }

    /// How many messages the question has logged ([`ArenaCtx::check_exponent`]).
    fn log_mark(_chk: &Checker<'_, Self>) -> usize {
        0
    }

    /// `checkpointDefEq`'s `s.restore`: the message log back to `mark` messages (Lean restores
    /// `Core.State.messages`, so a unification that fails takes its warnings with it).
    fn log_rollback(_chk: &mut Checker<'_, Self>, _mark: usize) {}

    /// `Meta.synthPending m` (`synthPendingImp`): instance synthesis for a stuck metavariable,
    /// `true` when it assigned `m`. The default declines whenever Lean would run a resolution (the
    /// metavariable may be class-typed) and answers `false` otherwise.
    fn synth_pending(chk: &mut Checker<'_, Self>, m: ExprId) -> R<bool> {
        default_synth_pending(chk, m)
    }

    /// `trySynthInstance ty` in the middle of an `isDefEq` (a unification hint's instance arguments), at the current position
    /// and `synthPendingDepth`: none where the search is stuck, too.
    fn try_synth_instance(_: &mut Checker<'_, Self>, _ty: ExprId) -> R<Option<ExprId>> {
        decline("trySynthInstance: no instances here")
    }

    /// `synthInstance? ty` at the current position; none where the search is stuck, too.
    fn synth_instance(_: &mut Checker<'_, Self>, _ty: ExprId) -> R<Option<ExprId>> {
        decline("synthInstance?: no instances here")
    }

    /// `annotation?`'s test of the metadata `m`: `kind := true` and nothing else. A context that
    /// holds Lean's metadata otherwise than by its entries reads it itself.
    fn is_annotation(chk: &mut Checker<'_, Self>, m: slean_term::MDataId, kind: NameLit) -> bool {
        let kind = Self::static_name(chk, kind);
        matches!(&chk.st.mdata(m).0[..], [(k, slean_term::DataValue::Bool(true))] if *k == kind)
    }

    /// Whether the metadata map `m` is a pattern annotation (`patternAnnotation?`:
    /// `_inaccessible`, `_patWithRef`).
    fn is_pattern_annotation(chk: &mut Checker<'_, Self>, m: slean_term::MDataId) -> bool;

    /// What of [`with_fresh_cache`] is the host's: the caches that it holds for `Meta`.
    fn with_empty_caches<'a, T>(
        chk: &mut Checker<'a, Self>,
        f: impl FnOnce(&mut Checker<'a, Self>) -> T,
    ) -> T {
        f(chk)
    }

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

    /// Whether a stop is recorded: the exception passes Lean's `try … catch` (`Core.tryCatch` lets a
    /// runtime exception and an interruption through).
    fn stopped(&self) -> bool {
        false
    }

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
    fn aux_parent_projection_info(chk: &mut Checker<'_, Self>, c: NameId) -> Option<(Cut, bool)>;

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

    /// What the question's options ask to be traced: nothing, in nearly every run.
    fn asked(_chk: &Checker<'_, Self>) -> crate::trace::Asked {
        crate::trace::Asked::default()
    }

    /// Whether they ask for `class` (one test).
    fn traces(chk: &Checker<'_, Self>, class: crate::trace::Class) -> bool {
        Self::asked(chk).has(class)
    }

    /// Keeps what was traced, in the order it comes in.
    fn trace_push(_chk: &mut Checker<'_, Self>, _ev: crate::trace::Event) {}

    /// Keeps the exception `stop`, which has just been thrown, for what's traced to say.
    fn keep_exception(_chk: &mut Checker<'_, Self>, _stop: &Stop) -> crate::trace::Exception {
        crate::trace::Exception(0)
    }

    /// `k`, or `None` where it throws anything (`MonadAlwaysExcept`), a limit's exception too. What ended the question before
    /// stays as it is.
    fn always_catch<T>(
        chk: &mut Checker<'_, Self>,
        k: impl FnOnce(&mut Checker<'_, Self>) -> R<T>,
    ) -> R<Option<T>> {
        match k(chk) {
            Err(stop) if caught(chk, &stop) => Ok(None),
            r => r.map(Some),
        }
    }

    /// Writes the report of a `panic!` of Lean's code (`panicCore`).
    fn report_panic(_report: &'static str) {}

    /// Whether the name of the variable `x` is `Name.anonymous`: no variable of a binder's, only one that a program names so.
    fn is_unnamed(_chk: &Checker<'_, Self>, _x: slean_term::FVarId) -> bool {
        false
    }

    /// Takes the last event back where it's a [`crate::trace::Event::Context`]: nothing was traced in that
    /// context.
    fn take_back_empty_context(_chk: &mut Checker<'_, Self>) -> bool {
        false
    }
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
            let (m2, x2) = (first_of_content(chk, memo, m), eqv_key(chk, memo, x));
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

/// `e`'s key in Lean's `Expr`-keyed maps: [`eqv_key`] with the overlay's own memo of classes
/// ([`slean_term::Local::eqv_memo`]), which holds for its terms' lifetime: the `isDefEq` caches,
/// type class resolution and `simp` key the same terms question after question.
pub fn eqv_key_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let mut memo = std::mem::take(chk.st.eqv_memo());
    let k = eqv_key(chk, &mut memo, e);
    *chk.st.eqv_memo() = memo;
    k
}

/// The first metadata map met of all those of `m`'s content ([`ArenaCtx::mdata_eq`]).
fn first_of_content<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    memo: &mut slean_term::EqvMemo,
    m: slean_term::MDataId,
) -> slean_term::MDataId {
    memo.mdata(m)
        .unwrap_or_else(|| match C::mdata_hash(chk, m) {
            Some(content) => memo.insert_mdata(m, content, |f| C::mdata_eq(chk, f, m)),
            None => m,
        })
}

/// `e`'s key in a table of Lean's by `ExprStructEq` (`Expr.equal`), where the binders' names count and where a syntax in the
/// metadata stands in the source doesn't: `e` with [`first_of_content`] of each metadata map. So of two terms that differ in
/// that alone the second one finds the first one's entry, as in Lean.
pub fn structural_key_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    fn go<C: ArenaCtx>(
        chk: &mut Checker<'_, C>,
        memo: &mut slean_term::EqvMemo,
        e: ExprId,
    ) -> ExprId {
        if !chk.st.expr(e).has_mdata() {
            return e;
        }
        if let Some(r) = memo.get_named(e) {
            return r;
        }
        let mut node = chk.st.expr_view(e);
        if let ExprView::MData(m, _) = &mut node {
            *m = first_of_content(chk, memo, *m);
        }
        let parts = synth::children(chk, e).into_iter().flatten();
        let parts: smallvec::SmallVec<[_; 3]> = parts.map(|(x, _)| go(chk, memo, x)).collect();
        let r = slean_kernel::expr::rebuild(&mut chk.st, node, &parts);
        memo.insert_named(e, r);
        r
    }
    if !chk.st.expr(e).has_mdata() {
        return e;
    }
    let mut memo = std::mem::take(chk.st.eqv_memo());
    let k = go(chk, &mut memo, e);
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
        match chk.st.expr(e).shape() {
            Shape::Lam(_, b) => {
                if i + 1 < sz {
                    e = b;
                    i += 1;
                } else {
                    return chk.beta_body(b, args, sz);
                }
            }
            Shape::Let(_, v) if zeta => e = chk.instantiate_body(chk.st.let_body(e), v),
            Shape::MData(_, x) => e = x,
            _ => return chk.beta_body(e, args, i),
        }
    }
}

/// Native `Lean.Meta.whnfDelayedAssigned? f e` (`src/Lean/Meta/WHNF.lean`): expands a
/// delayed-assigned metavariable `f` applied to `e`'s arguments when `d.fvars.len() <= args.len()`
/// and `inst(d.pending)` has no expression metavariables.
pub fn whnf_delayed_assigned<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    e: ExprId,
) -> crate::R<Option<ExprId>> {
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
/// under metadata). Where that has no value no pattern matches, but the metavariables in its arguments keep their values gone
/// through (spec 027 FR58).
pub(crate) fn inst_if_mvar_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if !chk.st.expr(e).has_expr_mvar() {
        return e;
    }
    let h = chk.st.app_head(e);
    if chk.st.expr(h).kind() != slean_term::ExprKind::MVar {
        return e;
    }
    inst(chk, e)
}

/// LOCAL debugging aid: when tracing, the engine frames that took `n` names from `first` on.
fn name_site(first: &Natural, n: u32) {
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
    trace(|| format!("  NAME {first} (of {n}) at {}", frames.join(" < ")));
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

    /// spec 027 FR43: the names that a kept reduction took are taken again at once, however many there are. (One by one
    /// these would take a quarter of an hour.)
    #[test]
    fn names_are_taken_again_at_once() {
        let mut m = MCtx::new(2u64.into(), 2u64.into(), Vec::new(), Vec::new(), [], []);
        for _ in 0..1000 {
            m.replay_names(1 << 30);
        }
        assert_eq!(m.ngen.idx, Natural::from(1000u64 << 30));
        m.silent = 1;
        m.replay_names(7);
        assert_eq!(m.ngen.idx, Natural::from(1000u64 << 30));
    }

    /// spec 027 FR39: the question's local context is read when something first asks for it, once, and it's the question's again
    /// after another one was entered and left, asked for there or not.
    #[test]
    fn a_question_s_context_is_read_when_it_s_asked_for() {
        crate::test_ctx::with_test_checker(|chk| {
            let read = |chk: &Checker<'_, crate::test_ctx::TestCtx>| chk.ctx.contexts_read;
            let other = Lctx::new([7, 8].into(), Home(1));
            // Another context alone: the question's isn't asked for.
            let outer = chk.ctx.mctx_mut().enter(&other);
            assert_eq!(chk.current_lctx().to_vec(), [7, 8]);
            chk.ctx.mctx_mut().leave(outer);
            assert_eq!(read(chk), 0);
            // Its own, below a binder that the engine opened, and without it.
            let own = 5 | LOCAL_FVAR;
            chk.ctx.mctx_mut().open = synth::Open::of(vec![own], vec![]);
            assert_eq!(chk.current_lctx().to_vec(), [0, 1, 2, own]);
            assert_eq!(chk.base_lctx().to_vec(), [0, 1, 2]);
            assert_eq!(chk.current_lctx().home(), Home::QUESTION);
            let outer = chk.ctx.mctx_mut().enter(&other);
            assert_eq!(chk.current_lctx().to_vec(), [7, 8]);
            chk.ctx.mctx_mut().leave(outer);
            assert_eq!(chk.current_lctx().to_vec(), [0, 1, 2, own]);
            assert_eq!(read(chk), 1);
            // The next question's is another one.
            let depths = (Natural::ZERO, Natural::ZERO);
            let counters = Counters::default();
            (chk.ctx.mctx_mut()).reset_for_question(depths, counters, None);
            assert_eq!(read(chk), 1);
            assert_eq!(chk.current_lctx().to_vec(), [0, 1, 2]);
            assert_eq!(read(chk), 2);
        });
    }

    /// spec 003 FR28: no two kinds of variables have a number in common, nor has any the wildcard's, and one more than there
    /// are numbers for is refused; a code of a local context tells the checker's own from the others.
    #[test]
    fn each_kind_of_variable_has_numbers_of_its_own() {
        use Vars::*;
        let mut last = None;
        for kind in [Own, Key, Foreign, Placeholder] {
            let (first, room) = (kind.first(), kind.room());
            assert!(last.is_none_or(|l| l < first), "{kind:?}");
            assert_eq!(kind.nth(0).0, first);
            last = Some(kind.nth(room as usize - 1).0);
            assert_eq!(last, Some(first + (room - 1)), "{kind:?}");
            for n in [room as usize, 1 << 32, usize::MAX] {
                assert!(
                    std::panic::catch_unwind(|| kind.nth(n)).is_err(),
                    "{kind:?} {n}"
                );
            }
        }
        let own = Own.nth(Own.room() as usize - 1).0;
        assert_eq!(own + 1, synth::WILD_FVAR);
        assert!(synth::WILD_FVAR < Key.first());
        assert!(own < LOCAL_FVAR && last.is_some_and(|l| l & !ctx::FOREIGN_FVAR < LOCAL_FVAR));
    }

    /// spec 023 FR83: a global candidate's universe metavariables take their names when
    /// `getInstances` finds it, in v4.36's order, and are made under those names, at that depth,
    /// only when the resolution tries it: the same levels the eager `mkFreshLevelMVar`s make.
    #[test]
    fn reserved_names_make_the_levels_fresh_ones_would() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        // (the generator's number has no limit: the second name of the last is `2^64`'s)
        for start in [7, u64::MAX] {
            let ctx = || {
                let mut a = MCtx::new(2u64.into(), 2u64.into(), Vec::new(), Vec::new(), [], []);
                let idx = start.into();
                a.ngen = NameGen { prefix, idx };
                a
            };
            let mut eager = ctx();
            let made: Vec<LevelId> = (0..3)
                .map(|_| eager.mk_fresh_level_mvar_in(&mut st))
                .collect();
            assert_ne!(made[0], made[1]);
            let mut lazy = ctx();
            let first = lazy.reserve_levels(3);
            assert_eq!(
                (&first.name, &lazy.ngen.idx),
                (&start.into(), &eager.ngen.idx)
            );
            assert_eq!(
                (&first.number, &lazy.counters),
                (&Natural::ZERO, &eager.counters)
            );
            // The second candidate level only, made after the names were taken.
            let l = lazy.mk_reserved_level_mvar_in(&mut st, first.after(1));
            assert_eq!(l, made[1]);
            assert_eq!(
                lazy.created_level_indices(),
                &eager.created_level_indices()[1..2]
            );
            assert_eq!(lazy.level_depth(l), Some(&2u64.into()));
            assert!(lazy.level_value(l).is_none());
            assert_eq!(lazy.created_lmvars().count(), 1);
        }
    }

    /// spec 027 FR22: the names `Checker::ensure` is done with are a set of bits by id, the base
    /// store's and an overlay's apart.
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
    }

    /// spec 027 FR20: a term's key for the `isDefEq` caches is its `Expr.eqv` class (every binder
    /// anonymous and default), a term already in that form its own; the memo of keys keeps only
    /// the terms with children.
    #[test]
    fn eqv_keys_are_the_terms_with_plain_binders() {
        let base = slean_term::Store::new().freeze();
        let env = slean_kernel::Env::new();
        let mut chk = Checker::with_ctx(&base, &env, level::LevelOnlyCtx::new(true, false));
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

    /// spec 027 FR77: `Expr.equal`'s key: one metadata map for all of one content, and the binders' names as they are. A term
    /// without metadata is its own.
    #[test]
    fn a_structural_key_has_one_map_for_each_content_and_the_binders_names() {
        use slean_term::{DataValue, KVMap};
        crate::test_ctx::with_test_checker(|chk| {
            let [x, y] = ["x", "y"].map(|n| chk.st.mk_name_from_dotted(n));
            let bi = slean_term::BinderInfo::Default;
            let ty = chk.st.mk_sort(LevelId::ZERO);
            let b0 = chk.st.mk_bvar(0);
            // (Those of as many entries have one content, in the test's checker.)
            let maps = [(1, x), (1, y), (2, x), (1, NameId::ANONYMOUS)].map(|(entries, k)| {
                let kv = vec![(k, DataValue::Bool(true)); entries];
                chk.st.intern_mdata(KVMap(kv))
            });
            let at = |chk: &mut Checker<'_, crate::test_ctx::TestCtx>, m: usize, n| {
                let b = chk.st.mk_mdata(maps[m], b0);
                let f = chk.st.mk_lam(n, ty, b, bi);
                let l = chk.st.mk_let(n, ty, f, b, false);
                let p = chk.st.mk_proj(x, 0, l);
                chk.st.mk_app(f, p)
            };
            let first = at(chk, 0, x);
            assert_eq!(structural_key_of(chk, first), first);
            for m in [1, 3] {
                let other = at(chk, m, x);
                assert_ne!(other, first);
                assert_eq!(structural_key_of(chk, other), first);
            }
            for (m, n) in [(2, x), (0, y)] {
                let other = at(chk, m, n);
                assert_eq!(structural_key_of(chk, other), other);
            }
            // One without metadata is its own.
            let plain = chk.st.mk_lam(x, ty, b0, bi);
            assert!(!chk.st.expr(plain).has_mdata() && chk.st.expr(first).has_mdata());
            assert_eq!(structural_key_of(chk, plain), plain);
        });
    }

    /// spec 027 FR20: a failed `checkpointDefEq` restores the metavariable context it saved,
    /// `instanceTypedMVars` with it: `rollback` unmarks what was marked instance-typed since its
    /// checkpoint (the declarations' flags too) and keeps the marks made before.
    #[test]
    fn rollback_unmarks_the_instance_typed_metavariables_marked_since() {
        let base = slean_term::Store::new().freeze();
        let mut st = base.local();
        let prefix = st.mk_name_from_dotted("_uniq");
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let m1 =
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO);
        let m2 = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx, Natural::ZERO);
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
            let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
            a.ngen = NameGen {
                prefix,
                idx: 1u64.into(),
            };
            let ty = st.mk_sort(LevelId::ZERO);
            let lctx = Lctx::default();
            let mut mk = |a: &mut MCtx| {
                a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO)
            };
            let outer: Vec<ExprId> = (0..before).map(|_| mk(&mut a)).collect();
            let m2 = mk(&mut a);
            for &m in &outer {
                a.assign(m, ty);
            }
            a.mark_instance_typed(outer[0]);
            let counters = a.counters.clone();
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
            let idx = a.ngen.idx.clone();
            a.thaw(frozen);
            assert_eq!((a.value(outer[0]), a.value(m2)), (Some(ty), None));
            assert_eq!(a.engine_assigned(), &outer[..]);
            assert_eq!(
                a.engine_instance_typed().collect::<Vec<_>>(),
                vec![outer[0]]
            );
            assert_eq!(a.counters, counters);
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
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let ty = st.mk_sort(LevelId::ZERO);
        let lctx = Lctx::default();
        let root_snap = a.snapshot();
        // Build a 4,000-step chain + branching side-trees (previously O(N^2) hash-map copies).
        let mut snaps = Vec::with_capacity(4_000);
        let mut mvars = Vec::with_capacity(4_000);
        for _ in 0..4_000 {
            let m = a.mk_fresh_expr_mvar_in(
                &mut st,
                ty,
                MVarKind::Natural,
                lctx.clone(),
                Natural::ZERO,
            );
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
        let alt =
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO);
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
        let tmp = a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx, Natural::ZERO);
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

    /// spec 023 FR83: a search leaves a chain of snapshots as long as it was, each the next one's only owner. Freeing it takes no
    /// deeper stack for a longer one, and those that a branch or a handle still keeps stay.
    #[test]
    fn a_long_chain_of_snapshots_is_freed_on_a_small_stack() {
        const LONG: u32 = 200_000;
        let freed = || {
            let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, vec![], vec![], [], []);
            let mut middle = None;
            for n in 1..=LONG {
                // (what makes a snapshot of its own)
                a.counters.mvars = u64::from(n).into();
                let snap = a.snapshot();
                if n == LONG / 2 {
                    middle = Some(snap);
                }
            }
            let middle = middle.expect("taken");
            drop(a);
            // What the handle keeps is its half, all of it.
            let mut depth = 0;
            let mut node = Some(&middle.0);
            while let Some(at) = node {
                assert_eq!(std::rc::Rc::strong_count(at), 1);
                node = at.parent.as_ref();
                depth += 1;
            }
            assert_eq!(depth, LONG / 2 + 1);
        };
        let thread = slean_base::thread::Builder::new().stack_size(64 << 10);
        thread.spawn(freed).unwrap().join().unwrap();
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
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let mut mk = |a: &mut MCtx| {
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO)
        };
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
        let mut b = MCtx::new(
            Natural::ZERO,
            Natural::ZERO,
            Vec::new(),
            Vec::new(),
            [(k, n)],
            [],
        );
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
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        let b = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        assert_ne!(
            a.reduction_generation(),
            b.reduction_generation(),
            "two contexts"
        );
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let mut mk = |a: &mut MCtx| {
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO)
        };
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
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let mut mk = |a: &mut MCtx| {
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::Natural, lctx.clone(), Natural::ZERO)
        };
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
        let mut a = MCtx::new(Natural::ZERO, Natural::ZERO, Vec::new(), Vec::new(), [], []);
        a.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let outer = a.mk_fresh_expr_mvar_in(
            &mut st,
            ty,
            MVarKind::SyntheticOpaque,
            lctx.clone(),
            Natural::ZERO,
        );
        a.depth = Natural::ONE;
        let inner =
            a.mk_fresh_expr_mvar_in(&mut st, ty, MVarKind::SyntheticOpaque, lctx, Natural::ZERO);
        let d_outer = a.decl(outer).expect("outer decl").clone();
        let d_inner = a.decl(inner).expect("inner decl").clone();
        assert!(a.read_only_or_synthetic_opaque(&d_outer, false));
        assert!(a.read_only_or_synthetic_opaque(&d_outer, true));
        assert!(a.read_only_or_synthetic_opaque(&d_inner, false));
        assert!(!a.read_only_or_synthetic_opaque(&d_inner, true));
    }
}

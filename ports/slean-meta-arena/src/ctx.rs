//! What the reference checker's reductions ask of their context (spec 027 FR22).
//!
//! [`crate::Checker`]'s `whnf_core`, `whnf`, `infer` and `is_def_eq` are generic over a
//! [`ReduceCtx`], so that one implementation serves both the kernel and a native Meta core
//! (Step 3, Phase 3.0 P2). The kernel's context, [`Kernel`], answers every question with a
//! constant, so the checker it instantiates compiles to the code it had before. A Meta context
//! answers at run time: its metavariables' assignments and types, the free variables of its
//! local context, the transparency that decides what unfolds, `zeta` and `zetaDelta`, and the
//! reductions the kernel does not know (matchers, auxiliary definitions), through
//! [`ReduceCtx::reduce_app`].
//!
//! What the kernel never decides stays with the context: assigning metavariables, postponing,
//! unification heuristics. A definitional-equality question whose answer depends on an
//! unassigned metavariable (an expression metavariable at a head, a universe metavariable in a
//! comparison that fails) declines ([`slean_kernel::Failure::Decline`]) for the context to answer;
//! facts about terms with metavariables are not cached, since an assignment can change them.
//! A context whose [`ReduceCtx::unfold_ok`] answers change (another transparency) calls
//! [`crate::Checker::clear_caches`] first.

use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, FVarId, Local};

use crate::checker::{CRef, Checker};
use slean_kernel::error::{LocalDecl, R};

/// What a context decides about unfolding the head of a term `whnf` reached
/// ([`ReduceCtx::delta`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delta {
    /// The kernel's delta: the definition's value (or [`ReduceCtx::unfold`]'s body).
    Kernel,
    /// The term unfolds to this one, which `whnf` goes on reducing.
    To(ExprId),
    /// The term does not unfold: it is the weak head normal form.
    Stop,
}

/// The free variables a context declares carry this bit ([`ReduceCtx::FOREIGN_FVARS`]); the
/// checker's own, opened under binders, are `FVarId(i)` for its local context's entry `i`.
pub const FOREIGN_FVAR: u32 = 1 << 31;

/// How often the rules read what decides a reduction and Meta's caches are not keyed by, so that
/// they may hold an answer found under another. A result worked out without a read is the same
/// whatever it is; one with a read is Meta's own cache's to give (spec 027 FR43).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnkeyedReads {
    /// An option (`smartUnfolding`, `exponentiation.threshold`, …).
    pub options: u64,
    /// Whether a constant unfolds, which a custom `canUnfold?` predicate decides where there is
    /// one. Meta's `whnf` cache is not used under a predicate; its `inferType` and `funInfo` caches
    /// are.
    pub unfolds: u64,
}

impl UnkeyedReads {
    /// An option was read.
    pub const OPTION: u32 = 1 << 31;
    /// Whether something unfolds was asked.
    pub const UNFOLD: u32 = 1 << 30;
    /// Either.
    pub const ANY: u32 = Self::OPTION | Self::UNFOLD;

    /// What was read from `before` to `self`, of [`Self::ANY`].
    #[inline(always)]
    pub fn since(self, before: UnkeyedReads) -> u32 {
        (((self.options != before.options) as u32) << 31)
            | (((self.unfolds != before.unfolds) as u32) << 30)
    }
}

/// Where a question's entries for Meta's caches, and what else it notes for Meta, stood
/// ([`ReduceCtx::lean_mark`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct LeanMark {
    /// The entries filed so far, by cache.
    pub filed: [u32; 3],
    /// The exponents warned about, and the unexposed definitions met.
    pub noted: [u32; 2],
    /// The names taken, and those of them on misses of Meta's caches.
    pub names: [u64; 2],
    /// The thread's heartbeats.
    pub heartbeats: u64,
}

/// The context of a [`Checker`]'s reductions. Every answer has the kernel's as its default.
pub trait ReduceCtx: Sized {
    /// Terms may contain metavariables (expression or universe ones). Off, none occurs: every
    /// fact is cached by its terms alone and no question declines on one.
    const MVARS: bool = false;

    /// The stack the calling thread has left below the caller, in bytes, when the host knows it
    /// (its threads' sizes are its own): the engine's recursion may use most of it before it
    /// stops (spec 027 FR20, [`crate::checker::stack_budget`]). `None`: a fixed few MiB.
    fn stack_room() -> Option<usize> {
        None
    }

    /// The kernel's recursor and quotient rules apply to an application whose head
    /// `whnf_core` left unchanged. Off, the context reduces recursors and quotients itself
    /// ([`ReduceCtx::reduce_app`], Meta's `reduceRec` and `reduceQuotRec`).
    const KERNEL_RECURSORS: bool = true;

    /// Free variables with [`FOREIGN_FVAR`] are declared by the context
    /// ([`ReduceCtx::foreign_local_decl`]).
    const FOREIGN_FVARS: bool = false;

    /// The value assigned to the expression metavariable `m` (an `MVar` term), if any: the
    /// reductions continue with it. Asked only with [`ReduceCtx::MVARS`].
    #[inline(always)]
    fn mvar_value(&mut self, _st: &mut Local<'_>, _m: ExprId) -> Option<ExprId> {
        None
    }

    /// The type of the expression metavariable `m`. Asked only with [`ReduceCtx::MVARS`].
    #[inline(always)]
    fn mvar_type(&mut self, _st: &mut Local<'_>, _m: ExprId) -> Option<ExprId> {
        None
    }

    /// `whnfDelayedAssigned? f e` (`src/Lean/Meta/WHNF.lean`): expands a delayed-assigned
    /// metavariable `f` applied to `e`'s arguments when `f`'s delayed assignment has no more
    /// abstracted free variables than `e` has arguments and its pending metavariable instantiates
    /// without expression metavariables. Asked only with [`ReduceCtx::MVARS`].
    #[inline(always)]
    fn whnf_delayed_assigned(
        _chk: &mut Checker<'_, Self>,
        _f: ExprId,
        _e: ExprId,
    ) -> R<Option<ExprId>> {
        Ok(None)
    }

    /// Called where the weak head normal form stops at the metavariable `m` with no value
    /// ([`ReduceCtx::mvar_value`]): an error ends the reduction (a context that cannot tell
    /// what Meta's `whnfCore` would do with `m`). Asked only with [`ReduceCtx::MVARS`].
    #[inline(always)]
    fn stuck_mvar(&mut self, _m: ExprId) -> R<()> {
        Ok(())
    }

    /// The declaration of a free variable with [`FOREIGN_FVAR`]. Asked only with
    /// [`ReduceCtx::FOREIGN_FVARS`]. Takes `&mut self` and `&mut Local<'_>` so a host may decode
    /// and register the variable's declaration lazily on demand.
    #[inline(always)]
    fn foreign_local_decl(&mut self, _st: &mut Local<'_>, _fv: FVarId) -> Option<LocalDecl> {
        None
    }

    /// Cheap check whether a foreign free variable with [`FOREIGN_FVAR`] is a `let` declaration
    /// (`ldecl`) without forcing its type to be decoded when it is a plain `cdecl`.
    #[inline(always)]
    fn foreign_is_let(&mut self, st: &mut Local<'_>, fv: FVarId) -> bool {
        self.foreign_local_decl(st, fv)
            .is_some_and(|d| d.value.is_some())
    }

    /// Whether delta reduction may unfold the definition or theorem `c` (Meta's transparency),
    /// whose names `st` holds. The kernel unfolds every one.
    #[inline(always)]
    fn unfold_ok(&self, _st: &Local<'_>, _c: &ConstantInfo) -> bool {
        true
    }

    /// Meta's `beta`: whether `(fun x => b) a` reduces to `b[a/x]`.
    #[inline(always)]
    fn beta(&self) -> bool {
        true
    }

    /// Meta's `iota`: whether recursors, quotients, matchers and the context's other
    /// reductions of an application ([`ReduceCtx::reduce_app`]) apply.
    #[inline(always)]
    fn iota(&self) -> bool {
        true
    }

    /// Whether a projection reduces (Meta's `proj` other than `no`).
    #[inline(always)]
    fn proj(&self) -> bool {
        true
    }

    /// Meta's `zeta`: whether `let x := v; b` reduces to `b[v/x]`.
    #[inline(always)]
    fn zeta(&self) -> bool {
        true
    }

    /// Meta's `zetaHave`: whether non-dependent `have x := v; b` reduces when `zeta` is on.
    #[inline(always)]
    fn zeta_have(&self) -> bool {
        true
    }

    /// Meta's `zetaUnused`: whether `let`/`have` whose binder does not appear in `b` reduces
    /// even when `zeta` (or `zetaHave`) is off.
    #[inline(always)]
    fn zeta_unused(&self) -> bool {
        true
    }

    /// Meta's `zetaDelta`: whether a `let` variable of the local context reduces to its value.
    #[inline(always)]
    fn zeta_delta(&self) -> bool {
        true
    }

    /// Whether the `let` variable `fv` reduces to its value: [`ReduceCtx::zeta_delta`], unless the
    /// context decides per variable (Meta's `whnfEasyCases`: an implementation detail always
    /// does, a `have` never does). Asked of `let` variables only, so a context may note what
    /// the unfolding implies.
    #[inline(always)]
    fn zeta_delta_fvar(&self, _fv: slean_term::FVarId) -> bool {
        self.zeta_delta()
    }

    /// Whether the question notes the `let` variables that reduce to their values
    /// (`Meta.Context.trackZetaDelta`, [`Checker::zeta_track`]).
    fn tracks_zeta_delta(&self) -> bool {
        false
    }

    /// Whether universe parameters are instantiated as Meta does (`instantiateTypeLevelParams`,
    /// `instantiateValueLevelParams`: `mkLevelMax'`) rather than as the kernel does.
    const META_LEVELS: bool = false;

    /// The `Nat` literal reduction of `whnf` (`reduceNat?`), `None` for the kernel's: Meta's
    /// leaves an operation alone whose argument has free variables and no metavariables
    /// (`withNatValue`), where the kernel reduces the argument first.
    fn reduce_nat(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<Option<ExprId>>>
    where
        Self: Sized,
    {
        Ok(None)
    }

    /// `checkSystem "whnf"` (`whnfImp`'s): the heartbeats or an interrupt may stop the reduction.
    fn check_whnf(_chk: &mut Checker<'_, Self>) -> R<()>
    where
        Self: Sized,
    {
        Ok(())
    }

    /// The recursion depth the question is asked at (`currRecDepth`) and the most it may reach
    /// (`maxRecDepth`; `u32::MAX`: no limit): [`Checker::with_inc_rec_depth`]'s.
    fn rec_depth(&self) -> (u32, u32) {
        (0, u32::MAX)
    }

    /// The question's recursion reached `maxRecDepth`, or took the stack the thread has left
    /// ([`crate::checker::stack_budget`]): Lean throws `maxRecDepth`'s error.
    fn throw_max_rec_depth<T>(_chk: &mut Checker<'_, Self>) -> R<T>
    where
        Self: Sized,
    {
        crate::decline(slean_kernel::nbe::OUT_OF_STACK)
    }

    /// The names a reduction takes as it goes (Meta's name generator; `None`: a context whose
    /// reductions take none): the generator's index, the names taken so far inside misses of
    /// Meta's own caches, and whether the names taken now count for a replay (not inside such a
    /// miss, nor inside a computation Meta does not make). A cached `whnf_core` or `whnf` result
    /// keeps the names its computation took, for the hits Meta recomputes ([`Self::replay_names`]).
    #[inline(always)]
    fn name_counter(&self) -> Option<(u64, u64, bool)> {
        None
    }

    /// Takes `n` names from the generator again: a cached reduction whose computation Meta makes
    /// again (it never caches `whnfCore`, nor `whnf` of a term with free variables).
    #[inline(always)]
    fn replay_names(&mut self, _n: u32) {}

    /// Whether every hit of a cached reduction takes its computation's names again
    /// ([`Self::replay_names`]): a context that does not follow Meta's own caches, whose names
    /// must not depend on what its caches kept from earlier questions (spec 001 DEC-9).
    #[inline(always)]
    fn replays_every_hit(&self) -> bool {
        false
    }

    /// Whether a custom `canUnfold?` predicate decides (`customCanUnfoldPredicate?`), under which
    /// Meta keeps no reduction.
    #[inline(always)]
    fn custom_can_unfold(&self) -> bool {
        false
    }

    /// spec 027 FR32: the state a reduction of a term with metavariables reads, as a key
    /// ([`crate::MCtx::reduction_generation`]); `None`: such reductions are not kept.
    #[inline(always)]
    fn reduction_generation(&self) -> Option<[u64; 3]> {
        None
    }

    /// The heartbeats counted so far on this thread (a kept reduction's computation's, charged
    /// again at each hit with [`Self::replay_heartbeats`]).
    #[inline(always)]
    fn heartbeats(&self) -> u64 {
        0
    }

    /// Charges again the `n` heartbeats a kept reduction's computation counted.
    #[inline(always)]
    fn replay_heartbeats(&self, _n: u64) {}

    /// The `n` names a computation took whose result Meta keeps in its own cache (`whnf` of a
    /// term without free variables): counted as taken on a miss of Meta's caches, so that a
    /// computation around it does not take them again ([`Self::name_counter`]).
    #[inline(always)]
    fn lean_cached_names(&mut self, _n: u32) {}

    /// How often the rules read what Meta's caches are not keyed by.
    #[inline(always)]
    fn unkeyed_reads(&self) -> UnkeyedReads {
        UnkeyedReads::default()
    }

    /// Counts the reads of a kept result that is used ([`UnkeyedReads::since`]).
    #[inline(always)]
    fn note_unkeyed(&self, _reads: u32) {}

    /// Fails for the free variable `e` when no local context declares it (Meta's `FVarId.getDecl`,
    /// spec 027 FR51).
    #[inline(always)]
    fn declared_fvar(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<()> {
        Ok(())
    }

    /// The constant `n`, which the kernel's environment holds as `c`, as the context's shows it:
    /// a module's public view, which Meta's `env.find?` reads there, lacks what the module imports
    /// privately, and has a definition whose body is not exposed as an axiom (spec 027 FR50).
    #[inline(always)]
    fn const_in_view<'a>(
        _chk: &Checker<'a, Self>,
        _n: slean_term::NameId,
        c: CRef<'a>,
    ) -> Option<CRef<'a>> {
        Some(c)
    }

    /// Whether `e`'s `whnf`, type or argument information read something unkeyed when it was
    /// worked out before, so that Meta's cache is asked before it is worked out again. A hint:
    /// without it the cache is asked after ([`Self::lean_forget_since`]).
    #[inline(always)]
    fn reads_unkeyed(&self, _e: ExprId) -> bool {
        false
    }

    /// Records that working `e` out read something unkeyed ([`Self::reads_unkeyed`]).
    fn note_reads_unkeyed(&self, _e: ExprId) {}

    /// Where what the question notes for Meta stands ([`Self::lean_forget_since`]).
    #[inline(always)]
    fn lean_mark(_chk: &Checker<'_, Self>) -> LeanMark {
        LeanMark::default()
    }

    /// Drops what the question noted for Meta since `mark`.
    fn lean_forget_since(_chk: &mut Checker<'_, Self>, _mark: LeanMark) {}

    /// Records `trace[Meta.whnf] e`, a step of `whnfCore` ([`Checker::whnf_traced`]).
    fn trace_whnf_step(_chk: &mut Checker<'_, Self>, _e: ExprId)
    where
        Self: Sized,
    {
    }

    /// Records the start of `whnf`'s ``withTraceNode `Meta.whnf`` (`None`), or its end: the term,
    /// and whether it answered ([`Checker::whnf_traced`]).
    fn trace_whnf_node(_chk: &mut Checker<'_, Self>, _end: Option<(ExprId, bool)>)
    where
        Self: Sized,
    {
    }

    /// Meta's `whnf` cache entry for `e` under the current configuration (`cached?`), as the
    /// question found the cache plus what the question filed in it since ([`Self::lean_whnf_insert`]);
    /// `None` when the context does not follow that cache. Asked for a term Meta's `useWHNFCache`
    /// keeps (no free variable, no expression metavariable) with universe metavariables, which may
    /// be assigned since, or whose reduction reads an option, which may have changed since; and
    /// under `diagnostics` for each such term: the engine's own caches can be dropped between two
    /// questions of one declaration (the store thawed by a kernel check on another thread), Meta's
    /// cannot, and a result reduced again counts its unfoldings again (spec 027 FR43).
    fn lean_whnf_cached(_chk: &mut Checker<'_, Self>, _e: ExprId) -> Option<ExprId> {
        None
    }

    /// Records that Meta's `whnf` cache gets `e ↦ r` under the current configuration (`cache
    /// useCache e r`), with the question's answer (spec 027 FR43).
    fn lean_whnf_insert(_chk: &mut Checker<'_, Self>, _e: ExprId, _r: ExprId) {}

    /// A reduction of the application `e`, whose head `whnf_core` left unchanged and is no
    /// `fun`, that the context knows and the kernel does not (Meta's matchers, auxiliary
    /// definitions, delayed assignments), tried before the recursor and quotient rules.
    /// `None`: no such reduction.
    #[inline(always)]
    fn reduce_app(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }

    /// How `whnf` unfolds `e`, the weak head normal form of `whnf_core` that no natural number
    /// operation reduced: Meta's `unfoldDefinition?` (smart unfolding, which unfolds only when
    /// the marked matches of the `_sunfold` body reduce; a matcher, which delta never unfolds).
    #[inline(always)]
    fn delta(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Delta> {
        Ok(Delta::Kernel)
    }

    /// The structure `x` of a projection reduced the context's way before the projection is
    /// taken (Meta's `proj` setting: `whnfCore`, or `whnf` at most at `instances`
    /// transparency). `None`: the kernel's `whnf`.
    #[inline(always)]
    fn proj_struct(_chk: &mut Checker<'_, Self>, _x: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }

    /// What delta unfolds the constant `c` (a `Const` term, with its universe levels) to, once
    /// [`ReduceCtx::unfold_ok`] allowed it, in place of its definition's value: Meta's smart
    /// unfolding (the `_sunfold` body), or another body the context chooses; the arguments of
    /// an application of `c` are applied to it. `None`: the definition's value (the kernel's,
    /// always).
    #[inline(always)]
    fn unfold(_chk: &mut Checker<'_, Self>, _c: ExprId) -> Option<ExprId> {
        None
    }
}

/// The kernel's context: no metavariables, no foreign free variables, every definition and
/// theorem unfolds, `zeta` and `zetaDelta` on.
#[derive(Clone, Copy, Debug, Default)]
pub struct Kernel;

impl ReduceCtx for Kernel {}

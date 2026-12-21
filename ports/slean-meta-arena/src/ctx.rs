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

use crate::checker::Checker;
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

    /// `Expr.toCtorIfLit` of a string literal (`src/Lean/Meta/WHNF.lean`): an error where the
    /// configuration forbids the step (Meta's `stringLitToCtor := false`).
    #[inline(always)]
    fn string_lit_to_ctor(_chk: &mut Checker<'_, Self>) -> R<()> {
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

    /// One more definition unfolded by the same `whnf` (`steps` so far): Meta's `whnfImp` recurses
    /// once per unfolding (`withIncRecDepth`), where the kernel's loops; a context counting
    /// Meta's recursion depth may refuse it.
    fn whnf_step(_chk: &mut Checker<'_, Self>, _steps: u32) -> R<()>
    where
        Self: Sized,
    {
        Ok(())
    }

    /// Called on entering a `whnf` / `whnf_core` frame (`depth` frames deep), matching Lean's
    /// `withIncRecDepth` + `checkSystem "whnf"` in `whnfImp`.
    fn whnf_enter(_chk: &mut Checker<'_, Self>, _depth: u32) -> R<()>
    where
        Self: Sized,
    {
        Ok(())
    }

    /// Whether a reduction, type or definitional equality fact may be cached now: a context
    /// whose `let` variables' values have metavariables answers `false` once one was unfolded
    /// (what it reduced to depends on their assignments, which change).
    #[inline(always)]
    fn caches_reliable(&self) -> bool {
        true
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

    /// Meta's `whnf` cache entry for `e` under the current configuration (`cached?`), as the
    /// question found the cache plus what the question filed in it since ([`Self::lean_whnf_insert`]);
    /// `None` when the context does not follow that cache. Asked, under `diagnostics`, for a term
    /// Meta's `useWHNFCache` keeps (no free variable, no expression metavariable) that the
    /// engine's own caches do not hold: they can be dropped between two questions of one
    /// declaration (the store thawed by a kernel check on another thread), Meta's cannot, and a
    /// result reduced again counts its unfoldings again (spec 027 FR43).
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

//! What the engine's reductions ask of their context (spec 027 FR22).
//!
//! [`crate::Checker`]'s `whnf_core` and `whnf` are generic over a [`ReduceCtx`]: Meta's
//! metavariables, their assignments and types, the free variables of its local context, the
//! transparency that decides what unfolds, `zeta` and `zetaDelta`, and the reductions of an
//! application that isn't a `fun`'s (recursors, matchers, auxiliary definitions), through
//! [`ReduceCtx::reduce_app`].
//!
//! Facts about terms with metavariables are not cached, since an assignment can change them. A
//! context whose [`ReduceCtx::unfold_ok`] answers change (another transparency) has other
//! [`ReduceCtx::rules`] then.

use slean_base::names::NameLit;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, FVarId, Local, NameId, TermsMut as _};

use crate::R;
use crate::checker::{CRef, Checker};
use slean_kernel::error::LocalDecl;

/// What a context decides about unfolding the head of a term `whnf` reached
/// ([`ReduceCtx::delta`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Delta {
    /// The term unfolds to this one, which `whnf` goes on reducing.
    To(ExprId),
    /// The same, not made: to a wide application of a recursor or an auxiliary definition, which this `fun` becomes, with these
    /// levels in the places of its universe parameters, on these arguments.
    Applied(
        ExprId,
        (Vec<slean_term::NameId>, Vec<slean_term::LevelId>),
        Vec<ExprId>,
    ),
    /// The term does not unfold: it is the weak head normal form.
    Stop,
}

/// What `whnfCore` does with a constant at the head of an application ([`ReduceCtx::head_step`]).
pub enum Head {
    /// Something else, or nothing.
    Other,
    /// Nothing: it's a recursor whose major premise reduces to no constructor's application.
    Stuck,
    /// It's an auxiliary definition, with this value, these its universe parameters.
    Unfolds(ExprId, Vec<slean_term::NameId>),
    /// It's a recursor: the rule for its major premise, and the recursor's universe parameters, which the rule names.
    Rule(Rule, Vec<slean_term::NameId>),
}

/// What an application of a recursor becomes: `rhs`, applied to the first `before` arguments, to `fields`, and to those behind the
/// major premise, the argument `major`.
pub struct Rule {
    /// The rule's right side.
    pub rhs: ExprId,
    /// How many parameters, motives and minor premises there are.
    pub before: usize,
    /// The constructor's fields.
    pub fields: Vec<ExprId>,
    /// The major premise's place.
    pub major: usize,
}

/// What a reduction has spent where it asks whether it may go on ([`ReduceCtx::check_whnf`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spent {
    /// Nothing but what was charged: a step of its own.
    Step,
    /// What the computation of a kept answer counted, which Lean does again: that and no more.
    Again(u64),
}

/// The free variables a context declares carry this bit ([`ReduceCtx::FOREIGN_FVARS`]); the
/// checker's own, opened under binders, are `FVarId(i)` for its local context's entry `i`.
pub use slean_term::FOREIGN_FVAR;

/// How often the rules read what decides a reduction and Meta's caches are not keyed by, so that
/// they may hold an answer found under another. A result worked out without a read is the same
/// whatever it is; one with a read is Meta's own cache's to give (spec 027 FR43).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnkeyedReads {
    /// An option (`smartUnfolding`, `exponentiation.threshold`, …) or a [`Setting`].
    pub options: u64,
    /// Whether a constant unfolds, which a custom `canUnfold?` predicate decides where there is
    /// one. Meta's `whnf` cache is not used under a predicate; its `inferType` and `funInfo` caches
    /// are.
    pub unfolds: u64,
    /// The local instances, for a search: a unification hint needs an instance, say. Below a binder there can be more of them.
    pub instances: u64,
}

impl UnkeyedReads {
    /// An option or a [`Setting`] was read.
    pub const OPTION: u32 = 1 << 31;
    /// Whether something unfolds was asked.
    pub const UNFOLD: u32 = 1 << 30;
    /// Either: all that an answer of Meta's caches may have read which it holds for all the same.
    pub const ANY: u32 = Self::OPTION | Self::UNFOLD;
    /// An instance was searched for.
    pub const INSTANCES: u32 = 1 << 29;

    /// What was read from `before` to `self`, of [`Self::ANY`] and [`Self::INSTANCES`].
    #[inline(always)]
    pub fn since(self, before: UnkeyedReads) -> u32 {
        (((self.options != before.options) as u32) << 31)
            | (((self.unfolds != before.unfolds) as u32) << 30)
            | (((self.instances != before.instances) as u32) << 29)
    }
}

/// What a question is asked under besides its configuration (`Meta.Context`'s own fields, an option). Meta's caches
/// aren't keyed by it, and neither is a fact of the engine's ([`crate::facts::Fact`]): whoever reads it says so.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Setting<T>(T);

impl<T> From<T> for Setting<T> {
    fn from(value: T) -> Self {
        Setting(value)
    }
}

impl<T> Setting<T> {
    /// The setting; the context of who reads it notes that ([`ReduceCtx::note_unkeyed`]).
    #[inline(always)]
    pub fn read(self, ctx: &impl ReduceCtx) -> T {
        ctx.note_unkeyed(UnkeyedReads::OPTION);
        self.0
    }

    /// The setting, for a key ([`Config::settings_key`]).
    pub(crate) fn in_key(self) -> T {
        self.0
    }
}

/// What a computation does besides answering, and again wherever Lean works it out again: it takes names from the generator,
/// and each `isDefEq` empties Meta's caches of `isDefEq`'s answers as it starts. What comes after sees both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    /// How many names (modulo `2^64`, where it's the generator's state).
    pub names: u64,
    /// How often it emptied the caches.
    pub emptied: u64,
}

impl Effects {
    /// Those from `before` to `self`.
    pub fn since(self, before: Effects) -> Effects {
        Effects {
            names: self.names.wrapping_sub(before.names),
            emptied: self.emptied.wrapping_sub(before.emptied),
        }
    }

    /// These, then `more`.
    pub fn then(self, more: Effects) -> Effects {
        Effects {
            names: self.names.wrapping_add(more.names),
            emptied: self.emptied.wrapping_add(more.emptied),
        }
    }
}

/// The context of a [`Checker`]'s reductions. By default it has no metavariables and no variables of
/// its own, every switch is on, and a definition unfolds to its value.
pub trait ReduceCtx: Sized {
    /// Terms may contain metavariables (expression or universe ones). Off, none occurs: every
    /// fact is cached by its terms alone and no question declines on one.
    const MVARS: bool = false;

    /// What the loader decodes a constant from ([`crate::checker::Loads`]): nothing where there's none.
    type Object;

    /// What the reductions go by, all of it: the key of what is kept of them ([`crate::facts::FactKey`]).
    fn rules(&self) -> crate::facts::Rules;

    /// The stack the calling thread has left below the caller, in bytes, when the host knows it
    /// (its threads' sizes are its own): the engine's recursion may use most of it before it
    /// stops (spec 027 FR20, [`crate::checker::stack_budget`]). `None`: a fixed few MiB.
    fn stack_room() -> Option<usize> {
        None
    }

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

    /// A term to reduce is a loose bound variable, at which Lean's `whnf` panics.
    fn loose_bvar<T>(_chk: &mut Checker<'_, Self>) -> R<T> {
        crate::decline("whnf: a loose bound variable")
    }

    /// A name of the engine's own vocabulary (`Nat.add`, `instOfNatNat`, ...) in the overlay:
    /// the host may remember it while the overlay lives.
    fn static_name(chk: &mut Checker<'_, Self>, name: NameLit) -> NameId {
        chk.st.mk_name_lit(name)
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
    /// whose names `st` holds.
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

    /// Meta's `stringLitToCtor`: whether a reduction step may take a `String` literal for its
    /// constructor applied, or throws ([`ReduceCtx::throw_string_lit_to_ctor`]).
    #[inline(always)]
    fn string_lit_to_ctor(&self) -> bool {
        true
    }

    /// A step that needs a `String` literal's constructor where [`ReduceCtx::string_lit_to_ctor`] is off: Meta's
    /// internal exception for it ([`crate::Throw::StringLitToCtor`]).
    fn throw_string_lit_to_ctor<T>(_chk: &mut Checker<'_, Self>) -> R<T>
    where
        Self: Sized,
    {
        crate::decline("a String literal's constructor")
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
    /// `instantiateValueLevelParams`: `mkLevelMax'`) rather than as Lean's kernel does.
    const META_LEVELS: bool = false;

    /// The `Nat` literal reduction of `whnf` (`reduceNat?`).
    fn reduce_nat(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>>
    where
        Self: Sized,
    {
        Ok(None)
    }

    /// spec 001 FR5: one of `Meta`'s functions is called, which takes `n` heartbeats in Lean beside what it calls
    /// ([`crate::beats::Call`]).
    #[inline(always)]
    fn called(&self, _n: crate::beats::Call) {}

    /// The same for `n` terms that Lean's makes. (If the answer to a question has them, Lean's objects are made of them, which would count
    /// again.)
    #[inline(always)]
    fn made(&self, n: crate::beats::Call) {
        self.called(n);
    }

    /// `checkSystem "whnf"` (`whnfImp`'s), after charging what was `spent`: the heartbeats or an interrupt may stop the
    /// reduction.
    fn check_whnf(_chk: &mut Checker<'_, Self>, _spent: Spent) -> R<()>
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
        crate::decline("maximum recursion depth has been reached")
    }

    /// What was done so far besides answering, and how much of it for what Meta's own caches keep: whoever comes there
    /// again does nothing. A kept `whnf_core` or `whnf` has the rest with it, for the hits that Meta works out again
    /// ([`Self::repeat`]). (`None`: a context where nothing of it happens.)
    #[inline(always)]
    fn effects(&self) -> Option<(Effects, Effects)> {
        None
    }

    /// Whether a trace is asked for that shows what's done inside a reduction, too.
    #[inline(always)]
    fn traces_anything(&self) -> bool {
        false
    }

    /// Does `effects` again: a kept reduction is used that Meta works out again.
    #[inline(always)]
    fn repeat(&mut self, _effects: Effects) {}

    /// Whether a custom `canUnfold?` predicate decides (`customCanUnfoldPredicate?`), under which
    /// Meta keeps no reduction.
    #[inline(always)]
    fn custom_can_unfold(&self) -> bool {
        false
    }

    /// Whether Meta keeps what a closed term reduces to in this context (`useWHNFCache`'s test of it).
    #[inline(always)]
    fn meta_keeps_whnf(&self) -> bool {
        true
    }

    /// spec 027 FR32: the state a reduction of a term with metavariables reads, as a key
    /// ([`crate::MCtx::reduction_generation`]); `None`: such reductions are not kept.
    #[inline(always)]
    fn reduction_generation(&self) -> Option<[u64; 3]> {
        None
    }

    /// The heartbeats counted so far on this thread (a kept reduction's computation's, charged
    /// again at each hit with [`Self::check_whnf`]).
    #[inline(always)]
    fn heartbeats(&self) -> u64 {
        0
    }

    /// Runs `k` so that nobody sees it did: what it takes, counts and spends is put back, and Meta's caches say
    /// nothing to it ([`Checker::recheck`]).
    fn aside<'a, T>(chk: &mut Checker<'a, Self>, k: impl FnOnce(&mut Checker<'a, Self>) -> T) -> T {
        k(chk)
    }

    /// Meta keeps in its own cache what a computation with `effects` found (`whnf` of a term without free variables): one
    /// around it doesn't have them again ([`Self::effects`]).
    #[inline(always)]
    fn meta_keeps(&mut self, _effects: Effects) {}

    /// How often the rules read what Meta's caches are not keyed by.
    #[inline(always)]
    fn unkeyed_reads(&self) -> UnkeyedReads {
        UnkeyedReads::default()
    }

    /// Counts the reads of a kept result that is used ([`UnkeyedReads::since`]).
    #[inline(always)]
    fn note_unkeyed(&self, _reads: u32) {}

    /// Fails for the free variable `e` when no local context declares it (Meta's `FVarId.getDecl`,
    /// spec 027 FR55).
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

    /// Meta's `whnf` cache entry for `e` under the current configuration (`cached?`), as the
    /// question found the cache; `None` when the context does not follow that cache. Asked for every term
    /// Meta's `useWHNFCache` keeps (no free variable, no expression metavariable) that the engine doesn't
    /// know, before it is reduced (spec 027 FR43).
    fn lean_whnf_cached(_chk: &mut Checker<'_, Self>, _e: ExprId) -> Option<ExprId> {
        None
    }

    /// Has Meta's `whnf` cache get `e ↦ r` under the current configuration (`cache
    /// useCache e r`), with the question's answer (spec 027 FR43): whether it does.
    fn lean_whnf_insert(_chk: &mut Checker<'_, Self>, _e: ExprId, _r: ExprId) -> bool {
        false
    }

    /// A reduction of the application `e`, whose head `whnf_core` left unchanged and is no
    /// `fun`: a recursor's or a quotient's rule, a matcher, an auxiliary definition, a delayed
    /// assignment. `None`: no such reduction. `in_whnf_core` is whether `whnfCore` asks, which counts an axiom at the
    /// head under `diagnostics` (`recordUnfoldAxiom`), or `reduceRecMatcher?`, which doesn't.
    #[inline(always)]
    fn reduce_app(
        _chk: &mut Checker<'_, Self>,
        _e: ExprId,
        _in_whnf_core: bool,
    ) -> R<Option<ExprId>> {
        Ok(None)
    }

    /// Whether [`Self::head_step`] has more for `_c` than [`Head::Other`]: whether it's a recursor or an auxiliary definition.
    #[inline(always)]
    fn takes_cases(_chk: &Checker<'_, Self>, _c: slean_term::NameId) -> bool {
        false
    }

    /// The same as [`Self::reduce_app`] in `whnfCore`, for an application of `c`, at the levels `_ls`, to `_n` arguments, which
    /// `_arg` makes ([`crate::unmade`]): the step alone, not what it comes to.
    #[inline(always)]
    fn head_step<'a>(
        _chk: &mut Checker<'a, Self>,
        _c: slean_term::NameId,
        _ls: slean_term::LevelsId,
        _n: usize,
        _arg: &mut dyn FnMut(&mut Checker<'a, Self>, usize) -> ExprId,
    ) -> R<Head> {
        Ok(Head::Other)
    }

    /// How `whnf` unfolds `e`, the weak head normal form of `whnf_core` that no natural number
    /// operation reduced: Meta's `unfoldDefinition?` (smart unfolding, which unfolds only when
    /// the marked matches of the `_sunfold` body reduce; a matcher, which delta never unfolds). By
    /// default, the definition at the head by its value.
    fn delta(chk: &mut Checker<'_, Self>, e: ExprId, _applied: bool) -> R<Delta> {
        let mut args = Vec::new();
        Ok(match chk.unfold_head_value(e, &mut args)? {
            Some(v) => Delta::To(chk.st.mk_apps(v, &args)),
            None => Delta::Stop,
        })
    }

    /// The structure `x` of a projection reduced the context's way before the projection is
    /// taken (Meta's `proj` setting: `whnfCore`, or `whnf` at most at `instances`
    /// transparency). `None`: [`Checker::whnf`].
    #[inline(always)]
    fn proj_struct(_chk: &mut Checker<'_, Self>, _x: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }
}

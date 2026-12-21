//! Port of `src/Lean/Meta/Tactic/Simp/{Main,Rewrite,Types}.lean` and the parts of
//! `src/Lean/Meta/AppBuilder.lean` they call (Lean v4.36.0, Copyright Microsoft Corporation,
//! Apache 2.0) on slean-term's arena: Step 4a's native `simp` (spec 027 FR27).
//!
//! The engine runs one `Simp.main` call on the question's terms: the simplification loop
//! (`simpLoop`: the cache, `maxSteps`, `pre`, `reduceStep`, `simpStep`, `post`), the default
//! congruence (`congrDefault`: `simpAppUsingCongr`), rewriting with the context's simp theorems
//! (`rewrite?`: `getMatchWithExtra` on Lean's discrimination trees, each candidate's telescope of
//! fresh metavariables, `isDefEq` with its left-hand side, `synthesizeArgs`) and the proofs Lean
//! builds (`mkEqTrans`, `mkCongrArg`, `mkCongrFun`, `mkCongr`, `congrArg`/`congrFun`/`congr`
//! prefixes). What it does not model it declines (the Obj engine then runs the whole call):
//! non-default methods, simprocs whose index matches, `@[congr]` theorems, automatically
//! generated congruence theorems, binders, `let`, projections, matchers, dischargers, `decide`,
//! `arith` and `ground`.

use crate::Checker;
use crate::synth::SynthHost;
use crate::{ArenaCtx, Config, Transparency, decline, inst};
use rustc_hash::FxHashMap;
use slean_kernel::R;
use slean_term::{ExprId, ExprView, LevelId, LevelView, NameId, Terms as _, TermsMut as _};

/// `Simp.Config`'s fields (`src/Init/MetaTypes.lean`).
#[derive(Clone, Copy, Debug)]
pub struct SimpConfig {
    /// `maxSteps`
    pub max_steps: u64,
    /// `maxDischargeDepth`
    pub max_discharge_depth: u64,
    /// `contextual`
    pub contextual: bool,
    /// `memoize`
    pub memoize: bool,
    /// `singlePass`
    pub single_pass: bool,
    /// `zeta`
    pub zeta: bool,
    /// `beta`
    pub beta: bool,
    /// `eta`
    pub eta: bool,
    /// `iota`
    pub iota: bool,
    /// `proj`
    pub proj: bool,
    /// `decide`
    pub decide: bool,
    /// `arith`
    pub arith: bool,
    /// `autoUnfold`
    pub auto_unfold: bool,
    /// `dsimp`
    pub dsimp: bool,
    /// `ground`
    pub ground: bool,
    /// `unfoldPartialApp`
    pub unfold_partial_app: bool,
    /// `zetaDelta`
    pub zeta_delta: bool,
    /// `index`
    pub index: bool,
    /// `implicitDefEqProofs`
    pub implicit_def_eq_proofs: bool,
    /// `zetaUnused`
    pub zeta_unused: bool,
    /// `zetaHave`
    pub zeta_have: bool,
    /// `letToHave`
    pub let_to_have: bool,
    /// `congrConsts`
    pub congr_consts: bool,
    /// `instances`
    pub instances: bool,
    /// `warnExponents`
    pub warn_exponents: bool,
}

/// A simp theorem the host gives (`SimpTheorem`), by its handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ThmRef(pub u32);

/// An `Origin`, by the host's handle (erased sets and `usedTheorems` are keyed by it), or with
/// [`LOCAL_ORIGIN`] set the engine's: a local hypothesis `simp +contextual` added (`.fvar x`,
/// [`Simp::local_origin_name`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OriginRef(pub u32);

/// The bit of an [`OriginRef`] the engine made: a local hypothesis's `.fvar` origin.
pub const LOCAL_ORIGIN: u32 = 1 << 31;

/// The `trace.Meta.Tactic.simp.*` classes a call traces (`isTracingEnabledFor`), whose events
/// the engine records ([`SimpHost::simp_trace`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct SimpTraces {
    /// `Meta.Tactic.simp.rewrite`
    pub rewrite: bool,
    /// `Meta.Tactic.simp.unify`
    pub unify: bool,
    /// `Meta.Tactic.simp.discharge`
    pub discharge: bool,
    /// `Meta.Tactic.simp.congr`
    pub congr: bool,
    /// `Meta.Tactic.simp.backwardDefEq`
    pub backward_defeq: bool,
    /// `Meta.Tactic.simp.heads`
    pub heads: bool,
    /// `Meta.Tactic.simp.ground`
    pub ground: bool,
    /// `congr.thm` (`mkCongrSimp?`'s choice of a constant's `congr_simp` theorem)
    pub congr_thm: bool,
}

/// A simp theorem as `ppSimpTheorem` prints it: its origin, priority and `:perm`.
#[derive(Clone, Copy, Debug)]
pub struct TracedThm {
    /// `thm.origin`
    pub origin: OriginRef,
    /// `thm.priority`
    pub priority: u64,
    /// `thm.perm`
    pub perm: bool,
}

impl TracedThm {
    fn of(thm: &SimpThm) -> TracedThm {
        TracedThm {
            origin: thm.origin,
            priority: thm.priority,
            perm: thm.perm,
        }
    }
}

/// The origin `synthesizeArgs` traces its failures with (`ppOrigin thmId`): a simp theorem's, or a
/// congruence theorem's `.decl c.theoremName`.
#[derive(Clone, Copy, Debug)]
pub enum TracedOrigin {
    /// A simp theorem's origin.
    Simp(OriginRef),
    /// `.decl n`
    Decl(NameId),
}

/// `mkCongrSimpForConst? n` ([`SimpHost::simp_congr_simp_const`]).
pub enum CongrConst {
    /// `n.congr_simp` on the current branch: its name and its recorded argument kinds
    /// (`congrKindsExt`, as `CongrArgKind` constructor indices; none recorded, none).
    Found(NameId, Vec<u8>),
    /// Lean would make it now (an environment change): the run declines for it.
    Realize,
    /// `none`: its reserved name's action threw or did not make it (`mkCongrSimpCore?` answers).
    Absent,
}

/// A Lean exception the engine throws where Lean's simp throws it ([`SimpHost::simp_throw`]).
#[derive(Clone, Copy, Debug)]
pub enum SimpThrow {
    /// `withIncRecDepth`'s `maxRecDepth` (a runtime exception).
    MaxRecDepth,
    /// ``throwError "`simp` failed: maximum number of steps exceeded"``
    MaxSteps,
    /// `checkSystem place`'s `throwMaxHeartbeat` (a runtime exception): the elaboration's
    /// `maxHeartbeats` reached at `place` (`simp`, `Lean.Meta.acLt`).
    MaxHeartbeats(&'static str),
}

/// `discharge?'`'s outcome (`DischargeResult`), which its trace node's message prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DischargeOutcome {
    /// `.proved`
    Proved,
    /// `.notProved`
    NotProved,
    /// `.maxDepth`
    MaxDepth,
    /// `.failedAssign`
    FailedAssign,
}

/// One trace message of the native simp, its terms instantiated when it was recorded (Lean's
/// message keeps the metavariable context of that moment).
#[derive(Clone, Copy, Debug)]
pub enum SimpTrace {
    /// `trace[Meta.Tactic.simp.rewrite] "{← ppSimpTheorem thm}:{indentExpr e}\n==>{indentExpr rhs}"`
    Rewrite {
        /// The theorem.
        thm: TracedThm,
        /// The term rewritten.
        e: ExprId,
        /// Its rewrite.
        rhs: ExprId,
    },
    /// `trace[Meta.Tactic.simp.rewrite] "{← ppSimpTheorem thm}, perm rejected {e} ==> {rhs}"`
    PermRejected {
        /// The theorem.
        thm: TracedThm,
        /// The term.
        e: ExprId,
        /// The rewrite rejected.
        rhs: ExprId,
    },
    /// `trace[Meta.Tactic.simp.rewrite] "{← ppSimpTheorem thm}, has unassigned metavariables after
    /// unification"`
    UnassignedProof {
        /// The theorem.
        thm: TracedThm,
    },
    /// `trace[Meta.Tactic.simp.rewrite] "{← ppSimpTheorem thm}, resulting expression has unassigned
    /// metavariables"`
    UnassignedResult {
        /// The theorem.
        thm: TracedThm,
    },
    /// `trace[Meta.Tactic.simp.rewrite] "unfold {.ofConst e.getAppFn}, {e} ==> {e'}"`
    Unfold {
        /// `e.getAppFn`, a constant.
        f: ExprId,
        /// The term unfolded.
        e: ExprId,
        /// Its unfolding.
        e2: ExprId,
    },
    /// `trace[Meta.Tactic.simp.unify] "{← ppSimpTheorem thm}, failed to unify{indentExpr lhs}\nwith{indentExpr e}"`
    Unify {
        /// The theorem.
        thm: TracedThm,
        /// Its left-hand side.
        lhs: ExprId,
        /// The term.
        e: ExprId,
    },
    /// `trace[Meta.Tactic.simp.discharge] "{← ppOrigin thmId}, failed to assign
    /// instance{indentExpr type}\nsynthesized value{indentExpr val}\nis not definitionally equal
    /// to{indentExpr x}"`
    InstanceNotDefEq {
        /// The theorem's origin.
        origin: TracedOrigin,
        /// The instance's type.
        ty: ExprId,
        /// The instance synthesized.
        val: ExprId,
        /// The argument.
        x: ExprId,
    },
    /// `trace[Meta.Tactic.simp.discharge] "{← ppOrigin thmId}, failed to synthesize
    /// instance{indentExpr type}"`
    InstanceFailed {
        /// The theorem's origin.
        origin: TracedOrigin,
        /// The instance's type.
        ty: ExprId,
    },
    /// The start of `discharge?'`'s `withTraceNode `Meta.Tactic.simp.discharge`: the messages up to
    /// the matching [`SimpTrace::DischargeExit`] are its children.
    DischargeEnter,
    /// The end of a `discharge?'` node: its message's origin, hypothesis type (as it is then) and
    /// outcome.
    DischargeExit {
        /// The theorem's origin.
        origin: TracedOrigin,
        /// The hypothesis's type.
        ty: ExprId,
        /// The outcome.
        outcome: DischargeOutcome,
    },
    /// `trace[Meta.Tactic.simp.discharge] "Discharging with rfl: {e}"`
    DischargeRfl {
        /// The equation, under the hypothesis's binders.
        e: ExprId,
    },
    /// `trace[Meta.Tactic.simp.backwardDefEq] "used `[backward_defeq]` theorem
    /// {← ppOrigin thm.origin} to rewrite{indentExpr e}"`
    BackwardDefEq {
        /// The theorem's origin.
        origin: OriginRef,
        /// The term rewritten.
        e: ExprId,
    },
    /// `trace[Meta.Tactic.simp.ground] "unfolded, {e} => {result.expr}"`
    GroundUnfolded {
        /// The term.
        e: ExprId,
        /// Its rewrite by an equation theorem.
        r: ExprId,
    },
    /// `trace[Meta.Tactic.simp.ground] "delta, {e} => {eNew}"`
    GroundDelta {
        /// The term.
        e: ExprId,
        /// Its unfolding.
        e2: ExprId,
    },
    /// `trace[congr.thm] "used global `{thm.proof.getAppFn}`"`
    CongrThmGlobal {
        /// The theorem's constant, at the function's universe levels.
        thm: ExprId,
    },
    /// `trace[congr.thm] "argKind mismatch while generating congr_simp theorem for `{declName}`"`
    CongrThmArgKinds {
        /// The function's constant.
        decl: NameId,
    },
    /// `trace[Meta.Tactic.simp.heads] "{repr e.toHeadIndex}"`
    Heads {
        /// The term visited.
        e: ExprId,
    },
    /// `trace[Meta.Tactic.simp.congr] "processCongrHypothesis {c.theoremName} failed {hType}"`
    CongrHypothesisFailed {
        /// The congruence theorem.
        name: NameId,
        /// The hypothesis's type.
        h_ty: ExprId,
    },
    /// `trace[Meta.Tactic.simp.congr] "{c.theoremName} not modified"`
    CongrNotModified {
        /// The congruence theorem.
        name: NameId,
    },
    /// `trace[Meta.Tactic.simp.congr] "{c.theoremName} synthesizeArgs failed"`
    CongrSynthesizeArgsFailed {
        /// The congruence theorem.
        name: NameId,
    },
    /// `trace[Meta.Tactic.simp.congr] "{c.theoremName} has unassigned metavariables"`
    CongrUnassigned {
        /// The congruence theorem.
        name: NameId,
    },
    /// `trace[Meta.Tactic.simp.congr] "failed to synthesize instance{indentExpr clsNew}"`
    CongrInstanceFailed {
        /// The instance's type.
        cls: ExprId,
    },
}

/// A candidate of a discrimination tree: the host's theorem, or a local hypothesis's theorem the
/// engine added (its index among [`Simp`]'s).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimpCand {
    /// The host's theorem.
    Thm(ThmRef),
    /// The engine's local hypothesis theorem.
    Local(u32),
}

/// What the engine reads of a `SimpTheorem`.
#[derive(Clone, Debug)]
pub struct SimpThm {
    /// The theorem (its `proof` decoded when it is tried: [`SimpHost::simp_thm_proof`]).
    pub thm: ThmRef,
    /// `levelParams`
    pub level_params: Vec<NameId>,
    /// `priority`
    pub priority: u64,
    /// `perm`
    pub perm: bool,
    /// `rfl`
    pub rfl: bool,
    /// `backwardRfl` (v4.36's `[backward_defeq]` theorems)
    pub backward_rfl: bool,
    /// `origin`
    pub origin: OriginRef,
    /// The `proof` of a theorem made outside the context's sets (a local hypothesis's, a
    /// matcher's equation theorem): `thm` is then not the host's handle.
    pub proof: Option<ExprId>,
}

mod aclt;
mod congr_core;
mod contextual;
mod have_telescope;
mod let_to_have;
pub mod simproc;

/// The heartbeats a step of the engine charges (each `checkSystem "simp"` point of a
/// `simpLoop`, a `dsimp` visit or a congruence argument; a candidate theorem charges through the
/// unifier's own steps): what the Obj port of Lean's `simp` allocates per step, about 90
/// (`simp [Nat.add_comm]` on `a + b = b + a`: 2,400 heartbeats over 29 steps; on three
/// variables, 6,600 over 67). Stock Lean allocates about four times as much.
const STEP_HEARTBEATS: u64 = 90;

/// `mkLambdaFVars xs e` as Meta's `simp` makes it: `elimMVarDeps xs e` first, a metavariable
/// with one of `xs` in its local context (one a closure made under the engine's binders, or
/// the engine's own) replaced by a new one applied to them, then `mkBinding`
/// ([`crate::synth::mk_lambda_fvars`], whose own `elimMVarDeps` relies on type class
/// resolution making none such).
pub(crate) fn mk_lambda_fvars<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
    eta_reduce: bool,
) -> R<ExprId> {
    let e = crate::assign::elim_mvar_deps(chk, xs, e)?;
    crate::synth::mk_lambda_fvars(chk, xs, e, eta_reduce)
}

/// `mkForallFVars xs e` likewise ([`mk_lambda_fvars`]).
pub(crate) fn mk_forall_fvars<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    let e = crate::assign::elim_mvar_deps(chk, xs, e)?;
    crate::synth::mk_forall_fvars(chk, xs, e)
}

/// Lean's side of a `simp` call: the context's simp theorems, unfolding sets, congruence
/// theorems and simprocs, the state's records.
pub trait SimpHost: SynthHost + crate::simp_arith::ArithHost {
    /// `checkSystem place` (`simp`, `Lean.Meta.acLt`), once the step's `heartbeats` are charged
    /// (the engine's steps allocate no Lean objects): past the elaboration's heartbeat budget,
    /// Lean's exception ([`SimpThrow::MaxHeartbeats`]).
    fn simp_check_system(
        chk: &mut Checker<'_, Self>,
        heartbeats: u64,
        place: &'static str,
    ) -> R<()>;

    /// The number of `SimpTheorems` in the context's array (`ctx.simpTheorems`).
    fn simp_tree_count(chk: &mut Checker<'_, Self>) -> usize;

    /// `getMatchWithExtra` on tree `i`'s `post` (or `pre`) discrimination tree, at the simp
    /// index configuration, with `overlay`'s paths inserted into it (the local hypotheses
    /// `simp +contextual` added): each candidate and its number of extra arguments, in Lean's
    /// order.
    fn simp_candidates(
        chk: &mut Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
        overlay: Option<&crate::discr::Overlay>,
    ) -> R<Vec<(SimpCand, u32)>>;

    /// `getMatchLiberal` on tree `i`'s `post` (or `pre`) discrimination tree (`index := false`),
    /// at the simp index configuration, with `overlay`'s paths: the candidates, in Lean's order,
    /// and the number of `e`'s arguments.
    fn simp_candidates_liberal(
        chk: &mut Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
        overlay: Option<&crate::discr::Overlay>,
    ) -> R<(Vec<SimpCand>, u32)>;

    /// `recordTheoremWithBadKeys thm` of the host's theorem `t`, under `diagnostics`.
    fn simp_record_bad_keys(chk: &mut Checker<'_, Self>, t: ThmRef);

    /// A candidate's data.
    fn simp_thm(chk: &mut Checker<'_, Self>, t: ThmRef) -> R<SimpThm>;
    /// The theorem's `proof`, decoded.
    fn simp_thm_proof(chk: &mut Checker<'_, Self>, t: ThmRef) -> R<ExprId>;
    /// Runs `f`, whose first `unfoldDefinition?` ignores the transparency
    /// (`unfoldDefinitionAny?`).
    fn with_ignore_transparency<T>(
        chk: &mut Checker<'_, Self>,
        f: impl FnOnce(&mut Checker<'_, Self>) -> T,
    ) -> T;
    /// `backward.whnf.reducibleClassField`
    fn reducible_class_field(chk: &mut Checker<'_, Self>) -> bool;
    /// `recordSimpTheorem (.decl n)`
    fn simp_record_decl(chk: &mut Checker<'_, Self>, n: NameId);
    /// `trySynthInstance ty` at the call's own local context: the instance, or none (a failure or
    /// a stuck search).
    fn simp_synth_instance(chk: &mut Checker<'_, Self>, ty: ExprId) -> R<Option<ExprId>>;
    /// `tactic.skipAssignedInstances`
    fn simp_skip_assigned_instances(chk: &mut Checker<'_, Self>) -> bool;
    /// `backward.defeqAttrib.useBackward`: `dsimp` rewrites with `[backward_defeq]` theorems too.
    fn simp_use_backward_defeq(chk: &mut Checker<'_, Self>) -> bool;

    /// Whether tree `i`'s erased set holds `o`.
    fn simp_erased(chk: &mut Checker<'_, Self>, i: usize, o: OriginRef) -> bool;

    /// `ctx.isDeclToUnfold n`.
    fn simp_decl_to_unfold(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `thms.isLetDeclToUnfold x` (any tree's).
    fn simp_let_decl_to_unfold(chk: &mut Checker<'_, Self>, x: ExprId) -> bool;

    /// `(← getSimpCongrTheorems).get n`: the `@[congr]` theorems for `n`, in their order.
    fn simp_congr_theorems(chk: &mut Checker<'_, Self>, n: NameId) -> Vec<CongrThm>;

    /// `mkCongrSimpForConst? n` ([`CongrConst`]).
    fn simp_congr_simp_const(chk: &mut Checker<'_, Self>, n: NameId) -> CongrConst;

    /// `intro1`'s binder name in a tactic's context (`mkFreshBinderNameForTactic`): under
    /// `tactic.hygienic`, `mkFreshUserName` takes Core's next macro scope.
    fn simp_take_macro_scope(chk: &mut Checker<'_, Self>);

    /// The number of `Simprocs` in the context's array, none when the `simprocs` option is off.
    fn simproc_array_count(chk: &mut Checker<'_, Self>) -> usize;

    /// `getMatchWithExtra` on array element `j`'s `pre` (or `post`) discrimination tree (at the
    /// configuration the caller sets): each candidate, in Lean's order.
    fn simproc_candidates(
        chk: &mut Checker<'_, Self>,
        j: usize,
        pre: bool,
        e: ExprId,
    ) -> R<Vec<simproc::SimprocCand>>;

    /// `recordSimpTheorem (.decl declName post)`
    fn simp_record_simproc(chk: &mut Checker<'_, Self>, n: NameId, post: bool);

    /// `recordSimpTheorem o`
    fn simp_record(chk: &mut Checker<'_, Self>, o: OriginRef);

    /// `recordTriedSimpTheorem o`, under `diagnostics` ([`Simp::diag`]).
    fn simp_record_tried(chk: &mut Checker<'_, Self>, o: OriginRef);

    /// The trace message `ev`, of a class [`Simp::traces`] turns on.
    fn simp_trace(chk: &mut Checker<'_, Self>, ev: SimpTrace);

    /// The binder name `n` of the telescope metavariable `m`, for the messages that print it.
    fn simp_trace_mvar_name(chk: &mut Checker<'_, Self>, m: ExprId, n: NameId);

    /// The Lean exception code of Lean's threw ([`crate::throw_lean`]) caught by a `try … catch`
    /// of Lean's simp: the host forgets it.
    fn simp_thrown_caught(chk: &mut Checker<'_, Self>);

    /// The Lean exception `what`, made and kept by the host, as [`crate::throw_lean`]'s error.
    fn simp_throw(chk: &mut Checker<'_, Self>, what: SimpThrow) -> Box<slean_kernel::KernelError>;

    /// `simpGround e` (`ground := true`) run by Lean in the context `ctx`: its step (`seval`'s
    /// `simp`, the engine's again), its effects left in Lean's state. `None`: the term cannot be
    /// handed over (the call declines).
    fn simp_ground(chk: &mut Checker<'_, Self>, e: ExprId, ctx: CallCtx) -> R<Option<Step>>;

    /// `withDefault <| getEqnsFor? n`'s equation theorems as `sevalGround` tries them (`.decl
    /// eqn`, the constant as its proof, `rfl` by `isRflTheorem`); a decline where Lean would make
    /// them (the run is run again once they are).
    fn simp_ground_eqns(chk: &mut Checker<'_, Self>, n: NameId) -> R<Option<Vec<SimpThm>>>;

    /// `recordCongrTheorem n`, under `diagnostics` ([`Simp::diag`]).
    fn simp_record_congr(chk: &mut Checker<'_, Self>, n: NameId);

    /// `recordSimpTheorem (.fvar x)` for a `let` variable of the question's the call unfolds.
    fn simp_record_fvar(chk: &mut Checker<'_, Self>, x: ExprId);

    /// `(← Match.getEquationsFor n).eqnNames` when the environment has them (the splitter
    /// realized on this branch), each as `simpMatchCore` makes its theorem: `.decl eqn`, the
    /// constant as its proof, `rfl`/`backwardRfl` by `isRflTheorem`/`isBackwardRflTheorem`.
    /// `None`: `getEquationsFor` would make them (an environment change), or those read no
    /// `[defeq]` attribute (`backward.dsimp.useDefEqAttr` off).
    fn simp_match_eqns(chk: &mut Checker<'_, Self>, n: NameId) -> Option<Vec<SimpThm>>;

    /// The question's declaration index (`LocalDecl.index`) of the foreign free variable `x`.
    fn simp_fvar_index(chk: &mut Checker<'_, Self>, x: slean_term::FVarId) -> Option<u64>;

    /// What Lean's code the closures ran wrote into the call's `Simp.State` since the last call
    /// ([`Imported`]), if anything.
    fn simp_imported(chk: &mut Checker<'_, Self>) -> Option<Imported>;

    /// What [`SimpHost::simp_cache_mark`] saves.
    type CacheMark;

    /// The cache of the `Simp.State` Lean's code the closures run in shares with the engine, to
    /// be put back with [`SimpHost::simp_cache_restore`].
    fn simp_cache_mark(chk: &mut Checker<'_, Self>) -> Self::CacheMark;

    /// `withPreservedCache`'s restore: that cache as it was at `mark`, and what the closures
    /// added there since dropped for the engine too.
    fn simp_cache_restore(chk: &mut Checker<'_, Self>, mark: Self::CacheMark);

    /// What [`SimpHost::simp_used_mark`] saves.
    type UsedMark;

    /// The state's `usedTheorems`: the engine's records and those Lean's code it ran made (a
    /// closure's, a nested call's), to be put back with [`SimpHost::simp_used_rollback`].
    fn simp_used_mark(chk: &mut Checker<'_, Self>) -> Self::UsedMark;

    /// `usedTheorems` as it was at `mark` (a discharger that failed records nothing, the code of
    /// Lean's it ran included: `discharge?'`'s `modify fun s => { s with usedTheorems }`).
    fn simp_used_rollback(chk: &mut Checker<'_, Self>, mark: Self::UsedMark);

    /// The `simp` state's `congrCache` entry for `f`: `mkCongrSimp?` caches its `none`.
    fn simp_congr_cache_none(chk: &mut Checker<'_, Self>, f: ExprId);

    /// `smartUnfolding` and whether `n` has a `_sunfold` declaration.
    fn simp_smart_unfolding(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `isIrreducible n`: whether `n`'s reducibility status is `@[irreducible]`.
    fn simp_is_irreducible(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// The simproc `n`, one the engine does not implement, run by Lean on `e` (`SimprocEntry.try`
    /// with its extra arguments removed) in the context `ctx`: its step, its effects left in
    /// Lean's state. `None`: the term or the step cannot be handed over (the call declines).
    fn simp_foreign_simproc(
        chk: &mut Checker<'_, Self>,
        n: NameId,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Step>>;

    /// `ctx.simpTheorems.isErased (.decl n)`: whether a theorem set of the call erases `n`.
    fn simp_decl_erased(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `hasSmartUnfoldingDecl env n`: whether `n` has a `_sunfold` declaration.
    fn simp_has_smart_unfolding_decl(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `withSimpMetaConfig <| reduceMatcher? e` run by Lean: `Some(Some(e'))` where it reduces
    /// (`.reduced e'`), `Some(None)` otherwise, `None` where it cannot be handed over (the call
    /// declines).
    fn simp_reduce_matcher(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<Option<ExprId>>>;

    /// `isSubobjectField? env s field`: whether `field` is a subobject field of the structure `s`.
    fn simp_is_subobject_field(chk: &mut Checker<'_, Self>, s: NameId, field: NameId) -> bool;

    /// `dischargeUsingAssumption? e`, then `dischargeEqnThmHypothesis? e` (Simp/Rewrite.lean), run
    /// by Lean on an equation theorem's hypothesis `e` in the context `ctx`: `Some(Some(proof))`,
    /// `Some(None)` where neither discharges it, `None` where it cannot be handed over (the call
    /// declines).
    fn simp_discharge_eqn_thm_hypothesis(
        chk: &mut Checker<'_, Self>,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Option<ExprId>>>;

    /// `Expr.resolveBinderNameHint e` (Lean/Meta/BinderNameHint.lean) run by Lean, whose fresh
    /// user names take its macro scopes: the term, its effects left in Lean's state. `None`: the
    /// term cannot be handed over (the call declines).
    fn simp_resolve_binder_name_hint(chk: &mut Checker<'_, Self>, e: ExprId) -> R<Option<ExprId>>;

    /// `pre e` (`post e` when `post`) of methods that are not the default ones
    /// ([`Simp::custom_methods`]), run by Lean in the context `ctx`: its step, its effects left in
    /// Lean's state. `None`: the term or the step cannot be handed over (the call declines).
    fn simp_methods_step(
        chk: &mut Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Step>>;

    /// `dpre e` (`dpost e` when `post`) of such methods, likewise.
    fn simp_methods_dstep(
        chk: &mut Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<DStep>>;

    /// `discharge? e` of methods whose discharger is not `dischargeDefault?`
    /// ([`Simp::default_discharge`] off), likewise: the proof it found, if any.
    fn simp_methods_discharge(
        chk: &mut Checker<'_, Self>,
        e: ExprId,
        ctx: CallCtx,
    ) -> R<Option<Option<ExprId>>>;

    /// The caller's recursion depth and the context's limit (`currRecDepth`, `maxRecDepth`).
    fn simp_rec_depth(chk: &mut Checker<'_, Self>) -> (u64, u64);

    /// `LocalDecl.isImplementationDetail` of the free variable `x`.
    fn is_implementation_detail_fvar(chk: &mut Checker<'_, Self>, x: ExprId) -> bool;

    /// Whether `c` is a class's constructor (`getClassSubobjectMask?`).
    fn is_class_constructor(chk: &mut Checker<'_, Self>, c: NameId) -> bool;
}

/// `Simp.Result`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Res {
    /// `expr`
    pub expr: ExprId,
    /// `proof?`
    pub proof: Option<ExprId>,
    /// `cache`
    pub cache: bool,
}

impl Res {
    fn of(e: ExprId) -> Res {
        Res {
            expr: e,
            proof: None,
            cache: true,
        }
    }
}

/// The `Simp.Context` a call into Lean sees where the engine has moved it: `parent?`
/// (`withParent`), `dischargeDepth` (`withIncDischargeDepth`), `inDSimp` (`withInDSimp`) and the
/// hypotheses `withNewLemmas` added to its theorems.
#[derive(Clone, Debug)]
pub struct CallCtx {
    /// `parent?`
    pub parent: Option<ExprId>,
    /// `dischargeDepth`
    pub discharge_depth: u32,
    /// `inDSimp`
    pub in_dsimp: bool,
    /// The proofs `withNewLemmas` added (`addTheorem (.fvar x) x`), outermost first.
    pub new_lemmas: std::rc::Rc<[ExprId]>,
    /// The state's `numSteps`, which Lean's code the call runs counts on from.
    pub num_steps: u64,
}

/// What Lean's code a closure ran wrote into the `Simp.State` the engine shares with it
/// ([`SimpHost::simp_imported`]): the cache entries the calls answered there added, and
/// `numSteps`.
#[derive(Default)]
pub struct Imported {
    /// `(e, r)` entries (`Simp.State.cache`), in the order they were added.
    pub cache: Vec<(ExprId, Res)>,
    /// `numSteps` after the closure.
    pub num_steps: Option<u64>,
}

/// `Simp.Step`: a pre or post step's answer (`.done` comes from simprocs and `simpUsingDecide`).
#[derive(Clone, Copy, Debug)]
pub enum Step {
    /// `.visit r`: `r`'s term simplified again.
    Visit(Res),
    /// `.done r`
    Done(Res),
    /// `.continue r?`: the next step on `r?`'s term.
    Continue(Option<Res>),
}

/// A `@[congr]` theorem (`SimpCongrTheorem`): its name and its hypotheses' positions among its
/// arguments.
#[derive(Clone, Debug)]
pub struct CongrThm {
    /// `theoremName`
    pub name: NameId,
    /// `hypothesesPos`
    pub hypotheses_pos: Vec<u32>,
}

/// One `simp` call's state (`Simp.State`) and context.
pub struct Simp {
    /// The call's configuration.
    pub cfg: SimpConfig,
    /// `ctx.metaConfig` (`withSimpMetaConfig`).
    pub meta_cfg: Config,
    /// `ctx.indexConfig` (`withSimpIndexConfig`).
    pub index_cfg: Config,
    /// `Simp.State.cache`, keyed by [`eqv_key`] (an `SExprMap`: `BEq Expr` is `Expr.eqv`).
    pub cache: FxHashMap<ExprId, Res>,
    /// The cache's keys in insertion order.
    pub cache_order: Vec<ExprId>,
    /// `numSteps`
    pub num_steps: u64,
    /// `Simp.State.dsimpCache`: each term the call's `dsimp`s visited, and its result.
    dsimp_cache: FxHashMap<ExprId, ExprId>,
    /// The caches the running `dsimp`s work on (`withInDSimpWithCache`), the innermost last.
    dsimp_work: Vec<FxHashMap<ExprId, ExprId>>,
    /// The theorems of the local hypotheses `simp +contextual` added (`withNewLemmas`) and their
    /// keys, in the order they were added; those of the binders the engine is under.
    local_thms: Vec<(Vec<crate::discr::Key>, SimpThm)>,
    /// The proofs whose theorems are among [`Simp::local_thms`] (`withNewLemmas`' `xs`), in order.
    local_hyps: Vec<ExprId>,
    /// Those theorems' paths in the first tree's `post` side.
    overlay: crate::discr::Overlay,
    /// The index of each local origin's variable's name in Meta's generator (none for a variable
    /// that takes none), and the variable.
    local_origins: Vec<(Option<u64>, ExprId)>,

    /// The methods' discharger is `dischargeDefault?` (another one is Lean's to run,
    /// [`SimpHost::simp_methods_discharge`]).
    pub default_discharge: bool,
    /// `Methods.wellBehavedDischarge`: without it, `withNewLemmas` starts a fresh cache.
    pub well_behaved_discharge: bool,
    /// The methods are not the default ones (`mkMethods`): their `pre`, `post`, `dpre` and
    /// `dpost` are Lean's to run ([`SimpHost::simp_methods_step`]).
    pub custom_methods: bool,
    /// `diagnostics`: the theorems tried and the congruence theorems tried are recorded
    /// (`recordTriedSimpTheorem`, `recordCongrTheorem`, [`SimpHost::simp_record_tried`]).
    pub diag: bool,
    /// The trace classes the call traces ([`SimpHost::simp_trace`]).
    pub traces: SimpTraces,
    /// The methods are `mkSEvalMethods`' (the ground evaluator `seval` runs): `pre` without
    /// `simpUsingDecide`, `post` ending with `sevalGround`, `dischargeGround`.
    pub seval: bool,
    /// `currRecDepth` of the call, and the most.
    depth: u64,
    max_depth: u64,
    /// `dischargeDepth`: the discharger calls this one is nested in (`withIncDischargeDepth`).
    discharge_depth: u32,
    /// `parent?`: the term whose arguments (`simpAppUsingCongr`) or body (`simpLambda`) are
    /// being simplified (`withParent`), which `simpArith` reads.
    parent: Option<ExprId>,
    /// `inDSimp` of the call's context (a call made where `withInDSimp` holds: Lean's simprocs
    /// then see `dsimp` mode throughout).
    in_dsimp_ctx: bool,
    /// `congrCache`'s theorems `mkCongrSimpCore?` made, per function.
    auto_congr: FxHashMap<ExprId, Option<std::rc::Rc<congr_core::AutoCongr>>>,
    /// The functions whose constant's `congr_simp` theorem `mkCongrSimp?` has considered, which
    /// it traces once (`congrCache`).
    congr_consts: rustc_hash::FxHashSet<ExprId>,
}

impl Simp {
    /// The context a call of the methods sees ([`CallCtx`]). Under hypotheses `withNewLemmas`
    /// added it declines: the context's simp theorems would carry them.
    fn call_ctx(&self, in_dsimp: bool) -> CallCtx {
        CallCtx {
            parent: self.parent,
            discharge_depth: self.discharge_depth,
            in_dsimp: in_dsimp || self.in_dsimp_ctx,
            new_lemmas: self.local_hyps.as_slice().into(),
            num_steps: self.num_steps,
        }
    }

    /// Takes in what Lean's code a closure ran wrote into the shared `Simp.State` ([`Imported`]):
    /// a later visit of a term a call answered there finds its entry, as in Lean's one state.
    fn import<C: SimpHost>(&mut self, chk: &mut Checker<'_, C>, imp: Imported) {
        if self.cfg.memoize {
            for (e, r) in imp.cache {
                let k = eqv_key(chk, e);
                if self.cache.insert(k, r).is_none() {
                    self.cache_order.push(e);
                }
            }
        }
        if let Some(n) = imp.num_steps {
            self.num_steps = n;
        }
    }

    /// The call's `Simp.Context` where its caller had moved it ([`CallCtx`]'s fields: a call
    /// Lean's code makes inside another, a discharger's own `simp` under `withIncDischargeDepth`):
    /// the run starts from its `dischargeDepth`, `parent?` and `inDSimp`.
    pub fn enter(&mut self, discharge_depth: u32, parent: Option<ExprId>, in_dsimp: bool) {
        self.discharge_depth = discharge_depth;
        self.parent = parent;
        self.in_dsimp_ctx = in_dsimp;
    }

    /// The index in Meta's name generator of the name of the variable whose theorem has the local
    /// origin `o` (`.fvar x`), when it has one.
    pub fn local_origin_name(&self, o: OriginRef) -> Option<u64> {
        let k = (o.0 & !LOCAL_ORIGIN) as usize;
        self.local_origins.get(k).and_then(|&(n, _)| n)
    }

    /// The variable whose theorem has the local origin `o` (`.fvar x`).
    pub fn local_origin_fvar(&self, o: OriginRef) -> Option<ExprId> {
        let k = (o.0 & !LOCAL_ORIGIN) as usize;
        self.local_origins.get(k).map(|&(_, x)| x)
    }

    /// The entries the call's `dsimp`s added to `Simp.State.dsimpCache`.
    pub fn dsimp_cached(&self) -> Vec<(ExprId, ExprId)> {
        self.dsimp_cache.iter().map(|(&k, &v)| (k, v)).collect()
    }

    /// A call with `cfg`, its metavariable and index configurations, and the state's step count.
    pub fn new(cfg: SimpConfig, meta_cfg: Config, index_cfg: Config, num_steps: u64) -> Simp {
        Simp {
            cfg,
            meta_cfg,
            index_cfg,
            cache: FxHashMap::default(),
            cache_order: Vec::new(),
            num_steps,
            dsimp_cache: FxHashMap::default(),
            dsimp_work: Vec::new(),
            local_thms: Vec::new(),
            local_hyps: Vec::new(),
            overlay: crate::discr::Overlay::default(),
            local_origins: Vec::new(),

            default_discharge: true,
            well_behaved_discharge: true,
            custom_methods: false,
            diag: false,
            traces: SimpTraces::default(),
            seval: false,
            depth: 0,
            max_depth: u64::MAX,
            discharge_depth: 0,
            parent: None,
            in_dsimp_ctx: false,
            auto_congr: FxHashMap::default(),
            congr_consts: rustc_hash::FxHashSet::default(),
        }
    }
}

fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: &'static str) -> NameId {
    C::static_name(chk, dotted)
}

/// `withIncRecDepth`: the call's depth, from the caller's (`currRecDepth`), throwing Lean's
/// exception at the context's `maxRecDepth` (`0`: no limit).
fn with_inc_rec_depth<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    f: impl FnOnce(&mut Checker<'_, C>, &mut Simp) -> R<T>,
) -> R<T> {
    if s.max_depth == u64::MAX {
        let (curr, max) = C::simp_rec_depth(chk);
        s.depth = curr;
        s.max_depth = if max == 0 { u64::MAX - 1 } else { max };
    }
    if s.depth == s.max_depth {
        return Err(C::simp_throw(chk, SimpThrow::MaxRecDepth));
    }
    s.depth += 1;
    let r = f(chk, s);
    s.depth -= 1;
    r
}

/// Runs `f` with Meta's configuration `cfg`.
fn with_cfg<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    cfg: Config,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    C::with_config(chk, cfg, f)
}

/// `withSimpMetaConfig`
fn with_meta_cfg<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    f: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    with_cfg(chk, s.meta_cfg, f)
}

// -------------------------------------------------------------------------------------------------
// AppBuilder (`src/Lean/Meta/AppBuilder.lean`)

fn spine<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> (ExprId, crate::SpineArgs) {
    crate::app_spine_small(&chk.st, e)
}

/// `e.isAppOfArity c n`
fn is_app_of_arity<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: &'static str,
    n: usize,
) -> bool {
    let (f, nargs) = crate::app_head_arity(&chk.st, e);
    if nargs != n {
        return false;
    }
    let ExprView::Const(k, _) = chk.st.expr_view(f) else {
        return false;
    };
    k == name(chk, c)
}

/// `e.isAppOf c`
fn is_app_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, c: &'static str) -> bool {
    let f = chk.st.app_head(e);
    let ExprView::Const(k, _) = chk.st.expr_view(f) else {
        return false;
    };
    k == name(chk, c)
}

/// `e.eq?`: `@Eq α a b`'s `(α, a, b)`.
fn eq_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<(ExprId, ExprId, ExprId)> {
    if !is_app_of_arity(chk, e, "Eq", 3) {
        return None;
    }
    let (_, a) = spine(chk, e);
    Some((a[0], a[1], a[2]))
}

/// `e.arrow?`: a non-dependent function type's domain and codomain.
fn arrow_q<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<(ExprId, ExprId)> {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, d, b, _) => {
            if crate::assign::has_loose_bvar(chk, b, 0) {
                None
            } else {
                Some((d, crate::assign::lower_loose_bvars(chk, b)))
            }
        }
        _ => None,
    }
}

fn mk_const<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: &'static str, ls: &[LevelId]) -> ExprId {
    let n = name(chk, c);
    let ls = chk.st.intern_levels(ls);
    chk.st.mk_const(n, ls)
}

/// `inferType` then `whnfD` (AppBuilder's `infer`).
fn infer_whnf_d<C: SimpHost>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    let ty = crate::infer::infer_type(chk, h)?;
    crate::funinfo::default_whnf(chk, ty)
}

/// `mkAppM c xs` (Lean/Meta/AppBuilder.lean) under `withNewMCtxDepth`: the constant at fresh
/// universe metavariables (`mkFun`), a metavariable for each implicit binder (`mkAppMArgs`: a
/// synthetic one for an instance binder), each explicit argument's type unified with its binder's
/// at least at default transparency (`withAtLeastTransparency .default (isDefEq d xType)`: simp's
/// reducible transparency would not unfold the definitions an assignment's type check meets), the
/// type reduced by `whnfD` past its binders; then `mkAppMFinal`
/// (instance arguments, which `synthAppInstances` resolves, are declined).
fn mk_app_m<C: SimpHost>(chk: &mut Checker<'_, C>, c: &'static str, xs: &[ExprId]) -> R<ExprId> {
    let n = name(chk, c);
    let Some(info) = chk.find_or_load_const(n) else {
        return decline("mkAppM: an unknown constant");
    };
    let nlv = info.cval().level_params.len();
    crate::with_new_mctx_depth(chk, |chk| {
        let us: Vec<LevelId> = (0..nlv)
            .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
            .collect();
        let ls = chk.st.intern_levels(&us);
        let f = chk.st.mk_const(n, ls);
        let mut ty = crate::infer::infer_type(chk, f)?;
        let mut args: Vec<ExprId> = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < xs.len() {
            match chk.st.expr_view(ty) {
                ExprView::Pi(_, d, b, bi) => {
                    let d = chk.instantiate_rev(d, &args[j..]);
                    match bi {
                        slean_term::BinderInfo::Default => {
                            let x = xs[i];
                            let xt = crate::infer::infer_type(chk, x)?;
                            // `withAtLeastTransparency .default (isDefEq d xType)`.
                            let mut cfg = chk.ctx.config();
                            if cfg.transparency < crate::Transparency::Default {
                                cfg.transparency = crate::Transparency::Default;
                            }
                            if !C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, d, xt))?
                            {
                                return decline("mkAppM: an argument's type");
                            }
                            args.push(x);
                            i += 1;
                        }
                        slean_term::BinderInfo::InstImplicit => {
                            return decline("mkAppM: an instance argument");
                        }
                        _ => {
                            let scope = chk.ctx.mctx().current_lctx();
                            let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                                &mut chk.st,
                                d,
                                crate::MVarKind::Natural,
                                scope,
                                0,
                            );
                            args.push(m);
                        }
                    }
                    ty = b;
                }
                _ => {
                    let t = chk.instantiate_rev(ty, &args[j..]);
                    let t = crate::funinfo::default_whnf(chk, t)?;
                    if !matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
                        return decline("mkAppM: too many explicit arguments");
                    }
                    j = args.len();
                    ty = t;
                }
            }
        }
        // `mkAppMFinal`: `instantiateMVars (mkAppN f args)`, no metavariable of the new depth left.
        let e = chk.st.mk_apps(f, &args);
        let e = inst(chk, e);
        if has_assignable_mvar(chk, e) {
            return decline("mkAppM: a metavariable left");
        }
        Ok(e)
    })
}

/// `simpLambda e`: `lambdaTelescopeDSimp` (each domain `dsimp`ed, then a variable for it:
/// `withLocalDecl`), the body simplified (`withNewLemmas`: with the default methods, whose
/// discharger is well behaved and without `contextual`, the same cache), `Result.addLambdas`.
fn simp_lambda<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    // `withParent e`
    let parent = s.parent.replace(e);
    // The variables are in the local context of the metavariables made under them.
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let mut xs = Vec::new();
        let mut t = e;
        while let ExprView::Lam(n, d, b, bi) = chk.st.expr_view(t) {
            let d = dsimp(chk, s, d)?;
            let x = open_binder(chk, n, d, bi)?;
            xs.push(x);
            t = chk.instantiate_body(b, x);
        }
        let r = with_new_lemmas(chk, s, &xs, |chk, s| simp(chk, s, t))?;
        add_lambdas(chk, r, &xs)
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    s.parent = parent;
    r
}

/// `simpForall e`'s dependent `∀` over a proposition `p₁` that simplifies to `p₂` (`h₁`):
/// `forall_prop_domain_congr p₁ p₂ q₁ q₂ h₁ h₂`, the body simplified at `h₁.substr a` for a new
/// `a : p₂` (`withLocalDecl`, `withNewLemmas`).
fn simp_forall_prop_domain<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    h1: ExprId,
    p2: ExprId,
) -> R<Res> {
    let ExprView::Pi(n, p1, b, bi) = chk.st.expr_view(e) else {
        unreachable!("a forall")
    };
    let q1 = chk.st.mk_lam(n, p1, b, bi);
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let a = open_binder(chk, n, p2, bi)?;
        with_new_lemmas(chk, s, &[a], |chk, s| {
            let prop = chk.st.mk_sort(LevelId::ZERO);
            let bv0 = chk.st.mk_bvar(0);
            let xn = name(chk, "x");
            let motive = chk
                .st
                .mk_lam(xn, prop, bv0, slean_term::BinderInfo::Default);
            let one = chk.st.mk_succ(LevelId::ZERO);
            let substr = mk_const(chk, "Eq.substr", &[one]);
            let h1_substr_a = chk.st.mk_apps(substr, &[prop, motive, p2, p1, h1, a]);
            let body = chk.instantiate_body(b, h1_substr_a);
            let rb = simp(chk, s, body)?;
            let pr = get_proof(chk, rb)?;
            let h2 = mk_lambda_fvars(chk, &[a], pr, false)?;
            let q2 = mk_lambda_fvars(chk, &[a], rb.expr, false)?;
            let result = mk_forall_fvars(chk, &[a], rb.expr)?;
            let k = mk_const(chk, "forall_prop_domain_congr", &[]);
            let proof = chk.st.mk_apps(k, &[p1, p2, q1, q2, h1, h2]);
            Ok(Res {
                expr: result,
                proof: Some(proof),
                cache: true,
            })
        })
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `simpForall e` (Lean/Meta/Tactic/Simp/Main.lean), without `contextual`.
fn simp_forall<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    // `withParent e`
    let parent = s.parent.replace(e);
    let r = simp_forall_core(chk, s, e);
    s.parent = parent;
    r
}

fn simp_forall_core<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(e) else {
        unreachable!("a forall")
    };
    // `e.isArrow`: the body has no loose bound variable.
    if chk.st.expr(b).loose_bvar_range() == 0 {
        // `simpArrow e`
        let rp = simp(chk, s, d)?;
        if s.cfg.contextual && crate::infer::is_prop(chk, d)? && crate::infer::is_prop(chk, b)? {
            return simp_arrow_contextual(chk, s, e, rp);
        }
        let rq = simp(chk, s, b)?;
        return mk_imp_congr(chk, e, rp, rq);
    }
    if !crate::infer::is_prop(chk, e)? {
        return Ok(Res::of(dsimp(chk, s, e)?));
    }
    if crate::infer::is_prop(chk, d)? {
        let rd = simp(chk, s, d)?;
        if let Some(h1) = rd.proof {
            return simp_forall_prop_domain(chk, s, e, h1, rd.expr);
        }
    }
    let d = dsimp(chk, s, d)?;
    // `withLocalDecl n bi domain fun x => withNewLemmas #[x] do …`
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let x = open_binder(chk, n, d, bi)?;
        with_new_lemmas(chk, s, &[x], |chk, s| {
            let body = chk.instantiate_body(b, x);
            let rb = simp(chk, s, body)?;
            let e_new = mk_forall_fvars(chk, &[x], rb.expr)?;
            match rb.proof {
                None => Ok(Res::of(e_new)),
                Some(h) => {
                    // `mkForallCongr (← mkLambdaFVars #[x] h)`: `mkAppM ``forall_congr #[…]`.
                    let l = mk_lambda_fvars(chk, &[x], h, false)?;
                    let p = mk_app_m(chk, "forall_congr", &[l])?;
                    Ok(Res {
                        expr: e_new,
                        proof: Some(p),
                        cache: true,
                    })
                }
            }
        })
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `simpArrow e` under `contextual` with propositions `p → q`: `q` simplified with a hypothesis
/// `h : p'` (`p`'s result; `withLocalDeclD`, `withNewLemmas #[h]`), the proof by
/// `implies_dep_congr_ctx` when the result mentions `h`, `implies_congr_ctx` otherwise (`mkAppM`
/// at default transparency).
fn simp_arrow_contextual<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    rp: Res,
) -> R<Res> {
    let ExprView::Pi(n, _, q, bi) = chk.st.expr_view(e) else {
        unreachable!("an arrow")
    };
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let h = open_binder(chk, n, rp.expr, slean_term::BinderInfo::Default)?;
        with_new_lemmas(chk, s, &[h], |chk, s| {
            let rq = simp(chk, s, q)?;
            let Some(hq) = rq.proof else {
                return mk_imp_congr(chk, e, rp, rq);
            };
            let hq = mk_lambda_fvars(chk, &[h], hq, false)?;
            let hp = get_proof(chk, rp)?;
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Default;
            if contextual::contains_fvar(chk, rq.expr, h) {
                let expr = mk_forall_fvars(chk, &[h], rq.expr)?;
                let p = with_cfg(chk, cfg, |chk| {
                    mk_app_m(chk, "implies_dep_congr_ctx", &[hp, hq])
                })?;
                return Ok(Res {
                    expr,
                    proof: Some(p),
                    cache: true,
                });
            }
            // `e.updateForallE! rp.expr rq.expr`
            let expr = chk.st.mk_pi(n, rp.expr, rq.expr, bi);
            let p = with_cfg(chk, cfg, |chk| {
                mk_app_m(chk, "implies_congr_ctx", &[hp, hq])
            })?;
            Ok(Res {
                expr,
                proof: Some(p),
                cache: true,
            })
        })
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `mkImpCongr src r₁ r₂` (Lean/Meta/Tactic/Simp/Types.lean): `src.updateForallE! r₁.expr
/// r₂.expr`, and `Meta.mkImpCongr` (`mkAppM ``implies_congr`) of the proofs when either has one.
fn mk_imp_congr<C: SimpHost>(chk: &mut Checker<'_, C>, src: ExprId, r1: Res, r2: Res) -> R<Res> {
    let ExprView::Pi(n, _, _, bi) = chk.st.expr_view(src) else {
        unreachable!("an arrow")
    };
    let e = chk.st.mk_pi(n, r1.expr, r2.expr, bi);
    if r1.proof.is_none() && r2.proof.is_none() {
        return Ok(Res::of(e));
    }
    let h1 = get_proof(chk, r1)?;
    let h2 = get_proof(chk, r2)?;
    let p = mk_app_m(chk, "implies_congr", &[h1, h2])?;
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

/// `Result.getProof`: the proof, or `mkEqRefl r.expr`.
fn get_proof<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res) -> R<ExprId> {
    match r.proof {
        Some(p) => Ok(p),
        None => mk_eq_refl(chk, r.expr),
    }
}

/// `withNewLemmas xs f` without `contextual`: `f`, in a fresh cache (`withFreshCache`: the old
/// one back after) unless the discharger is well behaved.
fn with_new_lemmas<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    xs: &[ExprId],
    f: impl FnOnce(&mut Checker<'_, C>, &mut Simp) -> R<T>,
) -> R<T> {
    if s.cfg.contextual {
        // `withFreshCache`, each proof among `xs` added as a theorem (`addTheorem (.fvar x) x`),
        // `withSimpTheorems`.
        let cache = std::mem::take(&mut s.cache);
        let order = std::mem::take(&mut s.cache_order);
        let saved = s.local_thms.len();
        let saved_hyps = s.local_hyps.len();
        let r = add_local_theorems(chk, s, xs).and_then(|()| f(chk, s));
        s.local_hyps.truncate(saved_hyps);
        if s.local_thms.len() != saved {
            s.local_thms.truncate(saved);
            s.overlay = crate::discr::Overlay::default();
            for (k, (keys, _)) in s.local_thms.iter().enumerate() {
                s.overlay.insert(keys, k as u32);
            }
        }
        s.cache = cache;
        s.cache_order = order;
        return r;
    }
    if s.well_behaved_discharge {
        return f(chk, s);
    }
    let cache = std::mem::take(&mut s.cache);
    let order = std::mem::take(&mut s.cache_order);
    let r = f(chk, s);
    s.cache = cache;
    s.cache_order = order;
    r
}

/// `withNewLemmas`' theorems: each of `xs` that is a proof (`isProof`).
fn add_local_theorems<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, xs: &[ExprId]) -> R<()> {
    for &x in xs {
        if is_proof(chk, x)? {
            contextual::add_theorems(chk, s, x)?;
            s.local_hyps.push(x);
        }
    }
    Ok(())
}

/// A variable of the checker's for a binder Meta opens with `mkFreshFVarId` (a `let` variable
/// with `value`): the name it takes from Meta's generator skipped, and its index noted
/// (`fvar_ngen`), so that the variable is named as Meta's is wherever a term names it (a local
/// hypothesis's origin, `Expr.lt`'s order of atoms, a term handed to Lean).
pub(crate) fn fresh_local<C: SimpHost>(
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

/// `withLocalDecl n bi d`'s variable ([`fresh_local`]; `withNewFVar`'s `isClass?`), in the local
/// context of the metavariables made under it.
fn open_binder<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    d: ExprId,
    bi: slean_term::BinderInfo,
) -> R<ExprId> {
    let x = fresh_local(chk, n, d, bi, None);
    let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
    chk.ctx.mctx_mut().open_locals.push(c);
    crate::synth::with_new_local_instances(chk, &[x], 0)?;
    Ok(x)
}

/// `Result.addLambdas r xs` (Types.lean): `mkLambdaFVars xs r.expr`, and the proof through
/// `funext` from the innermost variable out.
fn add_lambdas<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, xs: &[ExprId]) -> R<Res> {
    if xs.is_empty() {
        return Ok(r);
    }
    let e = mk_lambda_fvars(chk, xs, r.expr, false)?;
    let Some(h) = r.proof else {
        return Ok(Res::of(e));
    };
    let mut p = h;
    for &x in xs.iter().rev() {
        let l = mk_lambda_fvars(chk, &[x], p, false)?;
        // `mkFunExt`: `mkAppM ``funext #[h]`.
        p = mk_app_m(chk, "funext", &[l])?;
    }
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

/// `getLevel ty`
fn get_level<C: SimpHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<LevelId> {
    crate::infer::get_level(chk, ty)
}

/// `mkEq a b`: at the level of `a`'s type.
fn mk_eq<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let ty = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, ty)?;
    let c = mk_const(chk, "Eq", &[u]);
    Ok(chk.st.mk_apps(c, &[ty, a, b]))
}

/// `mkEqRefl a`
fn mk_eq_refl<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId) -> R<ExprId> {
    let ty = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, ty)?;
    let c = mk_const(chk, "Eq.refl", &[u]);
    Ok(chk.st.mk_apps(c, &[ty, a]))
}

/// `mkEqTrans h₁ h₂`
fn mk_eq_trans<C: SimpHost>(chk: &mut Checker<'_, C>, h1: ExprId, h2: ExprId) -> R<ExprId> {
    if is_app_of(chk, h1, "Eq.refl") {
        return Ok(h2);
    }
    if is_app_of(chk, h2, "Eq.refl") {
        return Ok(h1);
    }
    let t1 = infer_whnf_d(chk, h1)?;
    let t2 = infer_whnf_d(chk, h2)?;
    let (Some((alpha, a, b)), Some((_, _, c))) = (eq_q(chk, t1), eq_q(chk, t2)) else {
        return decline("simp: mkEqTrans of a non-equality");
    };
    let u = get_level(chk, alpha)?;
    let k = mk_const(chk, "Eq.trans", &[u]);
    Ok(chk.st.mk_apps(k, &[alpha, a, b, c, h1, h2]))
}

/// `isRefl? e`: `@Eq.refl α a`'s `a`.
fn is_refl<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    if is_app_of_arity(chk, e, "Eq.refl", 2) {
        let (_, a) = spine(chk, e);
        Some(a[1])
    } else {
        None
    }
}

/// `Expr.beta f args`
fn beta<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId, args: &[ExprId]) -> ExprId {
    crate::beta_rev(chk, f, args, false)
}

/// `congrArg? e`: `@congrArg α β a b f h`'s `(α, f, h)`, or `congrFun`'s as one.
fn congr_arg_q<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> Option<(ExprId, ExprId, ExprId)> {
    if is_app_of_arity(chk, e, "congrArg", 6) {
        let (_, a) = spine(chk, e);
        return Some((a[0], a[4], a[5]));
    }
    if is_app_of_arity(chk, e, "congrFun", 6) {
        let (_, a) = spine(chk, e);
        let (alpha, b, h, x) = (a[0], a[1], a[4], a[5]);
        // `.forallE `x α (β.beta #[.bvar 0]) .default`
        let bv = chk.st.mk_bvar(0);
        let body = beta(chk, b, &[bv]);
        let xn = name(chk, "x");
        let alpha2 = chk
            .st
            .mk_pi(xn, alpha, body, slean_term::BinderInfo::Default);
        // `.lam `f α' (.app (.bvar 0) a) .default`
        let bv0 = chk.st.mk_bvar(0);
        let app = chk.st.mk_app(bv0, x);
        let fnm = name(chk, "f");
        let f2 = chk
            .st
            .mk_lam(fnm, alpha2, app, slean_term::BinderInfo::Default);
        return Some((alpha2, f2, h));
    }
    None
}

/// `mkCongrArg f h`
fn mk_congr_arg<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId, h: ExprId) -> R<ExprId> {
    if let Some(a) = is_refl(chk, h) {
        let fa = chk.st.mk_app(f, a);
        return mk_eq_refl(chk, fa);
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(chk, h) {
        // `.lam `x α (f.beta #[f₁.beta #[.bvar 0]]) .default`
        let bv = chk.st.mk_bvar(0);
        let inner = beta(chk, f1, &[bv]);
        let body = beta(chk, f, &[inner]);
        let xn = name(chk, "x");
        let f2 = chk
            .st
            .mk_lam(xn, alpha, body, slean_term::BinderInfo::Default);
        return mk_congr_arg(chk, f2, h1);
    }
    let ht = infer_whnf_d(chk, h)?;
    let ft = infer_whnf_d(chk, f)?;
    let (Some((alpha, beta_)), Some((_, a, b))) = (arrow_q(chk, ft), eq_q(chk, ht)) else {
        return decline("simp: mkCongrArg's types");
    };
    let u = get_level(chk, alpha)?;
    let v = get_level(chk, beta_)?;
    let k = mk_const(chk, "congrArg", &[u, v]);
    Ok(chk.st.mk_apps(k, &[alpha, beta_, a, b, f, h]))
}

/// `mkCongrFun h a`
fn mk_congr_fun<C: SimpHost>(chk: &mut Checker<'_, C>, h: ExprId, a: ExprId) -> R<ExprId> {
    if let Some(f) = is_refl(chk, h) {
        let fa = chk.st.mk_app(f, a);
        return mk_eq_refl(chk, fa);
    }
    if let Some((alpha, f1, h1)) = congr_arg_q(chk, h) {
        // `.lam `x α (f₁.beta #[.bvar 0, a]) .default`
        let bv = chk.st.mk_bvar(0);
        let body = beta(chk, f1, &[bv, a]);
        let xn = name(chk, "x");
        let f2 = chk
            .st
            .mk_lam(xn, alpha, body, slean_term::BinderInfo::Default);
        return mk_congr_arg(chk, f2, h1);
    }
    let ht = infer_whnf_d(chk, h)?;
    let Some((rho, f, g)) = eq_q(chk, ht) else {
        return decline("simp: mkCongrFun of a non-equality");
    };
    let rho = crate::funinfo::default_whnf(chk, rho)?;
    let ExprView::Pi(n, alpha, b, _) = chk.st.expr_view(rho) else {
        return decline("simp: mkCongrFun of non-functions");
    };
    let beta2 = chk.st.mk_lam(n, alpha, b, slean_term::BinderInfo::Default);
    let u = get_level(chk, alpha)?;
    let ba = chk.st.mk_app(beta2, a);
    let v = get_level(chk, ba)?;
    let k = mk_const(chk, "congrFun", &[u, v]);
    Ok(chk.st.mk_apps(k, &[alpha, beta2, f, g, h, a]))
}

// -------------------------------------------------------------------------------------------------
// Results (`src/Lean/Meta/Tactic/Simp/Types.lean`)

/// `mkEqTransOptProofResult h? cache r`
fn mk_eq_trans_opt<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    h: Option<ExprId>,
    cache: bool,
    r: Res,
) -> R<Res> {
    match (h, cache) {
        (None, true) => Ok(r),
        (None, false) => Ok(Res { cache: false, ..r }),
        (Some(p1), cache) => match r.proof {
            None => Ok(Res {
                proof: Some(p1),
                cache: cache && r.cache,
                ..r
            }),
            Some(p2) => {
                let p = mk_eq_trans(chk, p1, p2)?;
                Ok(Res {
                    proof: Some(p),
                    cache: cache && r.cache,
                    ..r
                })
            }
        },
    }
}

/// `Result.mkEqTrans r₁ r₂`
fn res_trans<C: SimpHost>(chk: &mut Checker<'_, C>, r1: Res, r2: Res) -> R<Res> {
    mk_eq_trans_opt(chk, r1.proof, r1.cache, r2)
}

/// `Result.addExtraArgs r extraArgs`
fn add_extra_args<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, extra: &[ExprId]) -> R<Res> {
    let e = chk.st.mk_apps(r.expr, extra);
    match r.proof {
        None => Ok(Res::of(e)),
        Some(mut p) => {
            for &x in extra {
                p = mk_congr_fun(chk, p, x)?;
            }
            Ok(Res {
                expr: e,
                proof: Some(p),
                cache: true,
            })
        }
    }
}

/// `e.updateApp! f a`
fn update_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, f: ExprId, a: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::App(f0, a0) if f0 == f && a0 == a => e,
        _ => chk.st.mk_app(f, a),
    }
}

/// `mkCongrPrefix declName e`
fn mk_congr_prefix<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    decl: &'static str,
    e: ExprId,
) -> R<ExprId> {
    let ExprView::App(_, a) = chk.st.expr_view(e) else {
        return decline("simp: congruence prefix of a non-application");
    };
    let alpha = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, alpha)?;
    let beta_ = crate::infer::infer_type(chk, e)?;
    let v = get_level(chk, beta_)?;
    let k = mk_const(chk, decl, &[u, v]);
    Ok(chk.st.mk_apps(k, &[alpha, beta_]))
}

/// `mkCongrFun' e r a` (Types.lean, private)
fn mk_congr_fun_prime<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    r: Res,
    a: ExprId,
) -> R<Res> {
    let e2 = update_app(chk, e, r.expr, a);
    let Some(hf) = r.proof else {
        return Ok(Res::of(e2));
    };
    let alpha = crate::infer::infer_type(chk, a)?;
    let u = get_level(chk, alpha)?;
    let ety = crate::infer::infer_type(chk, e)?;
    let v = get_level(chk, ety)?;
    let ExprView::App(f, _) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let ft = crate::infer::infer_type(chk, f)?;
    let ft = crate::funinfo::default_whnf(chk, ft)?;
    let ExprView::Pi(x, _, bx, _) = chk.st.expr_view(ft) else {
        return decline("simp: congruence proof of a non-function");
    };
    let b = chk.st.mk_lam(x, alpha, bx, slean_term::BinderInfo::Default);
    let k = mk_const(chk, "congrFun", &[u, v]);
    let p = chk.st.mk_apps(k, &[alpha, b, f, r.expr, hf, a]);
    Ok(Res {
        expr: e2,
        proof: Some(p),
        cache: true,
    })
}

/// `mkCongr' e r₁ r₂` (Types.lean, private)
fn mk_congr_prime<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, r1: Res, r2: Res) -> R<Res> {
    let e2 = update_app(chk, e, r1.expr, r2.expr);
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let p = match (r1.proof, r2.proof) {
        (None, None) => return Ok(Res::of(e2)),
        (Some(hf), None) => {
            let h = mk_congr_prefix(chk, "congrFun'", e)?;
            chk.st.mk_apps(h, &[f, r1.expr, hf, r2.expr])
        }
        (None, Some(ha)) => {
            let h = mk_congr_prefix(chk, "congrArg", e)?;
            chk.st.mk_apps(h, &[a, r2.expr, r1.expr, ha])
        }
        (Some(hf), Some(ha)) => {
            let h = mk_congr_prefix(chk, "congr", e)?;
            chk.st.mk_apps(h, &[f, r1.expr, a, r2.expr, hf, ha])
        }
    };
    Ok(Res {
        expr: e2,
        proof: Some(p),
        cache: true,
    })
}

// -------------------------------------------------------------------------------------------------
// The loop (`src/Lean/Meta/Tactic/Simp/Main.lean`)

/// `simp e` (`simpImpl`): the entry point.
pub fn simp<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    with_inc_rec_depth(chk, s, |chk, s| {
        if is_proof(chk, e)? {
            return Ok(Res::of(e));
        }
        if s.traces.heads {
            C::simp_trace(chk, SimpTrace::Heads { e });
        }
        simp_loop(chk, s, e)
    })
}

/// `isProof e`
fn is_proof<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match crate::infer::is_proof_quick(chk, e)? {
        crate::defeq::LB::True => Ok(true),
        crate::defeq::LB::False => Ok(false),
        crate::defeq::LB::Undef => {
            let ty = crate::infer::infer_type(chk, e)?;
            crate::infer::is_prop(chk, ty)
        }
    }
}

/// A `DSimproc`'s answer (`DStep`): done, visit the new term, or go on (with a new term).
#[derive(Clone, Copy)]
pub enum DStep {
    /// `.done e`
    Done(ExprId),
    /// `.visit e`
    Visit(ExprId),
    /// `.continue e?`
    Continue(Option<ExprId>),
}

/// `dandThen f g` at `e`: `g` after `f`'s `.continue`, on its term.
fn dand_then<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    first: DStep,
    e: ExprId,
    g: impl FnOnce(&mut Checker<'_, C>, &mut Simp, ExprId) -> R<DStep>,
) -> R<DStep> {
    match first {
        DStep::Continue(None) => g(chk, s, e),
        DStep::Continue(Some(e2)) => g(chk, s, e2),
        other => Ok(other),
    }
}

/// `preDefault s e` (`postDefault s e` under `is_post`) as a call's entry point (a tactic's methods
/// call it on a subterm): the default methods' step at `e` over the call's simprocs.
pub fn default_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    is_post: bool,
) -> R<Step> {
    // The step itself is the default one; what it recurses into (a simproc's `simp`, a
    // discharger) runs the call's methods, a tactic's own included (`getMethods`).
    if is_post {
        post_default(chk, s, e)
    } else {
        pre_default(chk, s, e)
    }
}

/// `dpreDefault s e` (`dpostDefault s e` under `is_post`) as a call's entry point (a tactic's
/// methods call it on a term): the default methods' `dsimp` step at `e` over the call's simprocs,
/// `drewritePre` (`drewritePost`) then the `dsimprocs`.
pub fn default_dstep<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    is_post: bool,
) -> R<DStep> {
    // As [`default_step`]: the call's methods answer what the step recurses into.
    dsimp_dpre_post_default(chk, s, e, is_post)
}

/// `dischargeDefault? e` (`dischargeGround e` under `ground`) as a call's entry point (a tactic's
/// discharger, or methods, call it): the proof, if any.
pub fn discharge_step<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    ground: bool,
) -> R<Option<ExprId>> {
    if ground {
        discharge_ground(chk, s, e)
    } else {
        discharge_default(chk, s, e)
    }
}

/// `rewrite? e s erased tag rflOnly` as a call's entry point (a tactic's code rewriting with a
/// theorem tree of its own): [`rewrite`] over the host's extra tree, whose index is
/// [`SimpHost::simp_tree_count`] (past the call's theorem sets), both its sides that tree.
pub fn rewrite_extra<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    rfl_only: bool,
) -> R<Option<Res>> {
    let i = C::simp_tree_count(chk);
    rewrite(chk, s, e, i, false, rfl_only)
}

/// `Simp.dsimp e` as a call's entry point (`dsimpMainCore`'s `dsimp e`): [`dsimp`]'s term, with no
/// proof.
pub fn dsimp_main<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    Ok(Res {
        expr: dsimp(chk, s, e)?,
        proof: None,
        cache: true,
    })
}

/// `dsimp e` (`dsimpImpl`, Lean/Meta/Tactic/Simp/Main.lean): `transformWithCache` over the
/// state's `dsimpCache` with `dsimp`'s `pre` and `post`, in `dsimp` mode (`withInDSimp`).
fn dsimp<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    if !s.cfg.dsimp {
        return Ok(e);
    }
    // `withInDSimpWithCache`: the transform works on the state's cache, which it takes (a `dsimp`
    // nested in this one starts from an empty one), and the state gets its final cache back.
    let work = std::mem::take(&mut s.dsimp_cache);
    s.dsimp_work.push(work);
    let r = dsimp_visit(chk, s, e);
    s.dsimp_cache = s.dsimp_work.pop().unwrap_or_default();
    r
}

/// `transformWithCache`'s `visit` (Lean/Meta/Transform.lean): the cache, `withIncRecDepth`,
/// `checkSystem`, `pre`, the term's parts (`skipInstances := !cfg.instances`), `post`.
fn dsimp_visit<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    if let Some(&r) = s.dsimp_work.last().and_then(|c| c.get(&e)) {
        return Ok(r);
    }
    let r = with_inc_rec_depth(chk, s, |chk, s| {
        C::simp_check_system(chk, STEP_HEARTBEATS, "simp")?;
        match dsimp_pre(chk, s, e)? {
            DStep::Done(e2) => Ok(e2),
            DStep::Visit(e2) => dsimp_visit(chk, s, e2),
            DStep::Continue(e2) => {
                let e = e2.unwrap_or(e);
                match chk.st.expr_view(e) {
                    ExprView::Pi(..) | ExprView::Lam(..) => dsimp_visit_binders(chk, s, e),
                    ExprView::Let(..) => dsimp_visit_let(chk, s, e),
                    ExprView::App(..) => {
                        let (f, args) = spine(chk, e);
                        let f2 = dsimp_visit(chk, s, f)?;
                        let infos = if s.cfg.instances {
                            None
                        } else {
                            Some(crate::funinfo::fun_info(chk, f2, args.len())?)
                        };
                        let mut args2 = Vec::with_capacity(args.len());
                        for (i, &a) in args.iter().enumerate() {
                            let inst = infos
                                .as_ref()
                                .is_some_and(|p| p.get(i).is_some_and(|p| p.is_instance));
                            args2.push(if inst { a } else { dsimp_visit(chk, s, a)? });
                        }
                        let e2 = chk.st.mk_apps(f2, &args2);
                        dsimp_visit_post(chk, s, e2)
                    }
                    // `e.updateMData! (← visit b)`, `e.updateProj! (← visit b)`
                    ExprView::MData(m, b) => {
                        let b2 = dsimp_visit(chk, s, b)?;
                        let e2 = if b2 == b { e } else { chk.st.mk_mdata(m, b2) };
                        dsimp_visit_post(chk, s, e2)
                    }
                    ExprView::Proj(n, i, b) => {
                        let b2 = dsimp_visit(chk, s, b)?;
                        let e2 = if b2 == b { e } else { chk.st.mk_proj(n, i, b2) };
                        dsimp_visit_post(chk, s, e2)
                    }
                    _ => dsimp_visit_post(chk, s, e),
                }
            }
        }
    })?;
    if let Some(c) = s.dsimp_work.last_mut() {
        c.insert(e, r);
    }
    Ok(r)
}

/// `visitForall`/`visitLambda`: each domain visited, then a variable of it (`withLocalDecl`:
/// `mkFreshFVarId`, and `withNewFVar`'s `isClass?`), then the body, abstracted again
/// (`mkForallFVars`/`mkLambdaFVars`) for `post`.
fn dsimp_visit_binders<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<ExprId> {
    let pi = matches!(chk.st.expr_view(e), ExprView::Pi(..));
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let mut t = e;
        let mut xs = Vec::new();
        loop {
            let (name, d, b, bi) = match chk.st.expr_view(t) {
                ExprView::Pi(n, d, b, bi) if pi => (n, d, b, bi),
                ExprView::Lam(n, d, b, bi) if !pi => (n, d, b, bi),
                _ => break,
            };
            let d2 = dsimp_visit(chk, s, d)?;
            let x = fresh_local(chk, name, d2, bi, None);
            let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
            chk.ctx.mctx_mut().open_locals.push(c);
            crate::synth::with_new_local_instances(chk, &[x], 0)?;
            xs.push(x);
            t = chk.instantiate_body(b, x);
        }
        let body = dsimp_visit(chk, s, t)?;
        if pi {
            mk_forall_fvars(chk, &xs, body)
        } else {
            mk_lambda_fvars(chk, &xs, body, false)
        }
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    let e2 = r?;
    dsimp_visit_post(chk, s, e2)
}

/// `visitLet`: each `let`'s type and value visited, then its variable (`withLetDecl`:
/// `mkFreshFVarId`, and `withNewFVar`'s `isClass?`), then the body, abstracted again (`mkLetFVars
/// (usedLetOnly := cfg.zeta || cfg.zetaUnused) (generalizeNondepLet := false)`) for `post`. A
/// `have`'s variable is declared without its value, which `LocalDecl.value?` does not show for a
/// nondependent `let`.
fn dsimp_visit_let<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| -> R<ExprId> {
        let mut t = e;
        let mut xs = Vec::new();
        let mut decls = Vec::new();
        while let ExprView::Let(name, ty, v, b, nondep) = chk.st.expr_view(t) {
            let ty2 = dsimp_visit(chk, s, ty)?;
            let v2 = dsimp_visit(chk, s, v)?;
            let x = fresh_local(
                chk,
                name,
                ty2,
                slean_term::BinderInfo::Default,
                (!nondep).then_some(v2),
            );
            let c = crate::assign::lctx_code(chk, x).expect("a let's variable");
            chk.ctx.mctx_mut().open_locals.push(c);
            crate::synth::with_new_local_instances(chk, &[x], 0)?;
            xs.push(x);
            decls.push((name, ty2, v2, nondep));
            t = chk.instantiate_body(b, x);
        }
        let body = dsimp_visit(chk, s, t)?;
        Ok(mk_let_fvars(
            chk,
            &xs,
            &decls,
            body,
            s.cfg.zeta || s.cfg.zeta_unused,
        ))
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    let e2 = r?;
    dsimp_visit_post(chk, s, e2)
}

/// `mkLetFVars xs e (usedLetOnly := used_let_only) (generalizeNondepLet := false)` for the `let`
/// variables `xs` [`dsimp_visit_let`] declared, `decls` their names, types, values and
/// nondependence (`MkBinding.mkBinding`'s `ldecl` case: an unused one dropped under
/// `usedLetOnly`; `abstractRange`'s `elimMVarDeps` instantiates, as in [`crate::elim_inst`]).
fn mk_let_fvars<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    decls: &[(NameId, ExprId, ExprId, bool)],
    e: ExprId,
    used_let_only: bool,
) -> ExprId {
    let e = crate::elim_inst(chk, e);
    let mut r = chk.abstract_fvars(e, xs);
    for i in (0..xs.len()).rev() {
        let (name, ty, v, nondep) = decls[i];
        if used_let_only && !chk.has_loose_bvar(r, 0) {
            r = chk.lower_loose_bvars(r, 1, 1);
        } else {
            let ty = crate::elim_inst(chk, ty);
            let ty = chk.abstract_fvars(ty, &xs[..i]);
            let v = crate::elim_inst(chk, v);
            let v = chk.abstract_fvars(v, &xs[..i]);
            r = chk.st.mk_let(name, ty, v, r, nondep);
        }
    }
    r
}

/// `visitPost e`
fn dsimp_visit_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    match dsimp_post(chk, s, e)? {
        DStep::Done(e2) => Ok(e2),
        DStep::Visit(e2) => dsimp_visit(chk, s, e2),
        DStep::Continue(e2) => Ok(e2.unwrap_or(e)),
    }
}

/// `dpreDefault s >> doNotVisitOfNat >> doNotVisitOfScientific >> doNotVisitCharLit >>
/// doNotVisitProofs`
fn dsimp_pre<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<DStep> {
    let r = dsimp_dpre_post(chk, s, e, false)?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(chk, s, e, is_of_nat_nat_lit, "OfNat.ofNat")
    })?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(chk, s, e, is_of_scientific_lit, "OfScientific.ofScientific")
    })?;
    let r = dand_then(chk, s, r, e, |chk, s, e| {
        dsimp_do_not_visit(chk, s, e, is_char_lit, "Char.ofNat")
    })?;
    dand_then(chk, s, r, e, |chk, _s, e| {
        // `doNotVisitProofs` (`backward.dsimp.proofs` off).
        Ok(if is_proof(chk, e)? {
            DStep::Done(e)
        } else {
            DStep::Continue(Some(e))
        })
    })
}

/// `dpostDefault s >> dsimpReduce`
fn dsimp_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<DStep> {
    let r = dsimp_dpre_post(chk, s, e, true)?;
    dand_then(chk, s, r, e, |chk, s, e| {
        // `dsimpReduce`
        let mut e2 = reduce(chk, s, e)?;
        if matches!(chk.st.expr_view(e2), ExprView::FVar(_)) {
            e2 = reduce_fvar(chk, s, e2)?;
        }
        Ok(if !crate::defeq::eqv(chk, e2, e) {
            DStep::Visit(e2)
        } else {
            DStep::Done(e)
        })
    })
}

/// `dpre e` / `dpost e`: with the default methods `dpreDefault s` / `dpostDefault s`
/// (`drewritePre`/`drewritePost`, an `rfl` theorem's rewrite, `.visit`; then
/// `userPreDSimprocs`/`userPostDSimprocs`), other methods' run by Lean.
fn dsimp_dpre_post<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<DStep> {
    if s.custom_methods {
        let ctx = s.call_ctx(true);
        return handed(
            C::simp_methods_dstep(chk, post, e, ctx)?,
            "simp: the methods' dpre or dpost",
        );
    }
    dsimp_dpre_post_default(chk, s, e, post)
}

/// `dpreDefault s e` (`dpostDefault s e` under `post`): `drewritePre` (`drewritePost`), then the
/// `dsimprocs`.
fn dsimp_dpre_post_default<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<DStep> {
    let mut first = DStep::Continue(None);
    for i in 0..C::simp_tree_count(chk) {
        if let Some(r) = rewrite(chk, s, e, i, post, true)? {
            first = DStep::Visit(r.expr);
            break;
        }
    }
    dand_then(chk, s, first, e, |chk, s, e| {
        simproc::user_dsimprocs(chk, s, e, post)
    })
}

/// `doNotVisit pred declName`: a literal is not visited (`dpost e`, `.done` when it continues),
/// unless its function is to unfold.
fn dsimp_do_not_visit<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    pred: fn(&mut Checker<'_, C>, ExprId) -> bool,
    decl: &'static str,
) -> R<DStep> {
    if !pred(chk, e) {
        return Ok(DStep::Continue(Some(e)));
    }
    let n = name(chk, decl);
    if C::simp_decl_to_unfold(chk, n) {
        return Ok(DStep::Continue(Some(e)));
    }
    Ok(match dsimp_dpre_post(chk, s, e, true)? {
        DStep::Continue(None) => DStep::Done(e),
        r => r,
    })
}

/// `cacheResult e cfg r`
fn cache_result<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId, r: Res) -> Res {
    if s.cfg.memoize && r.cache {
        let k = eqv_key(chk, e);
        if s.cache.insert(k, r).is_none() {
            s.cache_order.push(e);
        }
    }
    r
}

/// `e`'s key in Lean's `Expr`-keyed maps ([`crate::eqv_key`], with the call's memo): a term
/// found under other binder names finds the entry (and its result, with the names it was made
/// with), as in Lean.
pub fn eqv_key<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    crate::eqv_key_of(&mut chk.st, e)
}

/// `simpLoop e`
fn simp_loop<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    with_inc_rec_depth(chk, s, |chk, s| {
        if let Some(imp) = C::simp_imported(chk) {
            s.import(chk, imp);
        }
        if s.cfg.memoize {
            let k = eqv_key(chk, e);
            if let Some(&r) = s.cache.get(&k) {
                return Ok(r);
            }
        }
        if s.num_steps > s.cfg.max_steps {
            return Err(C::simp_throw(chk, SimpThrow::MaxSteps));
        }
        C::simp_check_system(chk, STEP_HEARTBEATS, "simp")?;
        s.num_steps += 1;
        match pre(chk, s, e)? {
            Step::Done(r) => Ok(cache_result(chk, s, e, r)),
            Step::Visit(r) => {
                let r2 = simp_loop(chk, s, r.expr)?;
                let r = res_trans(chk, r, r2)?;
                Ok(cache_result(chk, s, e, r))
            }
            Step::Continue(None) => visit_pre_continue(chk, s, e, Res::of(e)),
            Step::Continue(Some(r)) => visit_pre_continue(chk, s, e, r),
        }
    })
}

/// `simpLoop.visitPreContinue`
fn visit_pre_continue<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    r: Res,
) -> R<Res> {
    let e_new = reduce_step(chk, s, r.expr)?;
    // `eNew != r.expr`: Lean's `==` on terms (`Expr.eqv`), binder names and infos aside.
    if !crate::defeq::eqv(chk, e_new, r.expr) {
        let r = Res { expr: e_new, ..r };
        let r2 = simp_loop(chk, s, r.expr)?;
        let r = res_trans(chk, r, r2)?;
        Ok(cache_result(chk, s, e, r))
    } else {
        let r2 = simp_step(chk, s, r.expr)?;
        let r = res_trans(chk, r, r2)?;
        visit_post(chk, s, e, r)
    }
}

/// `simpLoop.visitPost`
fn visit_post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId, r: Res) -> R<Res> {
    match post(chk, s, r.expr)? {
        Step::Done(r2) => {
            let r = res_trans(chk, r, r2)?;
            Ok(cache_result(chk, s, e, r))
        }
        Step::Continue(None) => visit_post_continue(chk, s, e, r),
        Step::Visit(r2) | Step::Continue(Some(r2)) => {
            let r = res_trans(chk, r, r2)?;
            visit_post_continue(chk, s, e, r)
        }
    }
}

/// `simpLoop.visitPostContinue`
fn visit_post_continue<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    mut r: Res,
) -> R<Res> {
    if !(s.cfg.single_pass || crate::defeq::eqv(chk, e, r.expr)) {
        let r2 = simp_loop(chk, s, r.expr)?;
        r = res_trans(chk, r, r2)?;
    }
    Ok(cache_result(chk, s, e, r))
}

/// `simpStep e`
fn simp_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    match chk.st.expr_view(e) {
        ExprView::App(..) => simp_app(chk, s, e),
        ExprView::Const(..) => {
            let e2 = reduce(chk, s, e)?;
            Ok(Res::of(e2))
        }
        ExprView::Sort(_) | ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) => {
            Ok(Res::of(e))
        }
        ExprView::MVar(_) => Ok(Res::of(inst(chk, e))),
        ExprView::FVar(_) => {
            let e2 = reduce_fvar(chk, s, e)?;
            Ok(Res::of(e2))
        }
        ExprView::MData(m, x) => {
            // `let r ← simp e; return { r with expr := mkMData m r.expr }`
            let r = simp(chk, s, x)?;
            Ok(Res {
                expr: chk.st.mk_mdata(m, r.expr),
                ..r
            })
        }
        ExprView::Proj(..) => simp_proj(chk, s, e),
        ExprView::Lam(..) => simp_lambda(chk, s, e),
        ExprView::Pi(..) => simp_forall(chk, s, e),
        ExprView::Let(..) => simp_let(chk, s, e),
        ExprView::BVar(_) => decline("simp: loose bound variable"),
    }
}

/// `simpLet e` (`reduceStep` left the `let`, so `zeta` or `zetaHave` is off): a `have` telescope
/// simplified at once (`simpHaveTelescope`); a dependent `let` made a `have` where it does not
/// depend on its value (`letToHave`, under `cfg.letToHave`), else only `dsimp`ed.
fn simp_let<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let ExprView::Let(_, _, _, _, nondep) = chk.st.expr_view(e) else {
        unreachable!("a let")
    };
    if nondep {
        return have_telescope::simp_have_telescope(chk, s, e);
    }
    let e = if s.cfg.let_to_have {
        let e2 = let_to_have::let_to_have(chk, e)?;
        if let ExprView::Let(_, _, _, _, true) = chk.st.expr_view(e2) {
            return have_telescope::simp_have_telescope(chk, s, e2);
        }
        e2
    } else {
        e
    };
    Ok(Res::of(dsimp(chk, s, e)?))
}

/// `dependsOn e x` (Lean/MetavarContext.lean, on an instantiated `e`): `x` occurs in `e`, or in
/// the local context of an unassigned metavariable of `e` (a "may dependency").
fn depends_on<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, x: ExprId) -> bool {
    let Some(code) = crate::assign::lctx_code(chk, x) else {
        return contextual::contains_fvar(chk, e, x);
    };
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(y) = todo.pop() {
        let d = chk.st.expr(y);
        if (!d.has_fvar() && !d.has_mvar()) || !seen.insert(y) {
            continue;
        }
        match chk.st.expr_view(y) {
            ExprView::FVar(_) if y == x => return true,
            ExprView::MVar(_) => {
                if chk
                    .ctx
                    .mctx()
                    .decl(y)
                    .is_some_and(|m| m.lctx.contains(&code))
                {
                    return true;
                }
            }
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => todo.extend([t, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    false
}

/// `simpProj e`: `reduceProj?`; else, when the projection's type is free of the structure
/// (`withLocalDeclD `s`, `dependsOn`), the structure simplified with the proof through
/// `Eq.ndrec` at the motive `fun s => e = s.i` (`mkEqNDRec`); else `dsimp e`. The motive is
/// type correct there (`isTypeCorrect`): both sides have the field's type, which mentions no
/// structure.
fn simp_proj<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let ExprView::Proj(sn, i, st) = chk.st.expr_view(e) else {
        unreachable!("a projection")
    };
    let meta_cfg = s.meta_cfg;
    if let Some(r) = with_cfg(chk, meta_cfg, |chk| reduce_proj(chk, e))? {
        return Ok(Res::of(r));
    }
    let sty = crate::infer::infer_type(chk, st)?;
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let motive = (|| {
        let n = name(chk, "s");
        let x = open_binder(chk, n, sty, slean_term::BinderInfo::Default)?;
        let p = chk.st.mk_proj(sn, i, x);
        let pty = crate::infer::infer_type(chk, p)?;
        let pty = inst(chk, pty);
        if depends_on(chk, pty, x) {
            return Ok(None);
        }
        let eq = mk_eq(chk, e, p)?;
        mk_lambda_fvars(chk, &[x], eq, false).map(Some)
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    let Some(motive) = motive? else {
        return Ok(Res::of(dsimp(chk, s, e)?));
    };
    let r = simp(chk, s, st)?;
    // `e.updateProj! r.expr`
    let e_new = if r.expr == st {
        e
    } else {
        chk.st.mk_proj(sn, i, r.expr)
    };
    let Some(h) = r.proof else {
        return Ok(Res::of(e_new));
    };
    let h1 = mk_eq_refl(chk, e)?;
    let proof = congr_core::mk_eq_ndrec(chk, motive, h1, h)?;
    Ok(Res {
        expr: e_new,
        proof: Some(proof),
        cache: true,
    })
}

/// `reduceFVar cfg thms e`
fn reduce_fvar<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let decl = chk.local_decl(e);
    let to_unfold = C::simp_let_decl_to_unfold(chk, e);
    let impl_detail = C::is_implementation_detail_fvar(chk, e);
    if s.cfg.zeta_delta || to_unfold || impl_detail {
        // `recordSimpTheorem (.fvar localDecl.fvarId)`
        if !s.cfg.zeta_delta && to_unfold {
            C::simp_record_fvar(chk, e);
        }
        // `LocalDecl.value? (allowNondep := false)` returns `none` for `have` bindings
        // (`nondep = true`): the kernel does not unfold `have`s, so reducing one with `rfl`
        // produces a kernel type mismatch.
        if C::is_nondep_let(chk, e) {
            return Ok(e);
        }
        match decl.and_then(|d| d.value) {
            Some(v) => Ok(v),
            None => Ok(e),
        }
    } else {
        Ok(e)
    }
}

/// `simpApp e`
fn simp_app<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    if is_of_nat_nat_lit(chk, e) || is_of_scientific_lit(chk, e) || is_char_lit(chk, e) {
        return Ok(Res::of(e));
    }
    congr(chk, s, e)
}

/// `isOfNatNatLit e`
fn is_of_nat_nat_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let (f, a) = spine(chk, e);
    let ExprView::Const(k, _) = chk.st.expr_view(f) else {
        return false;
    };
    k == name(chk, "OfNat.ofNat") && a.len() >= 3 && is_raw_nat_lit(chk, a[1])
}

fn is_raw_nat_lit<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(
        chk.st.expr_view(e),
        ExprView::NatSmall(_) | ExprView::NatBig(_)
    )
}

/// `isOfScientificLit e`
fn is_of_scientific_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !is_app_of_arity(chk, e, "OfScientific.ofScientific", 5) {
        return false;
    }
    let (_, a) = spine(chk, e);
    is_raw_nat_lit(chk, a[4]) && is_raw_nat_lit(chk, a[2])
}

/// `isCharLit e`
fn is_char_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !is_app_of_arity(chk, e, "Char.ofNat", 1) {
        return false;
    }
    let (_, a) = spine(chk, e);
    is_raw_nat_lit(chk, a[0])
}

/// `congr e`
fn congr<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let f = chk.st.app_head(e);
    if let ExprView::Const(c, _) = chk.st.expr_view(f) {
        for thm in C::simp_congr_theorems(chk, c) {
            if let Some(r) = try_simp_congr_theorem(chk, s, &thm, e)? {
                return Ok(r);
            }
        }
    }
    congr_default(chk, s, e)
}

/// `trySimpCongrTheorem? c e` (Lean/Meta/Tactic/Simp/Main.lean): under `withNewMCtxDepth` and
/// `withParent e`, the theorem's left-hand side unified with `e` (its extra arguments apart), each
/// hypothesis processed, the arguments synthesized, `congrArgs` of the extra arguments.
fn try_simp_congr_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    c: &CongrThm,
    e: ExprId,
) -> R<Option<Res>> {
    if s.diag {
        C::simp_record_congr(chk, c.name);
    }
    let parent = s.parent.replace(e);
    let r = crate::with_new_mctx_depth(chk, |chk| {
        // `mkConstWithFreshMVarLevels c.theoremName`
        let Some(info) = chk.find_or_load_const(c.name) else {
            return decline("simp: a @[congr] theorem's constant");
        };
        let n = info.cval().level_params.len();
        let us: Vec<LevelId> = (0..n)
            .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
            .collect();
        let ls = chk.st.intern_levels(&us);
        let thm = chk.st.mk_const(c.name, ls);
        let thm_ty = crate::infer::infer_type(chk, thm)?;
        // `thmType.hasBinderNameHint`: each hypothesis's type is resolved before it is processed.
        let hint = has_binder_name_hint(chk, thm_ty);
        let traced = s.traces.congr || s.traces.discharge;
        let (xs, bis, ty) = forall_meta_telescope_reducing(chk, thm_ty, traced)?;
        if c.hypotheses_pos.iter().any(|&p| p as usize >= xs.len()) {
            return Ok(None);
        }
        let is_iff = is_app_of(chk, ty, "Iff");
        let (ExprView::App(tf, rhs), true) = (chk.st.expr_view(ty), true) else {
            return decline("simp: a @[congr] theorem that is not a relation");
        };
        let ExprView::App(_, lhs) = chk.st.expr_view(tf) else {
            return decline("simp: a @[congr] theorem that is not a relation");
        };
        let num_args = spine(chk, lhs).1.len();
        let (ef, eargs) = spine(chk, e);
        let (e1, extra) = if eargs.len() > num_args {
            (
                chk.st.mk_apps(ef, &eargs[..num_args]),
                eargs[num_args..].to_vec(),
            )
        } else {
            (e, Vec::new())
        };
        if !with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, lhs, e1))? {
            return Ok(None);
        }
        let mut modified = false;
        for &i in &c.hypotheses_pos {
            let h = xs[i as usize];
            let h_ty = crate::infer::infer_type(chk, h)?;
            let h_ty = inst(chk, h_ty);
            // `hType.resolveBinderNameHint`
            let h_ty = if hint {
                handed(
                    C::simp_resolve_binder_name_hint(chk, h_ty)?,
                    "simp: a @[congr] theorem's binder name hint",
                )?
            } else {
                h_ty
            };
            // `try … catch _ => return none`: an exception the closures it ran threw too, but a
            // runtime one.
            let processed = match process_congr_hypothesis(chk, s, h, h_ty) {
                Err(e) if crate::thrown(&e) == Some(false) => {
                    C::simp_thrown_caught(chk);
                    None
                }
                r => r?,
            };
            match processed {
                Some(true) => modified = true,
                Some(false) => {}
                // `catch _ => return none`
                None => {
                    if s.traces.congr {
                        let name = c.name;
                        C::simp_trace(chk, SimpTrace::CongrHypothesisFailed { name, h_ty });
                    }
                    return Ok(None);
                }
            }
        }
        if !modified {
            if s.traces.congr {
                let name = c.name;
                C::simp_trace(chk, SimpTrace::CongrNotModified { name });
            }
            return Ok(None);
        }
        if !synthesize_args(chk, s, TracedOrigin::Decl(c.name), &xs, &bis)? {
            if s.traces.congr {
                let name = c.name;
                C::simp_trace(chk, SimpTrace::CongrSynthesizeArgsFailed { name });
            }
            return Ok(None);
        }
        let e_new = inst(chk, rhs);
        let p = chk.st.mk_apps(thm, &xs);
        let mut proof = inst(chk, p);
        if is_iff {
            proof = mk_app_m(chk, "propext", &[proof])?;
        }
        if has_assignable_mvar(chk, proof) || has_assignable_mvar(chk, e_new) {
            if s.traces.congr {
                let name = c.name;
                C::simp_trace(chk, SimpTrace::CongrUnassigned { name });
            }
            return Ok(None);
        }
        let r = Res {
            expr: e_new,
            proof: Some(proof),
            cache: true,
        };
        congr_args(chk, s, r, &extra).map(Some)
    });
    s.parent = parent;
    r
}

/// `processCongrHypothesis h hType`: whether it made progress, `None` where Lean throws (the
/// theorem then does not apply: its caller catches it).
fn process_congr_hypothesis<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    h: ExprId,
    h_ty: ExprId,
) -> R<Option<bool>> {
    let open = chk.ctx.mctx().open_locals.len();
    // `forallTelescopeReducing hType`: registers any class-typed binders in `C::local_instances`.
    let r = crate::synth::telescope_reducing(chk, h_ty, false, |chk, xs, body| {
        // The variables are in the local context of the metavariables made under them.
        for &x in xs {
            let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
            chk.ctx.mctx_mut().open_locals.push(c);
        }
        with_new_lemmas(chk, s, xs, |chk, s| {
            let ExprView::App(bf, rhs) = chk.st.expr_view(body) else {
                return decline("simp: a congruence hypothesis that is not a relation");
            };
            let ExprView::App(_, lhs) = chk.st.expr_view(bf) else {
                return decline("simp: a congruence hypothesis that is not a relation");
            };
            let lhs = inst(chk, lhs);
            let r = simp(chk, s, lhs)?;
            let (m, zs) = spine(chk, rhs);
            let val = mk_lambda_fvars(chk, &zs, r.expr, false)?;
            if !with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, m, val))? {
                return Ok(None);
            }
            let mut proof = get_proof(chk, r)?;
            if is_app_of(chk, body, "Iff") {
                // `mkIffOfEq proof`
                proof = if is_app_of_arity(chk, proof, "propext", 3) {
                    let ExprView::App(_, a) = chk.st.expr_view(proof) else {
                        unreachable!("an application")
                    };
                    a
                } else {
                    mk_app_m(chk, "Iff.of_eq", &[proof])?
                };
            }
            let l = mk_lambda_fvars(chk, xs, proof, false)?;
            if !crate::defeq::is_def_eq(chk, h, l)? {
                return Ok(None);
            }
            Ok(Some(
                r.proof.is_some() || (!xs.is_empty() && !crate::defeq::eqv(chk, lhs, r.expr)),
            ))
        })
    });
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `congrArgs r args` (Lean/Meta/Tactic/Simp/Types.lean)
fn congr_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    r: Res,
    args: &[ExprId],
) -> R<Res> {
    if args.is_empty() {
        return Ok(r);
    }
    let infos = crate::funinfo::full_fun_info(chk, r.expr, args.len())?;
    let mut r = r;
    for (i, &a) in args.iter().enumerate() {
        r = match infos.params.get(i) {
            Some(info) if info.info.is_instance && (!s.cfg.instances || s.cfg.ground) => {
                mk_congr_fun_res(chk, r, a)?
            }
            Some(info) if !info.has_fwd_deps => {
                let ra = simp(chk, s, a)?;
                mk_congr_res(chk, r, ra)?
            }
            _ => {
                if fn_type_is_arrow(chk, r.expr)? {
                    let ra = simp(chk, s, a)?;
                    mk_congr_res(chk, r, ra)?
                } else {
                    let a2 = dsimp(chk, s, a)?;
                    mk_congr_fun_res(chk, r, a2)?
                }
            }
        };
    }
    Ok(r)
}

/// `mkCongrFun r a` (Types.lean)
fn mk_congr_fun_res<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, a: ExprId) -> R<Res> {
    let e = chk.st.mk_app(r.expr, a);
    match r.proof {
        None => Ok(Res::of(e)),
        Some(h) => Ok(Res {
            expr: e,
            proof: Some(mk_congr_fun(chk, h, a)?),
            cache: true,
        }),
    }
}

/// `mkCongr r₁ r₂` (Types.lean)
fn mk_congr_res<C: SimpHost>(chk: &mut Checker<'_, C>, r1: Res, r2: Res) -> R<Res> {
    let e = chk.st.mk_app(r1.expr, r2.expr);
    let p = match (r1.proof, r2.proof) {
        (None, None) => return Ok(Res::of(e)),
        (Some(h), None) => mk_congr_fun(chk, h, r2.expr)?,
        (None, Some(h)) => mk_congr_arg(chk, r1.expr, h)?,
        (Some(h1), Some(h2)) => mk_congr_meta(chk, h1, h2)?,
    };
    Ok(Res {
        expr: e,
        proof: Some(p),
        cache: true,
    })
}

/// `congrDefault e`
fn congr_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    if let Some(r) = try_auto_congr_theorem(chk, s, e)? {
        // `result.mkEqTrans (← visitFn result.expr)`
        let r2 = visit_fn(chk, s, r.expr)?;
        return res_trans(chk, r, r2);
    }
    // `withParent e <| simpAppUsingCongr e`
    let parent = s.parent.replace(e);
    let r = simp_app_using_congr(chk, s, e);
    s.parent = parent;
    r
}

/// `visitFn e` (Lean/Meta/Tactic/Simp/Main.lean): the head simplified, `congrFun` over the
/// arguments.
fn visit_fn<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let (f, args) = spine(chk, e);
    let f_new = simp(chk, s, f)?;
    if crate::defeq::eqv(chk, f_new.expr, f) {
        return Ok(Res::of(e));
    }
    let e_new = chk.st.mk_apps(f_new.expr, &args);
    let Some(mut proof) = f_new.proof else {
        return Ok(Res::of(e_new));
    };
    for &a in &args {
        proof = mk_congr_fun(chk, proof, a)?;
    }
    Ok(Res {
        expr: e_new,
        proof: Some(proof),
        cache: true,
    })
}

/// A congruence theorem's argument kind (`CongrArgKind`), as `getCongrSimpKinds` gives them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CongrKind {
    Fixed,
    Eq,
    Cast,
    SubsingletonInst,
}

impl CongrKind {
    /// Its `CongrArgKind` constructor index.
    fn index(self) -> u8 {
        match self {
            CongrKind::Fixed => 0,
            CongrKind::Eq => 2,
            CongrKind::Cast => 3,
            CongrKind::SubsingletonInst => 5,
        }
    }
}

/// `getClassSubobjectMask? c` (Lean/Meta/CongrTheorems.lean) of the class constructor `c`: for
/// each parameter of its type (`forallTelescopeReducing`, annotations cleaned up) whether it is a
/// subobject field (`isSubobjectField?` of its binder's name), the type's parameters not.
fn class_subobject_mask<C: SimpHost>(chk: &mut Checker<'_, C>, c: NameId) -> R<Vec<bool>> {
    let Some(info) = chk.find_or_load_const(c) else {
        return decline("simp: a class constructor's congruence");
    };
    let slean_term::decl::ConstantInfo::Ctor(ctor) = &*info else {
        return decline("simp: a class constructor's congruence");
    };
    let (np, induct, mut ty) = (ctor.num_params as usize, ctor.induct, ctor.cval.ty);
    let mut mask = Vec::new();
    loop {
        match chk.st.expr_view(ty) {
            ExprView::MData(_, x) => ty = x,
            ExprView::Pi(n, _, b, _) => {
                let field = mask.len() >= np && C::simp_is_subobject_field(chk, induct, n);
                mask.push(field);
                ty = b;
            }
            _ => return Ok(mask),
        }
    }
}

/// `mkCongrSimp? f`'s argument kinds (`getFunInfo f`, then `getCongrSimpKinds f info`), or
/// `None` where it gives no theorem: a matcher, or every argument `fixed` or `eq` (the engine
/// follows `congrCache`'s record of it).
fn congr_simp_kinds<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId) -> R<Option<Vec<CongrKind>>> {
    if let ExprView::Const(c, _) = chk.st.expr_view(f)
        && C::is_matcher(chk, c)
    {
        return Ok(None);
    }
    let info = crate::funinfo::full_fun_info(chk, f, usize::MAX)?;
    // `getClassSubobjectMask? f`: a class constructor's subobject fields are regular parameters
    // (lean4#1808), not instances.
    let mask = match chk.st.expr_view(f) {
        ExprView::Const(c, _) if C::is_class_constructor(chk, c) => {
            Some(class_subobject_mask(chk, c)?)
        }
        _ => None,
    };
    let n = info.params.len();
    let mut kinds: Vec<CongrKind> = Vec::with_capacity(n);
    for i in 0..n {
        let p = &info.params[i];
        let k = if info.result_deps.contains(&(i as u32)) {
            CongrKind::Fixed
        } else if p.info.is_prop {
            CongrKind::Cast
        } else if p.info.is_instance && mask.as_ref().is_some_and(|m| m.get(i) == Some(&true)) {
            CongrKind::Eq
        } else if p.info.is_instance {
            // `shouldUseSubsingletonInst info result i`
            let sub = p.is_dec_inst
                && p.back_deps
                    .iter()
                    .any(|&j| kinds.get(j as usize) == Some(&CongrKind::Eq));
            if sub {
                CongrKind::SubsingletonInst
            } else {
                CongrKind::Fixed
            }
        } else {
            CongrKind::Eq
        };
        kinds.push(k);
    }
    // `fixKindsForDependencies info kinds`
    for i in 0..n {
        for j in i + 1..n {
            if info.params[j].back_deps.contains(&(i as u32))
                && matches!(kinds[j], CongrKind::Eq | CongrKind::Fixed)
            {
                kinds[i] = CongrKind::Fixed;
                break;
            }
        }
    }
    if kinds
        .iter()
        .all(|k| matches!(k, CongrKind::Fixed | CongrKind::Eq))
    {
        C::simp_congr_cache_none(chk, f);
        Ok(None)
    } else {
        Ok(Some(kinds))
    }
}

/// `tryAutoCongrTheorem? e` (Lean/Meta/Tactic/Simp/Types.lean), with `mkCongrSimp?`'s theorem:
/// a constant's `congr_simp` the environment already has, or `mkCongrSimpCore?`'s.
fn try_auto_congr_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<Res>> {
    let (f, args) = spine(chk, e);
    let Some(kinds) = congr_simp_kinds(chk, f)? else {
        return Ok(None);
    };
    // `go?`: with `congrConsts`, a constant's `congr_simp` theorem when its kinds are these (one
    // the environment does not have yet, `mkCongrSimpForConst?` would make: declines); otherwise
    // `mkCongrSimpCore?`, cached per function (`congrCache`).
    let global = match chk.st.expr_view(f) {
        ExprView::Const(c, us) if s.cfg.congr_consts => match C::simp_congr_simp_const(chk, c) {
            CongrConst::Realize => {
                return decline("simp: an automatically generated congruence theorem to make");
            }
            CongrConst::Absent => None,
            CongrConst::Found(thm_name, thm_kinds) => {
                let first = s.congr_consts.insert(f);
                if thm_kinds == kinds.iter().map(|k| k.index()).collect::<Vec<_>>() {
                    let thm = chk.st.mk_const(thm_name, us);
                    if first && s.traces.congr_thm {
                        C::simp_trace(chk, SimpTrace::CongrThmGlobal { thm });
                    }
                    Some(thm)
                } else {
                    if first && s.traces.congr_thm {
                        C::simp_trace(chk, SimpTrace::CongrThmArgKinds { decl: c });
                    }
                    None
                }
            }
        },
        _ => None,
    };
    let (proof0, mut ty, kinds) = match global {
        Some(p) => (p, crate::infer::infer_type(chk, p)?, kinds),
        None => {
            let thm = match s.auto_congr.get(&f) {
                Some(t) => t.clone(),
                None => {
                    let t = congr_core::mk_congr_simp_core(chk, f, &kinds)?.map(std::rc::Rc::new);
                    s.auto_congr.insert(f, t.clone());
                    t
                }
            };
            let Some(thm) = thm else {
                return Ok(None);
            };
            (thm.proof, thm.ty, thm.kinds.clone())
        }
    };
    if kinds.len() != args.len() {
        return Ok(None);
    }
    let infos = crate::funinfo::full_fun_info(chk, f, args.len())?;
    let (mut simplified, mut has_proof, mut has_cast) = (false, false, false);
    let mut args_new: Vec<ExprId> = Vec::with_capacity(args.len());
    let mut arg_results: Vec<Res> = Vec::new();
    for (i, (&a, &k)) in args.iter().zip(&kinds).enumerate() {
        if s.cfg.ground && infos.params.get(i).is_some_and(|p| p.info.is_instance) {
            args_new.push(a);
            continue;
        }
        match k {
            CongrKind::Fixed => {
                let a2 = dsimp(chk, s, a)?;
                if !crate::defeq::eqv(chk, a, a2) {
                    simplified = true;
                }
                args_new.push(a2);
            }
            CongrKind::Cast => {
                has_cast = true;
                args_new.push(a);
            }
            CongrKind::SubsingletonInst => args_new.push(a),
            CongrKind::Eq => {
                let r = simp(chk, s, a)?;
                if r.proof.is_some() {
                    has_proof = true;
                }
                if !crate::defeq::eqv(chk, a, r.expr) {
                    simplified = true;
                }
                args_new.push(r.expr);
                arg_results.push(r);
            }
        }
    }
    if !simplified {
        return Ok(Some(Res::of(e)));
    }
    if !has_proof && !has_cast {
        return Ok(Some(Res::of(chk.st.mk_apps(f, &args_new))));
    }
    let body = |chk: &Checker<'_, C>, t: ExprId| -> R<ExprId> {
        match chk.st.expr_view(t) {
            ExprView::Pi(_, _, b, _) => Ok(b),
            _ => decline("simp: a congruence theorem's type"),
        }
    };
    let mut proof = proof0;
    let mut subst: Vec<ExprId> = Vec::new();
    let mut j = 0;
    for ((&a, &a_new), &k) in args.iter().zip(&args_new).zip(&kinds) {
        proof = chk.st.mk_app(proof, a);
        ty = body(chk, ty)?;
        match k {
            CongrKind::Fixed => subst.push(a_new),
            CongrKind::Cast => subst.push(a),
            CongrKind::SubsingletonInst => {
                subst.push(a);
                let ExprView::Pi(_, d, _, _) = chk.st.expr_view(ty) else {
                    return decline("simp: a congruence theorem's type");
                };
                let cls_new = chk.instantiate_rev(d, &subst);
                let at = crate::infer::infer_type(chk, a)?;
                let inst_new = if crate::defeq::is_def_eq(chk, at, cls_new)? {
                    a
                } else {
                    match C::simp_synth_instance(chk, cls_new)? {
                        Some(v) => v,
                        None => {
                            if s.traces.congr {
                                let cls = inst(chk, cls_new);
                                C::simp_trace(chk, SimpTrace::CongrInstanceFailed { cls });
                            }
                            return Ok(None);
                        }
                    }
                };
                proof = chk.st.mk_app(proof, inst_new);
                subst.push(inst_new);
                ty = body(chk, ty)?;
            }
            CongrKind::Eq => {
                subst.push(a);
                let r = arg_results[j];
                j += 1;
                let ap = get_proof_prime(chk, a, r)?;
                proof = chk.st.mk_apps(proof, &[r.expr, ap]);
                subst.push(r.expr);
                subst.push(ap);
                let t1 = body(chk, ty)?;
                ty = body(chk, t1)?;
            }
        }
    }
    let t = chk.instantiate_rev(ty, &subst);
    let Some((_, _, rhs)) = eq_q(chk, t) else {
        return decline("simp: a congruence theorem that is not an equation");
    };
    let rhs = if has_cast {
        remove_unnecessary_casts(chk, rhs)
    } else {
        rhs
    };
    Ok(Some(if has_proof {
        Res {
            expr: rhs,
            proof: Some(proof),
            cache: true,
        }
    } else {
        Res::of(rhs)
    }))
}

/// `Result.getProof' source r` (Types.lean): the proof, `Eq.refl r.expr` when the terms are
/// definitionally equal at the call's transparency, else that reflexivity under an `id` type hint
/// (`mkExpectedTypeHint`).
fn get_proof_prime<C: SimpHost>(chk: &mut Checker<'_, C>, source: ExprId, r: Res) -> R<ExprId> {
    if let Some(p) = r.proof {
        return Ok(p);
    }
    if crate::defeq::is_def_eq(chk, source, r.expr)? {
        return mk_eq_refl(chk, r.expr);
    }
    let refl = mk_eq_refl(chk, r.expr)?;
    let eq = mk_eq(chk, source, r.expr)?;
    // `mkExpectedTypeHint refl eq`: `@id eq refl`
    let v = get_level(chk, eq)?;
    let idn = name(chk, "id");
    let ls = chk.st.intern_levels(&[v]);
    let idc = chk.st.mk_const(idn, ls);
    Ok(chk.st.mk_apps(idc, &[eq, refl]))
}

/// `removeUnnecessaryCasts e` (Types.lean): each argument that is `Eq.rec`/`Eq.ndrec` (six
/// arguments) of an `Eq.refl` proof replaced by its cast term, repeatedly.
fn remove_unnecessary_casts<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let (f, mut args) = spine(chk, e);
    let mut modified = false;
    for i in 0..args.len() {
        let mut a = args[i];
        while is_dummy_eq_rec(chk, a) {
            let (_, ra) = spine(chk, a);
            a = ra[3];
            modified = true;
        }
        args[i] = a;
    }
    if modified {
        chk.st.mk_apps(f, &args)
    } else {
        e
    }
}

/// `isDummyEqRec e`: `Eq.rec`/`Eq.ndrec` of six arguments whose last is an `Eq.refl` application.
fn is_dummy_eq_rec<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !(is_app_of_arity(chk, e, "Eq.rec", 6) || is_app_of_arity(chk, e, "Eq.ndrec", 6)) {
        return false;
    }
    let ExprView::App(_, last) = chk.st.expr_view(e) else {
        return false;
    };
    is_app_of(chk, last, "Eq.refl")
}

/// `simpAppUsingCongr e`
fn simp_app_using_congr<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Res> {
    let (f, args) = spine(chk, e);
    let infos = crate::funinfo::full_fun_info(chk, f, args.len())?;
    visit_app(chk, s, e, f, &infos, args.len())
}

/// `simpAppUsingCongr.visit e i`
fn visit_app<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    f0: ExprId,
    infos: &crate::funinfo::FullFunInfo,
    i: usize,
) -> R<Res> {
    if i == 0 {
        return simp(chk, s, f0);
    }
    C::simp_check_system(chk, STEP_HEARTBEATS, "simp")?;
    let i = i - 1;
    let ExprView::App(f, a) = chk.st.expr_view(e) else {
        unreachable!("an application")
    };
    let fr = visit_app(chk, s, f, f0, infos, i)?;
    if let Some(info) = infos.params.get(i) {
        if info.info.is_instance && (!s.cfg.instances || s.cfg.ground) {
            mk_congr_fun_prime(chk, e, fr, a)
        } else if !info.has_fwd_deps {
            let ra = simp(chk, s, a)?;
            mk_congr_prime(chk, e, fr, ra)
        } else if fn_type_is_arrow(chk, f)? {
            let ra = simp(chk, s, a)?;
            mk_congr_prime(chk, e, fr, ra)
        } else {
            let a2 = dsimp(chk, s, a)?;
            mk_congr_fun_prime(chk, e, fr, a2)
        }
    } else if fn_type_is_arrow(chk, f)? {
        let ra = simp(chk, s, a)?;
        mk_congr_prime(chk, e, fr, ra)
    } else {
        let a2 = dsimp(chk, s, a)?;
        mk_congr_fun_prime(chk, e, fr, a2)
    }
}

/// `(← whnfD (← inferType f)).isArrow`
fn fn_type_is_arrow<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId) -> R<bool> {
    let ty = infer_whnf_d(chk, f)?;
    Ok(match chk.st.expr_view(ty) {
        ExprView::Pi(_, _, b, _) => !crate::assign::has_loose_bvar(chk, b, 0),
        _ => false,
    })
}

/// `project? c i` (Lean/Meta/WHNF.lean): field `i` of `c`'s `whnf` when it is a constructor
/// application, a literal first its constructor's (`projectCore?`'s `toCtorIfLit`).
fn project<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: ExprId, i: u32) -> R<Option<ExprId>> {
    let w = chk.whnf(c)?;
    let w = match chk.st.expr_view(w) {
        // `Nat.zero`, which has no field, or `Nat.succ (n - 1)`.
        ExprView::NatSmall(_) | ExprView::NatBig(_) => {
            let Some(n) = crate::simp_arith::raw_nat(chk, w) else {
                return Ok(None);
            };
            if n == slean_term::BigUint::ZERO || i != 0 {
                return Ok(None);
            }
            return Ok(Some(chk.st.mk_nat_lit(&(n - 1u32))));
        }
        // `whnf (String.ofList (toExpr s.toList))`
        ExprView::Str(s) => {
            let chars: Vec<char> = chk.st.str(s).chars().collect();
            let ch = mk_const(chk, "Char", &[]);
            let of_nat = mk_const(chk, "Char.ofNat", &[]);
            let cons = mk_const(chk, "List.cons", &[LevelId::ZERO]);
            let nil = mk_const(chk, "List.nil", &[LevelId::ZERO]);
            let mut l = chk.st.mk_app(nil, ch);
            for c in chars.into_iter().rev() {
                let code = chk.st.mk_nat_small(u64::from(u32::from(c)));
                let c = chk.st.mk_app(of_nat, code);
                l = chk.st.mk_apps(cons, &[ch, c, l]);
            }
            let of_list = mk_const(chk, "String.ofList", &[]);
            let s = chk.st.mk_app(of_list, l);
            chk.whnf(s)?
        }
        _ => w,
    };
    let (h, args) = spine(chk, w);
    let ExprView::Const(k, _) = chk.st.expr_view(h) else {
        return Ok(None);
    };
    let Some(info) = chk.find_or_load_const(k) else {
        return Ok(None);
    };
    let slean_term::decl::ConstantInfo::Ctor(cv) = &*info else {
        return Ok(None);
    };
    Ok(args.get(cv.num_params as usize + i as usize).copied())
}

/// `reduceProj? e` (Lean/Meta/WHNF.lean)
fn reduce_proj<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    match chk.st.expr_view(e) {
        ExprView::Proj(_, i, c) => project(chk, c, i),
        _ => Ok(None),
    }
}

/// `isConstructorApp e` (Lean/Meta/CtorRecognizer.lean) on a term that is not a literal (one is
/// declined).
fn is_constructor_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    let e = inst(chk, e);
    if matches!(
        chk.st.expr_view(e),
        ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_)
    ) {
        return decline("simp: isConstructorApp of a literal");
    }
    let (h, args) = spine(chk, e);
    let ExprView::Const(k, _) = chk.st.expr_view(h) else {
        return Ok(false);
    };
    Ok(match chk.find_or_load_const(k).as_deref() {
        Some(slean_term::decl::ConstantInfo::Ctor(cv)) => {
            (cv.num_params + cv.num_fields) as usize == args.len()
        }
        _ => false,
    })
}

/// `reduceProjFn? e` (Lean/Meta/Tactic/Simp/Main.lean)
fn reduce_proj_fn<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    meta_cfg: Config,
    e: ExprId,
) -> R<Option<ExprId>> {
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    let Some(pi) = C::projection_info(chk, c) else {
        return Ok(None);
    };
    // `reduceProjCont?`: `reduceProj?` on the unfolded term's head, its arguments put back.
    let cont = |chk: &mut Checker<'_, C>, e2: Option<ExprId>| -> R<Option<ExprId>> {
        let Some(e2) = e2 else {
            return Ok(None);
        };
        let (h, args) = spine(chk, e2);
        match with_cfg(chk, meta_cfg, |chk| reduce_proj(chk, h))? {
            Some(f) => Ok(Some(chk.st.mk_apps(f, &args))),
            None => Ok(None),
        }
    };
    if pi.from_class {
        if C::simp_decl_to_unfold(chk, c) {
            // The user asked to unfold it: `withReducibleAndInstances <| unfoldDefinition? e`,
            // recorded when it unfolds.
            let mut cfg = chk.ctx.config();
            cfg.transparency = Transparency::Instances;
            let e2 = with_cfg(chk, cfg, |chk| crate::defeq::unfold_definition(chk, e))?;
            if e2.is_some() {
                C::simp_record_decl(chk, c);
            }
            return Ok(e2);
        }
        let (_, args) = spine(chk, e);
        if args.len() <= pi.num_params as usize {
            return Ok(None);
        }
        if !is_constructor_app(chk, args[pi.num_params as usize])? {
            return Ok(None);
        }
        // `unfoldDefinitionAny? e`; with `backward.whnf.reducibleClassField` the unfolding already
        // reduced the projection.
        let e2 = C::with_ignore_transparency(chk, |chk| crate::defeq::unfold_definition(chk, e))?;
        if C::reducible_class_field(chk) {
            Ok(e2)
        } else {
            cont(chk, e2)
        }
    } else {
        let e2 = crate::defeq::unfold_definition(chk, e)?;
        cont(chk, e2)
    }
}

/// `reduceStep e`
fn reduce_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    let f = chk.st.app_head(e);
    if let ExprView::MVar(_) = chk.st.expr_view(f) {
        return Ok(inst(chk, e));
    }
    let cfg = s.cfg;
    let meta_cfg = s.meta_cfg;
    let trace_unfold = s.traces.rewrite;
    with_cfg(chk, meta_cfg, |chk| {
        if cfg.beta && matches!(chk.st.expr_view(f), ExprView::Lam(..)) {
            // `f.isHeadBetaTargetFn false`: a lambda (an `mdata` around one is not);
            // `f.betaRev e.getAppRevArgs`.
            let (f, args) = spine(chk, e);
            return Ok(crate::beta_rev(chk, f, &args, false));
        }
        if cfg.proj {
            if let Some(r) = reduce_proj(chk, e)? {
                return Ok(r);
            }
            if let Some(r) = reduce_proj_fn(chk, meta_cfg, e)? {
                return Ok(r);
            }
        }
        // `reduceRecMatcher? e`: a matcher's application, a recursor's or a quotient's on a
        // constructor, an auxiliary recursor (`casesOn`, ...) or `noConfusion` unfolded: Meta's
        // `whnfCore` reductions the kernel does not know.
        if cfg.iota
            && matches!(chk.st.expr_view(e), ExprView::App(..))
            && let Some(r) = C::reduce_app(chk, e)?
        {
            return Ok(r);
        }
        // `zeta` (a `have` too under `zetaHave`): `expandLet b #[v]`; else under `zetaUnused`,
        // a body that does not use the variable: `consumeUnusedLet b`.
        if let ExprView::Let(_, _, v, b, nondep) = chk.st.expr_view(e) {
            if cfg.zeta && (!nondep || cfg.zeta_have) {
                return Ok(expand_let(chk, b, vec![v], cfg.zeta_have));
            }
            if cfg.zeta_unused && chk.st.expr(b).loose_bvar_range() == 0 {
                return Ok(consume_unused_let(chk, b));
            }
        }
        match unfold(chk, &cfg, e)? {
            Some(e2) => {
                if trace_unfold {
                    let f = chk.st.app_head(e);
                    let (e, e2) = (inst(chk, e), inst(chk, e2));
                    C::simp_trace(chk, SimpTrace::Unfold { f, e, e2 });
                }
                Ok(e2)
            }
            None => fold_raw_nat_lit(chk, e),
        }
    })
}

/// `expandLet e vs zetaHave` (Lean/Meta/WHNF.lean): the `let`s (and `have`s under `zetaHave`) at
/// the head of `e` instantiated with their values, `vs` the outer ones'.
fn expand_let<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    mut e: ExprId,
    mut vs: Vec<ExprId>,
    zeta_have: bool,
) -> ExprId {
    loop {
        match chk.st.expr_view(e) {
            ExprView::Let(_, _, v, b, nondep) if !nondep || zeta_have => {
                let v = chk.instantiate_rev(v, &vs);
                vs.push(v);
                e = b;
            }
            _ => return chk.instantiate_rev(e, &vs),
        }
    }
}

/// `consumeUnusedLet e (consumeNondep := false)` (Lean/Meta/WHNF.lean): the `let`s at the head of
/// `e` whose bodies have no loose bound variable dropped (not `have`s).
fn consume_unused_let<C: SimpHost>(chk: &mut Checker<'_, C>, mut e: ExprId) -> ExprId {
    while let ExprView::Let(_, _, _, b, nondep) = chk.st.expr_view(e) {
        if chk.st.expr(b).loose_bvar_range() > 0 || nondep {
            break;
        }
        e = b;
    }
    e
}

/// `reduce e`
fn reduce<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<ExprId> {
    with_inc_rec_depth(chk, s, |chk, s| {
        let e2 = reduce_step(chk, s, e)?;
        if crate::defeq::eqv(chk, e2, e) {
            Ok(e2)
        } else {
            reduce(chk, s, e2)
        }
    })
}

/// `foldRawNatLit e`: a raw literal as its `OfNat.ofNat` form (`toExpr n`: `mkNatLit n`), unless
/// `OfNat.ofNat` is to unfold (issue #788).
fn fold_raw_nat_lit<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    if let Some(n) = crate::simp_arith::raw_nat(chk, e) {
        let ofnat = name(chk, "OfNat.ofNat");
        if !C::simp_decl_to_unfold(chk, ofnat) {
            return Ok(crate::offset::mk_nat_lit(chk, &n));
        }
    }
    Ok(e)
}

/// `unfold? e`
fn unfold<C: SimpHost>(chk: &mut Checker<'_, C>, cfg: &SimpConfig, e: ExprId) -> R<Option<ExprId>> {
    let (f, args) = spine(chk, e);
    let ExprView::Const(fname, _) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    if C::projection_info(chk, fname).is_some() {
        return Ok(None);
    }
    if cfg.auto_unfold {
        // `ctx.simpTheorems.isErased (.decl fName)`
        if C::simp_decl_erased(chk, fname) {
            return Ok(None);
        }
        let r = if C::simp_has_smart_unfolding_decl(chk, fname) {
            unfold_definition_any(chk, e, fname, args.len())?
        } else if is_match_def(chk, fname) {
            let Some(v) = unfold_definition_any(chk, e, fname, args.len())? else {
                return Ok(None);
            };
            handed(
                C::simp_reduce_matcher(chk, v)?,
                "simp: autoUnfold's reduceMatcher?",
            )?
        } else {
            None
        };
        if r.is_some() {
            // `recordSimpTheorem (.decl fName)`
            C::simp_record_decl(chk, fname);
        }
        return Ok(r);
    }
    if !C::simp_decl_to_unfold(chk, fname) {
        return Ok(None);
    }
    // `unfoldDeclToUnfold?`: a partial application is not unfolded (issue #2042) unless
    // `unfoldPartialApp` or smart unfolding.
    if !cfg.unfold_partial_app && !C::simp_smart_unfolding(chk, fname) {
        // `cinfo.value?`, its `getNumHeadLambdas`.
        let Some(value) = chk.constant_value(fname) else {
            return Ok(None);
        };
        let mut arity = 0;
        let mut v = value;
        while let ExprView::Lam(_, _, b, _) = chk.st.expr_view(v) {
            arity += 1;
            v = b;
        }
        if arity > args.len() {
            return Ok(None);
        }
    }
    let r = unfold_definition_any(chk, e, fname, args.len())?;
    if r.is_some() {
        // `recordSimpTheorem (.decl fName)`
        C::simp_record_decl(chk, fname);
    }
    Ok(r)
}

/// `isMatchDef fName` (Simp/Main.lean): a definition whose value, past its `fun`s, is a matcher's
/// application.
fn is_match_def<C: SimpHost>(chk: &mut Checker<'_, C>, fname: NameId) -> bool {
    let Some(mut v) = chk.constant_value(fname) else {
        return false;
    };
    if !matches!(
        chk.find_or_load_const(fname).as_deref(),
        Some(slean_term::decl::ConstantInfo::Defn(_))
    ) {
        return false;
    }
    while let ExprView::Lam(_, _, b, _) = chk.st.expr_view(v) {
        v = b;
    }
    matches!(chk.st.expr_view(chk.st.app_head(v)), ExprView::Const(c, _) if C::is_matcher(chk, c))
}

/// `unfoldDefinitionAny? e` (Simp/Main.lean) of `e`, the constant `fname` applied to `nargs`
/// arguments: an irreducible definition is never unfolded, which Mathlib's `irreducible_def`
/// relies on (its `foo_def` equation rewrites instead).
fn unfold_definition_any<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    fname: NameId,
    nargs: usize,
) -> R<Option<ExprId>> {
    if C::simp_is_irreducible(chk, fname) {
        return Ok(None);
    }
    let r = if nargs == 0 {
        // `unfoldDefinitionAny?` of a constant alone: none with a smart unfolding body, else its
        // value at its universe levels (`deltaDefinition`).
        if C::simp_smart_unfolding(chk, fname) {
            None
        } else if matches!(
            chk.find_or_load_const(fname).as_deref(),
            Some(slean_term::decl::ConstantInfo::Thm(_))
        ) {
            return decline("simp: unfolding a theorem");
        } else {
            chk.unfold_head_definition(e)
        }
    } else {
        // `unfoldDefinitionAny? e`: the head unfolded whatever the transparency, smart
        // unfolding's matcher reduced at the call's own (`withReducible` in `Simp.main`).
        C::with_ignore_transparency(chk, |chk| crate::defeq::unfold_definition(chk, e))?
    };
    Ok(r)
}

/// `Simp.mkCongr r₁ r₂` (Types.lean): `mkApp`, its proof `Meta.mkCongrFun`/`mkCongrArg`/
/// `mkCongr` of the proofs there are.
fn res_mk_congr<C: SimpHost>(chk: &mut Checker<'_, C>, r1: Res, r2: Res) -> R<Res> {
    let e = chk.st.mk_app(r1.expr, r2.expr);
    let proof = match (r1.proof, r2.proof) {
        (None, None) => None,
        (Some(h), None) => Some(mk_congr_fun(chk, h, r2.expr)?),
        (None, Some(h)) => Some(mk_congr_arg(chk, r1.expr, h)?),
        (Some(h1), Some(h2)) => Some(mk_congr_meta(chk, h1, h2)?),
    };
    Ok(Res {
        expr: e,
        proof,
        cache: true,
    })
}

/// `Simp.mkCongrFun r a` (Types.lean)
fn res_mk_congr_fun<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, a: ExprId) -> R<Res> {
    let e = chk.st.mk_app(r.expr, a);
    let proof = match r.proof {
        None => None,
        Some(h) => Some(mk_congr_fun(chk, h, a)?),
    };
    Ok(Res {
        expr: e,
        proof,
        cache: true,
    })
}

/// `Meta.mkCongr h₁ h₂` (Lean/Meta/AppBuilder.lean)
fn mk_congr_meta<C: SimpHost>(chk: &mut Checker<'_, C>, h1: ExprId, h2: ExprId) -> R<ExprId> {
    // `h.isAppOf ``Eq.refl`, then `h.appArg!`
    let refl = name(chk, "Eq.refl");
    let refl_arg = |chk: &Checker<'_, C>, h: ExprId| match chk.st.expr_view(h) {
        ExprView::App(_, a) => {
            matches!(chk.st.expr_view(chk.st.app_head(h)), ExprView::Const(c, _) if c == refl)
                .then_some(a)
        }
        _ => None,
    };
    if let Some(a) = refl_arg(chk, h1) {
        return mk_congr_arg(chk, a, h2);
    }
    if let Some(a) = refl_arg(chk, h2) {
        return mk_congr_fun(chk, h1, a);
    }
    let t1 = infer_whnf_d(chk, h1)?;
    let t2 = infer_whnf_d(chk, h2)?;
    let (Some((rho, f, g)), Some((alpha, a, b))) = (eq_q(chk, t1), eq_q(chk, t2)) else {
        return decline("simp: mkCongr of a non-equality");
    };
    let rho = crate::funinfo::default_whnf(chk, rho)?;
    let Some((_, beta_)) = arrow_q(chk, rho) else {
        return decline("simp: mkCongr of a dependent function");
    };
    let u = get_level(chk, alpha)?;
    let v = get_level(chk, beta_)?;
    let k = mk_const(chk, "congr", &[u, v]);
    Ok(chk.st.mk_apps(k, &[alpha, beta_, f, g, a, b, h1, h2]))
}

/// `simpMatch e` (Rewrite.lean): with `iota`, `reduceRecMatcher?` at the meta configuration,
/// then a matcher's discriminants (`simpMatchDiscrs?`), then its equation theorems
/// (`simpMatchCore`) when the environment has them (`Match.getEquationsFor` would make them
/// otherwise: declined).
fn simp_match<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Option<Step>> {
    if !s.cfg.iota {
        return Ok(None);
    }
    // `reduceRecMatcher?`: annotations consumed, an application.
    let e0 = crate::simp_arith::consume_mdata(chk, e);
    if matches!(chk.st.expr_view(e0), ExprView::App(..)) {
        let meta_cfg = s.meta_cfg;
        if let Some(r) = with_cfg(chk, meta_cfg, |chk| C::reduce_app(chk, e0))? {
            return Ok(Some(Step::Visit(Res::of(r))));
        }
    }
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    if !C::is_matcher(chk, c) {
        return Ok(None);
    }
    let (Some((prefix, ndiscrs)), Some(arity)) =
        (C::matcher_discrs(chk, c), C::matcher_arity(chk, c))
    else {
        return decline("simp: simpMatch without the matcher's information");
    };
    if let Some(r) =
        simp_match_discrs(chk, s, e, prefix as usize, ndiscrs as usize, arity as usize)?
    {
        return Ok(Some(Step::Visit(r)));
    }
    Ok(simp_match_core(chk, s, e, c)?.map(Step::Visit))
}

/// `simpMatchCore matcherName e`: each equation theorem of the matcher `c` by `withReducible <|
/// tryTheorem? e thm` (extra arguments retried), the first that applies.
pub fn simp_match_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    c: NameId,
) -> R<Option<Res>> {
    let Some(eqns) = C::simp_match_eqns(chk, c) else {
        return decline("simp: simpMatch's equation theorems");
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    for thm in eqns {
        if let Some(r) = with_cfg(chk, cfg, |chk| try_theorem(chk, s, e, &thm))? {
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `simpMatchDiscrs? info e`: the discriminants simplified (`simp` where no later argument
/// depends on them or the function is an arrow there, else `dsimp`), if one changed.
pub fn simp_match_discrs<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    prefix: usize,
    ndiscrs: usize,
    arity: usize,
) -> R<Option<Res>> {
    let (head, all) = spine(chk, e);
    if all.len() < arity {
        return Ok(None);
    }
    let n = all.len() - prefix;
    // `e.stripArgsN n`
    let f = chk.st.mk_apps(head, &all[..prefix]);
    let infos = crate::funinfo::full_fun_info(chk, f, n)?;
    let args = &all[prefix..];
    let mut r = Res::of(f);
    let mut modified = false;
    for (i, &arg) in args.iter().enumerate().take(ndiscrs) {
        let no_fwd = i < infos.params.len() && !infos.params[i].has_fwd_deps;
        let simp_it = no_fwd || {
            let t = infer_whnf_d(chk, r.expr)?;
            arrow_q(chk, t).is_some()
        };
        if simp_it {
            let a2 = simp(chk, s, arg)?;
            if !slean_kernel::expr_eqv(&chk.st, a2.expr, arg) {
                modified = true;
            }
            r = res_mk_congr(chk, r, a2)?;
        } else {
            let a2 = dsimp(chk, s, arg)?;
            if !slean_kernel::expr_eqv(&chk.st, a2, arg) {
                modified = true;
            }
            r = res_mk_congr_fun(chk, r, a2)?;
        }
    }
    if !modified {
        return Ok(None);
    }
    for &a in &args[ndiscrs..] {
        r = res_mk_congr_fun(chk, r, a)?;
    }
    Ok(Some(r))
}

/// The answer of a call into Lean, or a decline `why` where the call could not be made.
fn handed<T>(r: Option<T>, why: &'static str) -> R<T> {
    match r {
        Some(r) => Ok(r),
        None => decline(why),
    }
}

/// `pre e`: with the default methods `preDefault` (`rewritePre`, `simpMatch`, the simprocs and
/// `simpUsingDecide`), other methods' `pre` run by Lean.
fn pre<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if s.custom_methods {
        let ctx = s.call_ctx(false);
        return handed(
            C::simp_methods_step(chk, false, e, ctx)?,
            "simp: the methods' pre",
        );
    }
    pre_default(chk, s, e)
}

/// `preDefault s e` (`preSEval s e` under `seval`).
fn pre_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    // `rewritePre`
    let n = C::simp_tree_count(chk);
    for i in 0..n {
        if let Some(r) = rewrite(chk, s, e, i, false, false)? {
            return Ok(Step::Visit(r));
        }
    }
    if let Some(step) = simp_match(chk, s, e)? {
        return Ok(step);
    }
    // `userPreSimprocs >> simpUsingDecide` (`preSEval`: `userPreSimprocs`).
    let step = simproc::user_simprocs(chk, s, e, false)?.unwrap_or(Step::Continue(None));
    if s.seval {
        return Ok(step);
    }
    and_then(chk, s, e, step, |chk, s, e| {
        simproc::simp_using_decide(chk, s, e)
    })
}

/// `f >> g` (`Simproc.andThen`) after `f`'s step at `e`: `g` on a `.continue`'s term, composed
/// with its result (`mkEqTransResultStep`); `f`'s `.done` or `.visit` stands.
fn and_then<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    step: Step,
    g: impl FnOnce(&mut Checker<'_, C>, &mut Simp, ExprId) -> R<Step>,
) -> R<Step> {
    match step {
        Step::Continue(None) => g(chk, s, e),
        Step::Continue(Some(r)) => {
            let step = g(chk, s, r.expr)?;
            mk_eq_trans_result_step(chk, r, step)
        }
        step => Ok(step),
    }
}

/// `post e`: with the default methods `postDefault` (`rewritePost`, the simprocs, `simpGround`,
/// `simpArith` and `simpUsingDecide`), other methods' `post` run by Lean.
fn post<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if s.custom_methods {
        let ctx = s.call_ctx(false);
        return handed(
            C::simp_methods_step(chk, true, e, ctx)?,
            "simp: the methods' post",
        );
    }
    post_default(chk, s, e)
}

/// `postDefault s e` (`postSEval s e` under `seval`).
fn post_default<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    let n = C::simp_tree_count(chk);
    for i in 0..n {
        if let Some(r) = rewrite(chk, s, e, i, true, false)? {
            return Ok(Step::Visit(r));
        }
    }
    // `userPostSimprocs >> simpGround >> simpArith >> simpUsingDecide` (`postSEval`:
    // `userPostSimprocs >> sevalGround`).
    let step = simproc::user_simprocs(chk, s, e, true)?.unwrap_or(Step::Continue(None));
    if s.seval {
        return and_then(chk, s, e, step, seval_ground);
    }
    let step = and_then(chk, s, e, step, simp_ground_step)?;
    let step = and_then(chk, s, e, step, simp_arith_step)?;
    and_then(chk, s, e, step, |chk, s, e| {
        simproc::simp_using_decide(chk, s, e)
    })
}

/// `simpGround e` as a step (`ground` off: `.continue`): Lean's, whose `seval` runs `simp` with
/// the `seval` methods and theorems, the engine's again.
fn simp_ground_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if !s.cfg.ground {
        return Ok(Step::Continue(None));
    }
    let ctx = s.call_ctx(false);
    handed(C::simp_ground(chk, e, ctx)?, "simp: simpGround")
}

/// `sevalGround e`: a ground application of a constant neither erased nor a matcher, rewritten
/// by the first of its equation theorems that applies (`getEqnsFor?`), or, without any, unfolded
/// (its value at its levels, beta reduced with `useZeta`).
fn seval_ground<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if chk.st.expr(e).has_expr_mvar() || chk.st.expr(e).has_fvar() {
        return Ok(Step::Continue(None));
    }
    let (f, args) = spine(chk, e);
    let ExprView::Const(c, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    if C::simp_decl_erased(chk, c) || C::is_matcher(chk, c) {
        return Ok(Step::Continue(None));
    }
    if let Some(eqns) = C::simp_ground_eqns(chk, c)? {
        for thm in eqns {
            if let Some(r) = try_theorem(chk, s, e, &thm)? {
                if s.traces.ground {
                    let (e, r) = (inst(chk, e), inst(chk, r.expr));
                    C::simp_trace(chk, SimpTrace::GroundUnfolded { e, r });
                }
                return Ok(Step::Visit(r));
            }
        }
        return Ok(Step::Continue(None));
    }
    // `e.isConst`: a constant that takes arguments is not unfolded.
    if args.is_empty() {
        let t = crate::infer::infer_type(chk, e)?;
        let mut cfg = chk.ctx.config();
        cfg.transparency = Transparency::Default;
        let t = with_cfg(chk, cfg, |chk| chk.whnf(t))?;
        if matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
            return Ok(Step::Continue(None));
        }
    }
    // `info.hasValue && info.levelParams.length == lvls.length`
    let Some(info) = chk.find_or_load_const(c) else {
        return Ok(Step::Continue(None));
    };
    let lps = info.cval().level_params.clone();
    let us: Vec<LevelId> = chk.st.levels(ls).to_vec();
    let Some(value) = chk.constant_value(c) else {
        return Ok(Step::Continue(None));
    };
    if lps.len() != us.len() {
        return Ok(Step::Continue(None));
    }
    let body = crate::level::instantiate_level_params(chk, value, &lps, &us);
    let e2 = crate::beta_rev(chk, body, &args, true);
    if s.traces.ground {
        let (ei, e2i) = (inst(chk, e), inst(chk, e2));
        C::simp_trace(chk, SimpTrace::GroundDelta { e: ei, e2: e2i });
    }
    Ok(Step::Visit(Res::of(e2)))
}

/// `dischargeGround e`: `e` simplified (`seval`'s `simp`); at `True`, `mkOfEqTrue` of its proof.
fn discharge_ground<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let r = simp(chk, s, e)?;
    // `r.expr.isTrue`
    let t = crate::simp_arith::cleanup_annotations(chk, r.expr);
    let tru = name(chk, "True");
    if !matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == tru) {
        return Ok(None);
    }
    let h = get_proof(chk, r)?;
    // `mkOfEqTrue h`: `eq_true _ h` gives `h` back, else `mkAppM ``of_eq_true #[h]`.
    if let Some(a) = crate::simp_arith::match_app_meta(chk, h, "eq_true", 2) {
        return Ok(Some(a[1]));
    }
    mk_app_m(chk, "of_eq_true", &[h]).map(Some)
}

/// `simpArith e` as a step (`arith` off: `.continue`).
fn simp_arith_step<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, e: ExprId) -> R<Step> {
    if !s.cfg.arith {
        return Ok(Step::Continue(None));
    }
    Ok(match crate::simp_arith::simp_arith(chk, e, s.parent)? {
        crate::simp_arith::Arith::None => Step::Continue(None),
        crate::simp_arith::Arith::Visit(expr, proof) => Step::Visit(Res {
            expr,
            proof: Some(proof),
            cache: true,
        }),
        crate::simp_arith::Arith::Uncached => Step::Continue(Some(Res {
            expr: e,
            proof: None,
            cache: false,
        })),
    })
}

/// `mkEqTransResultStep r s`
fn mk_eq_trans_result_step<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res, s: Step) -> R<Step> {
    Ok(match s {
        Step::Done(r2) => Step::Done(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?),
        Step::Visit(r2) => Step::Visit(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?),
        Step::Continue(None) => Step::Continue(Some(r)),
        Step::Continue(Some(r2)) => {
            Step::Continue(Some(mk_eq_trans_opt(chk, r.proof, r.cache, r2)?))
        }
    })
}

/// `rewrite? e thms.post (or .pre) thms.erased` with `index := true` (`rewriteUsingIndex?`).
fn rewrite<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    i: usize,
    post: bool,
    rfl_only: bool,
) -> R<Option<Res>> {
    if !s.cfg.index {
        return rewrite_no_index(chk, s, e, i, post, rfl_only);
    }
    let index_cfg = s.index_cfg;
    // `withNewLemmas` added the local hypotheses' theorems to the first tree's `post` side.
    let overlay = (i == 0 && post && !s.overlay.is_empty()).then(|| s.overlay.clone());
    let candidates = with_cfg(chk, index_cfg, |chk| {
        C::simp_candidates(chk, i, post, e, overlay.as_ref())
    })?;
    if candidates.is_empty() {
        return Ok(None);
    }
    let mut cands: Vec<(SimpThm, u32)> = Vec::with_capacity(candidates.len());
    for (t, k) in candidates {
        let thm = match t {
            SimpCand::Thm(t) => C::simp_thm(chk, t)?,
            SimpCand::Local(j) => s.local_thms[j as usize].1.clone(),
        };
        cands.push((thm, k));
    }
    // `insertionSort fun e₁ e₂ => e₁.1.priority > e₂.1.priority` (stable).
    for j in 1..cands.len() {
        let mut k = j;
        while k > 0 && cands[k].0.priority > cands[k - 1].0.priority {
            cands.swap(k, k - 1);
            k -= 1;
        }
    }
    for (thm, extra) in cands {
        C::simp_check_system(chk, 0, "simp")?;
        // A local hypothesis's origin is a new variable, in no erased set.
        if thm.proof.is_none() && C::simp_erased(chk, i, thm.origin) {
            continue;
        }
        // `rflOnly`: only `rfl` theorems (and `[backward_defeq]` ones under `useBackward`).
        if rfl_only && !(thm.rfl || (thm.backward_rfl && C::simp_use_backward_defeq(chk))) {
            continue;
        }
        if let Some(r) = try_theorem_with_extra_args(chk, s, e, &thm, extra as usize)? {
            if s.traces.backward_defeq && rfl_only && !thm.rfl && thm.backward_rfl {
                let e = inst(chk, e);
                let origin = thm.origin;
                C::simp_trace(chk, SimpTrace::BackwardDefEq { origin, e });
            }
            return Ok(Some(r));
        }
    }
    Ok(None)
}

/// `rewrite?`'s `rewriteNoIndex?` (`index := false`): each theorem under `e`'s root key
/// (`getMatchLiberal`), by priority, tried on `e` with the arguments it has past the theorem's
/// left-hand side as extra arguments; under `diagnostics`, the theorem that rewrites recorded
/// when the index would not have found it (`diagnoseWhenNoIndex`).
fn rewrite_no_index<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    i: usize,
    post: bool,
    rfl_only: bool,
) -> R<Option<Res>> {
    let index_cfg = s.index_cfg;
    let overlay = (i == 0 && post && !s.overlay.is_empty()).then(|| s.overlay.clone());
    let (candidates, num_args) = with_cfg(chk, index_cfg, |chk| {
        C::simp_candidates_liberal(chk, i, post, e, overlay.as_ref())
    })?;
    if candidates.is_empty() {
        return Ok(None);
    }
    let mut cands: Vec<(SimpThm, SimpCand)> = Vec::with_capacity(candidates.len());
    for c in candidates {
        let thm = match c {
            SimpCand::Thm(t) => C::simp_thm(chk, t)?,
            SimpCand::Local(j) => s.local_thms[j as usize].1.clone(),
        };
        cands.push((thm, c));
    }
    // `insertionSort fun e₁ e₂ => e₁.priority > e₂.priority` (stable).
    for j in 1..cands.len() {
        let mut k = j;
        while k > 0 && cands[k].0.priority > cands[k - 1].0.priority {
            cands.swap(k, k - 1);
            k -= 1;
        }
    }
    let use_backward = C::simp_use_backward_defeq(chk);
    for (thm, cand) in cands {
        C::simp_check_system(chk, 0, "simp")?;
        if thm.proof.is_none() && C::simp_erased(chk, i, thm.origin) {
            continue;
        }
        if rfl_only && !(thm.rfl || (use_backward && thm.backward_rfl)) {
            continue;
        }
        let named = s.traces.rewrite || s.traces.unify || s.traces.discharge;
        let r = crate::with_new_mctx_depth(chk, |chk| {
            let val = thm_value(chk, &thm)?;
            let ty = crate::infer::infer_type(chk, val)?;
            let (xs, bis, ty) = forall_meta_telescope_reducing(chk, ty, named)?;
            let ty = inst(chk, ty);
            let ty = chk.whnf(ty)?;
            let Some((_, lhs, _)) = eq_q(chk, ty) else {
                return decline("simp: a simp theorem that is not an equation");
            };
            let lhs_args = spine(chk, lhs).1.len() as u32;
            let extra = num_args.saturating_sub(lhs_args) as usize;
            // `e.appArg!` past `e`'s arguments (its `reduceDT` form had more): Lean's panic.
            if extra > spine(chk, e).1.len() {
                return decline("simp: index := false: extra arguments past the term's");
            }
            try_theorem_core(chk, s, lhs, &xs, &bis, val, ty, e, &thm, extra)
        })?;
        let Some(r) = r else {
            continue;
        };
        if s.traces.backward_defeq && rfl_only && !thm.rfl && thm.backward_rfl {
            let e = inst(chk, e);
            let origin = thm.origin;
            C::simp_trace(chk, SimpTrace::BackwardDefEq { origin, e });
        }
        // `diagnoseWhenNoIndex thm`
        if s.diag {
            let indexed = with_cfg(chk, index_cfg, |chk| {
                C::simp_candidates(chk, i, post, e, overlay.as_ref())
            })?;
            if !indexed.iter().any(|&(c, _)| c == cand) {
                match cand {
                    SimpCand::Thm(t) => C::simp_record_bad_keys(chk, t),
                    SimpCand::Local(_) => {
                        return decline("simp: a local hypothesis's theorem the index misses");
                    }
                }
            }
        }
        return Ok(Some(r));
    }
    Ok(None)
}

/// `SimpTheorem.getValue`
fn thm_value<C: SimpHost>(chk: &mut Checker<'_, C>, thm: &SimpThm) -> R<ExprId> {
    let proof = match thm.proof {
        Some(p) => p,
        None => C::simp_thm_proof(chk, thm.thm)?,
    };
    if let ExprView::Const(c, ls) = chk.st.expr_view(proof)
        && thm.level_params.is_empty()
    {
        let n = match chk.find_or_load_const(c) {
            Some(info) => info.cval().level_params.len(),
            None => return decline("simp: a simp theorem's constant"),
        };
        if n == 0 {
            return Ok(proof);
        }
        let _ = ls;
        let us: Vec<LevelId> = (0..n)
            .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
            .collect();
        let ls = chk.st.intern_levels(&us);
        return Ok(chk.st.mk_const(c, ls));
    }
    if thm.level_params.is_empty() {
        return Ok(proof);
    }
    let us: Vec<LevelId> = thm
        .level_params
        .iter()
        .map(|_| chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st))
        .collect();
    Ok(crate::level::instantiate_level_params(
        chk,
        proof,
        &thm.level_params,
        &us,
    ))
}

/// `forallMetaTelescopeReducing type`: a fresh metavariable per binder (synthetic for an
/// instance-implicit one), its binder infos and the body.
fn forall_meta_telescope_reducing<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    named: bool,
) -> R<(Vec<ExprId>, Vec<slean_term::BinderInfo>, ExprId)> {
    let mut xs = Vec::new();
    let mut bis = Vec::new();
    let mut t = ty;
    let mut j = 0;
    loop {
        if let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
            let d = chk.instantiate_rev(d, &xs[j..]);
            // `mkFreshExprMVar d k n`: an instance-implicit binder's is synthetic.
            let kind = if bi == slean_term::BinderInfo::InstImplicit {
                crate::MVarKind::Synthetic
            } else {
                crate::MVarKind::Natural
            };
            let scope = chk.ctx.mctx().current_lctx();
            let m = chk
                .ctx
                .mctx_mut()
                .mk_fresh_expr_mvar_in(&mut chk.st, d, kind, scope, 0);
            // `mkFreshExprMVar d k n`: a traced message names it by its binder.
            if named {
                C::simp_trace_mvar_name(chk, m, n);
            }
            xs.push(m);
            bis.push(bi);
            t = b;
            continue;
        }
        let body = chk.instantiate_rev(t, &xs[j..]);
        let w = chk.whnf(body)?;
        if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
            j = xs.len();
            t = w;
            continue;
        }
        return Ok((xs, bis, body));
    }
}

/// `tryTheoremWithExtraArgs? e thm numExtraArgs`
fn try_theorem_with_extra_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    thm: &SimpThm,
    num_extra: usize,
) -> R<Option<Res>> {
    // `withNewMCtxDepth` (`incDepth`: universe metavariables of the outer depths read-only too).
    crate::with_new_mctx_depth(chk, |chk| {
        let named = s.traces.rewrite || s.traces.unify || s.traces.discharge;
        let t = instantiate_theorem(chk, thm, named)?;
        try_theorem_core(chk, s, t.lhs, &t.xs, &t.bis, t.val, t.ty, e, thm, num_extra)
    })
}

/// `tryTheorem? e thm` (Lean/Meta/Tactic/Simp/Rewrite.lean, for `simpMatchCore`):
/// `tryTheoremCore` with no extra argument, then, failing, with the arguments `e` has past the
/// left-hand side's, in the same deeper context (what the first attempt assigned stays).
pub fn try_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    thm: &SimpThm,
) -> R<Option<Res>> {
    crate::with_new_mctx_depth(chk, |chk| {
        let named = s.traces.rewrite || s.traces.unify || s.traces.discharge;
        let t = instantiate_theorem(chk, thm, named)?;
        if let Some(r) = try_theorem_core(chk, s, t.lhs, &t.xs, &t.bis, t.val, t.ty, e, thm, 0)? {
            return Ok(Some(r));
        }
        let lhs_args = spine(chk, t.lhs).1.len();
        let e_args = spine(chk, e).1.len();
        if e_args <= lhs_args {
            return Ok(None);
        }
        try_theorem_core(
            chk,
            s,
            t.lhs,
            &t.xs,
            &t.bis,
            t.val,
            t.ty,
            e,
            thm,
            e_args - lhs_args,
        )
    })
}

/// A simp theorem made ready for `tryTheoremCore`: its value (`thm.getValue`), its type's
/// `forallMetaTelescopeReducing` metavariables and binder infos, the equation (`whnf` of the
/// instantiated type) and its left-hand side.
struct ThmInst {
    val: ExprId,
    xs: Vec<ExprId>,
    bis: Vec<slean_term::BinderInfo>,
    ty: ExprId,
    lhs: ExprId,
}

/// [`ThmInst`] of `thm`, at the current (new) depth; under `named`, its metavariables named by
/// their binders for the trace messages.
fn instantiate_theorem<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    thm: &SimpThm,
    named: bool,
) -> R<ThmInst> {
    let val = thm_value(chk, thm)?;
    let ty = crate::infer::infer_type(chk, val)?;
    let (xs, bis, ty) = forall_meta_telescope_reducing(chk, ty, named)?;
    let ty = inst(chk, ty);
    let ty = chk.whnf(ty)?;
    let Some((_, lhs, _)) = eq_q(chk, ty) else {
        return decline("simp: a simp theorem that is not an equation");
    };
    Ok(ThmInst {
        val,
        xs,
        bis,
        ty,
        lhs,
    })
}

/// `tryTheoremCore lhs xs bis val type e thm numExtraArgs`
#[allow(clippy::too_many_arguments)]
fn try_theorem_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    lhs: ExprId,
    xs: &[ExprId],
    bis: &[slean_term::BinderInfo],
    val: ExprId,
    ty: ExprId,
    e: ExprId,
    thm: &SimpThm,
    num_extra: usize,
) -> R<Option<Res>> {
    if s.diag {
        C::simp_record_tried(chk, thm.origin);
    }
    let mut extra = Vec::with_capacity(num_extra);
    let mut e = e;
    for _ in 0..num_extra {
        let ExprView::App(f, a) = chk.st.expr_view(e) else {
            unreachable!("an application")
        };
        extra.push(a);
        e = f;
    }
    extra.reverse();
    let unified = with_meta_cfg(chk, s, |chk| crate::defeq::is_def_eq(chk, lhs, e))?;
    if !unified {
        if s.traces.unify && !matches!(chk.st.expr_view(lhs), ExprView::MVar(_)) {
            let (lhs, e) = (inst(chk, lhs), inst(chk, e));
            let thm = TracedThm::of(thm);
            C::simp_trace(chk, SimpTrace::Unify { thm, lhs, e });
        }
        return Ok(None);
    }
    if !synthesize_args(chk, s, TracedOrigin::Simp(thm.origin), xs, bis)? {
        return Ok(None);
    }
    // `useImplicitDefEqProof thm`
    let use_implicit = (thm.rfl || (thm.backward_rfl && C::simp_use_backward_defeq(chk)))
        && s.cfg.implicit_def_eq_proofs;
    let proof = if use_implicit {
        None
    } else {
        let p = chk.st.mk_apps(val, xs);
        let p = inst(chk, p);
        if has_assignable_mvar(chk, p) {
            if s.traces.rewrite {
                let thm = TracedThm::of(thm);
                C::simp_trace(chk, SimpTrace::UnassignedProof { thm });
            }
            return Ok(None);
        }
        Some(p)
    };
    let ty2 = inst(chk, ty);
    let Some((_, _, rhs)) = eq_q(chk, ty2) else {
        unreachable!("an equation")
    };
    let e_inst = inst(chk, e);
    if crate::defeq::eqv(chk, e_inst, rhs) {
        return Ok(None);
    }
    // `acLt rhs e .reduceSimpleOnly`: a permutation theorem rewrites only to a smaller term.
    if thm.perm && !aclt::ac_lt(chk, rhs, e)? {
        if s.traces.rewrite {
            let thm = TracedThm::of(thm);
            C::simp_trace(
                chk,
                SimpTrace::PermRejected {
                    thm,
                    e: e_inst,
                    rhs,
                },
            );
        }
        return Ok(None);
    }
    if s.traces.rewrite {
        let thm = TracedThm::of(thm);
        C::simp_trace(
            chk,
            SimpTrace::Rewrite {
                thm,
                e: e_inst,
                rhs,
            },
        );
    }
    // `rhs.resolveBinderNameHint` where the theorem has a hint.
    let rhs = if has_binder_name_hint(chk, ty) {
        match C::simp_resolve_binder_name_hint(chk, rhs)? {
            Some(r) => r,
            None => return decline("simp: a binder name hint"),
        }
    } else {
        rhs
    };
    C::simp_record(chk, thm.origin);
    let r = Res {
        expr: rhs,
        proof,
        cache: true,
    };
    // "resulting expression has unassigned metavariables": none (the theorem stays recorded).
    if has_assignable_mvar(chk, r.expr) {
        if s.traces.rewrite {
            let thm = TracedThm::of(thm);
            C::simp_trace(chk, SimpTrace::UnassignedResult { thm });
        }
        return Ok(None);
    }
    add_extra_args(chk, r, &extra).map(Some)
}

/// `synthesizeArgs thmId bis xs`: instance arguments by the native resolution, propositions by the
/// default discharger (`discharge?'`).
fn synthesize_args<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    origin: TracedOrigin,
    xs: &[ExprId],
    bis: &[slean_term::BinderInfo],
) -> R<bool> {
    let skip_assigned = C::simp_skip_assigned_instances(chk);
    for (&x, &bi) in xs.iter().zip(bis) {
        let ty = crate::infer::infer_type(chk, x)?;
        if !skip_assigned && bi == slean_term::BinderInfo::InstImplicit {
            if !synthesize_instance(chk, s, origin, x, ty)? {
                return Ok(false);
            }
        }
        let xv = inst(chk, x);
        if let ExprView::MVar(_) = chk.st.expr_view(xv) {
            // A hypothesis can be both an instance and a proposition: synthesis, then the
            // discharger.
            if crate::synth::is_class(chk, ty)?.is_some()
                && synthesize_instance(chk, s, origin, x, ty)?
            {
                continue;
            }
            if crate::infer::is_prop(chk, ty)? && !discharge_prime(chk, s, origin, x, ty)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `discharge?' thmId x type`: past `maxDischargeDepth` nothing; else the methods' `discharge?
/// type` (`dischargeDefault?`, another one run by Lean) one level deeper
/// (`withIncDischargeDepth`), the cache as it was after (`withPreservedCache`:
/// what the discharger cached is dropped), its proof assigned to `x` by `isDefEq`; a failure puts
/// `usedTheorems` back.
fn discharge_prime<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    origin: TracedOrigin,
    x: ExprId,
    ty: ExprId,
) -> R<bool> {
    if !s.traces.discharge {
        return discharge_prime_core(chk, s, x, ty).map(|o| o == DischargeOutcome::Proved);
    }
    // `withTraceNode `Meta.Tactic.simp.discharge`, its message built after the discharger.
    C::simp_trace(chk, SimpTrace::DischargeEnter);
    let outcome = discharge_prime_core(chk, s, x, ty)?;
    let ty = inst(chk, ty);
    C::simp_trace(
        chk,
        SimpTrace::DischargeExit {
            origin,
            ty,
            outcome,
        },
    );
    Ok(outcome == DischargeOutcome::Proved)
}

/// [`discharge_prime`]'s body.
fn discharge_prime_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    x: ExprId,
    ty: ExprId,
) -> R<DischargeOutcome> {
    // `UInt32.ofNatClamp config.maxDischargeDepth`
    let max = u32::try_from(s.cfg.max_discharge_depth).unwrap_or(u32::MAX);
    if s.discharge_depth >= max {
        return Ok(DischargeOutcome::MaxDepth);
    }
    let used = C::simp_used_mark(chk);
    let cache_mark = C::simp_cache_mark(chk);
    let mark = s.cache_order.len();
    s.discharge_depth += 1;
    // Another discharger (`simp (disch := tac)`, a tactic's own) is Lean's to run.
    let r = if s.seval {
        discharge_ground(chk, s, ty)
    } else if s.default_discharge {
        discharge_default(chk, s, ty)
    } else {
        let ctx = s.call_ctx(false);
        C::simp_methods_discharge(chk, ty, ctx).and_then(|r| handed(r, "simp: a custom discharger"))
    };
    s.discharge_depth -= 1;
    // `withPreservedCache`: the entries the discharger added go (an entry is inserted once: the
    // cache is read before a term is simplified).
    for e in s.cache_order.split_off(mark) {
        let k = eqv_key(chk, e);
        s.cache.remove(&k);
    }
    C::simp_cache_restore(chk, cache_mark);
    match r? {
        Some(proof) => {
            if crate::defeq::is_def_eq(chk, x, proof)? {
                return Ok(DischargeOutcome::Proved);
            }
            C::simp_used_rollback(chk, used);
            Ok(DischargeOutcome::FailedAssign)
        }
        None => {
            C::simp_used_rollback(chk, used);
            Ok(DischargeOutcome::NotProved)
        }
    }
}

/// `isEqnThmHypothesis e`: `∀ …, False` whose domains are equations or dependent.
fn is_eqn_thm_hypothesis<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !matches!(chk.st.expr_view(e), ExprView::Pi(..)) {
        return false;
    }
    let mut t = e;
    while let ExprView::Pi(_, d, b, _) = chk.st.expr_view(t) {
        let ok = is_app_of_arity(chk, d, "Eq", 3)
            || is_app_of_arity(chk, d, "HEq", 4)
            || crate::assign::has_loose_bvar(chk, b, 0);
        if !ok {
            return false;
        }
        t = b;
    }
    // `e.isFalse`
    let t = crate::simp_arith::cleanup_annotations(chk, t);
    let f = name(chk, "False");
    matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == f)
}

/// `dischargeDefault? e`: an equation theorem's hypothesis by Lean (`dischargeUsingAssumption?`,
/// `dischargeEqnThmHypothesis?`); else `e` simplified, then `dischargeRfl` of the
/// result (declined under binders: its `forallTelescope` takes names) or, at `True`,
/// `mkOfEqTrue` of its proof.
fn discharge_default<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let e = crate::simp_arith::cleanup_annotations(chk, e);
    if is_eqn_thm_hypothesis(chk, e) {
        let ctx = s.call_ctx(false);
        match C::simp_discharge_eqn_thm_hypothesis(chk, e, ctx)? {
            Some(Some(p)) => return Ok(Some(p)),
            Some(None) => {}
            None => return decline("simp: discharging an equation theorem's hypothesis"),
        }
    }
    let r = simp(chk, s, e)?;
    if let Some(p) = discharge_rfl(chk, s, r.expr)? {
        let h = get_proof(chk, r)?;
        let mpr = mk_const(chk, "Eq.mpr", &[LevelId::ZERO]);
        return Ok(Some(chk.st.mk_apps(mpr, &[e, r.expr, h, p])));
    }
    // `r.expr.isTrue`
    let t = crate::simp_arith::cleanup_annotations(chk, r.expr);
    let tru = name(chk, "True");
    if !matches!(chk.st.expr_view(t), ExprView::Const(c, _) if c == tru) {
        return Ok(None);
    }
    let h = get_proof(chk, r)?;
    // `mkOfEqTrue h`: `eq_true _ h` gives `h` back, else `mkAppM ``of_eq_true #[h]`.
    if let Some(a) = crate::simp_arith::match_app_meta(chk, h, "eq_true", 2) {
        return Ok(Some(a[1]));
    }
    mk_app_m(chk, "of_eq_true", &[h]).map(Some)
}

/// `dischargeRfl e`: under `e`'s `∀`s (`forallTelescope`), an equation with a metavariable at
/// the head of a side that `isDefEq` proves, by `rfl` abstracted over them (`mkLambdaFVars`).
pub fn discharge_rfl<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
) -> R<Option<ExprId>> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let meta_cfg = s.meta_cfg;
    let trace_discharge = s.traces.discharge;
    let r = (|| {
        // `forallTelescope`: a variable for each `∀` (`withLocalDecl`).
        let mut xs = Vec::new();
        let mut body = e;
        while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(body) {
            let x = open_binder(chk, n, d, bi)?;
            xs.push(x);
            body = chk.instantiate_body(b, x);
        }
        let xs = &xs[..];
        let Some((t, a, b)) = eq_q(chk, body) else {
            return Ok(None);
        };
        let mvar_head = |chk: &Checker<'_, C>, x: ExprId| {
            matches!(chk.st.expr_view(chk.st.app_head(x)), ExprView::MVar(_))
        };
        if !mvar_head(chk, a) && !mvar_head(chk, b) {
            return Ok(None);
        }
        if !with_cfg(chk, meta_cfg, |chk| crate::defeq::is_def_eq(chk, a, b))? {
            return Ok(None);
        }
        if trace_discharge {
            let e = inst(chk, body);
            C::simp_trace(chk, SimpTrace::DischargeRfl { e });
        }
        let u = get_level(chk, t)?;
        let rfl = mk_const(chk, "rfl", &[u]);
        let p = chk.st.mk_apps(rfl, &[t, a]);
        mk_lambda_fvars(chk, xs, p, false).map(Some)
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `synthesizeArgs.synthesizeInstance x type`: `trySynthInstance type`, then
/// `withReducibleAndInstances <| isDefEq x val`.
fn synthesize_instance<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    origin: TracedOrigin,
    x: ExprId,
    ty: ExprId,
) -> R<bool> {
    let Some(val) = C::simp_synth_instance(chk, ty)? else {
        if s.traces.discharge {
            let ty = inst(chk, ty);
            C::simp_trace(chk, SimpTrace::InstanceFailed { origin, ty });
        }
        return Ok(false);
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    let ok = with_cfg(chk, cfg, |chk| crate::defeq::is_def_eq(chk, x, val))?;
    if !ok && s.traces.discharge {
        let (ty, val, x) = (inst(chk, ty), inst(chk, val), inst(chk, x));
        C::simp_trace(chk, SimpTrace::InstanceNotDefEq { origin, ty, val, x });
    }
    Ok(ok)
}

/// `hasAssignableMVar e` (Lean/Meta/HasAssignableMVar.lean): a metavariable at the context's
/// depth (`MVarId.isAssignable`, whatever its kind: a synthetic opaque one of an outer depth is
/// not, even under `assignSyntheticOpaque`), or an assignable universe metavariable.
fn has_assignable_mvar<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if !chk.st.expr(e).has_mvar() {
        return false;
    }
    let mut stack = vec![e];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_mvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::MVar(_) => {
                crate::ensure_mvar(chk, x);
                let m = chk.ctx.mctx();
                if m.decl(x).is_some_and(|d| !m.read_only(d)) {
                    return true;
                }
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(t);
                stack.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            ExprView::Const(_, ls) => {
                let ls = chk.st.levels(ls).to_vec();
                if ls.iter().any(|&l| level_assignable(chk, l)) {
                    return true;
                }
            }
            ExprView::Sort(l) => {
                if level_assignable(chk, l) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Whether the level mentions an assignable universe metavariable.
fn level_assignable<C: SimpHost>(chk: &mut Checker<'_, C>, l: LevelId) -> bool {
    match chk.st.level_view(l) {
        LevelView::MVar(_) => {
            crate::ensure_level_mvar(chk, l);
            chk.ctx.mctx().level_assignable(l)
        }
        LevelView::Succ(a) => level_assignable(chk, a),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            level_assignable(chk, a) || level_assignable(chk, b)
        }
        _ => false,
    }
}

/// `Expr.hasBinderNameHint`
fn has_binder_name_hint<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let hint = name(chk, "binderNameHint");
    let mut stack = vec![e];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::Const(c, _) if c == hint => return true,
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                stack.push(t);
                stack.push(b);
            }
            ExprView::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => stack.push(y),
            _ => {}
        }
    }
    false
}

/// `Transparency` the engine's unfolding reads (re-exported for the host).
pub fn simp_transparency() -> Transparency {
    Transparency::Reducible
}

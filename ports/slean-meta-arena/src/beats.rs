//! What the engine's steps charge in heartbeats (spec 001 FR5).
//!
//! A heartbeat is one small allocation. The engine makes few of Lean's: the closures and results of its
//! monads, the instantiated terms, the saved states. So a step charges for what Lean's allocates, and a
//! runaway unification or type class search ends at the limit about where Lean's does.
//!
//! The engine calls what `Meta` calls, function by function, but for what it knows already. So each function charges for itself,
//! what stock Lean v4.36.0's takes beside what it calls. That depends on what it finds, so the number isn't the middle of all
//! calls but what they take at the low end: a proof that Lean accepts must not run out of heartbeats here. They are from
//! counting each of these functions' calls and heartbeats in all of Mathlib, in stock Lean and here, and 334 kinds of small
//! questions, 40 at a time (a question that's nothing but one kind can go above what a whole command shows). Of Mathlib's 232,000
//! commands of 100,000 heartbeats or more, its 382,000 type class searches of 20,000 or more, and these questions none counts more
//! here than there.

/// The most that one charge adds ([`charged`]). A term's parts are counted as often as they occur, so a count can be
/// anything. This one is past every limit, and leaves the counter, which wraps, far from its end.
const MOST: u64 = 1 << 40;

/// What the engine charges for a walk or a step that takes `n` heartbeats in Lean: a quarter less. (A single heartbeat is none
/// by that, so a walk of many nodes charges for them at once.) Steps on Lean's own objects allocate by themselves; what they
/// charge beside is charged whole.
pub fn charged(n: u64) -> u64 {
    n.min(MOST) * 3 / 4
}

/// What a function takes in Lean beside what it calls, charged as it is ([`crate::ctx::ReduceCtx::called`]).
pub type Call = u64;

/// `isExprDefEqAux`
pub const UNIFY: Call = 2;
/// The same where its first rules don't decide: with its caches' keys.
pub(crate) const UNIFY_EXPENSIVE: Call = 9;
/// `isDefEq`: with the caches that it empties.
pub(crate) const IS_DEF_EQ: Call = 5;
/// `checkpointDefEq`
pub(crate) const CHECKPOINT: Call = 5;
/// `isDefEqQuick`
pub(crate) const QUICK: Call = 4;
/// `isDefEqProofIrrel`, `isDefEqEta`, `isDefEqEtaStruct`, `isDefEqProj`, `isDefEqUnitLike`: what each takes where it doesn't
/// apply.
pub(crate) const RULE: Call = 1;
/// `whnfCoreAtDefEq`
pub(crate) const CORE_AT_DEF_EQ: Call = 1;
/// `isDefEqArgs`
pub(crate) const ARGS: Call = 6;
/// The same for each argument.
pub(crate) const ARG: Call = 1;
/// `isDefEqApp`
pub(crate) const APP: Call = 5;
/// `isDefEqAppFallback`
pub(crate) const APP_FALLBACK: Call = 3;
/// `isDefEqProjDelta`
pub(crate) const PROJ_DELTA: Call = 4;
/// `isDefEqOnFailure`
pub(crate) const ON_FAILURE: Call = 14;
/// `isListLevelDefEqAux`
pub(crate) const LEVELS: Call = 6;
/// `getStuckMVar?`
pub(crate) const STUCK_MVAR: Call = 1;
/// `checkTypesAndAssign`
pub(crate) const ASSIGN: Call = 8;
/// `checkAssignment`
pub(crate) const CHECK_ASSIGNMENT: Call = 3;
/// The same of a value with a metavariable or a variable in it, beside its walks.
pub(crate) const CHECK_ASSIGNMENT_WALK: Call = 9;

/// `whnfImp`, but for its easy cases.
pub const WHNF: Call = 2;
/// `whnfCore`
pub(crate) const WHNF_CORE: Call = 2;
/// `projectCore?`
pub(crate) const PROJECT: Call = 2;
/// `reduceNat?`
pub const REDUCE_NAT: Call = 1;
/// `getUnfoldableConst?`, with `canUnfoldDefault` or another test.
pub const UNFOLDABLE: Call = 13;
/// `unfoldDefinition?`, with the definition's value applied to its arguments.
pub const UNFOLD: Call = 12;
/// `unfoldProjInst?`: a projection function of an instance.
pub const PROJ_INST: Call = 5;
/// The same where the instance reduces to a constructor.
pub const PROJ_INST_DONE: Call = 14;

/// `inferType`
pub(crate) const INFER: Call = 4;
/// `inferConstType`
pub(crate) const INFER_CONST: Call = 2;
/// The same for a constant with universes: its type at these levels.
pub(crate) const INFER_CONST_LEVELS: Call = 3;
/// `inferAppType`, `inferProjType`
pub(crate) const INFER_PART: Call = 3;
/// `inferForallType`, `inferLambdaType`
pub(crate) const INFER_BINDERS: Call = 10;
/// `isProp`, `isProof`
pub(crate) const IS_PROP: Call = 1;
/// `getFunInfo`
pub(crate) const FUN_INFO: Call = 4;
/// `getFunInfoAux`: worked out.
pub(crate) const FUN_INFO_AUX: Call = 35;
/// `instantiateMVars`, beside its walk.
pub(crate) const INSTANTIATE: Call = 4;
/// `mkFreshExprMVar`
pub(crate) const FRESH_MVAR: Call = 9;
/// `mkBinding`
pub(crate) const BINDING: Call = 6;
/// `elimMVarDeps`, beside its walk.
pub(crate) const ELIM_MVARS: Call = 5;

/// `SynthInstance.main` ([`GOAL`] beside).
pub(crate) const SEARCH: Call = 10;
/// `newSubgoal`, with `getInstances`, for a class.
pub(crate) const GOAL: Call = 46;
/// `getInstances`: a universe metavariable that it makes for a candidate. (Most of what the start of a search takes: a class like
/// `Category` has instances with a dozen universes.)
pub(crate) const CANDIDATE_LEVEL: Call = 9;
/// `generate`
pub(crate) const GENERATE: Call = 3;
/// `tryResolve`
pub(crate) const TRY_INSTANCE: Call = 14;
/// `getSubgoals`
pub(crate) const SUBGOALS: Call = 9;
/// `consume`
pub(crate) const CONSUME: Call = 17;
/// `resume`
pub(crate) const RESUME: Call = 5;
/// `addAnswer`
pub(crate) const ANSWER: Call = 12;
/// `abstractMVars` and `openAbstractMVarsResult`, beside their walks.
pub(crate) const ABSTRACT: Call = 4;
/// `synthPending` of a metavariable whose type is a class.
pub(crate) const SYNTH_PENDING: Call = 30;

/// `evalNat`: a term or an instance it looks at.
pub(crate) const EVAL_NAT: u64 = 1;

/// `Meta.check`: a term it visits. Lean's `checkCache` allocates for each, this walk doesn't. Lean's check of
/// a tower of `Nat.succ` uses 30 a node, and its search for `Inhabited (Fin (succⁿ ?x))`, which checks its
/// answer, 52: with these 31, without them 15.
pub(crate) const CHECK_TERM: u64 = 16;
/// `Meta.check`: a binder of a telescope, for which this walk makes no Lean object either: Lean's check uses
/// 23 a nested `fun`, 43 a `let`.
pub(crate) const CHECK_BINDER: u64 = 10;

/// `simpLoop`: a term, but for what `pre` and `post` take. Much of what Lean allocates for a term is in its application and
/// binder walks, so the term itself is cheap: a uniform charge made metadata, arrows and one-argument applications dearer than
/// in stock Lean.
pub(crate) const SIMP_TERM: u64 = 8;
/// `rewritePre`: a set of theorems of which none applies.
pub(crate) const SIMP_PRE: Call = 10;
/// `rewritePost`: the same.
pub(crate) const SIMP_POST: Call = 11;
/// `simpApp`: an application, but for a literal, whose parts and `post` come next.
pub(crate) const SIMP_APP: u64 = 4;
/// `simp`: an argument of an application, in the spine `simpLoop` walks and again in `visit`.
pub(crate) const SIMP_APP_ARG: u64 = 8;
pub(crate) const SIMP_ARG: u64 = 2;
/// `simpLambda`: a binder of the telescope it opens at once.
pub(crate) const SIMP_BINDER: u64 = 8;
/// `dsimp`: a term `transformWithCache` visits.
pub(crate) const DSIMP_TERM: u64 = 25;
/// `dsimp`: a term that `pre` lets go on, so not a literal.
pub(crate) const DSIMP_GOES_ON: u64 = 17;
/// `dsimp`: an argument of an application it rebuilds.
pub(crate) const DSIMP_ARG: u64 = 4;
/// `dsimp`: a binder or `let` of a telescope it opens at once.
pub(crate) const DSIMP_BINDER: u64 = 18;
/// `simp`: a metavariable for a variable of a theorem.
pub(crate) const SIMP_MVAR: u64 = 14;
/// `simp`: an instance a theorem asks for.
pub(crate) const SIMP_INSTANCE: u64 = 54;
/// `simp`: a hypothesis of a theorem.
pub(crate) const SIMP_DISCHARGE: u64 = 80;
/// `simp`: a theorem that applies.
pub(crate) const SIMP_REWRITE: u64 = 55;
/// `simp`: a congruence step of its proof, beside what [`CONGR`] says of its term.
pub(crate) const SIMP_CONGR: u64 = 50;
/// `simp`: a step of its proof by `mkAppM`, whose unification Lean's makes and the engine's doesn't, beside
/// [`APP_HOLE`].
pub(crate) const SIMP_APP_M: u64 = 440;

/// `mkAppM`, `mkAppOptM`: a parameter that's left open. Lean's makes a metavariable for it, unifies its type with others,
/// gives it a value and puts that in the result; of a call by name, 32 (`Nat.succ`, no parameter) to 870
/// (`HAdd.hAdd`, four).
pub(crate) const APP_HOLE: u64 = 20;
/// `mkCongrArg` and `mkCongrFun`, by name 40 and 43 with the inferences.
pub(crate) const CONGR: u64 = 15;

/// `omega`'s `Fact.combo`, of `n` coefficients, its constraint with so many bounds. This and the three below are counts of what
/// Lean's compiled functions allocate; of 184 random eliminations they give 85 to 95% as a rule and 97.5% at most.
pub(crate) fn omega_combo(n: usize, bounds: usize) -> u64 {
    (4 + n + 2 * bounds) as u64
}
/// `Fact.tidy`: the first coefficient made positive, or a division. (Lean's compiled code works each out twice.)
pub(crate) fn omega_tidy(n: usize, bounds: usize) -> u64 {
    (6 + 2 * (n + bounds)) as u64
}
/// `Problem.addConstraint`
pub(crate) const OMEGA_ADD: u64 = 2;
/// `Problem.fourierMotzkinData`: a variable, not in `irrelevant` constraints and with so many bounds by the others.
pub(crate) fn omega_data(irrelevant: usize, bounds: usize) -> u64 {
    (2 + 2 * irrelevant + 4 * bounds) as u64
}

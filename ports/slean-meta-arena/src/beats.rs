//! What the engine's steps charge in heartbeats (spec 001 FR5).
//!
//! A heartbeat is one small allocation. The engine makes few of Lean's: the closures and results of its
//! monads, the instantiated terms, the saved states. So a step charges for what Lean's allocates, and a
//! runaway unification or type class search ends at the limit about where Lean's does.
//!
//! **The terms.** Putting arguments into a definition's value, or variables into a binder's body, makes a term for each part of it
//! that has a loose variable, once each. That's a heartbeat a term ([`crate::Checker::beta_body`]), and in a proof with large terms
//! it's a third of all. The engine counts them where it does the same, though it makes few: it has most of them already.
//!
//! **The functions.** The engine calls what `Meta` calls, function by function, but for what it knows already. So each function
//! charges for itself, what stock Lean v4.36.0's takes beside what it calls and beside such terms. That depends on the way it goes,
//! so there's a number for each large way. They are from stock Lean, whose functions were watched one call at a time in ten files of
//! Mathlib: which functions a call calls, and what it allocates itself. A number is what a way takes at the low end, not in the
//! middle: a proof that Lean accepts must not run out of heartbeats here. (Those that are other ones in this version of Lean are its
//! own.)

use crate::FxHashMap;
use slean_term::ExprView;
use std::hash::Hash;

/// The most that one charge adds ([`charged`]). A term's parts are counted as often as they occur, so a count can be
/// anything. This one is past every limit, and leaves the counter, which wraps, far from its end.
const MOST: u64 = 1 << 40;

/// What the engine charges for a walk or a step that takes `n` heartbeats in Lean: a quarter less. (A single heartbeat is none
/// by that, so a walk of many nodes charges for them at once.) Steps on Lean's own objects allocate by themselves; what they
/// charge beside is charged whole.
pub fn charged(n: u64) -> u64 {
    n.min(MOST) * 3 / 4
}

/// What a walk over a term or a level knows of its parts, and what Lean's function takes for each in heartbeats (spec 001 FR5). Lean's goes through a
/// part as often as it occurs, which can be twice as often with each step of a proof that doesn't end (`x = F 3` as a `simp` lemma): here
/// what's asked of a part is worked out once, and counts as often (proofs/PartsOnce.lean).
#[derive(Debug)]
pub struct Parts<K, T> {
    known: FxHashMap<K, (T, u64)>,
    /// How many were worked out.
    worked_out: u32,
    pub(crate) beats: u64,
    /// How often the walk met a metavariable that nobody declares: Lean's says so in a panic each time that it comes there. So a part with one
    /// isn't kept.
    pub(crate) undeclared: u32,
}

impl<K: Copy + Eq + Hash, T: Copy> Default for Parts<K, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Eq + Hash, T: Copy> Parts<K, T> {
    /// So many aren't kept: most terms are small, and a table is an allocation.
    const FIRST: u32 = 32;

    /// A walk that knows nothing yet.
    pub fn new() -> Self {
        Parts {
            known: FxHashMap::default(),
            worked_out: 0,
            beats: 0,
            undeclared: 0,
        }
    }

    /// The walk takes `n` more, where it is.
    pub fn count(&mut self, n: u64) {
        self.beats = self.beats.saturating_add(n);
    }

    /// `anew`'s answer for the part `l`, or the one from before.
    pub fn part(&mut self, l: K, anew: impl FnOnce(&mut Self) -> T) -> T {
        if let Some(&(r, beats)) = self.known.get(&l) {
            self.count(beats);
            return r;
        }
        let (before, undeclared) = (std::mem::take(&mut self.beats), self.undeclared);
        let r = anew(self);
        self.worked_out = self.worked_out.saturating_add(1);
        if self.undeclared == undeclared && self.worked_out > Self::FIRST {
            self.known.insert(l, (r, self.beats));
        }
        self.count(before);
        r
    }

    /// What's counted since it was asked for last, at most [`MOST`].
    pub fn take_beats(&mut self) -> u64 {
        std::mem::take(&mut self.beats).min(MOST)
    }
}

/// What a function takes in Lean beside what it calls, charged as it is ([`crate::ctx::ReduceCtx::called`]).
pub type Call = u64;

/// `isExprDefEqAux`, where `isDefEqQuick` decides.
pub const UNIFY: Call = 2;
/// What it does itself where `isDefEqQuick` doesn't, the terms are in `whnfCore`'s form, and no cache has the answer: the cache's
/// key, the answer filed, and `isDefEqExpensive`, whose code is in it.
pub(crate) const UNIFY_EXPENSIVE: Call = 10;
/// The same from `isDefEqProj` on.
pub(crate) const UNIFY_ON: Call = 4;
/// The answer filed for terms with metavariables, by another key than it was looked for.
pub(crate) const UNIFY_FILED: Call = 2;
/// `isDefEq`: with the caches that it empties.
pub(crate) const IS_DEF_EQ: Call = 5;
/// `checkpointDefEq`
pub(crate) const CHECKPOINT: Call = 5;
/// `isDefEqQuick`, where it decides.
pub(crate) const QUICK: Call = 2;
/// The same where it doesn't.
pub(crate) const QUICK_UNDECIDED: Call = 3;
/// `isDefEqProofIrrel`, `isDefEqEta`, `isDefEqProj`, `isDefEqUnitLike`: what each takes where it doesn't apply.
pub(crate) const RULE: Call = 1;
/// `isDefEqEtaStruct`, where it doesn't apply.
pub(crate) const ETA_STRUCT: Call = 2;
/// `whnfCoreAtDefEq`
pub(crate) const CORE_AT_DEF_EQ: Call = 3;
/// `isDefEqArgs`, where the arguments are equal.
pub(crate) const ARGS: Call = 4;
/// The same for each argument.
pub(crate) const ARG: Call = 3;
/// `isDefEqApp`, beside [`CHECKPOINT`].
pub(crate) const APP: Call = 2;
/// `isDefEqAppFallback`
pub(crate) const APP_FALLBACK: Call = 4;
/// `isDefEqProjDelta`
pub(crate) const PROJ_DELTA: Call = 4;
/// `isDefEqOnFailure`
pub(crate) const ON_FAILURE: Call = 2;
/// The same where no metavariable keeps the terms from reducing: unification hints are looked for.
pub(crate) const HINTS: Call = 20;
/// `isListLevelDefEqAux`
pub(crate) const LEVELS: Call = 1;
/// The same for each level.
pub(crate) const LEVEL: Call = 3;
/// `unfoldBothDefEq`
pub(crate) const UNFOLD_BOTH: Call = 3;
/// `unfoldNonProjFnDefEq`
pub(crate) const UNFOLD_NON_PROJ: Call = 6;
/// `unfoldReducibleDefEq`
pub(crate) const UNFOLD_REDUCIBLE: Call = 8;
/// `getStuckMVar?`
pub(crate) const STUCK_MVAR: Call = 1;
/// `processAssignment`, where a metavariable's arguments are variables, each its own.
pub(crate) const PROCESS_ASSIGNMENT: Call = 12;
/// `checkTypesAndAssign`
pub(crate) const ASSIGN: Call = 5;
/// `checkAssignment`
pub(crate) const CHECK_ASSIGNMENT: Call = 2;
/// The same of a value with a metavariable or a variable in it, beside its walks.
pub(crate) const CHECK_ASSIGNMENT_WALK: Call = 7;

/// A walk that keeps the terms it has met in a set (`CheckAssignmentQuick.check`), for one of them that's new: its place in the set,
/// and what's said of each of its parts but the last. This and the three below hold for terms of each kind, to the last heartbeat.
pub(crate) fn met(e: ExprView) -> Call {
    match e {
        ExprView::App(..) | ExprView::Lam(..) | ExprView::Pi(..) => 2,
        ExprView::Let(..) => 3,
        _ => 1,
    }
}
/// `CheckAssignment.check` of a term, `args` its arguments where it's an application.
pub(crate) fn check(e: ExprView, args: usize) -> Call {
    match e {
        ExprView::App(..) => 5 + args as Call,
        ExprView::Lam(..) | ExprView::Pi(..) => 5,
        ExprView::Let(..) => 6,
        ExprView::MData(..) | ExprView::Proj(..) => 4,
        _ => 2,
    }
}
/// `MkBinding.elim` of a term, the same.
pub(crate) fn elim(e: ExprView, args: usize) -> Call {
    match e {
        ExprView::App(..) => 2 + 2 * args as Call,
        ExprView::Lam(..) | ExprView::Pi(..) => 3,
        ExprView::Let(..) => 4,
        _ => 2,
    }
}
/// The two before of a term that's there already.
pub(crate) const MET_AGAIN: Call = 1;
/// `MkBinding.elimMVar`: another metavariable for one, without the `xs` variables that its context had, of which the first has so many
/// `after` it.
pub(crate) fn elim_mvar(xs: usize, after: usize) -> Call {
    (26 + 14 * xs + after) as Call
}

/// `whnfImp`, where the term is one of the easy cases, or in `whnf`'s cache.
pub const WHNF: Call = 2;
/// The same where it isn't.
pub(crate) const WHNF_ON: Call = 0;
/// `whnfCore`
pub(crate) const WHNF_CORE: Call = 1;
/// `whnfDelayedAssigned?`, which `whnfCore` asks for each application whose head isn't a `fun`.
pub(crate) const DELAYED_ASSIGNED: Call = 1;
/// `reduceMatcher?`, which it asks next.
pub(crate) const REDUCE_MATCHER: Call = 1;
/// `isAuxDef`, which it asks last, for a definition.
pub const AUX_DEF: Call = 3;
/// `whnfCore` of an application, with its head.
pub(crate) const WHNF_CORE_APP: Call = 2 * WHNF_CORE + DELAYED_ASSIGNED + REDUCE_MATCHER;
/// `projectCore?`
pub(crate) const PROJECT: Call = 2;
/// `reduceNat?`
pub const REDUCE_NAT: Call = 1;
/// `getUnfoldableConst?` of what isn't a definition.
pub const LOOK_UP: Call = 5;
/// The same of an imported definition, with `canUnfoldDefault` or another test.
pub const UNFOLDABLE: Call = 8;
/// The same of a definition of the module itself.
pub const UNFOLDABLE_HERE: Call = 6;
/// `smartUnfoldingReduce?`, for each application that it goes through; it goes through a part as often as it occurs.
pub const SMART_APP: Call = 5;
/// The same for one that selects an argument by its condition (`reduceSmartUnfoldingCond?`), beside what the condition takes.
pub const SMART_SELECTS: Call = 4;
/// Where that's an `ite`, whose condition it makes a `Bool`: so much more. And a `dite`, with the proofs for both sides.
pub(crate) const SMART_ITE: Call = 4;
pub(crate) const SMART_DITE: Call = 21;
/// The same for a projection, and for metadata that marks nothing.
pub const SMART_PART: Call = 2;
/// The same for a function, with `lambdaTelescope` and `mkLambdaFVars`: beside what each of its binders takes.
pub const SMART_FUN: Call = 8;
/// What each of these binders takes.
pub const SMART_BINDER: Call = 15;
/// The same for a `let` or a `have`, with `mapLetDecl`.
pub const SMART_LET: Call = 25;
/// `unfoldDefinition?`, beside the terms that the definition's value becomes.
pub const UNFOLD: Call = 11;
/// The same of what isn't a constant's application.
pub const UNFOLD_NOTHING: Call = 1;
/// `unfoldProjInst?`, which asks whether an imported function is a class's projection.
pub const PROJECTION_INFO: Call = 3;
/// The same of a function of the module itself, and `unfoldProjInstWhenInstances?` at a transparency where it doesn't ask.
pub const PROJECTION_INFO_HERE: Call = 1;
/// `unfoldProjInst?` of a class's projection.
pub const PROJ_INST: Call = 4;
/// The same where the instance reduces to a constructor.
pub const PROJ_INST_DONE: Call = 2;

/// `inferType`
pub(crate) const INFER: Call = 1;
/// The same of a term that its cache has a place for.
pub(crate) const INFER_KEPT: Call = 3;
/// `inferConstType`
pub(crate) const INFER_CONST: Call = 2;
/// `inferAppType`
pub(crate) const INFER_APP: Call = 2;
/// `inferProjType`
pub(crate) const INFER_PROJ: Call = 5;
/// `inferForallType`, `inferLambdaType`
pub(crate) const INFER_BINDERS: Call = 10;
/// `inferConstTypeLazy`, beside [`INFER_CONST`]: `isPropQuick` and the like leave the constant's levels for later.
pub(crate) const LEVELS_LATER: Call = 3;
/// `isProp`, `isProof`
pub(crate) const IS_PROP: Call = 1;
/// `getFunInfo`
pub(crate) const FUN_INFO: Call = 4;
/// `getFunInfoAux`: worked out.
pub(crate) const FUN_INFO_AUX: Call = 18;
/// The same for each parameter.
pub(crate) const FUN_INFO_PARAM: Call = 8;
/// `instantiateMVars`, beside the terms it makes.
pub(crate) const INSTANTIATE: Call = 4;
/// The same for a metavariable whose value it writes down again, instantiated.
pub(crate) const INSTANTIATE_SAVED: Call = 4;
/// `mkFreshExprMVar`
pub(crate) const FRESH_MVAR: Call = 7;
/// `mkBinding`
pub(crate) const BINDING: Call = 3;
/// `elimMVarDeps`, beside its walk.
pub(crate) const ELIM_MVARS: Call = 5;

/// `SynthInstance.main` ([`GOAL`] beside).
pub(crate) const SEARCH: Call = 10;
/// `newSubgoal`, with `getInstances`, for a class.
pub(crate) const GOAL: Call = 46;
/// A universe metavariable of an instance, made when it's tried.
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
/// `isOffset?`: a `Nat.succ` or a sum that it takes apart, beside what `evalNat` and `matchesInstance` take.
pub(crate) const OFFSET: u64 = 2;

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

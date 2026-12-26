//! What the engine's steps charge in heartbeats (spec 001 FR5).
//!
//! A heartbeat is one small allocation. The engine makes few of Lean's: the closures and results of its
//! monads, the instantiated terms, the saved states. So a step charges for what Lean's allocates, and a
//! runaway unification or type class search ends at the limit about where Lean's does.
//!
//! The numbers are fitted, not counted, as what a step allocates depends on what it finds: as near to
//! the counts of stock Lean v4.36.0 as they get with no command of Mathlib above its count there. They
//! were fitted to two thirds of 5,934 commands of Mathlib (203 files, 100,000 heartbeats or more each),
//! 12,922 of Lean's own tests, 9,102 type class resolutions, 4,520 unifications and reductions and
//! 3,006 calls of `simp`, and tried on the last third.

/// The most that one charge adds ([`charged`]). A term's parts are counted as often as they occur, so a count can be
/// anything. This one is past every limit, and leaves the counter, which wraps, far from its end.
const MOST: u64 = 1 << 40;

/// What the engine charges for a step that takes `n` heartbeats in Lean: a quarter less. A number that's right for most
/// proofs is too much for some, and a proof that Lean accepts must not run out of heartbeats here. (A comparison that fails
/// at the limit gets there later than Lean's for it.) A single heartbeat is none by that, so a walk of many nodes charges for
/// them at once. Steps on Lean's own objects allocate by themselves; what they charge beside is charged whole.
pub fn charged(n: u64) -> u64 {
    n.min(MOST) * 3 / 4
}

/// `isExprDefEqAux`: the step itself ([`crate::ArenaCtx::check_heartbeats`]).
pub const UNIFY: u64 = 20;
/// `isDefEqExpensive`: the rules it tries before one decides.
pub(crate) const UNIFY_EXPENSIVE: u64 = 45;
/// `unfoldDefinition?` with the definition's value, applied to its arguments.
pub(crate) const UNFOLD: u64 = 55;
/// `checkpointDefEq`.
pub(crate) const CHECKPOINT: u64 = 12;
/// `whnfImp`: a step of the reduction ([`crate::ctx::ReduceCtx::check_whnf`]).
pub const WHNF: u64 = 15;
/// `SynthInstance.step`, the instances it tries and the goals it makes included
/// ([`crate::synth::SynthHost::check_system`]).
pub const SEARCH: u64 = 95;
/// `resume`: a consumer node continued with an answer.
pub(crate) const RESUME: u64 = 120;
/// `evalNat`: a term or an instance it looks at.
pub(crate) const EVAL_NAT: u64 = 1;

/// `Meta.check`: a term it visits. Lean's `checkCache` allocates for each, this walk doesn't. Lean's check of
/// a tower of `Nat.succ` uses 30 a node, and its search for `Inhabited (Fin (succⁿ ?x))`, which checks its
/// answer, 52: with these 31, without them 15.
pub(crate) const CHECK_TERM: u64 = 16;
/// `Meta.check`: a binder of a telescope, for which this walk makes no Lean object either: Lean's check uses
/// 23 a nested `fun`, 43 a `let`.
pub(crate) const CHECK_BINDER: u64 = 10;

/// `simpLoop`: a term, until `pre` and `reduceStep` have looked at it. Most of what Lean allocates
/// for a plain term is in its application and binder walks, so the term itself is cheap: a uniform
/// charge made metadata, arrows and one-argument applications dearer than in stock Lean.
pub(crate) const SIMP_TERM: u64 = 2;
/// `simpLoop`: an application that `reduceStep` leaves as it is, whose parts and `post` come next.
pub(crate) const SIMP_APP: u64 = 4;
/// `simp`: an argument of an application, in the spine `simpLoop` walks and again in `visit`.
pub(crate) const SIMP_APP_ARG: u64 = 8;
pub(crate) const SIMP_ARG: u64 = 2;
/// `simpLambda`: a binder of the telescope it opens at once.
pub(crate) const SIMP_BINDER: u64 = 8;
/// `dsimp`: a term `transformWithCache` visits.
pub(crate) const DSIMP_TERM: u64 = 42;
/// `dsimp`: an argument of an application it rebuilds.
pub(crate) const DSIMP_ARG: u64 = 4;
/// `dsimp`: a binder or `let` of a telescope it opens at once.
pub(crate) const DSIMP_BINDER: u64 = 18;
/// `simp`: a metavariable for a variable of a theorem.
pub(crate) const SIMP_MVAR: u64 = 50;
/// `simp`: an instance a theorem asks for.
pub(crate) const SIMP_INSTANCE: u64 = 230;
/// `simp`: a hypothesis of a theorem.
pub(crate) const SIMP_DISCHARGE: u64 = 500;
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

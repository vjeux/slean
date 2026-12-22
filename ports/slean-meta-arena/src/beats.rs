//! What the engine's steps charge in heartbeats (spec 001 FR5).
//!
//! A heartbeat is one small allocation. The engine makes few of Lean's: the closures and results of its
//! monads, the instantiated terms, the saved states. So a step charges for what Lean's allocates, and a
//! runaway unification or type class search ends at the limit about where Lean's does.
//!
//! The numbers are fitted, not counted, as what a step allocates depends on what it finds: as near to
//! the counts of stock Lean v4.36.0 as they get with no command of Mathlib above its count there. They
//! were fitted to two thirds of 5,934 commands (203 files, 100,000 heartbeats or more each), of 9,102
//! type class resolutions and of 4,520 unifications and reductions, and tried on the last third.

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

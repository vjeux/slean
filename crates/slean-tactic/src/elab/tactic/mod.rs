//! `Lean.Elab.Tactic.*` (minus Grind and the bv_decide core).

pub mod basic;
pub mod builtin_tactic;
pub mod change;
pub mod congr;
pub mod conv;
pub mod decide;
pub mod delta;
pub mod elab_term;
pub mod expose_names;
pub mod ext;
pub mod false_or_by_contra;
pub mod generalize;
pub mod guard;
pub mod induction;
pub mod injection;
pub mod lets;
pub mod location;
pub mod monotonicity;
pub mod rcases;
pub mod repeat;
pub mod rewrite;
pub mod rfl;
pub mod show;
pub mod split;
pub mod symm;
pub mod unfold;

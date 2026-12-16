//! Lean's `Meta.Tactic` modules that the Meta crate's own callers need (Apply, Assert, Assumption,
//! Clear, Delta, FVarSubst, Generalize, Induction, Injection, Intro, Refl, Replace, Revert, Subst,
//! UnifyEq): moved down from slean-tactic, which re-exports them, so that slean-meta, slean-meta-match,
//! slean-simp, slean-sym and slean-grind call them directly (spec 016 FR58; `direct-calls --move`:
//! the longest chain unchanged).

pub(crate) mod calls;
pub(crate) mod expr_util;
pub(crate) mod names;
pub mod startup;

pub mod apply;
pub mod assert;
pub mod assumption;
pub mod clear;
pub mod delta;
pub mod fvar_subst;
pub mod generalize;
pub mod induction;
pub mod injection;
pub mod intro;
pub mod refl;
pub mod replace;
pub mod revert;
pub mod subst;
pub mod unify_eq;

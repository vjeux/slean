//! Ports of `Lean.Elab.PreDefinition.WF`: well-founded recursion compiled to `WellFounded.fix`.

pub mod basic;
pub mod eqns;
pub mod fix;
pub mod guess_lex;
pub mod pack_mutual;
pub mod preprocess;
pub mod rel;
pub mod unfold;

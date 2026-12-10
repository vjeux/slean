//! Ports of `Lean.Elab.PreDefinition.WF`: well-founded recursion compiled to `WellFounded.fix`.

pub mod eqns;
pub mod fix;
pub mod float_rec_app;
pub mod guess_lex;
pub mod pack_mutual;
pub mod preprocess;
pub mod rel;
pub mod unfold;

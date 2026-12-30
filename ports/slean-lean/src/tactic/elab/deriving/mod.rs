//! `Lean.Elab.Deriving.*`: the deriving handlers.

pub(crate) use crate::tactic::names::dotted;

pub mod basic;
pub mod beq;
pub mod dec_eq;
pub mod from_to_json;
pub mod hashable;
pub mod inhabited;
pub mod lawful_beq;
pub mod nonempty;
pub mod ord;
pub mod refl_beq;
pub mod repr;
pub mod size_of;
pub mod to_expr;
pub mod util;

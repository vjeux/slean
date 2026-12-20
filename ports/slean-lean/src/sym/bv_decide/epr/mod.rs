//! Ports of `Lean.Meta.Tactic.BVDecide.EPR`, Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/EPR/`: `bv_decide`'s EPR mode, the effectively propositional
//! fragment over finite sorts encoded as bit vectors.

pub mod basic;
pub mod bit_vec;
pub mod inst_sets;
pub mod instances;
pub mod pass;
pub mod polarity_visitor;
pub mod sort_inference;
pub mod stratification;
pub mod tactic;

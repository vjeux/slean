//! Ports of `Lean.Meta.Tactic.BVDecide` (kernel-perf track), Lean v4.37.0's
//! `src/Lean/Meta/Tactic/BVDecide/`.

pub mod attr;
pub mod counterexample;
pub mod epr;
pub mod external;
pub mod external_in_process;
pub mod instances;
pub mod lrat;
pub mod main;
pub mod normalize;
pub mod prover;
pub mod reflect;
pub mod tactic_context;

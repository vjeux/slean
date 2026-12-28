//! `Lean.Meta.Tactic.Cbv` (`Lean/Meta/Tactic/Cbv.lean`): the `cbv` evaluator's modules. The root
//! module only registers the evaluator's trace classes (its compiled initializer).

pub mod builtin_cbv_simprocs;
pub mod cbv_eval_ext;
pub mod cbv_simproc;
pub mod control_flow;
pub mod main;
pub mod opaque;
mod reduce;
pub mod theorems_lookup;
pub mod util;

//! Ports of Lean v4.36.0's `src/Lean/Elab/ConfigEval.lean` and its modules
//! (`src/Lean/Elab/ConfigEval/*.lean`, Copyright Lean FRO, Apache 2.0): configuration
//! elaboration, which every tactic with a configuration runs.

#![forbid(unsafe_code)]

pub mod basic;
pub mod builtins;
pub mod commands;
pub mod derive_eval_config_item;
pub mod derive_eval_expr;
pub mod derive_eval_term;
pub mod derive_helpers;
pub mod engine;
pub mod ensured;
pub mod extra;
pub mod instances;
pub mod meta_instances;
pub mod util;

//! `Lean.Elab.Tactic.*` modules of the tactic-meta track: `try?` and auto-`try?`.
pub mod auto_try;
pub mod auto_try_hook;
pub mod calc;
// spec 036 FR4: held on v4.37 with the rest of Cbv (ports-compat.txt).
slean_version::if_lt_4_37! {
    pub mod cbv_simproc;
}
pub mod classical;
pub mod config;
pub mod config_legacy;
pub mod conv;
pub mod impossible;
pub mod meta;
pub mod rewrites;
pub mod rwa;
pub mod simp_arith;
pub mod simp_trace;
pub mod simpa;
pub mod simproc;
pub mod r#try;

//! `Lean.Elab.Tactic.VCGen` (`Lean/Elab/Tactic/VCGen.lean`) and its submodules: `vcgen`, the
//! verification condition generator of the `Std.WP` metatheory.

pub mod binder_name;
pub mod context;
pub mod driver;
pub mod entails;
pub mod excess_args_frame;
pub mod frame_proc;
pub mod frame_proc_attr;
pub mod frontend;
pub mod handles;
pub mod join_point;
pub mod lattice_op;
pub mod r_intro_attr;
pub mod reduce;
pub mod rule_cache;
pub mod rule_construction;
pub mod simp;
pub mod solve;
pub mod spec_db;
pub mod util;
pub mod wp_app;

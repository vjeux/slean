//! `Lean.Elab.Tactic.Do.Internal.VCGen` (`Lean/Elab/Tactic/Do/Internal/VCGen.lean`) and its submodules: `vcgen`, the
//! verification condition generator of the `Std.WP` metatheory.

pub mod context;
pub mod driver;
pub mod entails;
pub mod epost;
pub mod frame_proc;
pub mod frame_proc_attr;
pub mod frontend;
pub mod handles;
pub mod lattice_op;
pub mod reduce;
pub mod rule_cache;
pub mod rule_construction;
pub mod solve;
pub mod spec_db;
pub mod util;
pub mod wp_app;

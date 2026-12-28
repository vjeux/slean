//! `Lean.Meta.Tactic.Grind.Arith.*`.

pub(crate) mod by_variable;
pub mod comm_ring;
// spec 036 FR4: cutsat was reworked in v4.37 (ports-compat.txt holds every port): its Rust is left out
// of v4.37 builds, and the functions other modules call directly reach the compiled originals.

pub mod cutsat;

pub mod field_norm_num;
pub mod is_relevant;
pub mod linear;
pub mod main;
pub mod model_util;
pub mod propagate;
pub mod simproc;
pub mod util;

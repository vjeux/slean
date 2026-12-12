//! Ports of `Lean.Elab.PreDefinition` on the kernel-perf track: Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/` (recursion compilation). The frontend track's ports of the
//! same modules are in `slean-elab`'s `pre_definition`; the two are called through each other's
//! compiled symbols.

pub mod eqns;
pub mod inhabited_defaults;
pub mod mk_inhabitant;
pub mod partial_fixpoint;
pub mod structural;
pub mod termination_measure;
pub(crate) mod util;
pub mod wf;

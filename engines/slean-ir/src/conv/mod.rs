//! spec 046: the unboxed calling convention's passes over a unit's IR (multi-value returns,
//! flattened parameters, virtual objects, known closures), before Cranelift translation.

pub mod closure_spec;
pub mod mv;

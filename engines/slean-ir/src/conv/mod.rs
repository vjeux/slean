//! spec 046: the unboxed calling convention's passes over a unit's IR (multi-value returns,
//! flattened parameters, virtual objects, known closures, scalar constants), before Cranelift
//! translation.

pub mod alpha;
pub mod closure_spec;
pub mod mv;
pub mod of_others;
pub mod persistent;
pub mod scalar_const;
pub mod unmade;

//! slean's file as it's being built (spec 017 DEC-15): what stands where in it ([`layout`]), who reads it (`read`), and who writes it ([`write`]).

pub(crate) mod agree;
pub(crate) mod behind;
#[cfg(any(test, feature = "testing"))]
pub mod changed;
mod exprs;
pub(crate) mod gathered;
pub mod layout;
pub mod lz4;
pub mod lz4_pack;
pub mod order;
pub mod own;
pub(crate) mod read;
mod rows;
mod source;
mod sums;
mod walk;
pub mod write;

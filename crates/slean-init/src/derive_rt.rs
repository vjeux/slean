//! The runtime of lean-derive's derived instances in slean-init's modules (spec 002 FR17, FR29):
//! slean-data's (`slean_lean::data::derive_rt`) without its JSON part, since slean-init depends on no crate
//! that calls Init or Std and no Init or Std type derives `ToJson` or `FromJson` (their class
//! lives in Lean.Data.Json).

use lean_obj::{LString, Nat};
use lean_types::init::prelude::Name;

/// The operations of Lean's implementation that derived instances call.
pub struct Rt;

impl lean_types::derive::ReprRt for Rt {
    fn name_repr(n: &Name, prec: u64) -> lean_types::init::data::format::basic::Format {
        crate::core_data::init::meta::defs::name_repr_prec(n.clone(), &Nat::from_u64(prec))
    }
    fn inst(decl: &'static str) -> lean_obj::Obj {
        crate::derived::repr_inst(decl)
    }
}

/// A derived `fromJson?`'s result as Lean's `Except String α` (the generated code's import; no
/// Init or Std instance calls it).
pub fn except<T: lean_obj::Value>(
    r: Result<T, LString>,
) -> lean_types::init::prelude::Except<LString, T> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match r {
        Ok(x) => Except::ok(x),
        Err(e) => Except::error(e),
    }
}

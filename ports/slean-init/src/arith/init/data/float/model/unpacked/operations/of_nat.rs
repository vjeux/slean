//! `Init.Data.Float.Model.Unpacked.Operations.OfNat`
//! (src/Init/Data/Float/Model/Unpacked/Operations/OfNat.lean, Lean v4.36.0): natural numbers as
//! unpacked floats.

use crate::arith::init::data::float::model::format::basic::Spec;
use crate::arith::init::data::float::model::unpacked::basic::Unpacked;
use crate::arith::init::data::float::model::unpacked::round::normalize_spec;
use crate::arith::num::int;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::data::float::model::format::basic::Format;
use lean_types::init::data::float::model::unpacked::basic::UnpackedFloat;
use lean_types::init::data::float::model::unpacked::sign::Sign;

/// `UnpackedFloat.ofNat spec n`: `ofInt spec n`, i.e. `normalize spec n 0 .positive`.
pub(crate) fn of_nat_spec(spec: &Spec, n: &Nat) -> Unpacked {
    normalize_spec(spec, &of_nat_int(n), &int(0), Sign::Positive)
}

/// `UnpackedFloat.ofNat spec n`.
#[lean_obj::lean_export("Float.Model.UnpackedFloat.ofNat", boxed)]
pub fn of_nat(spec: &Format, n: Nat) -> UnpackedFloat {
    of_nat_spec(&Spec::of(spec), &n).into_lean()
}

/// `Nat.cast` specialized in `UnpackedFloat.ofNat` (`Nat.cast._at_.Float.Model.UnpackedFloat.ofNat.spec_0`):
/// `Int.ofNat a`.
#[lean_obj::lean_export("Nat.cast._at_.Float.Model.UnpackedFloat.ofNat.spec_0")]
pub fn nat_cast_at_of_nat(a: Obj) -> Obj {
    of_nat_int(&Nat::from_obj(a)).into_obj()
}

fn of_nat_int(n: &Nat) -> lean_obj::Int {
    crate::arith::num::of_nat(n)
}

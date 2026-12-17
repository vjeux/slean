//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `FloatArray.instBEq.beq`: lean-types' `derive_hand::float_array_beq`.
#[lean_obj::lean_export("FloatArray.instBEq.beq", boxed)]
pub fn float_array_inst_beq_beq(a: lean_types::FloatArray, b: lean_types::FloatArray) -> bool {
    lean_types::derive_hand::float_array_beq(&a, &b)
}
lean_obj::import! {
    /// The closure compiled code builds over `FloatArray.instBEq.beq`.
    pap fn float_array_inst_beq_closure() -> lean_obj::closure::Closure = "l_FloatArray_instBEq_beq___boxed" / 2;
}
/// `FloatArray.instBEq`: the closure over its one method.
#[lean_obj::lean_export("FloatArray.instBEq", module = "Init.Data.FloatArray.Basic")]
pub fn float_array_inst_beq() -> lean_types::init::prelude::BEq<lean_types::FloatArray> {
    <lean_types::init::prelude::BEq<lean_types::FloatArray> as lean_types::init::prelude::BEqApi<lean_types::FloatArray>>::mk(
        lean_obj::Value::into_obj(float_array_inst_beq_closure()))
}
}

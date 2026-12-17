//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedOptionFlags.default`: a scalar constant.
#[lean_obj::lean_export("Lean.instInhabitedOptionFlags.default", module = "Lean.CoreM")]
pub fn lean_inst_inhabited_option_flags_default() -> u16 {
    0u16
}
/// `Lean.instInhabitedOptionFlags`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export("Lean.instInhabitedOptionFlags", module = "Lean.CoreM")]
pub fn lean_inst_inhabited_option_flags() -> u16 {
    lean_inst_inhabited_option_flags_default()
}
/// `Lean.instBEqOptionFlags.beq`.
#[lean_obj::lean_export("Lean.instBEqOptionFlags.beq", boxed)]
pub fn lean_inst_beq_option_flags_beq(a: u16, b: u16) -> bool {
    BEq::beq(&a, &b)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instBEqOptionFlags.beq`.
    pap fn lean_inst_beq_option_flags_closure() -> lean_obj::closure::Closure = "l_Lean_instBEqOptionFlags_beq___boxed" / 2;
}
/// `Lean.instBEqOptionFlags`: the closure over its one method.
#[lean_obj::lean_export("Lean.instBEqOptionFlags", module = "Lean.CoreM")]
pub fn lean_inst_beq_option_flags() -> lean_types::init::prelude::BEq<lean_types::Boxed<u16>> {
    <lean_types::init::prelude::BEq<lean_types::Boxed<u16>> as lean_types::init::prelude::BEqApi<lean_types::Boxed<u16>>>::mk(
        lean_obj::Value::into_obj(lean_inst_beq_option_flags_closure()))
}
/// `Lean.instHashableOptionFlags.hash`: its one field's hash mixed into 0.
#[lean_obj::lean_export("Lean.instHashableOptionFlags.hash", boxed)]
pub fn lean_inst_hashable_option_flags_hash(x: u16) -> u64 {
    lean_types::derive::mix_hash(0, Hashable::hash(&x))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instHashableOptionFlags.hash`.
    pap fn lean_inst_hashable_option_flags_closure() -> lean_obj::closure::Closure = "l_Lean_instHashableOptionFlags_hash___boxed" / 1;
}
/// `Lean.instHashableOptionFlags`: the closure over its one method.
#[lean_obj::lean_export("Lean.instHashableOptionFlags", module = "Lean.CoreM")]
pub fn lean_inst_hashable_option_flags() -> lean_types::init::prelude::Hashable<lean_types::Boxed<u16>> {
    <lean_types::init::prelude::Hashable<lean_types::Boxed<u16>> as lean_types::init::prelude::HashableApi<lean_types::Boxed<u16>>>::mk(
        lean_obj::Value::into_obj(lean_inst_hashable_option_flags_closure()))
}
}

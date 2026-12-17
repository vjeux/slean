//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Cadical.instInhabitedState.default`: a scalar constant.
#[lean_obj::lean_export("Lean.Cadical.instInhabitedState.default", module = "Lean.Cadical.Basic")]
pub fn lean_cadical_inst_inhabited_state_default() -> u16 {
    0u16
}
/// `Lean.Cadical.instInhabitedState`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export("Lean.Cadical.instInhabitedState", module = "Lean.Cadical.Basic")]
pub fn lean_cadical_inst_inhabited_state() -> u16 {
    lean_cadical_inst_inhabited_state_default()
}
/// `Lean.Cadical.instHashableState.hash`: its one field's hash mixed into 0.
#[lean_obj::lean_export("Lean.Cadical.instHashableState.hash", boxed)]
pub fn lean_cadical_inst_hashable_state_hash(x: u16) -> u64 {
    lean_types::derive::mix_hash(0, Hashable::hash(&x))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Cadical.instHashableState.hash`.
    pap fn lean_cadical_inst_hashable_state_closure() -> lean_obj::closure::Closure = "l_Lean_Cadical_instHashableState_hash___boxed" / 1;
}
/// `Lean.Cadical.instHashableState`: the closure over its one method.
#[lean_obj::lean_export("Lean.Cadical.instHashableState", module = "Lean.Cadical.Basic")]
pub fn lean_cadical_inst_hashable_state() -> lean_types::init::prelude::Hashable<lean_types::Boxed<u16>> {
    <lean_types::init::prelude::Hashable<lean_types::Boxed<u16>> as lean_types::init::prelude::HashableApi<lean_types::Boxed<u16>>>::mk(
        lean_obj::Value::into_obj(lean_cadical_inst_hashable_state_closure()))
}
/// `Lean.Cadical.Status.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Cadical.Status.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_cadical_status_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Cadical.instDecidableEqState`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Cadical.instDecidableEqState", boxed, types(x0 = "u16", x1 = "u16"))]
pub fn lean_cadical_inst_decidable_eq_state<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u16 = lean_types::BoxedScalar::to_bits(x_1) as u16;
    let x_2: u16 = lean_types::BoxedScalar::to_bits(x_2) as u16;
    let x_3: u8 = u8::from(x_1 == x_2);
    (x_3) != 0
}
/// `Lean.Cadical.instDecidableEqState.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Cadical.instDecidableEqState.decEq",
    boxed,
    types(x0 = "u16", x1 = "u16")
)]
pub fn lean_cadical_inst_decidable_eq_state_dec_eq<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u16 = lean_types::BoxedScalar::to_bits(x_1) as u16;
    let x_2: u16 = lean_types::BoxedScalar::to_bits(x_2) as u16;
    let x_3: u8 = u8::from(x_1 == x_2);
    (x_3) != 0
}
/// `Lean.Cadical.instDecidableEqStatus`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Cadical.instDecidableEqStatus", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::cadical::basic::Status", x1 = "lean_types::lean::cadical::basic::Status"))]
pub fn lean_cadical_inst_decidable_eq_status<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
}

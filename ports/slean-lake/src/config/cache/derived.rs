//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `_private.Lake.Config.Cache.0.Lake.CacheService.TransferKind.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferKind.ofNat",
    boxed,
    types(x0 = "&lean_obj::Nat")
)]
pub fn _private_lake_config_cache_0_lake_cache_service_transfer_kind_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: u8 = 1u8; x_4 } 1 => { let x_5: u8 = 0u8; x_5 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Lake.Config.Cache.0.Lake.CacheService.instDecidableEqTransferKind`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.instDecidableEqTransferKind",
    boxed,
    types(x0 = "u8", x1 = "u8")
)]
pub fn _private_lake_config_cache_0_lake_cache_service_inst_decidable_eq_transfer_kind<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar>(x_1: A1, x_2: A2) -> bool {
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
/// `Lake.CacheServiceKind.ofNat` (v4.37, `deriving DecidableEq`): a derived instance (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.CacheServiceKind.ofNat",
    boxed,
    types(x0 = "&lean_obj::Nat")
)]
pub fn lake_cache_service_kind_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: u8 = 1u8; x_4 } 1 => { let x_5: u8 = 0u8; x_5 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lake.instDecidableEqCacheServiceKind` (v4.37, `deriving DecidableEq`): a derived instance (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqCacheServiceKind",
    boxed,
    types(x0 = "u8", x1 = "u8")
)]
pub fn lake_inst_decidable_eq_cache_service_kind<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar>(x_1: A1, x_2: A2) -> bool {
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

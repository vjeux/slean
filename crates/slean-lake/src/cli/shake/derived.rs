//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.Shake.instInhabitedBitset.default`.
#[lean_obj::lean_export("Lake.Shake.instInhabitedBitset.default", module = "Lake.CLI.Shake")]
pub fn lake_shake_inst_inhabited_bitset_default() -> lean_types::lake::cli::shake::Bitset {
    <lean_types::lake::cli::shake::Bitset as Inhabited>::default_value()
}
/// `_private.Lake.CLI.Shake.0.Lake.Shake.instDecidableEqBitset`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.instDecidableEqBitset",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn _private_lake_cli_shake_0_lake_shake_inst_decidable_eq_bitset<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    (x_3) != 0
}
}

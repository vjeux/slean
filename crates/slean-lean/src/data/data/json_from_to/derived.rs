//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Array.toJson._redArg._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Array.toJson._redArg._lam_0",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lean_array_to_json_red_arg_lam_0<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x_1.clone()).apply(
        vec![x_2.clone()]);
    x_3
}
}

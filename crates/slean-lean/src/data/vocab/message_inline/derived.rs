//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedBaseMessage`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedBaseMessage", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_base_message<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_MKERRORSTRINGWITHPOS___CLOSED__2.get().clone();
        let i1_3: lean_obj::Obj = G_L_LEAN_INSTINHABITEDPOSITION_DEFAULT.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: u8 = 0u8; let i1_6: u8 = 2u8;
        let mut i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_4.clone(), i1_2.clone(),
        i1_1.clone()], 3).finish(); i1_7.make_mut().expect("a new constructor").set_u8(0, i1_5); i1_7.make_mut().expect(
        "a new constructor").set_u8(1, i1_6); i1_7.make_mut().expect("a new constructor").set_u8(2, i1_5); i1_7 };
    x_3
}
/// `Lean.instInhabitedBaseMessage.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedBaseMessage.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_base_message_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_MKERRORSTRINGWITHPOS___CLOSED__2.get().clone();
        let i1_3: lean_obj::Obj = G_L_LEAN_INSTINHABITEDPOSITION_DEFAULT.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: u8 = 0u8; let i1_6: u8 = 2u8;
        let mut i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_4.clone(), i1_2.clone(),
        i1_1.clone()], 3).finish(); i1_7.make_mut().expect("a new constructor").set_u8(0, i1_5); i1_7.make_mut().expect(
        "a new constructor").set_u8(1, i1_6); i1_7.make_mut().expect("a new constructor").set_u8(2, i1_5); i1_7 };
    x_3
}
/// `Lean.instFromJsonBaseMessage`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instFromJsonBaseMessage", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>"))]
pub fn lean_inst_from_json_base_message<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_instfromjsonbasemessage_fromjson_2(lean_obj::Obj::boxed(
        0), x_2.clone()));
    x_3
}
/// `Lean.instToJsonBaseMessage`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instToJsonBaseMessage", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_inst_to_json_base_message<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_insttojsonbasemessage_tojson_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
}
lean_obj::import! {
    pap fn pap_l_lean_instfromjsonbasemessage_fromjson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instFromJsonBaseMessage_fromJson" / 3;
    pap fn pap_l_lean_insttojsonbasemessage_tojson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instToJsonBaseMessage_toJson" / 3;
}
lean_obj::global! {
    /// The constant `l_Lean_instInhabitedPosition_default`.
    pub static G_L_LEAN_INSTINHABITEDPOSITION_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedPosition_default";
}
lean_types::lean_items! {
/// `Lean.mkErrorStringWithPos._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_MKERRORSTRINGWITHPOS___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
}

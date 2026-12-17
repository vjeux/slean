//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.instReprSimpCongrTheorem.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Meta.instReprSimpCongrTheorem.repr.spec_0.spec_0.spec_2.spec_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Meta.instReprSimpCongrTheorem.repr.spec_0.spec_0.spec_2.spec_3",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lean_meta_inst_repr_simp_congr_theorem_repr_spec_0_spec_0_spec_2_spec_3<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = call_l_nat_reprfast(x_4.clone());
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_10.clone()], 0).finish();
        let x_12: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_meta_instreprsimpcongrtheorem_repr_spec_0_spec_0_spec_2_spec_3(
        x_1.clone(), x_11.clone(), x_5.clone()); x_12 }; match x_7 as usize { 0 => { x_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); x_6.make_mut().expect("a constructor").set(1, x_1.clone());
        x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_13.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_14: u8 = u8::from(
        !x_3.is_exclusive()); match x_14 as usize { 0 => {  jp_1(x_3.clone(), x_14) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_14) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_meta_instreprsimpcongrtheorem_repr_spec_0_spec_0_spec_2_spec_3(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_instReprSimpCongrTheorem_repr_spec__0_spec__0_spec__2_spec__3";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
}

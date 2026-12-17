//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Structural.instReprRecArgInfo.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_1.spec_3.spec_5`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_1.spec_3.spec_5",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lean_elab_structural_inst_repr_rec_arg_info_repr_spec_0_spec_1_spec_3_spec_5<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_10: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_4.clone(), x_9.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__1.get().clone();
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut i1_5: lean_obj::Obj,
        i1_6: u8| { let i1_7: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__3.get().clone();
        let i1_8: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone());
        let jp_2 = |i1_9: lean_obj::Obj| { let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_7.clone(),
        i1_9.clone()], 0).finish(); let i1_11: lean_obj::Obj = call_l_repr_addappparen(i1_10.clone(), &i1_2); i1_11 };
        match i1_6 as usize { 0 => { i1_5.make_mut().expect("a constructor").set_tag(3, 1, 0); i1_5.make_mut().expect(
        "a constructor").set(0, i1_8.clone()); jp_2(
        i1_5.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [i1_8.clone()], 0).finish(); jp_2(
        i1_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let i1_13: u8 = u8::from(
        !i1_1.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_1.clone(), i1_13) } 1 => {  jp_1(
        lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(),
        x_10.clone()], 0).finish(); let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_1.clone(), x_11.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(
        i1_3.tag().expect("an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_10: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_4.clone(), i1_9.clone(),);
         match i2_1.unbox().unwrap_or_else(|| usize::from(i2_1.tag().expect(
        "an object"))) { 0 => { let i2_3: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__1.get().clone();
        i2_3 } 1 => { let i2_4: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut i2_5: lean_obj::Obj,
        i2_6: u8| { let i2_7: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__3.get().clone();
        let i2_8: lean_obj::Obj = call_l_nat_reprfast(i2_4.clone());
        let jp_2 = |i2_9: lean_obj::Obj| { let i2_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_7.clone(),
        i2_9.clone()], 0).finish(); let i2_11: lean_obj::Obj = call_l_repr_addappparen(i2_10.clone(), &i2_2); i2_11 };
        match i2_6 as usize { 0 => { i2_5.make_mut().expect("a constructor").set_tag(3, 1, 0); i2_5.make_mut().expect(
        "a constructor").set(0, i2_8.clone()); jp_2(
        i2_5.clone()) } 1 => { let i2_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [i2_8.clone()], 0).finish(); jp_2(
        i2_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let i2_13: u8 = u8::from(
        !i2_1.is_exclusive()); match i2_13 as usize { 0 => {  jp_1(i2_1.clone(), i2_13) } 1 => {  jp_1(
        lean_obj::Obj::boxed(0), i2_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_8.clone(),
        i1_10.clone()], 0).finish();
        let i1_12: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_elab_structural_instreprrecarginfo_repr_spec_0_spec_1_spec_3_spec_5(
        i1_1.clone(), i1_11.clone(), i1_5.clone()); i1_12 }; match i1_7 as usize { 0 => { i1_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect("a constructor").set(1, i1_1.clone());
        i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_13.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_14: u8 = u8::from(!i1_3.is_exclusive()); match i1_14 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_14) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_14) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_12 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_13.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_14: u8 = u8::from(
        !x_3.is_exclusive()); match x_14 as usize { 0 => {  jp_1(x_3.clone(), x_14) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_14) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_1.spec_3.spec_6.spec_8`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_1.spec_3.spec_6.spec_8",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lean_elab_structural_inst_repr_rec_arg_info_repr_spec_1_spec_3_spec_6_spec_8<A1: lean_obj::Value,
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
        let x_12: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_elab_structural_instreprrecarginfo_repr_spec_1_spec_3_spec_6_spec_8(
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
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_elab_structural_instreprrecarginfo_repr_spec_0_spec_1_spec_3_spec_5(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_Structural_instReprRecArgInfo_repr_spec__0_spec__1_spec__3_spec__5";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_elab_structural_instreprrecarginfo_repr_spec_1_spec_3_spec_6_spec_8(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_Structural_instReprRecArgInfo_repr_spec__1_spec__3_spec__6_spec__8";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
    fn call_l_repr_addappparen(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Repr_addAppParen";
}
lean_types::lean_items! {
/// `Option.repr._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("none"));
    x_1
});
/// `Option.repr._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Option.repr._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("some "));
    x_1
});
/// `Option.repr._at_.Array.repr._at_.Lean.Elab.Structural.instReprRecArgInfo.repr.spec_0.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_OPTION_REPR___AT___00ARRAY_REPR___AT___00LEAN_ELAB_STRUCTURAL_INSTREPRRECARGINFO_REPR_SPEC__0_SPEC__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}

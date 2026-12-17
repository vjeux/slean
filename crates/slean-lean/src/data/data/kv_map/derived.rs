//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instReprKVMap.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg",
    types(x0 = "lean_obj::Obj")
)]
pub fn prod_repr_at_list_repr_at_lean_inst_repr_kvmap_repr_spec_0_spec_0_red_arg<A1: lean_obj::Value>(
        x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let jp_1 = |mut x_4: lean_obj::Obj, x_5: u8| { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = call_l_lean_name_reprprec(x_2.clone(), &x_6);
        let x_8: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let jp_2 = |x_9: lean_obj::Obj| { let x_10: lean_obj::Obj = call_l_lean_instreprdatavalue_repr(x_3.clone(), &x_6);
        let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_10.clone(), x_9.clone()], 0).finish();
        let x_12: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_11.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_3: lean_obj::Obj = call_l_list_reverseaux_redarg(
        i1_1.clone(), i1_2.clone()); i1_3 };
        let x_13: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__3.get().clone();
        let x_14: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_12.clone(), x_13.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        match i1_4.unbox().unwrap_or_else(|| usize::from(i1_4.tag().expect(
        "an object"))) { 0 => { let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        i1_5 } _ => { let i1_6: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_7: lean_obj::Obj = call_l_list_foldl_at_00std_format_joinsep_at_00prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_spec_2_spec_3(
        i1_2.clone(), i1_6.clone(), i1_4.clone()); i1_7 } } } _ => unreachable!("a constructor the case lists") } };
        let x_15: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__6.get().clone();
        let x_16: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__7.get().clone();
        let x_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_16.clone(), x_14.clone()], 0).finish();
        let x_18: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__8.get().clone();
        let x_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_17.clone(), x_18.clone()], 0).finish();
        let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_15.clone(), x_19.clone()], 0).finish();
        let x_21: u8 = 0u8; let mut x_22: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_20.clone()], 1).finish();
        x_22.make_mut().expect("a new constructor").set_u8(0, x_21); x_22 };
        match x_5 as usize { 0 => { x_4.make_mut().expect("a constructor").set_tag(1, 2, 0); x_4.make_mut().expect(
        "a constructor").set(1, x_8.clone()); x_4.make_mut().expect("a constructor").set(0, x_7.clone()); jp_2(
        x_4.clone()) } 1 => { let x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_7.clone(), x_8.clone()],
        0).finish(); jp_2(x_23.clone()) } _ => unreachable!("a constructor the case lists") } };
    let x_24: u8 = u8::from(!x_1.is_exclusive());
    match x_24 as usize { 0 => {  jp_1(x_1.clone(), x_24) } 1 => {  jp_1(lean_obj::Obj::boxed(0),
        x_24) } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_1.spec_4.spec_6`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_1.spec_4.spec_6",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_list_repr_at_lean_inst_repr_kvmap_repr_spec_0_spec_1_spec_4_spec_6<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = call_l_prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_redarg(
        x_4.clone()); let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        x_1.clone(), x_10.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(
        0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = call_l_prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_redarg(
        i1_4.clone()); let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_8.clone(), i1_9.clone()], 0).finish();
        let i1_11: lean_obj::Obj = { let (i2_1, i2_2, i2_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        i1_1.clone(), i1_10.clone(), i1_5.clone(),);  match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => {  i2_2 } 1 => { let i2_4: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(
        0).clone(); let i2_5: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i2_6: lean_obj::Obj,
        i2_7: u8| { let jp_2 = |i2_8: lean_obj::Obj| { let i2_9: lean_obj::Obj = call_l_prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_redarg(
        i2_4.clone()); let i2_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_8.clone(), i2_9.clone()], 0).finish();
        let i2_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_1_spec_4_spec_6(
        i2_1.clone(), i2_10.clone(), i2_5.clone()); i2_11 }; match i2_7 as usize { 0 => { i2_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i2_6.make_mut().expect("a constructor").set(1, i2_1.clone());
        i2_6.make_mut().expect("a constructor").set(0, i2_2.clone()); jp_2(
        i2_6.clone()) } 1 => { let i2_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_2.clone(), i2_1.clone()],
        0).finish(); jp_2(i2_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i2_13: u8 = u8::from(!i2_3.is_exclusive()); match i2_13 as usize { 0 => {  jp_1(i2_3.clone(),
        i2_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i2_13) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; i1_11 };
        match i1_7 as usize { 0 => { i1_6.make_mut().expect("a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect(
        "a constructor").set(1, i1_1.clone()); i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_13: u8 = u8::from(!i1_3.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_11 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_13: u8 = u8::from(
        !x_3.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_3.clone(), x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `List.foldl._at_.Std.Format.joinSep._at_.Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0.spec_2.spec_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.Std.Format.joinSep._at_.Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0.spec_2.spec_3",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_std_format_join_sep_at_prod_repr_at_list_repr_at_lean_inst_repr_kvmap_repr_spec_0_spec_0_spec_2_spec_3<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(),
        x_4.clone()], 0).finish(); let x_10: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_1.clone(), x_9.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(
        i1_3.tag().expect("an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_8.clone(),
        i1_4.clone()], 0).finish();
        let i1_10: lean_obj::Obj = call_l_list_foldl_at_00std_format_joinsep_at_00prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_spec_2_spec_3(
        i1_1.clone(), i1_9.clone(), i1_5.clone()); i1_10 }; match i1_7 as usize { 0 => { i1_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect("a constructor").set(1, i1_1.clone());
        i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_11.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_12: u8 = u8::from(!i1_3.is_exclusive()); match i1_12 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_12) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_12) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_10 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_11.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_12: u8 = u8::from(
        !x_3.is_exclusive()); match x_12 as usize { 0 => {  jp_1(x_3.clone(), x_12) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_12) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lean_instreprdatavalue_repr(a0: lean_obj::Obj,
        a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instReprDataValue_repr";
    fn call_l_lean_name_reprprec(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_reprPrec";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_1_spec_4_spec_6(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprKVMap_repr_spec__0_spec__1_spec__4_spec__6";
    fn call_l_list_foldl_at_00std_format_joinsep_at_00prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_spec_2_spec_3(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprKVMap_repr_spec__0_spec__0_spec__2_spec__3";
    fn call_l_list_reverseaux_redarg(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_List_reverseAux___redArg";
    fn call_l_prod_repr_at_00list_repr_at_00lean_instreprkvmap_repr_spec_0_spec_0_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Prod_repr___at___00List_repr___at___00Lean_instReprKVMap_repr_spec__0_spec__0___redArg";
}
lean_types::lean_items! {
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("("));
    x_1
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(")"));
    x_1
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Prod.repr._at_.List.repr._at_.Lean.instReprKVMap.repr.spec_0.spec_0._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_PROD_REPR___AT___00LIST_REPR___AT___00LEAN_INSTREPRKVMAP_REPR_SPEC__0_SPEC__0___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}
